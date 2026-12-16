module

public import EthLib.Cryptography.Proofs.Hash.Keccak.OneBlock
public import EthLib.Cryptography.Proofs.Hash.Keccak.Shake

/-!
# Proofs: one-block SHAKE256/320 over a random permutation

A message of at most 135 bytes pads to one block of 136 bytes.

SHAKE256/320 of it is the first 320 bits of one permutation call with suffix `0x1F`.

Table 4 of [FIPS 202][fips] gives 160-bit collision and ≥ 256-bit preimage strength at `d = 320`.

[fips]: https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open OracleComp OracleSpec ENNReal EthLib.Cryptography.LazyPermutation
open EthLib.Base (byteAtOrZero)

/-! ## Digest width and squeezing -/

/-- Digest width of SHAKE256/320 in bytes (`320` bits). -/
abbrev DIGEST_LEN_320 : Nat := 40

/-- The first 320 bits (40 bytes) of a Keccak state: lanes 0 to 4, least significant byte first. -/
def squeeze320 (S : State) : Vector UInt8 DIGEST_LEN_320 :=
  let b (v : UInt64) (j : UInt64) : UInt8 := (v >>> (8 * j)).toUInt8
  #v[b S.a0 0, b S.a0 1, b S.a0 2, b S.a0 3, b S.a0 4, b S.a0 5, b S.a0 6, b S.a0 7,
     b S.a1 0, b S.a1 1, b S.a1 2, b S.a1 3, b S.a1 4, b S.a1 5, b S.a1 6, b S.a1 7,
     b S.a2 0, b S.a2 1, b S.a2 2, b S.a2 3, b S.a2 4, b S.a2 5, b S.a2 6, b S.a2 7,
     b S.a3 0, b S.a3 1, b S.a3 2, b S.a3 3, b S.a3 4, b S.a3 5, b S.a3 6, b S.a3 7,
     b S.a4 0, b S.a4 1, b S.a4 2, b S.a4 3, b S.a4 4, b S.a4 5, b S.a4 6, b S.a4 7]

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

/-- Squeezing 40 bytes from byte 0 of a state matches `squeeze320`. -/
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

/-- The state `P_0 || 0^c` of SHAKE256 for a one-block message, with suffix byte `0x1F`. -/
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

/-! ## Single-permutation 80-byte compression -/

/-- Little-endian 64-bit lane from 8 bytes of a 40-byte vector starting at byte `8 * idx`. -/
def vecLane40 (v : Vector UInt8 40) (idx : Fin 5) : UInt64 :=
  let i := 8 * idx.val
  (v[i]'(by omega)).toUInt64 |||
    (v[i + 1]'(by omega)).toUInt64 <<< 8 |||
    (v[i + 2]'(by omega)).toUInt64 <<< 16 |||
    (v[i + 3]'(by omega)).toUInt64 <<< 24 |||
    (v[i + 4]'(by omega)).toUInt64 <<< 32 |||
    (v[i + 5]'(by omega)).toUInt64 <<< 40 |||
    (v[i + 6]'(by omega)).toUInt64 <<< 48 |||
    (v[i + 7]'(by omega)).toUInt64 <<< 56

/-- Initial Keccak-f[1600] state for an 80-byte SHAKE256 input `left || right`.

Lanes 0–4 hold `left`, 5–9 hold `right`, lane 10 is `0x1F`, lane 16 is `0x80 << 56`. -/
def compress80ShakeState (left right : Vector UInt8 40) : State :=
  { a0 := vecLane40 left ⟨0, by decide⟩
    a1 := vecLane40 left ⟨1, by decide⟩
    a2 := vecLane40 left ⟨2, by decide⟩
    a3 := vecLane40 left ⟨3, by decide⟩
    a4 := vecLane40 left ⟨4, by decide⟩
    a5 := vecLane40 right ⟨0, by decide⟩
    a6 := vecLane40 right ⟨1, by decide⟩
    a7 := vecLane40 right ⟨2, by decide⟩
    a8 := vecLane40 right ⟨3, by decide⟩
    a9 := vecLane40 right ⟨4, by decide⟩
    a10 := (0x1F : UInt8).toUInt64
    a11 := 0, a12 := 0, a13 := 0, a14 := 0, a15 := 0
    a16 := (0x80 : UInt64) <<< 56
    a17 := 0, a18 := 0, a19 := 0, a20 := 0, a21 := 0, a22 := 0, a23 := 0, a24 := 0 }

/-- Single-permutation 80-byte to 40-byte SHAKE256/320 compression. -/
def compress80Shake (left right : Vector UInt8 40) : Vector UInt8 DIGEST_LEN_320 :=
  squeeze320 (keccakF (compress80ShakeState left right))

private theorem byteAtOrZero_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    byteAtOrZero (a ++ b) i = byteAtOrZero a i := by
  unfold byteAtOrZero
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  simp only [h1, h, ↓reduceDIte]
  exact ByteArray.getElem_append_left h

private theorem byteAtOrZero_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    byteAtOrZero (a ++ b) i = byteAtOrZero b (i - a.size) := by
  unfold byteAtOrZero
  by_cases hb : i - a.size < b.size
  · have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [h1, hb, ↓reduceDIte]
    exact ByteArray.getElem_append_right h
  · have h1 : ¬ (i < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    simp only [h1, hb, ↓reduceDIte]

private theorem byteAtOrZero_vec40 (v : Vector UInt8 40) (i : Nat) (hi : i < 40) :
    byteAtOrZero ⟨v.toArray⟩ i = v[i] := by
  unfold byteAtOrZero
  have hsz : (ByteArray.mk v.toArray).size = 40 := by simp [ByteArray.size]
  have hlt : i < (ByteArray.mk v.toArray).size := by omega
  simp only [hlt, ↓reduceDIte]
  rfl

private theorem byteAtOrZero_concat80_left (left right : Vector UInt8 40) (i : Nat) (hi : i < 40) :
    byteAtOrZero (⟨left.toArray⟩ ++ ⟨right.toArray⟩) i = left[i] := by
  have hsz : (ByteArray.mk left.toArray).size = 40 := by simp [ByteArray.size]
  rw [byteAtOrZero_append_left _ _ i (by omega)]
  exact byteAtOrZero_vec40 left i hi

private theorem byteAtOrZero_concat80_right (left right : Vector UInt8 40) (i : Nat)
    (hlo : 40 ≤ i) (hhi : i < 80) :
    byteAtOrZero (⟨left.toArray⟩ ++ ⟨right.toArray⟩) i = right[i - 40]'(by omega) := by
  have hsz : (ByteArray.mk left.toArray).size = 40 := by simp [ByteArray.size]
  rw [byteAtOrZero_append_right _ _ i (by omega), hsz]
  exact byteAtOrZero_vec40 right (i - 40) (by omega)

private theorem byteAtOrZero_concat80_past (left right : Vector UInt8 40) (i : Nat) (hge : 80 ≤ i) :
    byteAtOrZero (⟨left.toArray⟩ ++ ⟨right.toArray⟩) i = 0 := by
  unfold byteAtOrZero
  have hsz : (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size = 80 := by
    simp [ByteArray.size]
  have hnot : ¬ (i < (ByteArray.mk left.toArray ++ ByteArray.mk right.toArray).size) := by omega
  simp only [hnot, ↓reduceDIte]

private theorem laneAt_concat80_left (left right : Vector UInt8 40) (idx : Fin 5) :
    Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) (8 * idx.val) = vecLane40 left idx := by
  unfold Internal.laneAt vecLane40
  rw [byteAtOrZero_concat80_left left right (8 * idx.val) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 1) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 2) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 3) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 4) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 5) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 6) (by omega),
      byteAtOrZero_concat80_left left right (8 * idx.val + 7) (by omega)]

private theorem laneAt_concat80_right (left right : Vector UInt8 40) (idx : Fin 5) :
    Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) (40 + 8 * idx.val) =
      vecLane40 right idx := by
  unfold Internal.laneAt vecLane40
  rw [byteAtOrZero_concat80_right left right (40 + 8 * idx.val) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 1) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 2) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 3) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 4) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 5) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 6) (by omega) (by omega),
      byteAtOrZero_concat80_right left right (40 + 8 * idx.val + 7) (by omega) (by omega)]
  have h0 : 40 + 8 * idx.val - 40 = 8 * idx.val := by omega
  have h1 : 40 + 8 * idx.val + 1 - 40 = 8 * idx.val + 1 := by omega
  have h2 : 40 + 8 * idx.val + 2 - 40 = 8 * idx.val + 2 := by omega
  have h3 : 40 + 8 * idx.val + 3 - 40 = 8 * idx.val + 3 := by omega
  have h4 : 40 + 8 * idx.val + 4 - 40 = 8 * idx.val + 4 := by omega
  have h5 : 40 + 8 * idx.val + 5 - 40 = 8 * idx.val + 5 := by omega
  have h6 : 40 + 8 * idx.val + 6 - 40 = 8 * idx.val + 6 := by omega
  have h7 : 40 + 8 * idx.val + 7 - 40 = 8 * idx.val + 7 := by omega
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem laneAt_concat80_zero (left right : Vector UInt8 40) (off : Nat) (hge : 80 ≤ off) :
    Internal.laneAt (⟨left.toArray⟩ ++ ⟨right.toArray⟩) off = 0 := by
  unfold Internal.laneAt
  rw [byteAtOrZero_concat80_past left right off (by omega),
      byteAtOrZero_concat80_past left right (off + 1) (by omega),
      byteAtOrZero_concat80_past left right (off + 2) (by omega),
      byteAtOrZero_concat80_past left right (off + 3) (by omega),
      byteAtOrZero_concat80_past left right (off + 4) (by omega),
      byteAtOrZero_concat80_past left right (off + 5) (by omega),
      byteAtOrZero_concat80_past left right (off + 6) (by omega),
      byteAtOrZero_concat80_past left right (off + 7) (by omega)]
  decide +kernel

/-- Single-permutation 80-byte compression agrees with `shake256 (left ++ right) 40`. -/
theorem compress80Shake_eq_shake256 (left right : Vector UInt8 40) :
    (⟨(compress80Shake left right).toArray⟩ : ByteArray) =
      shake256 (⟨left.toArray⟩ ++ ⟨right.toArray⟩) 40 := by
  set msg : ByteArray := ⟨left.toArray⟩ ++ ⟨right.toArray⟩
  have hsz : msg.size = 80 := by simp [msg, ByteArray.size]
  have hstate : Id.run (Internal.stateBeforeLastPermutation (m := Id) (fun S => pure (keccakF S))
      RATE_256 0x1F 80 (Internal.laneAt msg)) = compress80ShakeState left right := by
    unfold Internal.stateBeforeLastPermutation RATE_256
    simp only [show (80 : Nat) / 136 = 0 by decide, show (80 : Nat) % 136 = 80 by decide,
      show 136 * 0 = 0 by decide, show 136 - 1 = 135 by decide,
      Internal.absorbBlocks, Id.run, Pure.pure, Bind.bind]
    unfold Internal.absorbBlock Internal.blockLane Internal.xorBlockByte State.zero State.xorLane
      compress80ShakeState
    have hl0 := laneAt_concat80_left left right ⟨0, by decide⟩
    have hl1 := laneAt_concat80_left left right ⟨1, by decide⟩
    have hl2 := laneAt_concat80_left left right ⟨2, by decide⟩
    have hl3 := laneAt_concat80_left left right ⟨3, by decide⟩
    have hl4 := laneAt_concat80_left left right ⟨4, by decide⟩
    have hr0 := laneAt_concat80_right left right ⟨0, by decide⟩
    have hr1 := laneAt_concat80_right left right ⟨1, by decide⟩
    have hr2 := laneAt_concat80_right left right ⟨2, by decide⟩
    have hr3 := laneAt_concat80_right left right ⟨3, by decide⟩
    have hr4 := laneAt_concat80_right left right ⟨4, by decide⟩
    have hz10 := laneAt_concat80_zero left right 80 (by decide)
    have hz11 := laneAt_concat80_zero left right 88 (by decide)
    have hz12 := laneAt_concat80_zero left right 96 (by decide)
    have hz13 := laneAt_concat80_zero left right 104 (by decide)
    have hz14 := laneAt_concat80_zero left right 112 (by decide)
    have hz15 := laneAt_concat80_zero left right 120 (by decide)
    have hz16 := laneAt_concat80_zero left right 128 (by decide)
    simp only [msg] at hl0 hl1 hl2 hl3 hl4 hr0 hr1 hr2 hr3 hr4 hz10 hz11 hz12 hz13 hz14 hz15 hz16 ⊢
    simp only [show (0 : Nat) + 8 * 0 = 0 by decide, show (0 : Nat) + 8 * 1 = 8 by decide,
      show (0 : Nat) + 8 * 2 = 16 by decide, show (0 : Nat) + 8 * 3 = 24 by decide,
      show (0 : Nat) + 8 * 4 = 32 by decide, show (0 : Nat) + 8 * 5 = 40 by decide,
      show (0 : Nat) + 8 * 6 = 48 by decide, show (0 : Nat) + 8 * 7 = 56 by decide,
      show (0 : Nat) + 8 * 8 = 64 by decide, show (0 : Nat) + 8 * 9 = 72 by decide,
      show (0 : Nat) + 8 * 10 = 80 by decide, show (0 : Nat) + 8 * 11 = 88 by decide,
      show (0 : Nat) + 8 * 12 = 96 by decide, show (0 : Nat) + 8 * 13 = 104 by decide,
      show (0 : Nat) + 8 * 14 = 112 by decide, show (0 : Nat) + 8 * 15 = 120 by decide,
      show (0 : Nat) + 8 * 16 = 128 by decide, show (80 : Nat) / 8 = 10 by decide,
      show (80 : Nat) % 8 = 0 by decide, show (135 : Nat) / 8 = 16 by decide,
      show (135 : Nat) % 8 = 7 by decide,
      Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte,
      hl0, hl1, hl2, hl3, hl4, hr0, hr1, hr2, hr3, hr4, hz10, hz11, hz12, hz13, hz14, hz15, hz16,
      UInt64.zero_xor, UInt64.xor_zero]
    rfl
  rw [shake256, Internal.spongeAbsorb, hsz]
  have hrun : Id.run (Internal.stateBeforeLastPermutation (m := Id) (fun S => pure (keccakF S))
      RATE_256 0x1F 80 (Internal.laneAt msg) >>= fun S => pure (keccakF S)) =
      keccakF (compress80ShakeState left right) := by
    change keccakF (Id.run (Internal.stateBeforeLastPermutation (m := Id)
      (fun S => pure (keccakF S)) RATE_256 0x1F 80 (Internal.laneAt msg))) = _
    rw [hstate]
  rw [hrun, compress80Shake, ← squeeze320_eq_squeezeBytes]

/-! ## Encoding and fiber bounds -/

private theorem lane_eq_get (S : State) (x y : Fin 5) :
    S.lane x y = S.get ⟨x.val + 5 * y.val, by omega⟩ := by
  fin_cases x <;> fin_cases y <;> rfl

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
  · rw [lane_eq_get, lane_eq_get, State.get_xorLane]
  · unfold RATE_256 at *; omega

/-- Every one-block SHAKE256 state has a zero capacity. -/
theorem shakeOneBlockState_mem_zeroCapacity (msg : ByteArray) :
    shakeOneBlockState msg ∈ zeroCapacity := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x y h => ?_⟩
  unfold shakeOneBlockState Internal.xorBlockByte
  split
  · rename_i hp
    have hbase := (Finset.mem_filter.1 (oneBlockState_mem_zeroCapacity msg)).2 x y h
    rw [lane_eq_get, State.get_xorLane]
    have hneq : x.val + 5 * y.val ≠ msg.size / 8 := by unfold RATE_256 at hp; omega
    simp only [hneq, ↓reduceIte, ← lane_eq_get, hbase]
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
    rw [byte_eq_get _ k hk200, lane_eq_get]
    have hidx : (⟨(k / 8) % 5 + 5 * (k / 40), by omega⟩ : Fin 25) = ⟨k / 8, by omega⟩ := by
      apply Fin.ext
      dsimp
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

For `q` forward/inverse calls (`Q = q + 2`), short-message collision chance is at most this ratio.

Bound: `(Q(Q - 1)/2 * 2^1280 + Q * 2^1088) / (2^1600 - Q)`, near `Q(Q - 1)/2^321 + Q/2^512`. -/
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

For `q` forward/inverse calls (`Q = q + 1`), short-message preimage chance is at most this ratio.

The ratio is `Q (2^1280 + 2^1088) / (2^1600 - Q)`, about `Q / 2^320 + Q / 2^512`. -/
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
