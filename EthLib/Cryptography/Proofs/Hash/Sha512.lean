module

public import EthLib.Cryptography.Hash.Sha512
public import EthLib.Cryptography.Proofs.Hash.Padding
public import EthLib.Cryptography.Proofs.Hash.PrimeRoots

/-!
# Proofs: SHA-512

The constants are the ones that FIPS 180-4 derives from the roots of the first primes.

The message schedule of every block agrees with a model of FIPS 180-4 over 64-bit bit vectors.

The padded message is whole 128-byte blocks, and every digest is 64 bytes long.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Sha512

/-! ## The constants -/

/--
The initial hash value is the one that FIPS 180-4 §5.3.5 derives.

It comes from the square roots of the first 8 primes.

So no initial word is taken on trust.
-/
theorem IV_from_primes :
    (PrimeRoots.smallPrimes 20).length = 8 ∧ IV.toList.length = 8 ∧
      ((PrimeRoots.smallPrimes 20).zip (IV.toList.map UInt64.toNat)).all
        (fun pair => PrimeRoots.squareRootFraction 64 pair.1 pair.2) = true := by
  decide +kernel

/--
The round constants are the ones that FIPS 180-4 §4.2.3 derives.

They come from the cube roots of the first 80 primes.

So no round constant is taken on trust.
-/
theorem K_from_primes :
    (PrimeRoots.smallPrimes 410).length = 80 ∧ K.toList.length = 80 ∧
      ((PrimeRoots.smallPrimes 410).zip (K.toList.map UInt64.toNat)).all
        (fun pair => PrimeRoots.cubeRootFraction 64 pair.1 pair.2) = true := by
  decide +kernel

/-! ## The message schedule -/

namespace Spec

/-- A word whose arithmetic is modulo 2^64, FIPS 180-4 §3.2. -/
abbrev Word := BitVec 64

/-- σ0 of FIPS 180-4 §4.1.3 (4.12). -/
def small0 (x : Word) : Word := x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)

/-- σ1 of FIPS 180-4 §4.1.3 (4.13). -/
def small1 (x : Word) : Word := x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)

/-- The message schedule of FIPS 180-4 §6.4.2, step 1, as a recurrence. -/
def messageWord (input : Vector Word 16) (t : Nat) : Word :=
  if early : t < 16 then input[t]
  else
    small1 (messageWord input (t - 2)) + messageWord input (t - 7) +
      small0 (messageWord input (t - 15)) + messageWord input (t - 16)
termination_by t

/-- Eight bytes read as one big-endian word, FIPS 180-4 §3.1. -/
def inputWord (block : ByteArray) (start : Nat) : Word :=
  (BitVec.ofNat 64 block[start]!.toNat) <<< 56 |||
    (BitVec.ofNat 64 block[start + 1]!.toNat) <<< 48 |||
    (BitVec.ofNat 64 block[start + 2]!.toNat) <<< 40 |||
    (BitVec.ofNat 64 block[start + 3]!.toNat) <<< 32 |||
    (BitVec.ofNat 64 block[start + 4]!.toNat) <<< 24 |||
    (BitVec.ofNat 64 block[start + 5]!.toNat) <<< 16 |||
    (BitVec.ofNat 64 block[start + 6]!.toNat) <<< 8 |||
    BitVec.ofNat 64 block[start + 7]!.toNat

/-- The sixteen words of the block starting at a byte offset, FIPS 180-4 §5.2.2. -/
def inputWords (block : ByteArray) (start : Nat) : Vector Word 16 :=
  Vector.ofFn fun t => inputWord block (start + 8 * t.val)

end Spec

/-- The executable σ0 is σ0 of FIPS 180-4 §4.1.3. -/
theorem smallSigma0_toBitVec (x : UInt64) : (smallSigma0 x).toBitVec = Spec.small0 x.toBitVec := by
  -- Each pair of shifts joined by an or is a rotation.
  simp [smallSigma0, rotr, WORD_BITS, shr, Spec.small0, BitVec.rotateRight_def]

/-- The executable σ1 is σ1 of FIPS 180-4 §4.1.3. -/
theorem smallSigma1_toBitVec (x : UInt64) : (smallSigma1 x).toBitVec = Spec.small1 x.toBitVec := by
  simp [smallSigma1, rotr, WORD_BITS, shr, Spec.small1, BitVec.rotateRight_def]

/-- Eight bytes of a byte array, read as one big-endian word, FIPS 180-4 §3.1. -/
theorem big64_toBitVec (b : ByteArray) (off : Nat) :
    (big64 b[off]! b[off + 1]! b[off + 2]! b[off + 3]! b[off + 4]! b[off + 5]! b[off + 6]!
      b[off + 7]!).toBitVec = Spec.inputWord b off := by
  -- Widening a byte keeps its value.
  have byte (v : UInt8) : v.toBitVec.setWidth 64 = BitVec.ofNat 64 v.toNat :=
    BitVec.eq_of_toNat_eq (by simp)
  simp [big64, Spec.inputWord, byte]

/--
The schedule words `W_t` to `W_(t+15)` of the model, as machine words.

The block starts at a byte offset.
-/
def scheduleWindow (block : ByteArray) (start t : Nat) : Window :=
  let word (i : Nat) := UInt64.ofBitVec (Spec.messageWord (Spec.inputWords block start) (t + i))
  ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7,
    word 8, word 9, word 10, word 11, word 12, word 13, word 14, word 15⟩

/-- The first window holds the words of the block, FIPS 180-4 §6.4.2, step 1. -/
theorem ofBlock_eq_scheduleWindow (block : ByteArray) (start : Nat)
    (whole : start + 128 ≤ block.size) :
    Window.ofBlock block start whole = scheduleWindow block start 0 := by
  -- Each of the sixteen words reads eight bytes of the block.
  have word (i : Nat) (input : i < 16) :
      big64 (block[start + 8 * i]'(by omega)) (block[start + 8 * i + 1]'(by omega))
          (block[start + 8 * i + 2]'(by omega)) (block[start + 8 * i + 3]'(by omega))
          (block[start + 8 * i + 4]'(by omega)) (block[start + 8 * i + 5]'(by omega))
          (block[start + 8 * i + 6]'(by omega)) (block[start + 8 * i + 7]'(by omega))
        = UInt64.ofBitVec (Spec.messageWord (Spec.inputWords block start) (0 + i)) := by
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_ofBitVec, Nat.zero_add, Spec.messageWord]
    simp only [input, ↓reduceDIte, Spec.inputWords, Vector.getElem_ofFn]
    have read := big64_toBitVec block (start + 8 * i)
    simp (disch := omega) only [getElem!_pos] at read
    exact read
  simp (disch := decide) only [Window.ofBlock, scheduleWindow, word]
  -- The window numbers its words in `Fin 16`, whose values `0` to `15` are those numbers.
  rfl

/-- The schedule one word later: the window drops `W_t` and gains `W_(t+16)`. -/
private def shift (w : Window) : Window :=
  ⟨w.w1, w.w2, w.w3, w.w4, w.w5, w.w6, w.w7, w.w8, w.w9, w.w10, w.w11, w.w12, w.w13, w.w14, w.w15,
    w.w0 + smallSigma0 w.w1 + w.w9 + smallSigma1 w.w14⟩

/-- One shift moves the window of model words one word on. -/
private theorem shift_window (block : ByteArray) (start t : Nat) :
    shift (scheduleWindow block start t) = scheduleWindow block start (t + 1) := by
  have last (input : Vector Spec.Word 16) : Spec.messageWord input (t + 16) =
      Spec.messageWord input t + Spec.small0 (Spec.messageWord input (t + 1)) +
      Spec.messageWord input (t + 9) + Spec.small1 (Spec.messageWord input (t + 14)) := by
    rw [Spec.messageWord, dite_eq_right (by omega)]
    simp only [show t + 16 - 2 = t + 14 by omega, show t + 16 - 7 = t + 9 by omega,
      show t + 16 - 15 = t + 1 by omega, show t + 16 - 16 = t by omega]
    ac_rfl
  unfold scheduleWindow shift
  -- Only the last word needs the recurrence because the first fifteen move one place.
  congr 1
  apply UInt64.toBitVec_inj.mp
  simpa only [UInt64.toBitVec_add, UInt64.toBitVec_ofBitVec, smallSigma0_toBitVec,
    smallSigma1_toBitVec, Nat.add_zero] using (last (Spec.inputWords block start)).symm

/-- The window update gives the next sixteen words of the schedule. -/
theorem next_scheduleWindow (block : ByteArray) (start t : Nat) :
    (scheduleWindow block start t).next = scheduleWindow block start (t + 16) := by
  have shifts (n : Nat) :
      Nat.repeat shift n (scheduleWindow block start t) = scheduleWindow block start (t + n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.repeat, ih, shift_window, Nat.add_assoc]
  -- The sixteen assignments in the window update are sixteen single-word shifts.
  exact shifts 16

/--
The window of a block and its four successors hold `W_0` to `W_79`, sixteen words each.

These are the five windows that one compression reads, FIPS 180-4 §6.4.2, step 1.

The block is any 128 bytes from a byte offset.
-/
theorem message_schedule_eq_spec (block : ByteArray) (start : Nat)
    (whole : start + 128 ≤ block.size) :
    let w := Window.ofBlock block start whole
    let ref := scheduleWindow block start
    w = ref 0 ∧ w.next = ref 16 ∧ w.next.next = ref 32 ∧
      w.next.next.next = ref 48 ∧ w.next.next.next.next = ref 64 := by
  dsimp only
  simp only [ofBlock_eq_scheduleWindow, next_scheduleWindow, Nat.reduceAdd, and_self]

/-! ## The padding -/

/-- The length field has sixteen bytes. -/
@[simp] theorem lengthBytes_size (size : Nat) : (lengthBytes size).size = LENGTH_SIZE_BYTES := by
  simp [lengthBytes, ByteArray.size]

/-- A padded message is whole blocks of 128 bytes, FIPS 180-4 §5.1.2. -/
theorem pad_size_mod (message : ByteArray) : (pad message).size % BLOCK_SIZE_BYTES = 0 :=
  Padding.pad_size_mod (by decide) lengthBytes_size message

/-- The padded message holds the message, the `0x80` byte, the zeros and sixteen length bytes. -/
theorem pad_size (message : ByteArray) :
    (pad message).size = message.size + 1 +
      Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES message.size + LENGTH_SIZE_BYTES :=
  Padding.pad_size lengthBytes_size message

/-! ## The digest -/

/-- Writing a word appends eight bytes. -/
@[simp] theorem pushWord_size (out : ByteArray) (w : UInt64) :
    (pushWord out w).size = out.size + 8 := by
  simp [pushWord]

/-- The digest has 64 bytes. -/
@[simp] theorem digest_size (H : State) : (digest H).size = DIGEST_SIZE_BYTES := by
  simp only [digest, pushWord_size]
  rfl

/-- Every SHA-512 digest has 64 bytes, whatever the message. -/
@[simp] theorem hash_size (message : ByteArray) : (hash message).size = DIGEST_SIZE_BYTES :=
  digest_size _

/-- The digest as a vector holds the bytes of the digest. -/
@[simp] theorem hash64_toArray (message : ByteArray) :
    (hash64 message).toArray = (hash message).data := rfl

end EthLib.Cryptography.Hash.Sha512
