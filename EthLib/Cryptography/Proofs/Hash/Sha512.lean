module

public import EthLib.Cryptography.Hash.Sha512
public import EthLib.Cryptography.Proofs.Hash.Padding
public import EthLib.Cryptography.Proofs.Hash.PrimeRoots

/-!
# Proofs: SHA-512

The constants are the ones that FIPS 180-4 derives from the roots of the first primes.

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

/-- The first small sigma function, FIPS 180-4 §4.1.3 (4.12). -/
def small0 (x : BitVec 64) : BitVec 64 := x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)

/-- The second small sigma function, FIPS 180-4 §4.1.3 (4.13). -/
def small1 (x : BitVec 64) : BitVec 64 := x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)

/-- Schedule word W_t of FIPS 180-4 §6.4.2, step 1, for t from 0 to 79. -/
def messageWord (input : Vector (BitVec 64) 16) (t : Nat) : BitVec 64 :=
  if early : t < 16 then input[t]
  else
    small1 (messageWord input (t - 2)) + messageWord input (t - 7) +
      small0 (messageWord input (t - 15)) + messageWord input (t - 16)
termination_by t

/-- The sixteen big-endian words of a block, FIPS 180-4 §3.1 and §5.2.2. -/
def inputWords (bytes : ByteArray) (start : Nat) (whole : start + 128 ≤ bytes.size) :
    Vector (BitVec 64) 16 :=
  Vector.ofFn fun j =>
    -- Byte k of word j is 8j + k bytes from the block start.
    let byte (k : Fin 8) := (bytes[start + 8 * j + k]'(by omega)).toBitVec.setWidth 64
    byte 0 <<< 56 ||| byte 1 <<< 48 ||| byte 2 <<< 40 ||| byte 3 <<< 32 |||
      byte 4 <<< 24 ||| byte 5 <<< 16 ||| byte 6 <<< 8 ||| byte 7

/-- Sixteen consecutive reference words, starting at W_t, in window order. -/
def window (input : Vector (BitVec 64) 16) (t : Nat) : Window :=
  let word (i : Nat) := UInt64.ofBitVec (messageWord input (t + i))
  ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7,
    word 8, word 9, word 10, word 11, word 12, word 13, word 14, word 15⟩

end Spec

private theorem smallSigma0_toBitVec (x : UInt64) :
    (smallSigma0 x).toBitVec = Spec.small0 x.toBitVec := by
  simp [smallSigma0, rotr, WORD_BITS, shr, Spec.small0, BitVec.rotateRight_def]

private theorem smallSigma1_toBitVec (x : UInt64) :
    (smallSigma1 x).toBitVec = Spec.small1 x.toBitVec := by
  simp [smallSigma1, rotr, WORD_BITS, shr, Spec.small1, BitVec.rotateRight_def]

private theorem ofBlock_eq_window (bytes : ByteArray) (start : Nat)
    (whole : start + 128 ≤ bytes.size) :
    Window.ofBlock bytes start whole = Spec.window (Spec.inputWords bytes start whole) 0 := by
  have word (j : Fin 16) :
      big64 (bytes[start + 8 * j]'(by omega)) (bytes[start + 8 * j + 1]'(by omega))
        (bytes[start + 8 * j + 2]'(by omega)) (bytes[start + 8 * j + 3]'(by omega))
        (bytes[start + 8 * j + 4]'(by omega)) (bytes[start + 8 * j + 5]'(by omega))
        (bytes[start + 8 * j + 6]'(by omega)) (bytes[start + 8 * j + 7]'(by omega))
      = UInt64.ofBitVec (Spec.messageWord (Spec.inputWords bytes start whole) j) := by
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_ofBitVec, Spec.messageWord, dite_eq_left j.isLt]
    simp only [Spec.inputWords, Vector.getElem_ofFn]
    rfl
  simp only [Window.ofBlock, Spec.window, word]
  rfl

/-- Move the window one word, using the four predecessors of its new last word. -/
private def shift (w : Window) : Window :=
  ⟨w.w1, w.w2, w.w3, w.w4, w.w5, w.w6, w.w7, w.w8, w.w9, w.w10, w.w11, w.w12, w.w13, w.w14, w.w15,
    w.w0 + smallSigma0 w.w1 + w.w9 + smallSigma1 w.w14⟩

private theorem shift_window (input : Vector (BitVec 64) 16) (t : Nat) :
    shift (Spec.window input t) = Spec.window input (t + 1) := by
  have last : Spec.messageWord input (t + 16) =
      Spec.messageWord input t + Spec.small0 (Spec.messageWord input (t + 1)) +
      Spec.messageWord input (t + 9) + Spec.small1 (Spec.messageWord input (t + 14)) := by
    rw [Spec.messageWord, dite_eq_right (by omega)]
    simp only [show t + 16 - 2 = t + 14 by omega, show t + 16 - 7 = t + 9 by omega,
      show t + 16 - 15 = t + 1 by omega, show t + 16 - 16 = t by omega]
    ac_rfl
  unfold Spec.window shift
  -- Only the last word needs the recurrence because the first fifteen move one place.
  congr 1
  apply UInt64.toBitVec_inj.mp
  simpa only [UInt64.toBitVec_add, UInt64.toBitVec_ofBitVec, smallSigma0_toBitVec,
    smallSigma1_toBitVec, Nat.add_zero] using last.symm

private theorem next_window (input : Vector (BitVec 64) 16) (t : Nat) :
    (Spec.window input t).next = Spec.window input (t + 16) := by
  have shifts (n : Nat) : Nat.repeat shift n (Spec.window input t) = Spec.window input (t + n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.repeat, ih, shift_window, Nat.add_assoc]
  -- The sixteen assignments in the window update are sixteen single-word shifts.
  exact shifts 16

/--
At any offset with at least 128 bytes remaining, the five windows hold W_0 through W_79.

This is the schedule of FIPS 180-4 §6.4.2, step 1.
-/
theorem message_schedule_eq_spec (bytes : ByteArray) (start : Nat)
    (whole : start + 128 ≤ bytes.size) :
    let w := Window.ofBlock bytes start whole
    let ref := Spec.window (Spec.inputWords bytes start whole)
    w = ref 0 ∧ w.next = ref 16 ∧ w.next.next = ref 32 ∧
      w.next.next.next = ref 48 ∧ w.next.next.next.next = ref 64 := by
  dsimp only
  simp only [ofBlock_eq_window, next_window, Nat.reduceAdd, and_self]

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
