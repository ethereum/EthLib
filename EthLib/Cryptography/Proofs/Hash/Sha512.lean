module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Cryptography.Hash.Sha512
public import EthLib.Cryptography.Proofs.Hash.Padding
public import EthLib.Cryptography.Proofs.Hash.PrimeRoots
public import EthLib.Cryptography.Proofs.Hash.Sha256

/-!
# Proofs: SHA-512

SHA-512 agrees with a model of FIPS 180-4 over 64-bit bit vectors on every message.

The model shares only the 80 round constants with the code of SHA-512.

Theorems below derive them, and the code's initial hash value, from the roots of the first primes.

The last section states the padding and the words of a block on bit strings, as the standard does.

The padded message is whole 128-byte blocks, and every digest is 64 bytes long.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Sha512

/-! ## The model -/

namespace Spec

/-- A word whose arithmetic is modulo 2^64, FIPS 180-4 §3.2. -/
abbrev Word := BitVec 64

/-- The eight working variables a to h, FIPS 180-4 §6.4.2. -/
structure State where
  /-- The working variable `a`. -/
  a : Word
  /-- The working variable `b`. -/
  b : Word
  /-- The working variable `c`. -/
  c : Word
  /-- The working variable `d`. -/
  d : Word
  /-- The working variable `e`. -/
  e : Word
  /-- The working variable `f`. -/
  f : Word
  /-- The working variable `g`. -/
  g : Word
  /-- The working variable `h`. -/
  h : Word
  deriving DecidableEq

/-- σ0 of FIPS 180-4 §4.1.3 (4.12). -/
def small0 (x : Word) : Word := x.rotateRight 1 ^^^ x.rotateRight 8 ^^^ (x >>> 7)

/-- σ1 of FIPS 180-4 §4.1.3 (4.13). -/
def small1 (x : Word) : Word := x.rotateRight 19 ^^^ x.rotateRight 61 ^^^ (x >>> 6)

/-- Σ0 of FIPS 180-4 §4.1.3 (4.10). -/
def large0 (x : Word) : Word := x.rotateRight 28 ^^^ x.rotateRight 34 ^^^ x.rotateRight 39

/-- Σ1 of FIPS 180-4 §4.1.3 (4.11). -/
def large1 (x : Word) : Word := x.rotateRight 14 ^^^ x.rotateRight 18 ^^^ x.rotateRight 41

/-- One round of FIPS 180-4 §6.4.2, step 3. -/
def step (s : State) (constant word : Word) : State :=
  let choose := (s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)
  let majority := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  let t1 := s.h + large1 s.e + choose + constant + word
  let t2 := large0 s.a + majority
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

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

/-- The first `n` rounds of one block, FIPS 180-4 §6.4.2, steps 2 and 3. -/
def rounds (input : Vector Word 16) (initial : State) : Nat → State
  | 0 => initial
  | n + 1 => step (rounds input initial n) (K[n]!).toBitVec (messageWord input n)

/-- One block: 80 rounds, then the intermediate hash value added in, FIPS 180-4 §6.4.2, step 4. -/
def compression (input : Vector Word 16) (initial : State) : State :=
  let w := rounds input initial 80
  ⟨w.a + initial.a, w.b + initial.b, w.c + initial.c, w.d + initial.d,
    w.e + initial.e, w.f + initial.f, w.g + initial.g, w.h + initial.h⟩

/-- The initial hash value, FIPS 180-4 §5.3.5. -/
def initial : State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

/-- The number of zero bytes after the `0b10000000` byte, FIPS 180-4 §5.1.2. -/
def zeroCount (size : Nat) : Nat := (239 - size % 128) % 128

/--
The padded message, FIPS 180-4 §5.1.2.

It is the message, `0b10000000`, zeros, and the bit length modulo 2^128 in sixteen big-endian bytes.
-/
def padded (message : ByteArray) : ByteArray :=
  ⟨message.data ++ #[0b10000000] ++ Array.replicate (zeroCount message.size) 0 ++
    Array.ofFn fun i : Fin 16 => UInt8.ofNat ((message.size * 8 / 2 ^ (120 - 8 * i.val)) % 256)⟩

/-- The hash value after the first `n` blocks of a padded message, FIPS 180-4 §6.4.2. -/
def blocks (input : ByteArray) (initial : State) : Nat → State
  | 0 => initial
  | n + 1 => compression (inputWords input (128 * n)) (blocks input initial n)

/-- The eight words in digest order. -/
def State.words (s : State) : Vector Word 8 := #v[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h]

/-- The eight bytes of a word, most significant first, FIPS 180-4 §3.1. -/
def wordBytes (w : Word) : List UInt8 := (Base.ByteOrder.toBE 8 w.toNat).toList

/-- The digest `H_0 ‖ H_1 ‖ ... ‖ H_7`, each word as eight big-endian bytes, FIPS 180-4 §6.4.2. -/
def digest (s : State) : ByteArray :=
  ⟨(s.words.toList.flatMap wordBytes).toArray⟩

/-- SHA-512, FIPS 180-4 §6.4. -/
def hash (message : ByteArray) : ByteArray :=
  let input := padded message
  digest (blocks input initial (input.size / 128))

end Spec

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

/--
The zero count is the fewest zero bytes that bring the padded size to 112 modulo 128.

That is the smallest `k` of FIPS 180-4 §5.1.2, for a whole number of bytes.
-/
theorem zeroCount_least (size : Nat) :
    (size + 1 + Spec.zeroCount size) % 128 = 112 ∧
      ∀ zeros, (size + 1 + zeros) % 128 = 112 → Spec.zeroCount size ≤ zeros := by
  unfold Spec.zeroCount
  exact ⟨by omega, fun _ _ => by omega⟩

/-! ## The functions on words -/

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

/-- The executable Σ0 is Σ0 of FIPS 180-4 §4.1.3. -/
theorem bigSigma0_toBitVec (x : UInt64) : (bigSigma0 x).toBitVec = Spec.large0 x.toBitVec := by
  simp [bigSigma0, rotr, WORD_BITS, Spec.large0, BitVec.rotateRight_def]

/-- The executable Σ1 is Σ1 of FIPS 180-4 §4.1.3. -/
theorem bigSigma1_toBitVec (x : UInt64) : (bigSigma1 x).toBitVec = Spec.large1 x.toBitVec := by
  simp [bigSigma1, rotr, WORD_BITS, Spec.large1, BitVec.rotateRight_def]

/-! ## The message schedule -/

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

/-! ## One block -/

/-- A state read as the model's working variables. -/
def interpret (s : State) : Spec.State :=
  ⟨s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec,
    s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec⟩

/-- One round is one round of the model. -/
theorem round_toState (s : State) (constant word : UInt64) :
    interpret (round s constant word) =
      Spec.step (interpret s) constant.toBitVec word.toBitVec := by
  -- Machine addition and bit operations are the model's, word for word.
  simp [interpret, round, Spec.step, ch, maj, bigSigma0_toBitVec, bigSigma1_toBitVec]

/-- Round `n` on the schedule word `W_n` of the model is the model's round `n`. -/
private theorem round_rounds {input : Vector Spec.Word 16} {initial : Spec.State} {s : State}
    (n : Nat) (inside : n < 80) (before : interpret s = Spec.rounds input initial n) :
    interpret (round s K[n] (UInt64.ofBitVec (Spec.messageWord input n))) =
      Spec.rounds input initial (n + 1) := by
  rw [round_toState, before, Spec.rounds, UInt64.toBitVec_ofBitVec, getElem!_pos K n inside]

/-- Sixteen rounds on the window of the model's words `W_t` to `W_(t+15)` are its rounds. -/
private theorem rounds_window {initial : Spec.State} (block : ByteArray) (start t : Nat)
    (inside : t + 16 ≤ 80) (s : State)
    (before : interpret s = Spec.rounds (Spec.inputWords block start) initial t) :
    interpret (rounds s (scheduleWindow block start t) t inside) =
      Spec.rounds (Spec.inputWords block start) initial (t + 16) :=
  round_rounds (t + 15) (by omega) <| round_rounds (t + 14) (by omega) <|
    round_rounds (t + 13) (by omega) <| round_rounds (t + 12) (by omega) <|
    round_rounds (t + 11) (by omega) <| round_rounds (t + 10) (by omega) <|
    round_rounds (t + 9) (by omega) <| round_rounds (t + 8) (by omega) <|
    round_rounds (t + 7) (by omega) <| round_rounds (t + 6) (by omega) <|
    round_rounds (t + 5) (by omega) <| round_rounds (t + 4) (by omega) <|
    round_rounds (t + 3) (by omega) <| round_rounds (t + 2) (by omega) <|
    round_rounds (t + 1) (by omega) <| round_rounds (t + 0) (by omega) before

/-- The compression of a whole block is the one of FIPS 180-4 §6.4.2, steps 1 to 4. -/
theorem compress_toState (s : State) (block : ByteArray) (start : Nat)
    (whole : start + BLOCK_SIZE_BYTES ≤ block.size) :
    interpret (compress s block start whole) =
      Spec.compression (Spec.inputWords block start) (interpret s) := by
  -- The five windows are those of the model's schedule, sixteen words apart.
  have all := rounds_window block start 64 (by omega) _ <| rounds_window block start 48
    (by omega) _ <| rounds_window block start 32 (by omega) _ <| rounds_window block start 16
    (by omega) _ <| rounds_window block start 0 (by omega) s
    (initial := interpret s) rfl
  simp only [Nat.reduceAdd] at all
  simp only [compress, (message_schedule_eq_spec block start whole).1, next_scheduleWindow,
    Nat.reduceAdd]
  simp only [Spec.compression, ← all]
  simp [interpret]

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

/-- The padding is the byte-level padding of FIPS 180-4 §5.1.2, for every message. -/
theorem pad_eq_spec (message : ByteArray) : pad message = Spec.padded message := by
  have zeros :
      Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES message.size =
        Spec.zeroCount message.size := by
    unfold Padding.paddingZeros Spec.zeroCount BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES
    omega
  have length : (lengthBytes message.size).data =
      Array.ofFn fun i : Fin 16 =>
        UInt8.ofNat ((message.size * 8 / 2 ^ (120 - 8 * i.val)) % 256) := by
    -- Each byte keeps the low eight bits of the bit length shifted to its place.
    show (Array.ofFn fun i : Fin 16 =>
      UInt8.ofNat ((message.size * 8) >>> (120 - 8 * i.val))) = _
    congr 1
    funext i
    apply UInt8.toNat_inj.mp
    simp [Nat.shiftRight_eq_div_pow]
  -- The message, the `0b10000000` byte, the zeros and the length agree region by region.
  apply ByteArray.ext
  simp [pad, Padding.pad, Spec.padded, zeros, length, ByteArray.data_append, ByteArray.push]

/-! ## The hash -/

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

/-- Writing a word appends its eight bytes, as the model writes them. -/
private theorem pushWord_toList (out : ByteArray) (w : UInt64) :
    (pushWord out w).data.toList = out.data.toList ++ Spec.wordBytes w.toBitVec := by
  have := w.toNat_lt
  rw [Spec.wordBytes, show (8 : Nat) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  simp only [Base.ByteOrder.toList_toBE_succ, Base.ByteOrder.toList_toBE_zero, pushWord,
    ByteArray.push, Array.toList_push, List.append_assoc, List.nil_append, List.cons_append,
    List.append_cancel_left_eq, List.cons.injEq, and_true]
  -- Each byte is one base-256 digit of the word.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul] <;> omega

/-- The digest is the model's digest. -/
theorem digest_eq_spec (s : State) : digest s = Spec.digest (interpret s) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  -- The model writes the eight words in order, eight bytes each.
  have model : (Spec.digest (interpret s)).data.toList =
      Spec.wordBytes s.a.toBitVec ++ (Spec.wordBytes s.b.toBitVec ++
        (Spec.wordBytes s.c.toBitVec ++ (Spec.wordBytes s.d.toBitVec ++
        (Spec.wordBytes s.e.toBitVec ++ (Spec.wordBytes s.f.toBitVec ++
        (Spec.wordBytes s.g.toBitVec ++ (Spec.wordBytes s.h.toBitVec ++ []))))))) := rfl
  have empty : (ByteArray.emptyWithCapacity DIGEST_SIZE_BYTES).data.toList = [] := rfl
  simp only [digest, pushWord_toList, model, empty, List.nil_append, List.append_assoc,
    List.append_nil]

/-- The blocks from any block on continue the model's chain of blocks. -/
theorem chain_toState (block : ByteArray) (initial : Spec.State) :
    ∀ count first start s (whole : start + BLOCK_SIZE_BYTES * count ≤ block.size),
      start = BLOCK_SIZE_BYTES * first →
      interpret s = Spec.blocks block initial first →
      interpret (chain block count start whole s) = Spec.blocks block initial (first + count) := by
  intro count
  induction count with
  | zero => intro first start s _ _ before; exact before
  | succ count ih =>
    intro first start s whole place before
    -- One block of 128 bytes, then the rest from the next block on.
    have fits : start + 128 ≤ block.size := by
      unfold BLOCK_SIZE_BYTES at whole
      rw [Nat.mul_succ] at whole
      omega
    unfold BLOCK_SIZE_BYTES at place
    unfold chain
    rw [show first + (count + 1) = first + 1 + count by omega]
    apply ih (first + 1) (start + BLOCK_SIZE_BYTES) _ _ (by unfold BLOCK_SIZE_BYTES; omega)
    rw [compress_toState s block start fits, before, place, Spec.blocks]

/-- The code's initial hash value is the one of FIPS 180-4 §5.3.5. -/
theorem interpret_initial : interpret initial = Spec.initial := by
  decide

/-- SHA-512 is the model of FIPS 180-4 §6.4, on every message. -/
theorem hash_eq_spec (message : ByteArray) : hash message = Spec.hash message := by
  have start := interpret_initial
  -- The padded bytes are the model's, and the chain then runs over them.
  --
  -- From 2^125 bytes, past the limit of FIPS 180-4 §1, both keep the low 128 bits of the length.
  have padded : ∀ bytes, bytes = Spec.padded message → ∀ whole,
      digest (chain bytes (bytes.size / BLOCK_SIZE_BYTES) 0 whole initial) = Spec.hash message := by
    intro bytes same whole
    subst same
    rw [digest_eq_spec, chain_toState _ Spec.initial _ 0 0 initial whole (by omega) start,
      Nat.zero_add, Spec.hash]
    -- A block is 128 bytes.
    rfl
  exact padded (pad message) (pad_eq_spec message) _

/-- The digest as a vector holds the bytes of the digest. -/
@[simp] theorem hash64_toArray (message : ByteArray) :
    (hash64 message).toArray = (hash message).data := rfl

/-! ## The message in bits

FIPS 180-4 defines the padding and the parsing on bit strings.

The statements below read the byte arrays as those bit strings, with the bits of SHA-256's model.
-/

namespace Spec

open Sha256.Spec (byteBits messageBits)

/--
The padding of a message `M` of `ℓ` bits, FIPS 180-4 §5.1.2.

It appends the bit 1, then `k` zero bits, then the low 128 bits of `ℓ`, most significant first.

FIPS 180-4 §5.1.2 admits only `ℓ < 2^128`, where these 128 bits are `ℓ` itself.

The number `k` is the smallest non-negative solution of `ℓ + 1 + k ≡ 896 (mod 1024)`.
-/
def bitPad (M : List Bool) : List Bool :=
  let ℓ := M.length
  -- The solutions repeat every 1024, so the smallest one is below 1024.
  let k := ((List.range 1024).find? fun k => (ℓ + 1 + k) % 1024 = 896).getD 0
  M ++ [true] ++ List.replicate k false ++ (List.range 128).reverse.map ℓ.testBit

/-- The padding congruence of FIPS 180-4 §5.1.2 first holds at `7` plus eight bits per zero byte. -/
theorem find_padding_bits (size : Nat) :
    ((List.range 1024).find? fun k => (8 * size + 1 + k) % 1024 = 896).getD 0 =
      7 + 8 * Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES size := by
  have below : Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES size < 128 := by
    unfold Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES
    omega
  have found : (List.range 1024).find? (fun k => decide ((8 * size + 1 + k) % 1024 = 896)) =
      some (7 + 8 * Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES size) := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨?_, 7 + 8 * Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES size,
      by simp; omega, by simp, ?_⟩
    · simp only [decide_eq_true_eq]
      unfold Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES
      omega
    · intro j smaller
      simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
      unfold Padding.paddingZeros BLOCK_SIZE_BYTES LENGTH_SIZE_BYTES at smaller
      omega
  rw [found]
  rfl

end Spec

open Sha256.Spec (byteBits messageBits messageBits_length messageBits_getElem)

/-- The 128 bits of the length are the low bits of the bit length, `8 size` modulo 2^128. -/
theorem messageBits_lengthBytes (size : Nat) :
    messageBits (lengthBytes size) = (List.range 128).reverse.map (8 * size).testBit := by
  apply List.ext_getElem
  · simp [messageBits_length, lengthBytes_size, LENGTH_SIZE_BYTES]
  · intro j left right
    rw [messageBits_getElem]
    have inside : j < 128 := by simpa using right
    simp only [lengthBytes, ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn,
      List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]
    have byte : 7 - j % 8 < 8 := by omega
    have index : 120 - 8 * (j / 8) + (7 - j % 8) = 128 - 1 - j := by omega
    -- Byte `j / 8` keeps the eight bits of the length from bit `120 - 8 (j / 8)` on.
    rw [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, index,
      Nat.mul_comm size 8]
    simp [byte]

/--
The padded bytes are the padded bits of FIPS 180-4 §5.1.2.

The 128 length bits are the low bits of `ℓ`, so the statement needs no bound on the message.
-/
theorem pad_bits (message : ByteArray) :
    messageBits (pad message) = Spec.bitPad (messageBits message) := by
  unfold Spec.bitPad
  simp only [messageBits_length, Spec.find_padding_bits]
  -- The message, the delimiter byte, the zero bytes and the length are the four parts.
  simp only [pad, Padding.pad, Sha256.Spec.messageBits_append, Sha256.Spec.messageBits_push,
    Sha256.Spec.messageBits_replicate_zero, messageBits_lengthBytes,
    Sha256.Spec.byteBits_delimiter]
  rw [← List.replicate_append_replicate]
  simp [List.append_assoc]

/-- The model's padded message is the padded bits of FIPS 180-4 §5.1.2, for every message. -/
theorem padded_bits (message : ByteArray) :
    messageBits (Spec.padded message) = Spec.bitPad (messageBits message) := by
  rw [← pad_eq_spec message, pad_bits]

/-- A word of a block is its 64 bits from the offset, FIPS 180-4 §5.2.2, byte by byte. -/
private theorem inputWord_getMsbD (block : ByteArray) (start : Nat) (whole : start + 8 ≤ block.size)
    (i : Nat) (inside : i < 64) :
    (Spec.inputWord block start).getMsbD i =
      (block[start + i / 8]'(by omega)).toNat.testBit (7 - i % 8) := by
  have b0 : block[start]! = block[start]'(by omega) := getElem!_pos block start (by omega)
  have b1 : block[start + 1]! = block[start + 1]'(by omega) :=
    getElem!_pos block (start + 1) (by omega)
  have b2 : block[start + 2]! = block[start + 2]'(by omega) :=
    getElem!_pos block (start + 2) (by omega)
  have b3 : block[start + 3]! = block[start + 3]'(by omega) :=
    getElem!_pos block (start + 3) (by omega)
  have b4 : block[start + 4]! = block[start + 4]'(by omega) :=
    getElem!_pos block (start + 4) (by omega)
  have b5 : block[start + 5]! = block[start + 5]'(by omega) :=
    getElem!_pos block (start + 5) (by omega)
  have b6 : block[start + 6]! = block[start + 6]'(by omega) :=
    getElem!_pos block (start + 6) (by omega)
  have b7 : block[start + 7]! = block[start + 7]'(by omega) :=
    getElem!_pos block (start + 7) (by omega)
  obtain ⟨q, r, hr, hq, rfl⟩ : ∃ q r, r < 8 ∧ q < 8 ∧ i = 8 * q + r :=
    ⟨i / 8, i % 8, by omega, by omega, by omega⟩
  have high (byte : UInt8) (k : Nat) (above : 8 ≤ k) : byte.toNat.testBit k = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt byte)
      (Nat.pow_le_pow_right (by decide) above))
  have quotient : (8 * q + r) / 8 = q := by omega
  have remainder : (8 * q + r) % 8 = r := by omega
  simp only [quotient, remainder]
  rw [BitVec.getMsbD_eq_getLsbD]
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Spec.inputWord, b0, b1, b2, b3, b4, b5, b6, b7, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
     simp [high])

/--
A word of a block is its 64 bits from the offset, FIPS 180-4 §5.2.2.

Bit `i` from the left of the word is bit `8 start + i` of the block, for each `i` below 64.
-/
theorem inputWord_bits (block : ByteArray) (start : Nat) (whole : start + 8 ≤ block.size)
    (i : Nat) (inside : i < 64) :
    (Spec.inputWord block start).getMsbD i =
      (messageBits block)[8 * start + i]'(by
        rw [messageBits_length]
        omega) := by
  rw [messageBits_getElem, inputWord_getMsbD block start whole i inside]
  simp only [show (8 * start + i) / 8 = start + i / 8 by omega,
    show (8 * start + i) % 8 = i % 8 by omega]

/--
Word `t` of the block from byte `start` is its bits `64 t` to `64 t + 63`, FIPS 180-4 §5.2.2.

Bit `i` from the left of the word is bit `8 start + 64 t + i` of the bytes, for each `i` below 64.
-/
theorem inputWords_bits (block : ByteArray) (start : Nat) (whole : start + 128 ≤ block.size)
    (t : Fin 16) (i : Nat) (inside : i < 64) :
    (Spec.inputWords block start)[t].getMsbD i =
      (messageBits block)[8 * start + 64 * t.val + i]'(by
        rw [messageBits_length]
        omega) := by
  have word : (Spec.inputWords block start)[t] = Spec.inputWord block (start + 8 * t.val) := by
    simp [Spec.inputWords]
  rw [word, inputWord_bits block (start + 8 * t.val) (by omega) i inside]
  simp only [show 8 * (start + 8 * t.val) + i = 8 * start + 64 * t.val + i by omega]

end EthLib.Cryptography.Hash.Sha512
