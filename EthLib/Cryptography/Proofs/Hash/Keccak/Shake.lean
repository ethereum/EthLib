module

public import EthLib.Cryptography.Hash.Keccak.Shake
public import EthLib.Cryptography.Proofs.Hash.Keccak.State

/-!
# Proofs: SHAKE256

SHAKE256 absorbs the padded message of Keccak-256 with one padding byte changed.

That byte goes from `0x01` to `0x1F`, the padding of `M || 1111` in FIPS 202 Appendix B.2.

SHAKE256 also returns exactly as many bytes as it is asked for.

For one message, a longer output starts with every shorter one, as FIPS 202 Appendix A.2 states.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-! ## The suffix byte -/

open Internal in
/-- XORing two bytes into one byte of a block XORs their sum into it. -/
theorem xorBlockByte_xorBlockByte (rate : Nat) (S : State) (p : Nat) (a b : UInt8) :
    xorBlockByte rate (xorBlockByte rate S p a) p b = xorBlockByte rate S p (a ^^^ b) := by
  unfold xorBlockByte
  split
  · rw [State.xorLane_xorLane, ← UInt64.shiftLeft_xor, ← UInt8.toUInt64_xor]
  · rfl

open Internal in
/-- XORs into two bytes of a block commute. -/
theorem xorBlockByte_comm (rate : Nat) (S : State) (p q : Nat) (a b : UInt8) :
    xorBlockByte rate (xorBlockByte rate S p a) q b =
      xorBlockByte rate (xorBlockByte rate S q b) p a := by
  unfold xorBlockByte
  split <;> split <;> first | rfl | exact State.xorLane_comm _ _ _ _ _

open Internal in
/-- For any suffix byte, the state before the last permutation is Keccak's, with one byte changed.

Byte `len mod r` of the last block gets `suffix ^^^ 0x01`, so it holds `suffix`, not `0x01`. -/
theorem stateBeforeLastPermutation_suffix {m : Type → Type} [Monad m] [LawfulMonad m]
    (f : State → m State) (rate : Nat) (suffix : UInt8) (len : Nat) (read : Nat → UInt64) :
    stateBeforeLastPermutation f rate suffix len read =
      (fun S => xorBlockByte rate S (len % rate) (suffix ^^^ 0x01)) <$>
        stateBeforeLastPermutation f rate 0x01 len read := by
  simp only [stateBeforeLastPermutation, map_bind, map_pure]
  refine congrArg _ (funext fun S => congrArg pure ?_)
  rw [xorBlockByte_comm _ _ (rate - 1), xorBlockByte_xorBlockByte, UInt8.xor_comm 0x01,
    UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- SHAKE256 squeezes the state of the sponge of Keccak-256, run with the suffix byte `0x1F`. -/
theorem shake256_eq
    -- A message and an output length in bytes.
    (msg : ByteArray) (length : Nat) :
    -- SHAKE256 squeezes `length` bytes at the rate of Keccak-256.
    shake256 msg length =
      Internal.squeezeBytes keccakF RATE_256 length
        -- It squeezes the permutation of the state below.
        (keccakF (Internal.xorBlockByte RATE_256
          -- That state is the one of Keccak-256 before its last permutation.
          (Id.run (Internal.stateBeforeLastPermutation (fun S => pure (keccakF S)) RATE_256 0x01
            msg.size (Internal.laneAt msg)))
          -- It has `0x1E` XORed into the byte of the last block that follows the message.
          (msg.size % RATE_256) 0x1E))
        -- The squeeze starts at byte 0 of the block, with an empty output.
        0 (ByteArray.emptyWithCapacity length) := by
  -- The XOR turns the padding byte `0x01` at byte `len mod r` into `0x1F`.
  rw [shake256, Internal.spongeAbsorb, stateBeforeLastPermutation_suffix]
  rfl

/-! ## The output length -/

/-- Squeezing `n` bytes appends exactly `n` bytes to the output. -/
theorem squeezeBytes_size (f : State → State) (rate n : Nat) (S : State) (p : Nat)
    (out : ByteArray) : (Internal.squeezeBytes f rate n S p out).size = out.size + n := by
  induction n generalizing S p out with
  | zero => rfl
  | succ n ih =>
    rw [Internal.squeezeBytes]
    -- Each step pushes one byte, then either goes on or stops with no byte left to squeeze.
    split
    · rw [ih, ByteArray.size_push]
      omega
    · split
      · rename_i h
        rw [ByteArray.size_push, h]
      · rw [ih, ByteArray.size_push]
        omega

/-- SHAKE256 with `length` bytes of output returns `length` bytes. -/
theorem shake256_size (msg : ByteArray) (length : Nat) : (shake256 msg length).size = length := by
  -- The output starts empty, whatever room it was made with.
  rw [shake256, squeezeBytes_size, show (ByteArray.emptyWithCapacity length).size = 0 from rfl,
    Nat.zero_add]

/-! ## Prefixes of the output -/

open Internal in
/-- Squeezing one more byte appends one byte to the output. -/
private theorem exists_squeezeBytes_succ_eq_push (f : State → State) (rate n : Nat) (S : State)
    (p : Nat) (out : ByteArray) :
    ∃ b, squeezeBytes f rate (n + 1) S p out = (squeezeBytes f rate n S p out).push b := by
  induction n generalizing S p out with
  | zero =>
    -- One byte comes from the current state even at the end of a block.
    use S.byte p
    unfold squeezeBytes
    split <;> rfl
  | succ n ih =>
    unfold squeezeBytes
    split
    · exact ih _ _ _
    · -- At the block boundary the shorter request stops here exactly when `n = 0`.
      cases n <;> exact ih (f S) 0 (out.push (S.byte p))

open Internal in
/-- Squeezing fewer bytes gives a prefix of squeezing more, from the same state and output. -/
theorem squeezeBytes_prefix (f : State → State) (rate : Nat) (S : State) (p : Nat)
    (out : ByteArray) {m n : Nat} (h : m ≤ n) :
    squeezeBytes f rate m S p out = (squeezeBytes f rate n S p out).extract 0 (out.size + m) := by
  induction h with
  | refl =>
    rw [← squeezeBytes_size f rate m S p out, ByteArray.extract_zero_size]
  | @step n h ih =>
    obtain ⟨b, hb⟩ := exists_squeezeBytes_succ_eq_push f rate n S p out
    -- The new byte lies outside the first `out.size + m` bytes.
    apply ByteArray.ext
    rw [hb, ByteArray.data_extract, ByteArray.data_push,
      Array.extract_push_of_le (by simpa [squeezeBytes_size] using h), ← ByteArray.data_extract,
      ← ih]

/-- Squeezing `n` bytes from byte `p`, within the block, appends state bytes `p` to `p + n - 1`. -/
theorem toList_data_squeezeBytes_of_le (f : State → State) (rate n p : Nat) (S : State)
    (out : ByteArray) (h : p + n ≤ rate) :
    (Internal.squeezeBytes f rate n S p out).data.toList =
      out.data.toList ++ List.ofFn (fun i : Fin n => S.byte (p + i.val)) := by
  induction n generalizing p out with
  | zero => simp [Internal.squeezeBytes]
  | succ n ih =>
    rw [Internal.squeezeBytes]
    by_cases hlt : p + 1 < rate
    · rw [ite_eq_left hlt, ih _ _ (by omega)]
      simp only [ByteArray.data_push, Array.toList_push, List.append_assoc,
        List.singleton_append, List.ofFn_succ, Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 3
      funext j
      congr 1
      omega
    · have h0 : n = 0 := by omega
      subst n
      simp [hlt]

/-- Squeezing through the end of the block squeezes the rest of it, then the next block. -/
theorem squeezeBytes_add_of_add_eq (f : State → State) (rate n p r : Nat) (S : State)
    (out : ByteArray) (h : p + n = rate) (hn : 0 < n) :
    Internal.squeezeBytes f rate (n + r) S p out =
      Internal.squeezeBytes f rate r (f S) 0 (Internal.squeezeBytes f rate n S p out) := by
  induction n generalizing p out with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_add, Internal.squeezeBytes, Internal.squeezeBytes]
    by_cases hlt : p + 1 < rate
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact ih _ _ (by omega) (by omega)
    · -- The last byte of the block is the last byte of the first squeeze.
      have h0 : n = 0 := by omega
      subst n
      cases r <;> simp [hlt, Internal.squeezeBytes]

/-- Squeezing `n` bytes from the start of a block appends them in order.

Byte `i` is byte `i % rate` of the given state after `i / rate` more calls of `f`.

The rate must be positive. -/
theorem toList_data_squeezeBytes (f : State → State) {rate : Nat} (hr : 0 < rate) (n : Nat)
    (S : State) (out : ByteArray) :
    (Internal.squeezeBytes f rate n S 0 out).data.toList =
      out.data.toList ++ List.ofFn (fun i : Fin n =>
        ((List.range (i.val / rate)).foldl (fun S _ => f S) S).byte (i.val % rate)) := by
  induction n using Nat.strongRecOn generalizing S out with
  | ind n ih =>
    by_cases h : n ≤ rate
    · -- One block holds the output, so every byte comes from the given state.
      rw [toList_data_squeezeBytes_of_le f rate n 0 S out (by omega)]
      refine congrArg (out.data.toList ++ List.ofFn ·) (funext fun i => ?_)
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.zero_add]
      rfl
    · -- The first block comes from the given state, and the rest from its permutation.
      obtain ⟨r, rfl⟩ : ∃ r, n = rate + r := ⟨n - rate, by omega⟩
      rw [squeezeBytes_add_of_add_eq f rate rate 0 r S out (Nat.zero_add _) hr, ih r (by omega),
        toList_data_squeezeBytes_of_le f rate rate 0 S out (by omega), List.append_assoc,
        List.ofFn_add]
      congr 2
      · refine congrArg List.ofFn (funext fun i => ?_)
        simp only [Fin.val_castLE, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt, Nat.zero_add,
          List.range_zero, List.foldl_nil]
      · refine congrArg List.ofFn (funext fun i => ?_)
        simp only [Fin.val_natAdd, Nat.add_div_left _ hr, Nat.add_mod_left, List.range_succ_eq_map,
          List.foldl_cons, List.foldl_map]

/-- For one message, a SHAKE256 output starts with every shorter one.

FIPS 202 Appendix A.2 states this property. -/
theorem shake256_prefix (msg : ByteArray) {m n : Nat} (h : m ≤ n) :
    shake256 msg m = (shake256 msg n).extract 0 m := by
  have short := squeezeBytes_prefix keccakF RATE_256
    (Id.run (Internal.spongeAbsorb (fun S => pure (keccakF S)) RATE_256 0x1F msg.size
      (Internal.laneAt msg))) 0 ByteArray.empty h
  rw [show ByteArray.empty.size = 0 from rfl, Nat.zero_add] at short
  -- Both outputs start empty, whatever room they were made with.
  exact short

/-- The vector form of SHAKE256 holds the bytes of the output, in order. -/
theorem toArray_shake256Vector (msg : ByteArray) (length : Nat) :
    (shake256Vector msg length).toArray = (shake256 msg length).data := by
  apply Array.ext
  · have := shake256_size msg length
    simp only [Vector.size_toArray]
    exact this.symm
  · intro i inVector inOutput
    simp [shake256Vector, Array.getElem?_eq_getElem inOutput]

end EthLib.Cryptography.Hash.Keccak
