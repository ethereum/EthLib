module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Sponge
public import EthLib.Cryptography.Proofs.Hash.Keccak.State

/-!
# Proofs: overwriting at most 16 lanes of Keccak-256 absorbs a block that no padding ends with

Overwriting lanes of the rate is XORing the difference into them, [the duplex][duplex], §6.2.

pad10*1 (FIPS 202 §5.1) sets the last bit of the rate in the last block of every message.

A step that keeps lane 16, the last lane of the rate, absorbs a block where that bit is 0.

So no padded message ends with such a block; separating whole paths is left to the sponge proofs.

[duplex]: https://keccak.team/files/SpongeDuplex.pdf
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open EthLib.Cryptography.Sponge

/-! ## The last bit of the rate -/

/-- Bit 1087, the last of the 1088-bit rate of a Keccak-256 block: bit 63 of lane 16. -/
def rateLastBit (B : BitVec 256 × BitVec 832) : Bool :=
  B.2.getLsbD 831

/-- The last block of every padded message has the last bit of the rate set.

pad10*1 (FIPS 202 §5.1, Algorithm 9) ends with a 1.

That 1 ends a block, since §4, Algorithm 8, step 1 pads to a whole number of blocks. -/
theorem rateLastBit_of_pad {msg : ByteArray} {β : List (BitVec 256 × BitVec 832)}
    {B : BitVec 256 × BitVec 832} (h : keccakPadding.pad msg = β ++ [B]) :
    rateLastBit B = true := by
  -- The last block of the padding is block `msg.size / 136`.
  have hlast : B = spongeBlock (Internal.laneAt (pad RATE_256 msg))
      (RATE_256 * (msg.size / RATE_256)) := by
    have hl := congrArg (fun l => l[l.length - 1]?) h
    simp only [keccakPadding, spongePad, List.length_ofFn, List.getElem?_ofFn, blockCount,
      Nat.add_sub_cancel, List.length_append, List.length_singleton] at hl
    simpa using hl.symm
  subst hlast
  -- Bit 831 of the rate past the digest is bit 63 of lane 16, the top bit of byte 135.
  simp only [rateLastBit, spongeBlock, lanesBits13, BitVec.getLsbD_append]
  simp only [Nat.reduceLT, ↓reduceIte, Nat.reduceSub]
  have hd := Nat.div_add_mod msg.size 136
  have hr := Nat.mod_lt msg.size (show 0 < 136 by decide)
  -- That byte is the last padding byte, which pad10*1 sets to 0x80 or 0x81.
  rw [Internal.laneAt_testBit _ _ _ (by decide),
    byteAtOrZero_pad_of_le _ (by simp only [RATE_256]; omega),
    ite_eq_left (by simp only [RATE_256]; omega), paddingByte_testBit _ _ _ _ (by decide)]
  simp only [RATE_256, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨by omega, trivial⟩

/-- No padded message ends with a block whose last rate bit is 0. -/
theorem keccakPadding_lastBlockNotIn :
    keccakPadding.LastBlockNotIn fun B => rateLastBit B = false :=
  fun _ _ _ h hB => Bool.false_ne_true (hB.symm.trans (rateLastBit_of_pad h))

/-! ## Overwriting is absorbing -/

/-- Lane `i` after overwriting is lane `i` of `M` below `k`, and lane `i` of the state above. -/
@[simp] theorem State.get_overwrite (A : State) (k : Nat) (M : Fin k → UInt64) (i : Fin 25) :
    (A.overwrite k M).get i = if h : i.val < k then M ⟨i.val, h⟩ else A.get i :=
  State.get_ofFn _ i

/-- The rate difference that replacing the first `k` lanes of `A` by `M` makes.

For at most 17 lanes, it is the block that the replacement absorbs. -/
def overwriteBlock (A : State) (k : Nat) (M : Fin k → UInt64) : BitVec 256 × BitVec 832 :=
  blockTo (spongeEquiv A) (spongeEquiv (A.overwrite k M))

/-- Overwriting at most the 17 lanes of the rate keeps the capacity. -/
theorem spongeEquiv_overwrite_snd (A : State) {k : Nat} (hk : k ≤ 17) (M : Fin k → UInt64) :
    (spongeEquiv (A.overwrite k M)).2 = (spongeEquiv A).2 := by
  -- Lanes 17 to 24 are past the overwritten lanes.
  have keep : ∀ i : Fin 25, 17 ≤ i.val → (A.overwrite k M).get i = A.get i := fun i hi => by
    rw [State.overwrite, State.get_ofFn, dite_eq_right (by omega)]
  have := fun n (h : n < 25) (hn : 17 ≤ n) => keep ⟨n, h⟩ hn
  simp only [spongeEquiv, Equiv.coe_fn_mk, toSpongeState]
  congr 1 <;> [exact this 17 (by decide) (by decide); exact this 18 (by decide) (by decide);
    exact this 19 (by decide) (by decide); exact this 20 (by decide) (by decide);
    exact this 21 (by decide) (by decide); exact this 22 (by decide) (by decide);
    exact this 23 (by decide) (by decide); exact this 24 (by decide) (by decide)]

/-- Overwriting at most the 17 lanes of the rate is absorbing a block into the sponge state. -/
theorem spongeEquiv_overwrite (A : State) {k : Nat} (hk : k ≤ 17) (M : Fin k → UInt64) :
    spongeEquiv (A.overwrite k M) = absorb (spongeEquiv A) (overwriteBlock A k M) :=
  (absorb_blockTo (spongeEquiv_overwrite_snd A hk M).symm).symm

/-- A step between two states that keeps lane 16 absorbs a block whose last rate bit is 0. -/
theorem rateLastBit_blockTo (A B : State) (h : B.a16 = A.a16) :
    rateLastBit (blockTo (spongeEquiv A) (spongeEquiv B)) = false := by
  simp only [rateLastBit, blockTo, rateXor, spongeEquiv, Equiv.coe_fn_mk, toSpongeState, h]
  -- Bit 831 of the rest of the rate is bit 63 of lane 16, which both states share.
  simp only [lanesBits13, BitVec.getLsbD_xor, BitVec.getLsbD_append]
  simp

/-- Overwriting at most 16 lanes keeps lane 16, so the last bit of the rate of the block is 0. -/
theorem rateLastBit_overwriteBlock (A : State) {k : Nat} (hk : k ≤ 16) (M : Fin k → UInt64) :
    rateLastBit (overwriteBlock A k M) = false := by
  -- Lane 16 is past the overwritten lanes.
  apply rateLastBit_blockTo
  show (A.overwrite k M).get 16 = A.get 16
  rw [State.get_overwrite, dite_eq_right (by show ¬ 16 < k; omega)]

/-- No padded message ends with the block of an overwrite of at most 16 lanes. -/
theorem pad_ne_append_overwriteBlock (A : State) {k : Nat} (hk : k ≤ 16) (M : Fin k → UInt64)
    (msg : ByteArray) (β : List (BitVec 256 × BitVec 832)) :
    keccakPadding.pad msg ≠ β ++ [overwriteBlock A k M] := fun h => by
  have := rateLastBit_of_pad h
  rw [rateLastBit_overwriteBlock A hk M] at this
  exact Bool.false_ne_true this

/-- For a fixed state and at most 17 lanes, the overwritten lanes are determined by the block. -/
theorem overwriteBlock_injective (A : State) {k : Nat} (hk : k ≤ 17) :
    Function.Injective (overwriteBlock A k) := by
  intro M M' h
  -- Both overwrites absorb the same block into the same state, so they are the same state.
  have hs : A.overwrite k M = A.overwrite k M' := spongeEquiv.injective (by
    rw [spongeEquiv_overwrite A hk, spongeEquiv_overwrite A hk, h])
  funext i
  have := congrArg (fun S : State => S.get ⟨i.val, by omega⟩) hs
  simpa [State.get_overwrite, i.isLt] using this

end EthLib.Cryptography.Hash.Keccak
