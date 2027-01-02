module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract

/-!
# Proofs: the leanXMSS verifier of EIP-8483 reverts on malformed input

The [verifier][eip-8483] accepts only the canonical 2,596-byte ABI encoding of its one function.

Its code first checks the value, the selector, the size, the offsets, the lengths and the padding.

When any check fails, it reverts with no output, before it reads the signature.

So this proof needs no model of the signature scheme.

[eip-8483]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#leanxmss-verifier-contract
-/

@[expose] public section

namespace EthLib.Execution.Blocks.LeanXmssVerifier

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.SystemContract (Answer)

/-- The input of a call is not the canonical encoding that the verifier accepts.

Each disjunct is one check of the [verifier][eip-8483], in the order of its code.

[eip-8483]: https://github.com/ethereum/EIPs/blob/f47b12ce76f518c65223aa782e7defa3f8bf5e9e/EIPS/eip-8483.md#leanxmss-verifier-contract -/
def Malformed {fork : Fork} (message : Message fork) : Prop :=
  let input := message.calldata
  -- The call sends ether.
  message.value ≠ 0 ∨
    -- The first 4 bytes are not the selector of `verify(bytes,bytes,bytes)`, `0xde8f50a1`.
    loadWord input 0 32 >>> 224 ≠ 0xde8f50a1 ∨
    -- The input does not have 2,596 bytes.
    input.size ≠ 2596 ∨
    -- The three offsets are not 0x60, 0xc0 and 0x120.
    loadWord input 4 32 ≠ 0x60 ∨ loadWord input 36 32 ≠ 0xc0 ∨
    loadWord input 68 32 ≠ 0x120 ∨
    -- The public key and the message do not have 40 bytes each.
    loadWord input 100 32 ≠ 40 ∨ loadWord input 196 32 ≠ 40 ∨
    -- The signature does not have 2,264 bytes.
    loadWord input 292 32 ≠ 2264 ∨
    -- The 24 bytes of padding after the public key are not zero.
    loadWord input 172 32 >>> 64 ≠ 0 ∨
    -- The 24 bytes of padding after the message are not zero.
    loadWord input 268 32 >>> 64 ≠ 0 ∨
    -- The 8 bytes of padding after the signature are not zero.
    loadWord input 2588 32 >>> 192 ≠ 0

/-- The code of the verifier as one number, in runs of at most 32 bytes in a tree of sums. -/
private def CODE_NUMBER : Nat :=
  (((0x345f3560e01c63de8f50a118 * 256 ^ 256 +
  (((0x1736610a2418176004356060181760243560c018176044356101201817606435 * 256 ^ 32 +
  0x6028181760c43560281817610124356108d8181760ac3560401c1761010c3560) * 256 ^ 64 +
  (0x401c17610a1c3560c01c1715605e575f5ffd5b6101443560e01c610148355f52 * 256 ^ 32 +
  0x6084358060145260601c60601b6098356028527e126c65616e584d53533a3136)) * 256 ^ 128 +
  ((0x302d7631000000000000000000000000000000603c5260e43560505261010435 * 256 ^ 32 +
  0x8260a01b1760705290607c5f208060601c733333333333333333333333333333) * 256 ^ 64 +
  (0x3333333333338160021c81169116018060041c01730f0f0f0f0f0f0f0f0f0f0f * 256 ^ 32 +
  0x0f0f0f0f0f0f0f0f0f1673010101010101010101010101010101010101010102)))) * 256 ^ 256 +
  (((0x600c1a60a01461011d575f5f5260205ff35b8160101c83178260f01b815f5280 * 256 ^ 32 +
  0x600260b01b176020528160505280600160b01b176070528160a0528060c05261) * 256 ^ 64 +
  (0x011052620100001760f0525f5f5b828160021c1a8060011c8116918361015c01 * 256 ^ 32 +
  0x35836040166101aa578260801661019e57826040166101915760ca528060c553)) * 256 ^ 128 +
  ((0x603e60a0205b607a5280607553603e6050205b602a5280602553603e5f205b84 * 256 ^ 32 +
  0x61011a0152600101836101700135836010166101f757826020166101eb578260) * 256 ^ 64 +
  (0x10166101de5760ca528060c553603e60a0205b607a5280607553603e6050205b * 256 ^ 32 +
  0x602a5280602553603e5f205b8461012e01526001018361018401358360041661)))) * 256 ^ 256 +
  (((0x02445782600816610238578260041661022b5760ca528060c553603e60a0205b * 256 ^ 32 +
  0x607a5280607553603e6050205b602a5280602553603e5f205b84610142015260) * 256 ^ 64 +
  (0x0101836101980135836001166102915782600216610285578260011661027857 * 256 ^ 32 +
  0x60ca528060c553603e60a0205b607a5280607553603e6050205b602a52806025)) * 256 ^ 128 +
  ((0x53603e5f205b8461015601526001019150509060500190806050186101595750 * 256 ^ 32 +
  0x505061066a60f0209162020000175f5260015b8160011c8060b01b8260d01b17) * 256 ^ 64 +
  (0x602052916001166014029283602a185291603e18826014026107880160149137 * 256 ^ 32 +
  0x60525f2091600101806021186102be5750506098351860601c155f5260205ff3))))

/-- The code of the verifier is its number, read as 780 bytes.

The proof restates the code of the spec file as one number, and checks it against that file.

So a new code there breaks this proof. -/
private theorem code_eq_ofNat : LEANXMSS_VERIFIER_CODE = NatCode.ofNat CODE_NUMBER 780 :=
  -- The kernel compares the number of the code with the tree of sums.
  (NatCode.toBE_toArray_eq_ofNat 780 _).trans
    (congrArg (NatCode.ofNat · 780) (by decide +kernel))

variable {fork : Fork} {message : Message fork} {gas : Nat} {state : TransactionState}
  {substate : Substate} {returnData : ByteArray}

/-- A call with malformed input reverts with no output, and its state reads as at the start. -/
theorem reverts_of_malformed
    -- The fork is Shapella or later, so PUSH0 runs.
    (hfork : .shapella ≤ fork)
    -- The input is not the canonical encoding.
    (hmalformed : Malformed message)
    -- It assumes fewer than `2^256` bytes of input, which the size word of the EVM can hold.
    (hbound : message.calldata.size < 2 ^ 256)
    -- The frame has at least 300 gas.
    (hgas : 300 ≤ gas) :
    -- The call reverts with no output, and its state reads as at the start.
    Spec fork (At LEANXMSS_VERIFIER_CODE message 0 [] .empty gas state substate returnData)
      (Answer state none) := by
  -- The 59 steps to the branch leave one accumulator on the stack, the OR of every check.
  iterate 59 evm_step [code_eq_ofNat, CODE_NUMBER]
  -- The accumulator is nonzero, so the branch falls through to the revert.
  refine Triple.seq (jumpi_of_eq_zero (by evm_code [code_eq_ofNat])
    (by evm_code [code_eq_ofNat, CODE_NUMBER]) (by omega) (ite_eq_right fun h => ?_)) ?_
  · simp only [bitwiseOr, bitwiseXor, bitwiseShr, BitVec.reduceToNat, Nat.reduceLT,
      ↓reduceIte] at h
    change _ = 0#256 at h
    simp only [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff] at h
    -- A zero OR gives that every check passes, which contradicts the malformed input.
    obtain ⟨hpad2588, hpad268, hpad172, hlen292, hlen196, hlen100, hoff68, hoff36, hoff4, hsize,
      hselector, hvalue⟩ := h
    have hsize' : message.calldata.size = 2596 := by
      simpa [Nat.mod_eq_of_lt hbound] using (congrArg BitVec.toNat hsize).symm
    simp [Malformed, hvalue, ← hselector, hsize', ← hoff4, ← hoff36, ← hoff68, ← hlen100,
      ← hlen196, ← hlen292, hpad172, hpad268, hpad2588] at hmalformed
  · exact SystemContract.revertEmpty hfork (by evm_code [code_eq_ofNat])
      (by evm_code [code_eq_ofNat, CODE_NUMBER]) (by evm_code [code_eq_ofNat, CODE_NUMBER])
      (by evm_code [code_eq_ofNat, CODE_NUMBER]) (by decide) (by omega)

end EthLib.Execution.Blocks.LeanXmssVerifier
