module

public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue
public import EthLib.Execution.Proofs.Evm.Instructions.Bitwise

/-!
# Proofs: the record of a withdrawal request in memory

The system call of the withdrawal request contract writes a record of 76 bytes per request.

The record is three words of memory, then eight single bytes in reverse order.

The proofs relate memory to the stored words and the record to the original calldata.

They do not run the bytecode of the contract.
-/

@[expose] public section

namespace EthLib.Execution.Blocks.WithdrawalRequests

open EthLib.Base (Fork U256)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.RequestQueue
open GasCosts

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

/-- The three words that start a record of 76 bytes, after the bytes `pre` from offset 0. -/
theorem holds_head
    -- The memories, the bytes before, the offset, the growths and the three words.
    {M M₁ M₂ M₃ pre : ByteArray} {off e₁ e₂ e₃ : Nat} {v₀ v₁ v₂ : U256}
    -- Memory `M` holds `pre` from offset 0.
    (hpre : Holds M 0 pre)
    -- The bytes `pre` have size `off`.
    (hoff : pre.size = off)
    -- The first word, written at `off`, holds the address in its first 20 bytes.
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    -- The second, the first 32 bytes of the key, starts at `off + 20`, over the tail of the first.
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 20) (wordBytes v₁))
    -- The third, at `off + 52`, holds the end of the key in its first 16 bytes, under the mask.
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 52) (wordBytes (bitwiseAnd
      0xffffffffffffffffffffffffffffffff00000000000000000000000000000000#256 v₂)))
    -- The first growth covers the first word.
    (h₁ : off + 32 ≤ M.size + e₁)
    -- The second growth covers the second word.
    (h₂ : off + 20 + 32 ≤ M₁.size + e₂)
    -- The third growth covers the third word.
    (h₃ : off + 52 + 32 ≤ M₂.size + e₃) :
    -- Memory then holds `pre`, the address, the second word and the first 16 bytes of the third.
    Holds M₃ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++
      (wordBytes v₂).extract 0 16)) := by
  -- The mask keeps the 16 bytes that the record takes from the third word.
  rw [← extract_wordBytes_and v₂]
  exact holds_recordHead hpre hoff hM₁ hM₂ hM₃ h₁ h₂ h₃

/-- The 76 bytes that the system call returns for one request, with the amount reversed.

The [EIP-7002 bytecode][source] stores the input unchanged and reverses the amount on output.

[source]: https://eips.ethereum.org/EIPS/eip-7002#bytecode -/
def requestBytes (caller : EthLib.Base.Address) (input : ByteArray) : ByteArray :=
  -- The caller occupies 20 bytes.
  (wordBytes caller.toU256).extract 12 32 ++
    -- The validator public key occupies the first 48 bytes of the input.
    input.extract 0 48 ++
    -- The eight bytes of the amount come out little-endian.
    ⟨(input.extract 48 56).data.reverse⟩

/-- The two input words supply the key and the reversed amount, without the trailing padding. -/
theorem requestBytes_eq {input : ByteArray} (caller : EthLib.Base.Address)
    (hsize : input.size = 56) :
    requestBytes caller input =
      (wordBytes caller.toU256).extract 12 32 ++ wordBytes (loadWord input 0 32) ++
        (wordBytes (loadWord input 32 32)).extract 0 16 ++
        ⟨((wordBytes (loadWord input 32 32)).extract 16 24).data.reverse⟩ := by
  -- The last word contains 24 input bytes followed by eight zero bytes.
  have h := extract_wordBytes_loadWord (data := input) (s := 32) (n := 24)
    (by decide) (by omega)
  have ha := congrArg (fun b => b.extract 16 24) h
  simp only [ByteArray.extract_extract, Nat.zero_add, Nat.reduceAdd, Nat.min_self] at ha
  rw [ha, requestBytes, wordBytes_loadWord_eq_extract (by omega),
    extract_wordBytes_loadWord (by decide) (by omega),
    ByteArray.extract_eq_extract_append_extract (a := input) (i := 0) (k := 48) 32
      (by decide) (by decide), ← ByteArray.append_assoc (b := input.extract 0 32)]

end EthLib.Execution.Blocks.WithdrawalRequests
