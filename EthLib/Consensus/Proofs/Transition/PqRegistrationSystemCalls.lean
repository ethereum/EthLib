module

public import EthLib.Execution.Proofs.Blocks.SystemCall.Contract
public import EthLib.Execution.Proofs.Blocks.SystemCall.RequestQueue
public import EthLib.Execution.Blocks.PqRegistrationPredeploys
public import EthLib.Consensus.Containers.Requests
public import EthLib.Consensus.HonestProposer
import EthLib.Execution.Proofs.Blocks.SystemCall.BuilderExits
import EthLib.Execution.Proofs.Blocks.SystemCall.DequeueTail
import EthLib.Consensus.Proofs.Containers.Requests

/-!
# Proofs: the system calls of the PQ registration contracts of EIP-8483

From Hegotá, the end-of-block system calls to both EIP-8483 registration contracts succeed.

Each contract returns up to 1,024 queued requests as SSZ and updates its queue storage.

The consensus layer decodes the outputs as types 5 and 6.

Source: [EIP-8483][eip], `process_pq_registration_requests` and the builder contract queue.

[eip]: https://github.com/ethereum/EIPs/blob/f34250ba80bf6779e66a9784fde3b0782b5b5b31/EIPS/eip-8483.md#system-call
-/

@[expose] public section

namespace EthLib.Consensus.PqRegistrationSystemCalls

open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks (systemCall VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
  BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS SYSTEM_TRANSACTION_GAS)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE
  VALIDATOR_CODE_NUMBER BUILDER_CODE_NUMBER)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Serialization.Ssz (SszType)
open EthLib.Consensus (Preset ExecutionRequests ValidatorPQRegistrationRequests
  BuilderPQRegistrationRequests setRequestList)

/-- The bytes of a number, most significant first, are the code stored as that number. -/
private theorem toBE_eq_ofNat (n x : Nat) :
    (⟨(EthLib.Base.ByteOrder.toBE n x).toArray⟩ : ByteArray) = NatCode.ofNat x n := by
  apply ByteArray.ext
  apply Array.ext
  · simp [NatCode.ofNat]
  · intro i h1 h2
    simp only [Vector.size_toArray] at h1
    simp only [NatCode.ofNat, Array.getElem_ofFn, NatCode.natByte, ite_eq_left h1]
    simp only [Vector.getElem_toArray]
    simp only [EthLib.Base.ByteOrder.toBE_eq_reverse_toLE, Vector.getElem_reverse,
      EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]

/-- The code of validators, stored as one number. -/
private theorem vcode_eq : VALIDATOR_CODE = NatCode.ofNat VALIDATOR_CODE_NUMBER 570 :=
  toBE_eq_ofNat 570 VALIDATOR_CODE_NUMBER

/-- The number of the code of validators, as runs of at most 32 bytes in a balanced tree. -/
private theorem vnum_eq : VALIDATOR_CODE_NUMBER =
    -- Precondition `hypothesis`.
    (((((0x3373fffffffffffffffffffffffffffffffffffffffe1461017a * 256 ^ 32 +
    0x575f547fffffffffffffffffffffffffffffffffffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffff14610236576601c6bf526340003661095a14606b5736608014610124) * 256 ^ 96 +
    -- Precondition `hypothesis`.
    ((0x57366102365734610236575f5260205ff35b3410610236576030351561023657 * 256 ^ 32 +
    0x7f2fe199f0484c92004a7143682fc0a7d76126031eb8591245f6db46fed85894) * 256 ^ 32 +
    0x975f524660205260585f60403760985f2060e45263de8f50a160e01b5f526060)) * 256 ^ 160 +
    -- Precondition `hypothesis`.
    (((0x60045260c0602452610120604452602860645260286030608437602860c45261 * 256 ^ 32 +
    0x08d8610124526108d860826101443760205f610a245f730435cdb9d078c10dd7) * 256 ^ 32 +
    0xbf49838f916c1a260c84835afa153d602018175f516001181761023657608035) * 256 ^ 64 +
    -- Precondition `hypothesis`.
    (0x60f01c60f01b610133565b341061023657603035610236575f5b600354806005 * 256 ^ 32 +
    0x026004019133178255906001015f358155600101602035815560010160403581))) * 256 ^ 224 +
    -- Precondition `hypothesis`.
    (((0x5560010160603590553360601b5f5260825f60143760965fa060010160035500 * 256 ^ 32 +
    0x5b600354600254808203806104001161019157506104005b5f5b8181146101e4) * 256 ^ 64 +
    -- Precondition `hypothesis`.
    (0x578281016005026004018160960281548060601b825281609401526014018160 * 256 ^ 32 +
    0x0101548152602001816002015481526020018160030154815260200190600401)) * 256 ^ 96 +
    -- Precondition `hypothesis`.
    ((0x549052600101610193565b91018092146101f65790600255610201565b90505f * 256 ^ 32 +
    0x6002555f6003555b3661020c575f61022e565b7fffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffffffffffffffffffffffffffffffffffff5b5f556096025ff35b5f5ffd))) := by
  decide +kernel

/-- The code of builders, stored as one number. -/
private theorem bcode_eq : BUILDER_CODE = NatCode.ofNat BUILDER_CODE_NUMBER 504 :=
  toBE_eq_ofNat 504 BUILDER_CODE_NUMBER

/-- The number of the code of builders, as runs of at most 32 bytes in a balanced tree. -/
private theorem bnum_eq : BUILDER_CODE_NUMBER =
    -- Precondition `hypothesis`.
    (((((0x3373fffffffffffffffffffffffffffffffffffffffe1461 * 256 ^ 32 +
    0x0148575f547fffffffffffffffffffffffffffffffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffffffff146101f4576601c6bf526340003661093014606357366101f457) * 256 ^ 64 +
    -- Precondition `hypothesis`.
    (0x346101f4575f5260205ff35b34106101f4577f2fe199f0484c92004a7143682f * 256 ^ 32 +
    0xc0a7d76126031eb8591245f6db46fed85894975f524660205260585f60403760)) * 256 ^ 128 +
    -- Precondition `hypothesis`.
    ((0x985f2060e45263de8f50a160e01b5f52606060045260c0602452610120604452 * 256 ^ 32 +
    0x602860645260286030608437602860c4526108d8610124526108d86058610144) * 256 ^ 64 +
    -- Precondition `hypothesis`.
    (0x3760205f610a245f730435cdb9d078c10dd7bf49838f916c1a260c84835afa15 * 256 ^ 32 +
    0x3d602018175f51600118176101f457600354806004026004013381556001015f))) * 256 ^ 224 +
    -- Precondition `hypothesis`.
    (((0x358155600101602035815560010160403560401c60401b90553360601b5f5260 * 256 ^ 32 +
    0x585f601437606c5fa0600101600355005b600354600254808203806104001161) * 256 ^ 64 +
    -- Precondition `hypothesis`.
    (0x015f57506104005b5f5b8181146101a25782810160040260040181606c028154 * 256 ^ 32 +
    0x60601b8152601401816001015481526020018160020154815260200190600301)) * 256 ^ 96 +
    -- Precondition `hypothesis`.
    ((0x549052600101610161565b91018092146101b457906002556101bf565b90505f * 256 ^ 32 +
    0x6002555f6003555b366101ca575f6101ec565b7fffffffffffffffffffffffff) * 256 ^ 32 +
    0xffffffffffffffffffffffffffffffffffffffff5b5f55606c025ff35b5f5ffd))) := by
  decide +kernel


/-- The 150 bytes of the request at `index`: the EIP's record, from its five slots. -/
private def vRecord (read : U256 → U256) (index : U256) : ByteArray :=
  (wordBytes (read (4 + 5 * index))).extract 12 32 ++ wordBytes (read (4 + 5 * index + 1)) ++
    wordBytes (read (4 + 5 * index + 2)) ++ wordBytes (read (4 + 5 * index + 3)) ++
    wordBytes (read (4 + 5 * index + 4)) ++ (wordBytes (read (4 + 5 * index))).extract 0 2

/-- The storage after the system call: the head moves or the queue empties, then the inhibitor. -/
private def store (data : ByteArray) (read : U256 → U256) : U256 → U256 :=
  setSlot (afterHead read (numDequeued 1024 read)) 0 (if data.size = 0 then 0 else EXCESS_INHIBITOR)

/-- The 108 bytes of the request at `index`: the EIP's record, from its four slots. -/
private def bRecord (read : U256 → U256) (index : U256) : ByteArray :=
  (wordBytes (read (4 + 4 * index))).extract 12 32 ++ wordBytes (read (4 + 4 * index + 1)) ++
    wordBytes (read (4 + 4 * index + 2)) ++ (wordBytes (read (4 + 4 * index + 3))).extract 0 24


open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.BuilderQueue (deq_loop_pending)

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

/-- At the loop head at byte 0x193, with all `c` records written, the loop leaves at 0x1e4. -/
private theorem v_exit {M : ByteArray} {g c : Nat} {S : TransactionState} {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At VALIDATOR_CODE message 0x1e4
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At VALIDATOR_CODE message 0x193 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail]
      M g S ss returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  exact next _ (by omega)

/-- From byte 0, a system call reaches the validator loop head at byte 0x193. -/
private theorem v_start {gas : Nat} {state : TransactionState} {substate : Substate}
    {r : U256 → U256}
    {Q : Evm fork Nat → Prop}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hcaller : message.caller = SYSTEM_ADDRESS)
    -- Precondition `hpure`.
    (hpure : message.txEnv.pure = false)
    -- Precondition `hr`.
    (hr : storageOf state message.currentTarget = r) (hq : (r 2).toNat ≤ (r 3).toNat)
    -- Precondition `hgas`.
    (hgas : 5000 ≤ gas)
    -- Precondition `next`.
    (next : ∀ S' ss' g', WritesStorage message.currentTarget r state S' →
      -- Precondition `hypothesis`.
      (.hegota ≤ fork → S'.pendingCode = state.pendingCode) → gas ≤ g' + 5000 →
      Spec fork (At VALIDATOR_CODE message 0x193 [BitVec.ofNat 256 0,
        BitVec.ofNat 256 (numDequeued 1024 r), r 2, r 3] .empty g' S' ss' returnData) Q) :
    -- Postcondition of the step.
    Spec fork (At VALIDATOR_CODE message 0 [] .empty gas state substate returnData) Q := by
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) (by omega) hpure fun g₁ ss₁ hg₁ _ => ?_
  evm_step [vcode_eq, vnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) (by omega) hpure fun g₂ ss₂ hg₂ _ => ?_
  simp only [storageOf_recordStorageRead, hr]
  have hsubv : sub (r 3#256) (r 2#256) = BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat) := by
    show sub (r 3) (r 2) = _
    apply BitVec.eq_of_toNat_eq
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (r 2).isLt
    have := (r 3).isLt
    rw [Nat.mod_eq_of_lt (by omega : (r 3).toNat - (r 2).toNat < 2 ^ 256)]
    rw [show 2 ^ 256 - (r 2).toNat + (r 3).toNat =
      ((r 3).toNat - (r 2).toNat) + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  rw [hsubv]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  have hw : WritesStorage message.currentTarget r state
      ((state.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)).recordStorageRead
        message.currentTarget (U256.toBeBytes 2#256)) := by
    rw [← hr]
    exact WritesStorage.trans
      (WritesStorage.recordStorageRead message.currentTarget state message.currentTarget
        (U256.toBeBytes 3#256))
      (WritesStorage.recordStorageRead message.currentTarget _ message.currentTarget
        (U256.toBeBytes 2#256))
  have hd256 : (r 3).toNat - (r 2).toNat < 2 ^ 256 := by have := (r 3).isLt; omega
  by_cases hd' : (r 3).toNat - (r 2).toNat < 1024
  · have hz : greaterThan (1024#256)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) ≠ 0 := by
      have hlt : (1024#256).toNat >
          (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)).toNat := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256]
        omega
      rw [greaterThan, ite_eq_left hlt]
      decide
    have hn : numDequeued 1024 r = (r 3).toNat - (r 2).toNat :=
      Nat.min_eq_left (by omega)
    evm_step [vcode_eq, vnum_eq, hz]
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    rw [← hn]
    exact next _ ss₂ _ hw (fun _ => rfl) (by omega)
  · have hz : greaterThan (1024#256)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) = 0 := by
      rw [greaterThan, ite_eq_right_iff]
      intro h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256] at h
      omega
    have hn : numDequeued 1024 r = 1024 := Nat.min_eq_right (by omega)
    evm_step [vcode_eq, vnum_eq, hz]
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    refine Spec.reshape (s' := [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 1024 r),
      r 2, r 3]) (by rw [hn]; rfl) rfl rfl ?_
    exact next _ ss₂ _ hw (fun _ => rfl) (by omega)

/-- At the loop head at byte 0x161, with all `c` records written, the loop leaves at 0x1a2. -/
private theorem b_exit {M : ByteArray} {g c : Nat} {S : TransactionState} {ss : Substate}
    {r2 tail : U256} {Q : Evm fork Nat → Prop} (hg : 30 ≤ g)
    (next : ∀ g', g ≤ g' + 30 → Spec fork (At BUILDER_CODE message 0x1a2
      [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail] M g' S ss returnData) Q) :
    Spec fork (At BUILDER_CODE message 0x161 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r2, tail]
      M g S ss returnData) Q := by
  have heq : equal (BitVec.ofNat 256 c) (BitVec.ofNat 256 c) ≠ 0 := by simp [equal]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  exact next _ (by omega)

/-- From byte 0, a system call reaches the builder loop head at byte 0x161. -/
private theorem b_start {gas : Nat} {state : TransactionState} {substate : Substate}
    {r : U256 → U256}
    {Q : Evm fork Nat → Prop}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hcaller : message.caller = SYSTEM_ADDRESS)
    -- Precondition `hpure`.
    (hpure : message.txEnv.pure = false)
    -- Precondition `hr`.
    (hr : storageOf state message.currentTarget = r) (hq : (r 2).toNat ≤ (r 3).toNat)
    -- Precondition `hgas`.
    (hgas : 5000 ≤ gas)
    -- Precondition `next`.
    (next : ∀ S' ss' g', WritesStorage message.currentTarget r state S' →
      -- Precondition `hypothesis`.
      (.hegota ≤ fork → S'.pendingCode = state.pendingCode) → gas ≤ g' + 5000 →
      Spec fork (At BUILDER_CODE message 0x161 [BitVec.ofNat 256 0,
        BitVec.ofNat 256 (numDequeued 1024 r), r 2, r 3] .empty g' S' ss' returnData) Q) :
    -- Postcondition of the step.
    Spec fork (At BUILDER_CODE message 0 [] .empty gas state substate returnData) Q := by
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  rw [hcaller, equal_SYSTEM_ADDRESS_self]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [bcode_eq, bnum_eq])
    (by evm_code [bcode_eq, bnum_eq]) (by omega) hpure fun g₁ ss₁ hg₁ _ => ?_
  evm_step [bcode_eq, bnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [bcode_eq, bnum_eq])
    (by evm_code [bcode_eq, bnum_eq]) (by omega) hpure fun g₂ ss₂ hg₂ _ => ?_
  simp only [storageOf_recordStorageRead, hr]
  have hsubv : sub (r 3#256) (r 2#256) = BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat) := by
    show sub (r 3) (r 2) = _
    apply BitVec.eq_of_toNat_eq
    simp only [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (r 2).isLt
    have := (r 3).isLt
    rw [Nat.mod_eq_of_lt (by omega : (r 3).toNat - (r 2).toNat < 2 ^ 256)]
    rw [show 2 ^ 256 - (r 2).toNat + (r 3).toNat =
      ((r 3).toNat - (r 2).toNat) + 2 ^ 256 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  rw [hsubv]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  have hw : WritesStorage message.currentTarget r state
      ((state.recordStorageRead message.currentTarget (U256.toBeBytes 3#256)).recordStorageRead
        message.currentTarget (U256.toBeBytes 2#256)) := by
    rw [← hr]
    exact WritesStorage.trans
      (WritesStorage.recordStorageRead message.currentTarget state message.currentTarget
        (U256.toBeBytes 3#256))
      (WritesStorage.recordStorageRead message.currentTarget _ message.currentTarget
        (U256.toBeBytes 2#256))
  have hd256 : (r 3).toNat - (r 2).toNat < 2 ^ 256 := by have := (r 3).isLt; omega
  by_cases hd' : (r 3).toNat - (r 2).toNat < 1024
  · have hz : greaterThan (1024#256)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) ≠ 0 := by
      have hlt : (1024#256).toNat >
          (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)).toNat := by
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256]
        omega
      rw [greaterThan, ite_eq_left hlt]
      decide
    have hn : numDequeued 1024 r = (r 3).toNat - (r 2).toNat :=
      Nat.min_eq_left (by omega)
    evm_step [bcode_eq, bnum_eq, hz]
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    rw [← hn]
    exact next _ ss₂ _ hw (fun _ => rfl) (by omega)
  · have hz : greaterThan (1024#256)
        (BitVec.ofNat 256 ((r 3).toNat - (r 2).toNat)) = 0 := by
      rw [greaterThan, ite_eq_right_iff]
      intro h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd256] at h
      omega
    have hn : numDequeued 1024 r = 1024 := Nat.min_eq_right (by omega)
    evm_step [bcode_eq, bnum_eq, hz]
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    refine Spec.reshape (s' := [BitVec.ofNat 256 0, BitVec.ofNat 256 (numDequeued 1024 r),
      r 2, r 3]) (by rw [hn]; rfl) rfl rfl ?_
    exact next _ ss₂ _ hw (fun _ => rfl) (by omega)


open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.BuilderQueue (deq_loop_pending)

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

private theorem T_vhead : DequeueHeadCode VALIDATOR_CODE 0x1e4 := by
  rw [vcode_eq]
  exact {
    size_le := by simp [NatCode.size_ofNat]
    end_lt := by decide
    byte := DequeueHeadCode.byte_ofNat (by decide +kernel)
    push11 := by evm_code [vnum_eq]
    push22 := by evm_code [vnum_eq]
    push26 := by evm_code [vnum_eq]
    push6 := by evm_code [vnum_eq]
    push14 := by evm_code [vnum_eq]
    dest18 := by evm_dest [vnum_eq]
    dest29 := by evm_dest [vnum_eq] }

private theorem T_vend {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat} {v : U256}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    -- Precondition `hacc`.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- Precondition `hc`.
    (hc : c ≤ 1024) (hMs : 150 * c ≤ M.size)
    -- Precondition `hg`.
    (hg : 50000 * storageGasScale fork ≤ g) :
    -- Postcondition of the step.
    Spec fork (At VALIDATOR_CODE message 0x22e [v, BitVec.ofNat 256 c] M g S ss returnData)
      (Returned message.currentTarget M (150 * c)
        (setSlot (storageOf S message.currentTarget) 0 v) S) := by
  have hscale := one_le_storageGasScale fork
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  refine sstore_then_pending (Nat.le_trans (by decide) hfork) (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) hstatic hacc (by omega)
    fun S₁ hw₁ hp₁ hacc₁ g₁ ss₁ hg₁ _ => ?_
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  have hmul : (mul (BitVec.ofNat 256 150) (BitVec.ofNat 256 c)).toNat = 150 * c := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256), Nat.mod_eq_of_lt (by omega : 150 < 2 ^ 256)]
    exact Nat.mod_eq_of_lt (by omega)
  have hle : extendMemory M.size [((0 : U256), mul (BitVec.ofNat 256 150) (BitVec.ofNat 256 c))]
      = ⟨0, 0⟩ := extendMemory_of_le (by rw [hmul]; simpa using hMs)
  refine Spec.consequence («return» (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨by simpa using herr, ?_, ?_, fun _ => by rw [hst, hp₁]⟩
  · rw [hout, hle]
    dsimp only
    rw [memoryExtend_zero, hmul]
    rfl
  · rw [hst]
    exact hw₁

private theorem v_tail {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {r : U256 → U256}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    -- Precondition `hacc`.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- Precondition `hr`.
    (hr : storageOf S message.currentTarget = r)
    -- Precondition `hle`.
    (hle : (r 2).toNat + c ≤ (r 3).toNat) (hc : c ≤ 1024)
    -- Precondition `hdata`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- Precondition `hMs`.
    (hMs : 150 * c ≤ M.size)
    -- Precondition `hg`.
    (hg : 110000 * storageGasScale fork ≤ g) :
    -- Postcondition of the step.
    Spec fork (At VALIDATOR_CODE message 0x1e4 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r 2, r 3]
      M g S ss returnData)
      (Returned message.currentTarget M (150 * c)
        (setSlot (afterHead r c) 0
          (if message.calldata.size = 0 then 0 else EXCESS_INHIBITOR)) S) := by
  have hscale := one_le_storageGasScale fork
  refine T_vhead.move_then_pending hfork hstatic hacc hr hle (by omega)
    fun S' g' ss' hw hp hacc' hg' _ => ?_
  have eF : storageOf S' message.currentTarget = afterHead r c := funext hw.1
  show Spec fork (At VALIDATOR_CODE message 0x201 _ _ _ _ _ _) _
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  by_cases h0 : message.calldata.size = 0
  · have hz : BitVec.ofNat 256 message.calldata.size = 0 := by rw [h0]; rfl
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    refine Spec.consequence (T_vend hfork hstatic hacc' hc hMs (by omega)) (fun _ h => h) ?_
    rintro evm ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, fun hf => by rw [h4 hf, hp]⟩
    rw [eF] at h3
    rw [ite_eq_left h0]
    exact WritesStorage.trans hw h3
  · have hnz : BitVec.ofNat 256 message.calldata.size ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdata] at this
      exact h0 this
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    evm_step [vcode_eq, vnum_eq]
    refine Spec.consequence (T_vend hfork hstatic hacc' hc hMs (by omega)) (fun _ h => h) ?_
    rintro evm ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, fun hf => by rw [h4 hf, hp]⟩
    rw [eF] at h3
    rw [ite_eq_right h0]
    exact WritesStorage.trans hw h3

private theorem T_bhead : DequeueHeadCode BUILDER_CODE 0x1a2 := by
  rw [bcode_eq]
  exact {
    size_le := by simp [NatCode.size_ofNat]
    end_lt := by decide
    byte := DequeueHeadCode.byte_ofNat (by decide +kernel)
    push11 := by evm_code [bnum_eq]
    push22 := by evm_code [bnum_eq]
    push26 := by evm_code [bnum_eq]
    push6 := by evm_code [bnum_eq]
    push14 := by evm_code [bnum_eq]
    dest18 := by evm_dest [bnum_eq]
    dest29 := by evm_dest [bnum_eq] }

private theorem T_bend {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat} {v : U256}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    -- Precondition `hacc`.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- Precondition `hc`.
    (hc : c ≤ 1024) (hMs : 108 * c ≤ M.size)
    -- Precondition `hg`.
    (hg : 50000 * storageGasScale fork ≤ g) :
    -- Postcondition of the step.
    Spec fork (At BUILDER_CODE message 0x1ec [v, BitVec.ofNat 256 c] M g S ss returnData)
      (Returned message.currentTarget M (108 * c)
        (setSlot (storageOf S message.currentTarget) 0 v) S) := by
  have hscale := one_le_storageGasScale fork
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  refine sstore_then_pending (Nat.le_trans (by decide) hfork) (by evm_code [bcode_eq, bnum_eq])
    (by evm_code [bcode_eq, bnum_eq]) hstatic hacc (by omega)
    fun S₁ hw₁ hp₁ hacc₁ g₁ ss₁ hg₁ _ => ?_
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  have hmul : (mul (BitVec.ofNat 256 108) (BitVec.ofNat 256 c)).toNat = 108 * c := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 256), Nat.mod_eq_of_lt (by omega : 108 < 2 ^ 256)]
    exact Nat.mod_eq_of_lt (by omega)
  have hle : extendMemory M.size [((0 : U256), mul (BitVec.ofNat 256 108) (BitVec.ofNat 256 c))]
      = ⟨0, 0⟩ := extendMemory_of_le (by rw [hmul]; simpa using hMs)
  refine Spec.consequence («return» (by evm_code [bcode_eq, bnum_eq])
    (by evm_code [bcode_eq, bnum_eq]) (by rw [hle]; exact Nat.zero_le _)) (fun _ h => h) ?_
  rintro evm ⟨-, herr, hout, -, hst, -⟩
  refine ⟨by simpa using herr, ?_, ?_, fun _ => by rw [hst, hp₁]⟩
  · rw [hout, hle]
    dsimp only
    rw [memoryExtend_zero, hmul]
    rfl
  · rw [hst]
    exact hw₁

private theorem b_tail {S : TransactionState} {ss : Substate} {M : ByteArray} {g c : Nat}
    {r : U256 → U256}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hstatic : message.isStatic = false)
    -- Precondition `hacc`.
    (hacc : (S.getAccountOptional message.currentTarget).isSome = true)
    -- Precondition `hr`.
    (hr : storageOf S message.currentTarget = r)
    -- Precondition `hle`.
    (hle : (r 2).toNat + c ≤ (r 3).toNat) (hc : c ≤ 1024)
    -- Precondition `hdata`.
    (hdata : message.calldata.size < 2 ^ 256)
    -- Precondition `hMs`.
    (hMs : 108 * c ≤ M.size)
    -- Precondition `hg`.
    (hg : 110000 * storageGasScale fork ≤ g) :
    -- Postcondition of the step.
    Spec fork (At BUILDER_CODE message 0x1a2 [BitVec.ofNat 256 c, BitVec.ofNat 256 c, r 2, r 3]
      M g S ss returnData)
      (Returned message.currentTarget M (108 * c)
        (setSlot (afterHead r c) 0
          (if message.calldata.size = 0 then 0 else EXCESS_INHIBITOR)) S) := by
  have hscale := one_le_storageGasScale fork
  refine T_bhead.move_then_pending hfork hstatic hacc hr hle (by omega)
    fun S' g' ss' hw hp hacc' hg' _ => ?_
  have eF : storageOf S' message.currentTarget = afterHead r c := funext hw.1
  show Spec fork (At BUILDER_CODE message 0x1bf _ _ _ _ _ _) _
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  by_cases h0 : message.calldata.size = 0
  · have hz : BitVec.ofNat 256 message.calldata.size = 0 := by rw [h0]; rfl
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    refine Spec.consequence (T_bend hfork hstatic hacc' hc hMs (by omega)) (fun _ h => h) ?_
    rintro evm ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, fun hf => by rw [h4 hf, hp]⟩
    rw [eF] at h3
    rw [ite_eq_left h0]
    exact WritesStorage.trans hw h3
  · have hnz : BitVec.ofNat 256 message.calldata.size ≠ 0 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdata] at this
      exact h0 this
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    evm_step [bcode_eq, bnum_eq]
    refine Spec.consequence (T_bend hfork hstatic hacc' hc hMs (by omega)) (fun _ h => h) ?_
    rintro evm ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, fun hf => by rw [h4 hf, hp]⟩
    rw [eF] at h3
    rw [ite_eq_right h0]
    exact WritesStorage.trans hw h3


open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.BuilderQueue (deq_loop_pending)

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

/-- Growing word-aligned memory by at most six words up to 160,000 bytes costs at most 147 gas. -/
private theorem B_extendMemory_cost_le {size : Nat} {start : U256} (hmod : size % 32 = 0)
    (hgrow : start.toNat + 32 ≤ size + 192) (hend : start.toNat + 32 ≤ 160000) :
    (extendMemory size [(start, 32)]).cost ≤ 147 := by
  by_cases h : size < start.toNat + (32 : U256).toNat
  · rw [extendMemory_of_lt hmod (by decide) h]
    have h32 : (32 : U256).toNat = 32 := rfl
    rw [h32] at h ⊢
    show memoryGasCost (ceil32 (start.toNat + 32)) - memoryGasCost size ≤ 147
    rw [memoryGasCost_ceil32, memoryGasCost_eq, memoryGasCost_eq, wordCount_eq, wordCount_eq]
    have h1 : (start.toNat + 32 + 31) / 32 ≤ size / 32 + 6 := by omega
    have h2 : (start.toNat + 32 + 31) / 32 ≤ 5000 := by omega
    have h0 : (size + 31) / 32 = size / 32 := by omega
    rw [h0]
    generalize (start.toNat + 32 + 31) / 32 = v at h1 h2 ⊢
    generalize size / 32 = w at h1 h2 ⊢
    have hsq : v * v ≤ w * w + 12 * w + 36 := by
      have := Nat.mul_le_mul h1 h1
      have e : (w + 6) * (w + 6) = w * w + 12 * w + 36 := by
        simp only [Nat.add_mul, Nat.mul_add]; omega
      omega
    generalize v * v = V at hsq ⊢
    generalize w * w = W at hsq ⊢
    omega
  · rw [extendMemory_of_le (by omega)]
    decide

/-- MSTORE of a word that grows memory by at most six words, to at most 160,000 bytes. -/
private theorem B_mstore_big {code : ByteArray} {pc t : Nat} {start value : U256}
    {rest : List U256} {M : ByteArray} {gas : Nat} {S : TransactionState} {ss : Substate}
    {Q : Evm fork Nat → Prop}
    -- Precondition `hlt`.
    (hlt : pc < code.size) (hbyte : code[pc] = 0x52) (hmod : M.size % 32 = 0)
    -- Precondition `ht`.
    (ht : start.toNat = t) (hgrow : t + 32 ≤ M.size + 192) (hend : t + 32 ≤ 160000)
    -- Precondition `hgas`.
    (hgas : 150 ≤ gas)
    -- Precondition `next`.
    (next : ∀ M' e g', M' = memoryWrite (memoryExtend M e) t (wordBytes value) →
      t + 32 ≤ M.size + e → M'.size = max M.size (ceil32 (t + 32)) → M'.size % 32 = 0 →
      gas ≤ g' + 150 →
      Spec fork (At code message (pc + 1) rest M' g' S ss returnData) Q) :
    -- Postcondition of the step.
    Spec fork (At code message pc (start :: value :: rest) M gas S ss returnData) Q := by
  have hcost := B_extendMemory_cost_le (size := M.size) hmod (ht ▸ hgrow) (ht ▸ hend)
  refine Triple.seq (mstore hlt hbyte (by omega)) ?_
  have hsz := size_memoryExtend_extendMemory (memory := M) (start := start) (length := 32) hmod
    (by decide)
  rw [size_memoryExtend] at hsz
  have hc := ceil32_mod (start.toNat + (32 : U256).toNat)
  have hl := le_ceil32 (start.toNat + (32 : U256).toNat)
  have h32 : (32 : U256).toNat = 32 := rfl
  rw [ht]
  rw [h32, ht] at hsz hc hl
  have hfit : t + 32 ≤ M.size + (extendMemory M.size [(start, 32)]).expandBy := by
    rw [hsz]
    omega
  have hs := size_memoryWrite
    (memory := memoryExtend M (extendMemory M.size [(start, 32)]).expandBy) (start := t)
    (value := wordBytes value) (by rw [size_memoryExtend, size_wordBytes]; exact hfit)
  rw [size_memoryExtend] at hs
  refine next _ _ _ rfl hfit (by rw [hs, hsz]) ?_ (by omega)
  rw [hs, hsz]
  omega

/-- Growth then a write before a range keeps the bytes of the range. -/
private theorem B_extend_write_before {M bytes value : ByteArray} {s t e : Nat}
    -- Precondition `h`.
    (h : Holds M s bytes)
    -- Precondition `hfit`.
    (hfit : t + value.size ≤ M.size + e) (hd : t + value.size ≤ s) :
    -- Postcondition of the step.
    Holds (memoryWrite (memoryExtend M e) t value) s bytes :=
  (h.memoryExtend e).memoryWrite_of_disjoint (by rw [size_memoryExtend]; exact hfit) (.inr hd)

/-- The six writes of a validator record, after the bytes `pre` from offset 0. -/
private theorem B_holds_vRecord
    {M M₁ M₂ M₃ M₄ M₅ M₆ pre : ByteArray} {off e₁ e₂ e₃ e₄ e₅ e₆ : Nat}
    {v₀ v₁ v₂ v₃ v₄ : U256}
    -- The memory holds the first prefix.
    (hpre : Holds M 0 pre) (hoff : pre.size = off)
    -- The memory write stays within the prefix.
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    -- First write offset condition.
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 148) (wordBytes v₀))
    -- Second write offset condition.
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 20) (wordBytes v₁))
    -- Third write offset condition.
    (hM₄ : M₄ = memoryWrite (memoryExtend M₃ e₄) (off + 52) (wordBytes v₂))
    -- Fourth write offset condition.
    (hM₅ : M₅ = memoryWrite (memoryExtend M₄ e₅) (off + 84) (wordBytes v₃))
    -- Fifth write offset condition.
    (hM₆ : M₆ = memoryWrite (memoryExtend M₅ e₆) (off + 116) (wordBytes v₄))
    -- Sixth write offset condition.
    (h₁ : off + 32 ≤ M.size + e₁) (h₂ : off + 148 + 32 ≤ M₁.size + e₂)
    -- Seventh write offset condition.
    (h₃ : off + 20 + 32 ≤ M₂.size + e₃) (h₄ : off + 52 + 32 ≤ M₃.size + e₄)
    -- Eighth write offset condition.
    (h₅ : off + 84 + 32 ≤ M₄.size + e₅) (h₆ : off + 116 + 32 ≤ M₅.size + e₆) :
    -- Postcondition of the step.
    Holds M₆ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++ wordBytes v₂ ++
      wordBytes v₃ ++ wordBytes v₄ ++ (wordBytes v₀).extract 0 2)) := by
  have s := size_wordBytes
  have w₁ : off + (wordBytes (bitwiseShl 96#256 v₀)).size ≤ M.size + e₁ := by rw [s]; exact h₁
  have w₂ : off + 148 + (wordBytes v₀).size ≤ M₁.size + e₂ := by rw [s]; omega
  have w₃ : off + 20 + (wordBytes v₁).size ≤ M₂.size + e₃ := by rw [s]; omega
  have w₄ : off + 52 + (wordBytes v₂).size ≤ M₃.size + e₄ := by rw [s]; omega
  have w₅ : off + 84 + (wordBytes v₃).size ≤ M₄.size + e₅ := by rw [s]; omega
  have w₆ : off + 116 + (wordBytes v₄).size ≤ M₅.size + e₆ := by rw [s]; omega
  have hA₁ : Holds M₁ off ((wordBytes v₀).extract 12 32) := by
    have hw := hM₁ ▸ holds_extend_write w₁
    have hfit : off + ((wordBytes v₀).extract 12 32).size ≤ M₁.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), byteAtOrZero_wordBytes_shl v₀ (by omega),
      EthLib.Base.byteAtOrZero_extract, s, ite_eq_left (by omega)]
  have hsA : ((wordBytes v₀).extract 12 32).size = 20 := by simp [s]
  have hT₂ : Holds M₂ (off + 148) ((wordBytes v₀).extract 0 2) := by
    have hw := hM₂ ▸ holds_extend_write w₂
    have hfit : off + 148 + ((wordBytes v₀).extract 0 2).size ≤ M₂.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), EthLib.Base.byteAtOrZero_extract, s,
      ite_eq_left (by omega), Nat.zero_add]
  have hT₆ : Holds M₆ (off + 148) ((wordBytes v₀).extract 0 2) :=
    hM₆ ▸ B_extend_write_before (hM₅ ▸ B_extend_write_before (hM₄ ▸ B_extend_write_before
      (hM₃ ▸ B_extend_write_before hT₂ w₃ (by rw [s]; omega)) w₄ (by rw [s]; omega)) w₅
      (by rw [s]; omega)) w₆ (by rw [s]; omega)
  have hA₆ : Holds M₆ off ((wordBytes v₀).extract 12 32) :=
    hM₆ ▸ Holds.extend_write (hM₅ ▸ Holds.extend_write (hM₄ ▸ Holds.extend_write
      (hM₃ ▸ Holds.extend_write (hM₂ ▸ Holds.extend_write hA₁ w₂ (by omega)) w₃ (by omega)) w₄
      (by omega)) w₅ (by omega)) w₆ (by omega)
  have hB₆ : Holds M₆ (off + 20) (wordBytes v₁) :=
    hM₆ ▸ Holds.extend_write (hM₅ ▸ Holds.extend_write (hM₄ ▸ Holds.extend_write
      (hM₃ ▸ holds_extend_write w₃) w₄ (by rw [s]; omega)) w₅ (by rw [s]; omega)) w₆
      (by rw [s]; omega)
  have hC₆ : Holds M₆ (off + 52) (wordBytes v₂) :=
    hM₆ ▸ Holds.extend_write (hM₅ ▸ Holds.extend_write (hM₄ ▸ holds_extend_write w₄) w₅
      (by rw [s]; omega)) w₆ (by rw [s]; omega)
  have hD₆ : Holds M₆ (off + 84) (wordBytes v₃) :=
    hM₆ ▸ Holds.extend_write (hM₅ ▸ holds_extend_write w₅) w₆ (by rw [s]; omega)
  have hE₆ : Holds M₆ (off + 116) (wordBytes v₄) := hM₆ ▸ holds_extend_write w₆
  have hP₆ : Holds M₆ 0 pre := hM₆ ▸ Holds.extend_write (hM₅ ▸ Holds.extend_write
    (hM₄ ▸ Holds.extend_write (hM₃ ▸ Holds.extend_write (hM₂ ▸ Holds.extend_write
      (hM₁ ▸ Holds.extend_write hpre w₁ (by omega)) w₂ (by omega)) w₃ (by omega)) w₄ (by omega))
    w₅ (by omega)) w₆ (by omega)
  have hR := ((((Holds.append hA₆ (by rw [hsA]; exact hB₆)).append
    (by rw [ByteArray.size_append, hsA, s]; exact hC₆)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, hsA, s]; exact hD₆)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, hsA, s];
        exact hE₆)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append,
          ByteArray.size_append, hsA, s]; exact hT₆)
  exact Holds.append hP₆ (by rw [Nat.zero_add, hoff]; exact hR)

/-- `max A (ceil32 x)` is at least `A` and at most any bound `B` of `A` and `x + 31`. -/
private theorem B_size_le {n A x B : Nat} (h : n = max A (ceil32 x))
    (hA : A ≤ B) (hx : x + 31 ≤ B) :
    A ≤ n ∧ n ≤ B := by
  have hc := ceil32_le (value := x) (bound := 32 * ((x + 31) / 32)) (by omega) (by omega)
  rcases Nat.le_total A (ceil32 x) with h' | h'
  · rw [Nat.max_eq_right h'] at h
    omega
  · rw [Nat.max_eq_left h'] at h
    omega

/-- A record has 150 bytes. -/
private theorem B_size_vRecord (read : U256 → U256) (index : U256) :
    (vRecord read index).size = 150 := by
  simp only [vRecord, ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  decide

/-- From byte 0x1b5 of the validator code, four words are written and the loop advances. -/
private theorem B_v_rest {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {off sl tail : U256} {Q : Evm fork Nat → Prop}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hpure : message.txEnv.pure = false) (hk : k < 1024)
    -- Precondition `hread`.
    (hread : storageOf S message.currentTarget = read) (hoff : off.toNat = 150 * k)
    -- Precondition `hMs`.
    (hMs : M.size % 32 = 0) (hlo : 150 * k ≤ M.size) (hhi : M.size ≤ 150 * k + 211)
    -- Precondition `hg`.
    (hg : 9100 ≤ g)
    -- Precondition `next`.
    (next : ∀ M₃ M₄ M₅ M₆ e₃ e₄ e₅ e₆ S' g' ss',
      M₃ = memoryWrite (memoryExtend M e₃) (150 * k + 20) (wordBytes (read (add 1#256 sl))) →
      M₄ = memoryWrite (memoryExtend M₃ e₄) (150 * k + 52) (wordBytes (read (add 2#256 sl))) →
      M₅ = memoryWrite (memoryExtend M₄ e₅) (150 * k + 84) (wordBytes (read (add 3#256 sl))) →
      M₆ = memoryWrite (memoryExtend M₅ e₆) (150 * k + 116) (wordBytes (read (add 4#256 sl))) →
      150 * k + 20 + 32 ≤ M.size + e₃ → 150 * k + 52 + 32 ≤ M₃.size + e₄ →
      150 * k + 84 + 32 ≤ M₄.size + e₅ → 150 * k + 116 + 32 ≤ M₅.size + e₆ →
      M₆.size % 32 = 0 → M.size ≤ M₆.size → M₆.size ≤ 150 * k + 211 →
      WritesStorage message.currentTarget read S S' →
      -- Precondition `hypothesis`.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      g ≤ g' + 9100 →
      Spec fork (At VALIDATOR_CODE message 0x193
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M₆ g' S' ss' returnData) Q) :
    -- Postcondition of the step.
    Spec fork (At VALIDATOR_CODE message 0x1b5 [off, sl, BitVec.ofNat 256 k, BitVec.ofNat 256 c,
      read 2, tail] M g S ss returnData) Q := by
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) (by omega) hpure fun g2 ss2 hg2 _ => ?_
  simp only [hread]
  evm_step [vcode_eq, vnum_eq]
  have h20 : (add 20#256 off).toNat = 150 * k + 20 := toNat_add_ofNat_of_lt hoff (by omega)
  generalize add 20#256 off = o20 at h20 ⊢
  refine B_mstore_big (by evm_code [vcode_eq, vnum_eq]) (by evm_code [vcode_eq, vnum_eq])
    hMs h20 (by omega) (by omega) (by omega) fun M3 e3 gm3 hM3 hf3 hs3 hm3 hgm3 => ?_
  have hb3 := B_size_le (B := 150 * k + 211) hs3 (by omega) (by omega)
  have G3 : g ≤ gm3 + 2268 := by omega
  clear hg2 hgm3
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) (by omega) hpure fun g4 ss4 hg4 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  evm_step [vcode_eq, vnum_eq]
  have h52 : (add 32#256 o20).toNat = 150 * k + 52 :=
    toNat_add_ofNat_of_lt h20 (by omega)
  generalize add 32#256 o20 = o52 at h52 ⊢
  refine B_mstore_big (by evm_code [vcode_eq, vnum_eq]) (by evm_code [vcode_eq, vnum_eq])
    hm3 h52 (by omega) (by omega) (by omega) fun M4 e4 gm4 hM4 hf4 hs4 hm4 hgm4 => ?_
  have hb4 := B_size_le (B := 150 * k + 211) hs4 (by omega) (by omega)
  have G4 : g ≤ gm4 + 4536 := by omega
  clear hg4 hgm4 G3
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) (by omega) hpure fun g6 ss6 hg6 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  evm_step [vcode_eq, vnum_eq]
  have h84 : (add 32#256 o52).toNat = 150 * k + 84 :=
    toNat_add_ofNat_of_lt h52 (by omega)
  generalize add 32#256 o52 = o84 at h84 ⊢
  refine B_mstore_big (by evm_code [vcode_eq, vnum_eq]) (by evm_code [vcode_eq, vnum_eq])
    hm4 h84 (by omega) (by omega) (by omega) fun M5 e5 gm5 hM5 hf5 hs5 hm5 hgm5 => ?_
  have hb5 := B_size_le (B := 150 * k + 211) hs5 (by omega) (by omega)
  have G5 : g ≤ gm5 + 6804 := by omega
  clear hg6 hgm5 G4
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) (by omega) hpure fun g8 ss8 hg8 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  evm_step [vcode_eq, vnum_eq]
  have h116 : (add 32#256 o84).toNat = 150 * k + 116 :=
    toNat_add_ofNat_of_lt h84 (by omega)
  generalize add 32#256 o84 = o116 at h116 ⊢
  refine B_mstore_big (by evm_code [vcode_eq, vnum_eq]) (by evm_code [vcode_eq, vnum_eq])
    hm5 h116 (by omega) (by omega) (by omega) fun M6 e6 gm6 hM6 hf6 hs6 hm6 hgm6 => ?_
  have hb6 := B_size_le (B := 150 * k + 211) hs6 (by omega) (by omega)
  have G6 : g ≤ gm6 + 9072 := by omega
  clear hg8 hgm6 G5
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M3 M4 M5 M6 e3 e4 e5 e6 _ _ _ hM3 hM4 hM5 hM6 hf3 hf4 hf5 hf6 hm6 (by omega) (by omega)
      ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩ (fun _ => rfl) (by omega))

/-- From the loop head at byte 0x193, one run writes the record `k` places after the head. -/
private theorem v_body {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hpure : message.txEnv.pure = false)
    -- Precondition `hk`.
    (hk : k < c) (hc : c ≤ 1024)
    -- Precondition `hread`.
    (hread : storageOf S message.currentTarget = read)
    -- Precondition `hM`.
    (hM : Holds M 0 (taken vRecord read k)) (hMs : M.size % 32 = 0)
    -- Precondition `hMb`.
    (hMb : M.size ≤ 150 * k + 192) (hg : 12000 ≤ g)
    -- Precondition `next`.
    (next : ∀ M' S' g' ss',
      Holds M' 0 (taken vRecord read (k + 1)) → M'.size % 32 = 0 →
      M'.size ≤ 150 * (k + 1) + 192 →
      WritesStorage message.currentTarget read S S' →
      -- Precondition `hypothesis`.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      g ≤ g' + 12000 →
      Spec fork (At VALIDATOR_CODE message 0x193
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M' g' S' ss' returnData) Q) :
    -- Postcondition of the step.
    Spec fork (At VALIDATOR_CODE message 0x193
      [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail]
      M g S ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 150#256 (BitVec.ofNat 256 k)).toNat = 150 * k := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
    omega
  have hsl : add 4#256 (mul 5#256 (add (BitVec.ofNat 256 k) (read 2))) =
      4 + 5 * (read 2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    bv_omega
  have hMk := hM.1
  rw [Nat.zero_add, size_taken B_size_vRecord] at hMk
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  rw [hsl]
  generalize hgo : mul 150#256 (BitVec.ofNat 256 k) = off at hoff
  generalize hsl' : 4 + 5 * (read 2 + BitVec.ofNat 256 k) = sl
  evm_step [vcode_eq, vnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [vcode_eq, vnum_eq])
    (by evm_code [vcode_eq, vnum_eq]) (by omega) hpure fun g0 ss0 hg0 _ => ?_
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  refine B_mstore_big (by evm_code [vcode_eq, vnum_eq]) (by evm_code [vcode_eq, vnum_eq])
    hMs hoff (by omega) (by omega) (by omega) fun M1 e1 gm1 hM1 hf1 hs1 hm1 hgm1 => ?_
  have hb1 := B_size_le (B := 150 * k + 211) hs1 (by omega) (by omega)
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  evm_step [vcode_eq, vnum_eq]
  have h148 : (add 148#256 off).toNat = 150 * k + 148 := toNat_add_ofNat_of_lt hoff (by omega)
  refine B_mstore_big (by evm_code [vcode_eq, vnum_eq]) (by evm_code [vcode_eq, vnum_eq])
    hm1 h148 (by omega) (by omega) (by omega) fun M2 e2 gm2 hM2 hf2 hs2 hm2 hgm2 => ?_
  have hb2 := B_size_le (B := 150 * k + 211) hs2 (by omega) (by omega)
  have hread₁ : storageOf (S.recordStorageRead message.currentTarget (U256.toBeBytes sl))
      message.currentTarget = read := by
    funext x
    simp [hread, storageOf_recordStorageRead]
  simp only [hread] at hM1 hM2
  refine B_v_rest hfork hpure (by omega) hread₁ hoff hm2 (by omega) (by omega) (by omega)
    fun M3 M4 M5 M6 e3 e4 e5 e6 S' g' ss' hM3 hM4 hM5 hM6 hf3 hf4 hf5 hf6
      hm6 hl6 hu6 hw hp hg' => ?_
  have hR := B_holds_vRecord hM (size_taken B_size_vRecord read k) hM1 hM2 hM3 hM4 hM5 hM6
    hf1 hf2 hf3 hf4 hf5 hf6
  have e : vRecord read (read 2 + BitVec.ofNat 256 k) = (wordBytes (read sl)).extract 12 32 ++
      wordBytes (read (add 1#256 sl)) ++ wordBytes (read (add 2#256 sl)) ++
      wordBytes (read (add 3#256 sl)) ++ wordBytes (read (add 4#256 sl)) ++
      (wordBytes (read sl)).extract 0 2 := by
    simp only [vRecord, hsl', add, BitVec.add_comm sl]
    rfl
  have hw₀ : WritesStorage message.currentTarget read S
      (S.recordStorageRead message.currentTarget (U256.toBeBytes sl)) :=
    ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  refine next M6 S' g' ss' ?_ hm6 (by omega) (WritesStorage.trans hw₀ hw) (fun hf => hp hf)
    (by omega)
  rw [taken_succ, e]
  exact hR

/-- The four writes of a builder record, after the bytes `pre` from offset 0. -/
private theorem B_holds_bRecord
    {M M₁ M₂ M₃ M₄ pre : ByteArray} {off e₁ e₂ e₃ e₄ : Nat} {v₀ v₁ v₂ v₃ : U256}
    -- Precondition `hpre`.
    (hpre : Holds M 0 pre) (hoff : pre.size = off)
    -- Precondition `hypothesis`.
    (hM₁ : M₁ = memoryWrite (memoryExtend M e₁) off (wordBytes (bitwiseShl 96#256 v₀)))
    -- Precondition `hypothesis`.
    (hM₂ : M₂ = memoryWrite (memoryExtend M₁ e₂) (off + 20) (wordBytes v₁))
    -- Precondition `hypothesis`.
    (hM₃ : M₃ = memoryWrite (memoryExtend M₂ e₃) (off + 52) (wordBytes v₂))
    -- Precondition `hypothesis`.
    (hM₄ : M₄ = memoryWrite (memoryExtend M₃ e₄) (off + 84) (wordBytes v₃))
    -- Precondition `hypothesis`.
    (h₁ : off + 32 ≤ M.size + e₁) (h₂ : off + 20 + 32 ≤ M₁.size + e₂)
    -- Precondition `hypothesis`.
    (h₃ : off + 52 + 32 ≤ M₂.size + e₃) (h₄ : off + 84 + 32 ≤ M₃.size + e₄) :
    -- Postcondition of the step.
    Holds M₄ 0 (pre ++ ((wordBytes v₀).extract 12 32 ++ wordBytes v₁ ++ wordBytes v₂ ++
      (wordBytes v₃).extract 0 24)) := by
  have s := size_wordBytes
  have w₁ : off + (wordBytes (bitwiseShl 96#256 v₀)).size ≤ M.size + e₁ := by rw [s]; exact h₁
  have w₂ : off + 20 + (wordBytes v₁).size ≤ M₁.size + e₂ := by rw [s]; omega
  have w₃ : off + 52 + (wordBytes v₂).size ≤ M₂.size + e₃ := by rw [s]; omega
  have w₄ : off + 84 + (wordBytes v₃).size ≤ M₃.size + e₄ := by rw [s]; omega
  have hA₁ : Holds M₁ off ((wordBytes v₀).extract 12 32) := by
    have hw := hM₁ ▸ holds_extend_write w₁
    have hfit : off + ((wordBytes v₀).extract 12 32).size ≤ M₁.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), byteAtOrZero_wordBytes_shl v₀ (by omega),
      EthLib.Base.byteAtOrZero_extract, s, ite_eq_left (by omega)]
  have hsA : ((wordBytes v₀).extract 12 32).size = 20 := by simp [s]
  have hA₄ : Holds M₄ off ((wordBytes v₀).extract 12 32) :=
    hM₄ ▸ Holds.extend_write (hM₃ ▸ Holds.extend_write (hM₂ ▸ Holds.extend_write hA₁ w₂
      (by omega)) w₃ (by omega)) w₄ (by omega)
  have hB₄ : Holds M₄ (off + 20) (wordBytes v₁) :=
    hM₄ ▸ Holds.extend_write (hM₃ ▸ Holds.extend_write (hM₂ ▸ holds_extend_write w₂) w₃
      (by rw [s]; omega)) w₄ (by rw [s]; omega)
  have hC₄ : Holds M₄ (off + 52) (wordBytes v₂) :=
    hM₄ ▸ Holds.extend_write (hM₃ ▸ holds_extend_write w₃) w₄ (by rw [s]; omega)
  have hD₄ : Holds M₄ (off + 84) ((wordBytes v₃).extract 0 24) := by
    have hw := hM₄ ▸ holds_extend_write w₄
    have hfit : off + 84 + ((wordBytes v₃).extract 0 24).size ≤ M₄.size := by
      have := hw.1
      simp only [s, ByteArray.size_extract] at this ⊢
      omega
    refine Holds.of_byteAtOrZero hfit fun i hi => ?_
    simp only [ByteArray.size_extract, s] at hi
    rw [hw.byteAtOrZero_eq (by rw [s]; omega), EthLib.Base.byteAtOrZero_extract, s,
      ite_eq_left (by omega), Nat.zero_add]
  have hP₄ : Holds M₄ 0 pre := hM₄ ▸ Holds.extend_write (hM₃ ▸ Holds.extend_write
    (hM₂ ▸ Holds.extend_write (hM₁ ▸ Holds.extend_write hpre w₁ (by omega)) w₂ (by omega)) w₃
    (by omega)) w₄ (by omega)
  have hR := ((Holds.append hA₄ (by rw [hsA]; exact hB₄)).append
    (by rw [ByteArray.size_append, hsA, s]; exact hC₄)).append
    (by rw [ByteArray.size_append, ByteArray.size_append, hsA, s]; exact hD₄)
  exact Holds.append hP₄ (by rw [Nat.zero_add, hoff]; exact hR)

/-- A record has 108 bytes. -/
private theorem B_size_bRecord (read : U256 → U256) (index : U256) :
    (bRecord read index).size = 108 := by
  simp only [bRecord, ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  decide

/-- From the loop head at byte 0x161, one run writes the record `k` places after the head. -/
private theorem b_body {read : U256 → U256} {S : TransactionState} {ss : Substate}
    {M : ByteArray} {g k c : Nat} {tail : U256} {Q : Evm fork Nat → Prop}
    -- Precondition `hfork`.
    (hfork : .shapella ≤ fork) (hpure : message.txEnv.pure = false)
    -- Precondition `hk`.
    (hk : k < c) (hc : c ≤ 1024)
    -- Precondition `hread`.
    (hread : storageOf S message.currentTarget = read)
    -- Precondition `hM`.
    (hM : Holds M 0 (taken bRecord read k)) (hMs : M.size % 32 = 0)
    -- Precondition `hMb`.
    (hMb : M.size ≤ 108 * k + 192) (hg : 12000 ≤ g)
    -- Precondition `next`.
    (next : ∀ M' S' g' ss',
      Holds M' 0 (taken bRecord read (k + 1)) → M'.size % 32 = 0 →
      M'.size ≤ 108 * (k + 1) + 192 →
      WritesStorage message.currentTarget read S S' →
      -- Precondition `hypothesis`.
      (.hegota ≤ fork → S'.pendingCode = S.pendingCode) →
      g ≤ g' + 12000 →
      Spec fork (At BUILDER_CODE message 0x161
        [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail] M' g' S' ss' returnData) Q) :
    -- Postcondition of the step.
    Spec fork (At BUILDER_CODE message 0x161 [BitVec.ofNat 256 k, BitVec.ofNat 256 c, read 2, tail]
      M g S ss returnData) Q := by
  have hne : equal (BitVec.ofNat 256 k) (BitVec.ofNat 256 c) = 0 := by
    rw [equal, ite_eq_right_iff]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hoff : (mul 108#256 (BitVec.ofNat 256 k)).toNat = 108 * k := by
    simp only [mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
    omega
  have hsl : add 4#256 (mul 4#256 (add (BitVec.ofNat 256 k) (read 2))) =
      4 + 4 * (read 2 + BitVec.ofNat 256 k) := by
    simp only [add, mul]
    bv_omega
  have hMk := hM.1
  rw [Nat.zero_add, size_taken B_size_bRecord] at hMk
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  rw [hsl]
  generalize hgo : mul 108#256 (BitVec.ofNat 256 k) = off at hoff
  generalize hsl' : 4 + 4 * (read 2 + BitVec.ofNat 256 k) = sl
  evm_step [bcode_eq, bnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [bcode_eq, bnum_eq])
    (by evm_code [bcode_eq, bnum_eq]) (by omega) hpure fun g0 ss0 hg0 _ => ?_
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  refine B_mstore_big (by evm_code [bcode_eq, bnum_eq]) (by evm_code [bcode_eq, bnum_eq])
    hMs hoff (by omega) (by omega) (by omega) fun M1 e1 gm1 hM1 hf1 hs1 hm1 hgm1 => ?_
  have hb1 := B_size_le (B := 108 * k + 192) hs1 (by omega) (by omega)
  have G1 : g ≤ gm1 + 2400 := by omega
  clear hg0 hgm1
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [bcode_eq, bnum_eq])
    (by evm_code [bcode_eq, bnum_eq]) (by omega) hpure fun g2 ss2 hg2 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  evm_step [bcode_eq, bnum_eq]
  have h20 : (add 20#256 off).toNat = 108 * k + 20 := toNat_add_ofNat_of_lt hoff (by omega)
  generalize add 20#256 off = o20 at h20 ⊢
  refine B_mstore_big (by evm_code [bcode_eq, bnum_eq]) (by evm_code [bcode_eq, bnum_eq])
    hm1 h20 (by omega) (by omega) (by omega) fun M2 e2 gm2 hM2 hf2 hs2 hm2 hgm2 => ?_
  have hb2 := B_size_le (B := 108 * k + 192) hs2 (by omega) (by omega)
  have G2 : g ≤ gm2 + 4700 := by omega
  clear hg2 hgm2 G1
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [bcode_eq, bnum_eq])
    (by evm_code [bcode_eq, bnum_eq]) (by omega) hpure fun g4 ss4 hg4 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  evm_step [bcode_eq, bnum_eq]
  have h52 : (add 32#256 o20).toNat = 108 * k + 52 := toNat_add_ofNat_of_lt h20 (by omega)
  generalize add 32#256 o20 = o52 at h52 ⊢
  refine B_mstore_big (by evm_code [bcode_eq, bnum_eq]) (by evm_code [bcode_eq, bnum_eq])
    hm2 h52 (by omega) (by omega) (by omega) fun M3 e3 gm3 hM3 hf3 hs3 hm3 hgm3 => ?_
  have hb3 := B_size_le (B := 108 * k + 192) hs3 (by omega) (by omega)
  have G3 : g ≤ gm3 + 7000 := by omega
  clear hg4 hgm3 G2
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  refine sload_then (Nat.le_trans (by decide) hfork) (by evm_code [bcode_eq, bnum_eq])
    (by evm_code [bcode_eq, bnum_eq]) (by omega) hpure fun g6 ss6 hg6 _ => ?_
  simp only [storageOf_recordStorageRead, hread]
  evm_step [bcode_eq, bnum_eq]
  have h84 : (add 32#256 o52).toNat = 108 * k + 84 := toNat_add_ofNat_of_lt h52 (by omega)
  generalize add 32#256 o52 = o84 at h84 ⊢
  refine B_mstore_big (by evm_code [bcode_eq, bnum_eq]) (by evm_code [bcode_eq, bnum_eq])
    hm3 h84 (by omega) (by omega) (by omega) fun M4 e4 gm4 hM4 hf4 hs4 hm4 hgm4 => ?_
  have hb4 := B_size_le (B := 108 * k + 192) hs4 (by omega) (by omega)
  have G4 : g ≤ gm4 + 9300 := by omega
  clear hg6 hgm4 G3
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  evm_step [bcode_eq, bnum_eq]
  simp only [hread] at hM1 hM2 hM3 hM4
  have hR := B_holds_bRecord hM (size_taken B_size_bRecord read k) hM1 hM2 hM3 hM4 hf1 hf2 hf3 hf4
  have e : bRecord read (read 2 + BitVec.ofNat 256 k) = (wordBytes (read sl)).extract 12 32 ++
      wordBytes (read (add 1#256 sl)) ++ wordBytes (read (add 2#256 sl)) ++
      (wordBytes (read (add 3#256 sl))).extract 0 24 := by
    simp only [bRecord, hsl', add, BitVec.add_comm sl]
    rfl
  refine Spec.reshape (s' := [BitVec.ofNat 256 (k + 1), BitVec.ofNat 256 c, read 2, tail])
    (by rw [add, BitVec.ofNat_add_ofNat, Nat.add_comm]) rfl rfl
    (next M4 _ _ _ ?_ hm4 (by omega)
      ⟨fun _ => by simp [hread, storageOf_recordStorageRead], fun _ _ _ => rfl, fun _ => rfl,
        fun _ => rfl⟩ (fun _ => rfl) (by omega))
  rw [taken_succ, e]
  exact hR


open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks (systemCall VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
  BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS SYSTEM_TRANSACTION_GAS)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE
  VALIDATOR_CODE_NUMBER BUILDER_CODE_NUMBER)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Serialization.Ssz (SszType)
open EthLib.Consensus (Preset ExecutionRequests ValidatorPQRegistrationRequests
  BuilderPQRegistrationRequests setRequestList)

open EthLib.Serialization.Ssz in
private def Z_vec (n : Nat) (b : ByteArray) : Vector UInt8 n :=
  if h : b.data.size = n then ⟨b.data, h⟩ else Vector.replicate n 0

open EthLib.Serialization.Ssz in
private theorem Z_ser_vec {n : Nat} {b : ByteArray} (h : b.size = n) (hn : n < 2 ^ 32) :
    SszType.serialize (Z_vec n b) = .ok b := by
  have h' : b.data.size = n := h
  simp only [SszType.serialize, SszType.encode, Z_vec, h', dite_true]
  simp [bytesPerOffset, Nat.not_le.mpr hn]

open EthLib.Serialization.Ssz in
private def Z_u16 (b : ByteArray) : UInt16 :=
  match SszType.deserialize UInt16 b with
  | .ok x => x
  | .error _ => 0

open EthLib.Serialization.Ssz in
private theorem Z_ser_u16 {b : ByteArray} (h : b.size = 2) :
    SszType.serialize (Z_u16 b) = .ok b := by
  unfold Z_u16
  cases hd : SszType.deserialize UInt16 b with
  | error e =>
    simp [SszType.deserialize, SszType.decode, SszType.decodeUint, h] at hd
  | ok x => exact SszType.serialize_deserialize hd


open EthLib.Serialization.Ssz in
private theorem Z_cp_nil : concatParts [] = ByteArray.empty := rfl

open EthLib.Serialization.Ssz in
private theorem Z_cp_cons (a : ByteArray) (l : List ByteArray) :
    concatParts (a :: l) = a ++ concatParts l := rfl

open EthLib.Serialization.Ssz in
private theorem Z_asm (parts : List ByteArray) (h : (concatParts parts).size < 2 ^ 32) :
    assemble (parts.map fun _ => true) parts = .ok (concatParts parts) := by
  rw [assemble_inline_eq, ite_eq_right (by simp only [bytesPerOffset]; omega)]

private theorem Z_w32 (w : U256) : (wordBytes w).extract 0 32 = wordBytes w := by
  conv => rhs; rw [← ByteArray.extract_zero_size (b := wordBytes w)]
  rw [size_wordBytes]

open EthLib.Consensus in
private def Z_vElem (read : U256 → U256) (index : U256) : ValidatorPQRegistrationRequest :=
  { sourceAddress := Z_vec 20 ((wordBytes (read (4 + 5 * index))).extract 12 32)
    validatorPubkey := ⟨Z_vec 48 (wordBytes (read (4 + 5 * index + 1)) ++
      (wordBytes (read (4 + 5 * index + 2))).extract 0 16)⟩
    pqData := Z_vec 80 ((wordBytes (read (4 + 5 * index + 2))).extract 16 32 ++
      wordBytes (read (4 + 5 * index + 3)) ++ wordBytes (read (4 + 5 * index + 4)))
    sweepThreshold := Z_u16 ((wordBytes (read (4 + 5 * index))).extract 0 2) }

open EthLib.Serialization.Ssz EthLib.Consensus in
private theorem Z_vElem_ser (read : U256 → U256) (index : U256) :
    SszType.serialize (Z_vElem read index) = .ok (vRecord read index) := by
  have e1 := Z_ser_vec (n := 20) (b := (wordBytes (read (4 + 5 * index))).extract 12 32)
    (by simp [size_wordBytes]) (by decide)
  have e2 := Z_ser_vec (n := 48) (b := wordBytes (read (4 + 5 * index + 1)) ++
      (wordBytes (read (4 + 5 * index + 2))).extract 0 16)
    (by simp [size_wordBytes]) (by decide)
  have e3 := Z_ser_vec (n := 80) (b := (wordBytes (read (4 + 5 * index + 2))).extract 16 32 ++
      wordBytes (read (4 + 5 * index + 3)) ++ wordBytes (read (4 + 5 * index + 4)))
    (by simp [size_wordBytes]) (by decide)
  have e4 := Z_ser_u16 (b := (wordBytes (read (4 + 5 * index))).extract 0 2)
    (by simp [size_wordBytes])
  simp only [SszType.serialize] at e1 e2 e3 e4
  have hd : List.map Desc.isFixed
      (SszFields.descs (ExecutionAddress × EthLib.Cryptography.Bls.BLSPubkey × Vector UInt8 80 ×
        UInt16)) = [true, true, true, true] := by decide
  simp only [SszType.serialize]
  show encodeStruct _ = _
  simp only [encodeStruct, Z_vElem, SszFields.encodes, hd]
  have e2' : SszType.encode (⟨Z_vec 48 (wordBytes (read (4 + 5 * index + 1)) ++
      (wordBytes (read (4 + 5 * index + 2))).extract 0 16)⟩ : EthLib.Cryptography.Bls.BLSPubkey) =
      .ok (wordBytes (read (4 + 5 * index + 1)) ++
        (wordBytes (read (4 + 5 * index + 2))).extract 0 16) := e2
  simp only [e1, e2', e3, e4, bind, Except.bind, pure, Except.pure]
  refine (Z_asm [_, _, _, _] ?_).trans ?_
  · simp [Z_cp_cons, Z_cp_nil, size_wordBytes]
  · simp only [Z_cp_cons, Z_cp_nil, vRecord, ByteArray.append_assoc, ByteArray.append_empty]
    rw [← ByteArray.append_assoc (a := (wordBytes (read (4 + 5 * index + 2))).extract 0 16),
      ByteArray.extract_append_extract]
    simp only [show min 0 16 = 0 from rfl, show max 16 32 = 32 from rfl, Z_w32]


open EthLib.Serialization.Ssz in
private theorem Z_cp_append (a b : List ByteArray) :
    concatParts (a ++ b) = concatParts a ++ concatParts b := by
  induction a with
  | nil => simp only [List.nil_append, Z_cp_nil, ByteArray.empty_append]
  | cons x l ih => simp only [List.cons_append, Z_cp_cons, ih, ByteArray.append_assoc]

open EthLib.Serialization.Ssz in
private theorem Z_taken (record : (U256 → U256) → U256 → ByteArray) (read : U256 → U256) (k : Nat) :
    concatParts ((List.range k).map fun i => record read (read 2 + BitVec.ofNat 256 i)) =
      taken record read k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [taken_succ, List.range_succ, List.map_append, Z_cp_append, ih]
    simp only [List.map_cons, List.map_nil, Z_cp_cons, Z_cp_nil, ByteArray.append_empty]

open EthLib.Serialization.Ssz in
private theorem Z_each {α : Type} [SszType α] (l : List α) (f : α → ByteArray)
    (h : ∀ x ∈ l,
      EthLib.Serialization.Ssz.serialize (SszType.desc α) (SszType.toValue x) = .ok (f x)) :
    serializeEach (SszType.desc α) (l.map SszType.toValue) = .ok (l.map f) := by
  induction l with
  | nil => exact serializeEach_nil _
  | cons x l ih =>
    rw [List.map_cons, serializeEach_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

open EthLib.Serialization.Ssz in
private theorem Z_list {α : Type} [SszType α] [LawfulSszType α] {limit : Nat}
    (fixed : (SszType.desc α).isFixed = true) (l : LimitedProgressiveList α limit)
    (f : α → ByteArray) (h : ∀ x ∈ l.data.toList, SszType.serialize x = .ok (f x))
    (hs : (concatParts (l.data.toList.map f)).size < 2 ^ 32) :
    SszType.serialize l = .ok (concatParts (l.data.toList.map f)) := by
  show (if (SszType.desc α).isFixed then SszType.encodeFixedElements l.data else _) = _
  rw [ite_eq_left fixed]
  simp only [SszType.encodeFixedElements]
  rw [encodeElementsOnto_eq, List.drop_zero,
    Z_each _ f fun x hx => (LawfulSszProjection.encode_eq x).symm.trans (h x hx)]
  have empty : ∀ c, ByteArray.emptyWithCapacity c ++ concatParts (l.data.toList.map f) =
      concatParts (l.data.toList.map f) := fun c => by
    ext1
    simp [show (ByteArray.emptyWithCapacity c).data = #[] from rfl]
  simp only [Except.map, empty, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by simp only [bytesPerOffset]; omega)]

private theorem Z_ser_pk {b : ByteArray} (h : b.size = 48) :
    SszType.serialize (⟨Z_vec 48 b⟩ : EthLib.Cryptography.Bls.BLSPubkey) = .ok b := by
  have e := Z_ser_vec h (by decide)
  simp only [SszType.serialize] at e ⊢
  exact e

private theorem Z_vElem_fields (read : U256 → U256) (index : U256) :
    -- Each validator request matches its storage slots.
    SszType.serialize (Z_vElem read index).sourceAddress =
        .ok ((wordBytes (read (4 + 5 * index))).extract 12 32) ∧
      -- The SSZ serialization matches the contract output.
      SszType.serialize (Z_vElem read index).validatorPubkey =
        .ok (wordBytes (read (4 + 5 * index + 1)) ++
          -- Precondition `hypothesis`.
          (wordBytes (read (4 + 5 * index + 2))).extract 0 16) ∧
      SszType.serialize (Z_vElem read index).pqData =
        .ok ((wordBytes (read (4 + 5 * index + 2))).extract 16 32 ++
          wordBytes (read (4 + 5 * index + 3)) ++ wordBytes (read (4 + 5 * index + 4))) ∧
      SszType.serialize (Z_vElem read index).sweepThreshold =
        .ok ((wordBytes (read (4 + 5 * index))).extract 0 2) := by
  dsimp only [Z_vElem]
  refine ⟨Z_ser_vec (n := 20) (b := (wordBytes (read (4 + 5 * index))).extract 12 32)
      (by simp [size_wordBytes]) (by decide),
    Z_ser_pk (b := wordBytes (read (4 + 5 * index + 1)) ++
      (wordBytes (read (4 + 5 * index + 2))).extract 0 16) (by simp [size_wordBytes]),
    Z_ser_vec (n := 80) (b := (wordBytes (read (4 + 5 * index + 2))).extract 16 32 ++
      wordBytes (read (4 + 5 * index + 3)) ++ wordBytes (read (4 + 5 * index + 4)))
      (by simp [size_wordBytes]) (by decide),
    Z_ser_u16 (b := (wordBytes (read (4 + 5 * index))).extract 0 2) (by simp [size_wordBytes])⟩

open EthLib.Consensus in
private theorem v_requests {preset : Preset} (read : U256 → U256) (n : Nat) (hn : n ≤ 1024)
    -- Precondition `hlimit`.
    (hlimit : 1024 ≤ preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    -- Postcondition of the step.
    ∃ requests : ValidatorPQRegistrationRequests preset,
      requests.data.size = n ∧
      (∀ i request slot, requests.data[i]? = some request →
        slot = 4 + 5 * (read 2 + BitVec.ofNat 256 i) →
        SszType.serialize request.sourceAddress = .ok ((wordBytes (read slot)).extract 12 32) ∧
        SszType.serialize request.validatorPubkey =
          .ok (wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16) ∧
        SszType.serialize request.pqData =
          .ok ((wordBytes (read (slot + 2))).extract 16 32 ++ wordBytes (read (slot + 3)) ++
            wordBytes (read (slot + 4))) ∧
        SszType.serialize request.sweepThreshold = .ok ((wordBytes (read slot)).extract 0 2)) ∧
      SszType.serialize requests = .ok (taken vRecord read n) := by
  refine ⟨⟨((List.range n).map fun i => Z_vElem read (read 2 + BitVec.ofNat 256 i)).toArray,
    by simp only [List.size_toArray, List.length_map, List.length_range]; omega⟩,
    by simp only [List.size_toArray, List.length_map, List.length_range], ?_, ?_⟩
  · intro i request slot hi hslot
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [List.getElem?_eq_some_iff, List.getElem_range] at hj
    obtain ⟨-, rfl⟩ := hj
    subst hslot
    exact Z_vElem_fields read _
  · have hsz : ∀ r index, (vRecord r index).size = 150 := fun r index => by
      simp [vRecord, size_wordBytes]
    have hmap : ((List.range n).map fun i => Z_vElem read (read 2 + BitVec.ofNat 256 i)).map
        (fun x => (SszType.serialize x).toOption.getD ByteArray.empty) =
        (List.range n).map fun i => vRecord read (read 2 + BitVec.ofNat 256 i) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Z_vElem_ser]
      rfl
    rw [Z_list (f := fun x => (SszType.serialize x).toOption.getD .empty) (by decide)]
    · simp only [hmap, Z_taken]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      rw [Z_vElem_ser]
      rfl
    · simp only [hmap, Z_taken, size_taken hsz]
      omega


open EthLib.Consensus in
private def Z_bElem (read : U256 → U256) (index : U256) : BuilderPQRegistrationRequest :=
  { sourceAddress := Z_vec 20 ((wordBytes (read (4 + 4 * index))).extract 12 32)
    builderPubkey := ⟨Z_vec 48 (wordBytes (read (4 + 4 * index + 1)) ++
      (wordBytes (read (4 + 4 * index + 2))).extract 0 16)⟩
    pqData := Z_vec 40 ((wordBytes (read (4 + 4 * index + 2))).extract 16 32 ++
      (wordBytes (read (4 + 4 * index + 3))).extract 0 24) }

open EthLib.Serialization.Ssz EthLib.Consensus in
private theorem Z_bElem_ser (read : U256 → U256) (index : U256) :
    SszType.serialize (Z_bElem read index) = .ok (bRecord read index) := by
  have e1 := Z_ser_vec (n := 20) (b := (wordBytes (read (4 + 4 * index))).extract 12 32)
    (by simp [size_wordBytes]) (by decide)
  have e2 := Z_ser_vec (n := 48) (b := wordBytes (read (4 + 4 * index + 1)) ++
      (wordBytes (read (4 + 4 * index + 2))).extract 0 16)
    (by simp [size_wordBytes]) (by decide)
  have e3 := Z_ser_vec (n := 40) (b := (wordBytes (read (4 + 4 * index + 2))).extract 16 32 ++
      (wordBytes (read (4 + 4 * index + 3))).extract 0 24)
    (by simp [size_wordBytes]) (by decide)
  simp only [SszType.serialize] at e1 e2 e3
  have hd : List.map Desc.isFixed
      (SszFields.descs (ExecutionAddress × EthLib.Cryptography.Bls.BLSPubkey × Vector UInt8 40)) =
      [true, true, true] := by decide
  simp only [SszType.serialize]
  show encodeStruct _ = _
  simp only [encodeStruct, Z_bElem, SszFields.encodes, hd]
  have e2' : SszType.encode (⟨Z_vec 48 (wordBytes (read (4 + 4 * index + 1)) ++
      (wordBytes (read (4 + 4 * index + 2))).extract 0 16)⟩ : EthLib.Cryptography.Bls.BLSPubkey) =
      .ok (wordBytes (read (4 + 4 * index + 1)) ++
        (wordBytes (read (4 + 4 * index + 2))).extract 0 16) := e2
  simp only [e1, e2', e3, bind, Except.bind, pure, Except.pure]
  refine (Z_asm [_, _, _] ?_).trans ?_
  · simp [Z_cp_cons, Z_cp_nil, size_wordBytes]
  · simp only [Z_cp_cons, Z_cp_nil, bRecord, ByteArray.append_assoc, ByteArray.append_empty]
    rw [← ByteArray.append_assoc (a := (wordBytes (read (4 + 4 * index + 2))).extract 0 16),
      ByteArray.extract_append_extract]
    simp only [show min 0 16 = 0 from rfl, show max 16 32 = 32 from rfl, Z_w32]

private theorem Z_bElem_fields (read : U256 → U256) (index : U256) :
    -- Each builder request matches its storage slots.
    SszType.serialize (Z_bElem read index).sourceAddress =
        .ok ((wordBytes (read (4 + 4 * index))).extract 12 32) ∧
      -- The SSZ serialization matches the contract output.
      SszType.serialize (Z_bElem read index).builderPubkey =
        .ok (wordBytes (read (4 + 4 * index + 1)) ++
          -- Precondition `hypothesis`.
          (wordBytes (read (4 + 4 * index + 2))).extract 0 16) ∧
      SszType.serialize (Z_bElem read index).pqData =
        .ok ((wordBytes (read (4 + 4 * index + 2))).extract 16 32 ++
          -- Precondition `hypothesis`.
          (wordBytes (read (4 + 4 * index + 3))).extract 0 24) := by
  dsimp only [Z_bElem]
  refine ⟨Z_ser_vec (n := 20) (b := (wordBytes (read (4 + 4 * index))).extract 12 32)
      (by simp [size_wordBytes]) (by decide),
    Z_ser_pk (b := wordBytes (read (4 + 4 * index + 1)) ++
      (wordBytes (read (4 + 4 * index + 2))).extract 0 16) (by simp [size_wordBytes]),
    Z_ser_vec (n := 40) (b := (wordBytes (read (4 + 4 * index + 2))).extract 16 32 ++
      (wordBytes (read (4 + 4 * index + 3))).extract 0 24) (by simp [size_wordBytes]) (by decide)⟩

open EthLib.Consensus in
private theorem b_requests {preset : Preset} (read : U256 → U256) (n : Nat) (hn : n ≤ 1024)
    -- Precondition `hlimit`.
    (hlimit : 1024 ≤ preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    -- Postcondition of the step.
    ∃ requests : BuilderPQRegistrationRequests preset,
      requests.data.size = n ∧
      (∀ i request slot, requests.data[i]? = some request →
        slot = 4 + 4 * (read 2 + BitVec.ofNat 256 i) →
        SszType.serialize request.sourceAddress = .ok ((wordBytes (read slot)).extract 12 32) ∧
        SszType.serialize request.builderPubkey =
          .ok (wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16) ∧
        SszType.serialize request.pqData =
          .ok ((wordBytes (read (slot + 2))).extract 16 32 ++
            (wordBytes (read (slot + 3))).extract 0 24)) ∧
      SszType.serialize requests = .ok (taken bRecord read n) := by
  refine ⟨⟨((List.range n).map fun i => Z_bElem read (read 2 + BitVec.ofNat 256 i)).toArray,
    by simp only [List.size_toArray, List.length_map, List.length_range]; omega⟩,
    by simp only [List.size_toArray, List.length_map, List.length_range], ?_, ?_⟩
  · intro i request slot hi hslot
    simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [List.getElem?_eq_some_iff, List.getElem_range] at hj
    obtain ⟨-, rfl⟩ := hj
    subst hslot
    exact Z_bElem_fields read _
  · have hsz : ∀ r index, (bRecord r index).size = 108 := fun r index => by
      simp [bRecord, size_wordBytes]
    have hmap : ((List.range n).map fun i => Z_bElem read (read 2 + BitVec.ofNat 256 i)).map
        (fun x => (SszType.serialize x).toOption.getD ByteArray.empty) =
        (List.range n).map fun i => bRecord read (read 2 + BitVec.ofNat 256 i) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Z_bElem_ser]
      rfl
    rw [Z_list (f := fun x => (SszType.serialize x).toOption.getD .empty) (by decide)]
    · simp only [hmap, Z_taken]
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      rw [Z_bElem_ser]
      rfl
    · simp only [hmap, Z_taken, size_taken hsz]
      omega


private theorem v_decode {preset : Preset} {fork : Fork} (hfork : .hegota ≤ fork)
    {requests : ValidatorPQRegistrationRequests preset} {data : ByteArray}
    (h : SszType.serialize requests = .ok data) (lists : ExecutionRequests preset fork) :
    setRequestList lists 5 data =
      .ok { lists with validatorPqRegistrations := fun _ => requests } := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) hfork
  simp [setRequestList, EthLib.Consensus.DEPOSIT_REQUEST_TYPE,
    EthLib.Consensus.WITHDRAWAL_REQUEST_TYPE,
    EthLib.Consensus.CONSOLIDATION_REQUEST_TYPE, EthLib.Consensus.BUILDER_DEPOSIT_REQUEST_TYPE,
    EthLib.Consensus.BUILDER_EXIT_REQUEST_TYPE,
    EthLib.Consensus.VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE,
    SszType.deserialize_serialize h, bind, Except.bind, Except.mapError, pure, Except.pure,
    gloas, hfork]

private theorem b_decode {preset : Preset} {fork : Fork} (hfork : .hegota ≤ fork)
    {requests : BuilderPQRegistrationRequests preset} {data : ByteArray}
    (h : SszType.serialize requests = .ok data) (lists : ExecutionRequests preset fork) :
    setRequestList lists 6 data =
      .ok { lists with builderPqRegistrations := fun _ => requests } := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) hfork
  simp [setRequestList, EthLib.Consensus.DEPOSIT_REQUEST_TYPE,
    EthLib.Consensus.WITHDRAWAL_REQUEST_TYPE,
    EthLib.Consensus.CONSOLIDATION_REQUEST_TYPE, EthLib.Consensus.BUILDER_DEPOSIT_REQUEST_TYPE,
    EthLib.Consensus.BUILDER_EXIT_REQUEST_TYPE,
    EthLib.Consensus.VALIDATOR_PQ_REGISTRATION_REQUEST_TYPE,
    EthLib.Consensus.BUILDER_PQ_REGISTRATION_REQUEST_TYPE,
    SszType.deserialize_serialize h, bind, Except.bind, Except.mapError, pure, Except.pure,
    gloas, hfork]


open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.BuilderQueue (deq_loop_pending)

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

/-- A record has 150 bytes. -/
private theorem size_vRecord (read : U256 → U256) (index : U256) :
    (vRecord read index).size = 150 := by
  simp only [vRecord, ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  decide

/-- What the frame of a system call to the validator code ends with. -/
private theorem v_frame {gas : Nat} {state : TransactionState} {substate : Substate}
    -- Precondition `hfork`.
    (hfork : .hegota ≤ fork) (hcaller : message.caller = SYSTEM_ADDRESS)
    -- Precondition `hstatic`.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- Precondition `hacc`.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- Precondition `hq`.
    (hq : (storageOf state message.currentTarget 2).toNat ≤
      -- Precondition `hypothesis`.
      (storageOf state message.currentTarget 3).toNat)
    -- Precondition `hdata`.
    (hdata : message.calldata.size < 2 ^ 256) (hgas : 20000000 ≤ gas) :
    -- Postcondition of the step.
    Spec fork (At VALIDATOR_CODE message 0 [] .empty gas state substate .empty) fun evm =>
      evm.error = none ∧
      evm.output = taken vRecord (storageOf state message.currentTarget)
        (numDequeued 1024 (storageOf state message.currentTarget)) ∧
      WritesStorage message.currentTarget
        (store message.calldata (storageOf state message.currentTarget)) state evm.state ∧
      (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode) := by
  have hsh : Fork.shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hscale := storageGasScale_le fork
  generalize hr : storageOf state message.currentTarget = r at hq ⊢
  have hc : numDequeued 1024 r ≤ 1024 := Nat.min_le_right _ _
  have hle : (r 2).toNat + numDequeued 1024 r ≤ (r 3).toNat := by
    have : numDequeued 1024 r ≤ (r 3).toNat - (r 2).toNat := Nat.min_le_left _ _
    omega
  have hdg := deqGas_le 12000 hc
  refine v_start hsh hcaller hpure hr hq (by omega) fun S₁ ss₁ g₁ hw₁ hp₁ hg₁ => ?_
  have hacc₁ : (S₁.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw₁.2.2.1]; exact hacc
  refine deq_loop_pending 12000
    (fun k M => Holds M 0 (taken vRecord r k) ∧ M.size % 32 = 0 ∧ M.size ≤ 150 * k + 192)
    v_exit
    (fun hk hread hM hg next => v_body hsh hpure hk hc hread hM.1 hM.2.1 hM.2.2 hg
      fun M' S' g' ss' h1 h2 h3 hw hp hg' => next M' S' g' ss' ⟨h1, h2, h3⟩ hw hp hg')
    (numDequeued 1024 r) (by omega) (funext hw₁.1) ⟨holds_empty (Nat.le_refl _), rfl, by simp⟩
    (by omega) fun M' S' g' ss' ⟨hM', _, _⟩ hw' hp' hg' => ?_
  have hacc' : (S'.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw'.2.2.1]; exact hacc₁
  have hMs := hM'.1
  rw [Nat.zero_add, size_taken (size_vRecord) r] at hMs
  refine Spec.consequence (v_tail hsh hstatic hacc' (funext (fun s => (hw'.1 s).trans
    (hw₁.1 s).symm ▸ (hw₁.1 s))) hle hc hdata hMs (by omega)) (fun _ h => h) ?_
  rintro evm ⟨h1, h2, h3, h4⟩
  refine ⟨h1, ?_, WritesStorage.trans hw₁ (WritesStorage.trans hw' h3),
    fun hf => (h4 hf).trans ((hp' hf).trans (hp₁ hf))⟩
  rw [h2]
  have := hM'.2
  rw [size_taken size_vRecord] at this
  exact this


open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (TransactionState)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (BUILDER_CODE)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Execution.Blocks.BuilderQueue (deq_loop_pending)

variable {fork : Fork} {message : Message fork} {returnData : ByteArray}

/-- A record has 108 bytes. -/
private theorem size_bRecord (read : U256 → U256) (index : U256) :
    (bRecord read index).size = 108 := by
  simp only [bRecord, ByteArray.size_append, ByteArray.size_extract, size_wordBytes]
  decide

/-- What the frame of a system call to the builder code ends with. -/
private theorem b_frame {gas : Nat} {state : TransactionState} {substate : Substate}
    -- Precondition `hfork`.
    (hfork : .hegota ≤ fork) (hcaller : message.caller = SYSTEM_ADDRESS)
    -- Precondition `hstatic`.
    (hstatic : message.isStatic = false) (hpure : message.txEnv.pure = false)
    -- Precondition `hacc`.
    (hacc : (state.getAccountOptional message.currentTarget).isSome = true)
    -- Precondition `hq`.
    (hq : (storageOf state message.currentTarget 2).toNat ≤
      -- Precondition `hypothesis`.
      (storageOf state message.currentTarget 3).toNat)
    -- Precondition `hdata`.
    (hdata : message.calldata.size < 2 ^ 256) (hgas : 20000000 ≤ gas) :
    -- Postcondition of the step.
    Spec fork (At BUILDER_CODE message 0 [] .empty gas state substate .empty) fun evm =>
      evm.error = none ∧
      evm.output = taken bRecord (storageOf state message.currentTarget)
        (numDequeued 1024 (storageOf state message.currentTarget)) ∧
      WritesStorage message.currentTarget
        (store message.calldata (storageOf state message.currentTarget)) state evm.state ∧
      (.hegota ≤ fork → evm.state.pendingCode = state.pendingCode) := by
  have hsh : Fork.shapella ≤ fork := Nat.le_trans (by decide) hfork
  have hscale := storageGasScale_le fork
  generalize hr : storageOf state message.currentTarget = r at hq ⊢
  have hc : numDequeued 1024 r ≤ 1024 := Nat.min_le_right _ _
  have hle : (r 2).toNat + numDequeued 1024 r ≤ (r 3).toNat := by
    have : numDequeued 1024 r ≤ (r 3).toNat - (r 2).toNat := Nat.min_le_left _ _
    omega
  have hdg := deqGas_le 12000 hc
  refine b_start hsh hcaller hpure hr hq (by omega) fun S₁ ss₁ g₁ hw₁ hp₁ hg₁ => ?_
  have hacc₁ : (S₁.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw₁.2.2.1]; exact hacc
  refine deq_loop_pending 12000
    (fun k M => Holds M 0 (taken bRecord r k) ∧ M.size % 32 = 0 ∧ M.size ≤ 108 * k + 192)
    b_exit
    (fun hk hread hM hg next => b_body hsh hpure hk hc hread hM.1 hM.2.1 hM.2.2 hg
      fun M' S' g' ss' h1 h2 h3 hw hp hg' => next M' S' g' ss' ⟨h1, h2, h3⟩ hw hp hg')
    (numDequeued 1024 r) (by omega) (funext hw₁.1) ⟨holds_empty (Nat.le_refl _), rfl, by simp⟩
    (by omega) fun M' S' g' ss' ⟨hM', _, _⟩ hw' hp' hg' => ?_
  have hacc' : (S'.getAccountOptional message.currentTarget).isSome = true := by
    rw [hw'.2.2.1]; exact hacc₁
  have hMs := hM'.1
  rw [Nat.zero_add, size_taken (size_bRecord) r] at hMs
  refine Spec.consequence (b_tail hsh hstatic hacc' (funext (fun s => (hw'.1 s).trans
    (hw₁.1 s).symm ▸ (hw₁.1 s))) hle hc hdata hMs (by omega)) (fun _ h => h) ?_
  rintro evm ⟨h1, h2, h3, h4⟩
  refine ⟨h1, ?_, WritesStorage.trans hw₁ (WritesStorage.trans hw' h3),
    fun hf => (h4 hf).trans ((hp' hf).trans (hp₁ hf))⟩
  rw [h2]
  have := hM'.2
  rw [size_taken size_bRecord] at this
  exact this


open EthLib.Base (Fork U256 Address)
open EthLib.Execution.Evm
open EthLib.Execution.Evm.Logic
open EthLib.Execution.State (BlockState TransactionState)
open EthLib.Execution.Blocks (systemCall VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
  BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS SYSTEM_TRANSACTION_GAS)
open EthLib.Execution.Blocks.PqRegistrationPredeploys (VALIDATOR_CODE BUILDER_CODE
  VALIDATOR_CODE_NUMBER BUILDER_CODE_NUMBER)
open EthLib.Execution.Blocks.SystemContract
open EthLib.Execution.Blocks.RequestQueue
open EthLib.Serialization.Ssz (SszType)
open EthLib.Consensus (Preset ExecutionRequests ValidatorPQRegistrationRequests
  BuilderPQRegistrationRequests setRequestList)

/-! ## Memory -/

/-! ## The contract of validators -/

/-! ## The contract of builders -/

/-! ## The system calls of a block -/

/-- The scaled-down gas bound of the frame fits in a system call. -/
private theorem gas_le {fork : Fork} {message : Message fork}
    (hgas : message.gas = SYSTEM_TRANSACTION_GAS) : 20000000 ≤ message.gas := by
  rw [hgas]; decide

/-- The validator contract is in the table of system contracts. -/
private theorem v_mem : EthLib.Execution.Blocks.VALIDATOR_PQ_REGISTRATION_CONTRACT ∈
    EthLib.Execution.Blocks.SYSTEM_CONTRACTS := by
  simp [EthLib.Execution.Blocks.SYSTEM_CONTRACTS]

/-- The builder contract is in the table of system contracts. -/
private theorem b_mem : EthLib.Execution.Blocks.BUILDER_PQ_REGISTRATION_CONTRACT ∈
    EthLib.Execution.Blocks.SYSTEM_CONTRACTS := by
  simp [EthLib.Execution.Blocks.SYSTEM_CONTRACTS]

private theorem v_supported : SupportedCode VALIDATOR_CODE = true := by
  rw [vcode_eq]; decide +kernel

private theorem v_delegated {fork : Fork} : delegatedAddress fork VALIDATOR_CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation, vcode_eq,
    NatCode.size_ofNat, DELEGATION_SIZE]

private theorem b_supported : SupportedCode BUILDER_CODE = true := by
  rw [bcode_eq]; decide +kernel

private theorem b_delegated {fork : Fork} : delegatedAddress fork BUILDER_CODE = none := by
  simp [delegatedAddress, isDelegation, isValidDelegation, isEcdsaDisabledDelegation, bcode_eq,
    NatCode.size_ofNat, DELEGATION_SIZE]

/-- From Hegotá, the EIP-8483 validator registration system call succeeds and returns SSZ. -/
theorem validatorPqRegistration_systemCall {preset : Preset} {fork : Fork}
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray} {read : U256 → U256}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The system-call input has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256)
    -- The contract holds the EIP-8483 validator registration bytecode.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok VALIDATOR_CODE)
    -- The contract storage before the call is `read`.
    (hread : storageOf (.ofBlock block) VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = read)
    -- The head of the queue is not past the tail.
    (hq : (read 2).toNat ≤ (read 3).toNat)
    -- The consensus preset accepts at least 1,024 requests per payload.
    (hlimit : 1024 ≤ preset.MAX_VALIDATOR_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    -- The system call succeeds, returns the SSZ of up to 1,024 requests, and updates storage.
    ∃ out, ∃ requests : ValidatorPQRegistrationRequests preset,
      systemCall env block VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      out.error = none ∧
      -- The call takes the requests at most 1,024 from the head.
      requests.data.size = numDequeued 1024 read ∧
      -- Each request is read from its five slots as the EIP reads it.
      (∀ i request slot, requests.data[i]? = some request →
        slot = 4 + 5 * (read 2 + BitVec.ofNat 256 i) →
        SszType.serialize request.sourceAddress = .ok ((wordBytes (read slot)).extract 12 32) ∧
        SszType.serialize request.validatorPubkey =
          .ok (wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16) ∧
        SszType.serialize request.pqData =
          .ok ((wordBytes (read (slot + 2))).extract 16 32 ++ wordBytes (read (slot + 3)) ++
            wordBytes (read (slot + 4))) ∧
        SszType.serialize request.sweepThreshold = .ok ((wordBytes (read slot)).extract 0 2)) ∧
      -- The call returns their SSZ bytes, which the consensus layer decodes as type 5.
      SszType.serialize requests = .ok out.returnData ∧
      (∀ lists : ExecutionRequests preset fork, setRequestList lists 5 out.returnData =
        .ok { lists with validatorPqRegistrations := fun _ => requests }) ∧
      -- The storage after the call; every other slot, account and code stays.
      WritesStorage VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (setSlot (afterHead read (numDequeued 1024 read)) 0
          (if data.size = 0 then 0 else EXCESS_INHIBITOR))
        (.ofBlock block) out.postState := by
  have hparis : Fork.paris ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨out, hcall, herr, hout, hw⟩ := systemCall_of_writesStorage
    (env := env) (data := data) (P := fun r => (r 2).toNat ≤ (r 3).toNat)
    (fun r => taken vRecord r (numDequeued 1024 r)) (store data) hparis
    (fun _ => v_supported) hcode (by simp [VALIDATOR_CODE])
    (addedAt_of_mem_SYSTEM_CONTRACTS v_mem) (isProtocolVerifier_of_mem_SYSTEM_CONTRACTS v_mem)
    v_delegated (hread ▸ hq)
    fun message state substate hcaller htarget hstatic _ hdata' hpure hgas hacc hP => by
      rw [← htarget, ← hdata']
      exact v_frame hfork hcaller hstatic hpure (htarget ▸ hacc) (htarget ▸ hP)
        (hdata' ▸ hdata) (gas_le hgas)
  obtain ⟨requests, hsize, hfields, hser⟩ :=
    v_requests (preset := preset) read (numDequeued 1024 read) (Nat.min_le_right _ _) hlimit
  rw [hread] at hout hw
  refine ⟨out, requests, hcall, herr, hsize, hfields, hout ▸ hser, fun lists => ?_, hw⟩
  exact v_decode hfork (hout ▸ hser) lists

/-- From Hegotá, the EIP-8483 builder registration system call succeeds and returns SSZ. -/
theorem builderPqRegistration_systemCall {preset : Preset} {fork : Fork}
    {env : BlockEnvironment fork} {block : BlockState} {data : ByteArray} {read : U256 → U256}
    -- The fork is Hegotá or later.
    (hfork : .hegota ≤ fork)
    -- The system-call input has fewer than `2^256` bytes.
    (hdata : data.size < 2 ^ 256)
    -- The contract holds the EIP-8483 builder registration bytecode.
    (hcode : (TransactionState.ofBlock block).getAccountCode
      BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = .ok BUILDER_CODE)
    -- The contract storage before the call is `read`.
    (hread : storageOf (.ofBlock block) BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS = read)
    -- The head of the queue is not past the tail.
    (hq : (read 2).toNat ≤ (read 3).toNat)
    -- The consensus preset accepts at least 1,024 requests per payload.
    (hlimit : 1024 ≤ preset.MAX_BUILDER_PQ_REGISTRATION_REQUESTS_PER_PAYLOAD.toNat) :
    -- The system call succeeds, returns the SSZ of up to 1,024 requests, and updates storage.
    ∃ out, ∃ requests : BuilderPQRegistrationRequests preset,
      systemCall env block BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS data = .ok out ∧
      out.error = none ∧
      -- The call takes the requests at most 1,024 from the head.
      requests.data.size = numDequeued 1024 read ∧
      -- Each request is read from its four slots as the EIP reads it.
      (∀ i request slot, requests.data[i]? = some request →
        slot = 4 + 4 * (read 2 + BitVec.ofNat 256 i) →
        SszType.serialize request.sourceAddress = .ok ((wordBytes (read slot)).extract 12 32) ∧
        SszType.serialize request.builderPubkey =
          .ok (wordBytes (read (slot + 1)) ++ (wordBytes (read (slot + 2))).extract 0 16) ∧
        SszType.serialize request.pqData =
          .ok ((wordBytes (read (slot + 2))).extract 16 32 ++
            (wordBytes (read (slot + 3))).extract 0 24)) ∧
      -- The call returns their SSZ bytes, which the consensus layer decodes as type 6.
      SszType.serialize requests = .ok out.returnData ∧
      (∀ lists : ExecutionRequests preset fork, setRequestList lists 6 out.returnData =
        .ok { lists with builderPqRegistrations := fun _ => requests }) ∧
      -- The storage after the call; every other slot, account and code stays.
      WritesStorage BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS
        (setSlot (afterHead read (numDequeued 1024 read)) 0
          (if data.size = 0 then 0 else EXCESS_INHIBITOR))
        (.ofBlock block) out.postState := by
  have hparis : Fork.paris ≤ fork := Nat.le_trans (by decide) hfork
  obtain ⟨out, hcall, herr, hout, hw⟩ := systemCall_of_writesStorage
    (env := env) (data := data) (P := fun r => (r 2).toNat ≤ (r 3).toNat)
    (fun r => taken bRecord r (numDequeued 1024 r)) (store data) hparis
    (fun _ => b_supported) hcode (by simp [BUILDER_CODE])
    (addedAt_of_mem_SYSTEM_CONTRACTS b_mem) (isProtocolVerifier_of_mem_SYSTEM_CONTRACTS b_mem)
    b_delegated (hread ▸ hq)
    fun message state substate hcaller htarget hstatic _ hdata' hpure hgas hacc hP => by
      rw [← htarget, ← hdata']
      exact b_frame hfork hcaller hstatic hpure (htarget ▸ hacc) (htarget ▸ hP)
        (hdata' ▸ hdata) (gas_le hgas)
  obtain ⟨requests, hsize, hfields, hser⟩ :=
    b_requests (preset := preset) read (numDequeued 1024 read) (Nat.min_le_right _ _) hlimit
  rw [hread] at hout hw
  refine ⟨out, requests, hcall, herr, hsize, hfields, hout ▸ hser, fun lists => ?_, hw⟩
  exact b_decode hfork (hout ▸ hser) lists

end EthLib.Consensus.PqRegistrationSystemCalls
