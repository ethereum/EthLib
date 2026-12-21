module

public import EthLib.Execution.Exports.Ere
import all EthLib.Execution.Exports.Ere
import all EthLib.Base.Exports.Result
import EthLib.Base.Proofs.U256
import EthLib.Execution.Proofs.History.Ere
import EthLib.Execution.Proofs.History.EreWrite

/-!
# Proofs: the ere archive exports

The public ere writer accepts every decoded file, and writes it as the internal writer does.

When it writes fewer than `2^63` bytes, they read back with the same readout and file name.
-/

@[expose] public section

namespace EthLib.Execution.History.Exports

open EthLib.Base (Bytes32 U256)
open EthLib.Exports (Result rejectArgument toResult)
open EthLib.Serialization.E2store (Record)

/-- The plain values of one block that the public ere writer takes. -/
def ereBlockArgs (block : EreBlock) :
    ByteArray × ByteArray × Option ByteArray × Option Nat × Option (Option Nat × ByteArray) :=
  (block.header, block.body, block.receipts, block.totalDifficulty.map (·.toNat),
    block.proof.map fun
      | .typed proofType object => (some proofType.toNat, object)
      | .genesis data => (none, data))

/-- The plain values of a file that the public ere writer takes. -/
def encodeEreArgs (ere : Ere) :
    Nat × List (ByteArray × ByteArray × Option ByteArray × Option Nat ×
        Option (Option Nat × ByteArray)) ×
      List (UInt16 × ByteArray) × Option Bytes32 :=
  (ere.startingNumber, ere.blocks.map ereBlockArgs, ere.others.map fun r => (r.type, r.data),
    ere.accumulator)

/-- A proof matches its block number: untyped only at block 0, typed only after block 0. -/
private def ProofAt (number : Nat) : Option EreProof → Prop
  | none => True
  | some (.genesis _) => number = 0
  | some (.typed _ _) => number ≠ 0

/-- Reading a single block produces a proof matching its block number. -/
private theorem readEreBlock_proofAt {start i : Nat} {records : BlockRecords}
    {block : EreBlock} {parent : Base.Hash32}
    (read : readEreBlock start i records = .ok (block, parent)) :
    ProofAt (start + i) block.proof := by
  cases proofRecord : records.2.2.2.2 with
  | none =>
    have spec := (readEreBlock_spec read).2.2.2.1
    rw [proofRecord] at spec
    cases blockProof : block.proof with
    | none => trivial
    | some _ =>
      rw [blockProof] at spec
      cases spec
  | some pr =>
    obtain ⟨proof, eqProof, atGenesis, afterGenesis⟩ :=
      (readEreBlock_parts read).2.2.2 pr proofRecord
    by_cases zero : start + i = 0
    · rw [eqProof, atGenesis zero]
      exact zero
    · obtain ⟨proofType, object, typed⟩ := readProof_typed (afterGenesis zero)
      rw [eqProof, typed]
      exact zero

/-- Every block of a decoded ere file has a proof matching its block number. -/
private theorem decodeEre_proofAt {bytes : ByteArray} {ere : Ere}
    (decoded : decodeEre bytes = .ok ere) :
    ∀ i (inBounds : i < ere.blocks.length),
      ProofAt (ere.startingNumber + i) ere.blocks[i].proof := by
  obtain ⟨records, readBlocks⟩ := decodeEre_readBlocks decoded
  intro i inBounds
  have lengthEq := (readEreBlocks_spec readBlocks).1
  obtain ⟨parent, readBlock⟩ := readEreBlocks_each readBlocks i inBounds (lengthEq ▸ inBounds)
  rw [Nat.zero_add] at readBlock
  exact readEreBlock_proofAt readBlock

/-- The writer rebuilds a block whose proof matches its number, with a difficulty of 0. -/
private theorem ereBlockOfArgs_ereBlockArgs (start i : Nat) (block : EreBlock)
    (validProof : ProofAt (start + i) block.proof) :
    ereBlockOfArgs start i (ereBlockArgs block) = .ok { block with difficulty := 0 } := by
  cases block with
  | mk header body receipts td proof difficulty =>
    change ProofAt (start + i) proof at validProof
    cases proof with
    | none =>
      cases td <;> simp [ereBlockOfArgs, ereBlockArgs, Option.mapM, U256.ofNat?_toNat,
        bind, pure, Except.bind, Except.pure] <;> rfl
    | some proof =>
      cases proof with
      | genesis data =>
        change start + i = 0 at validProof
        cases td <;> simp [ereBlockOfArgs, ereBlockArgs, Option.mapM, U256.ofNat?_toNat,
          validProof, bind, pure, Except.bind, Except.pure] <;> rfl
      | typed proofType object =>
        change start + i ≠ 0 at validProof
        have notZero : ¬ (start = 0 ∧ i = 0) := by omega
        have roundtrip : ProofType.ofNat? proofType.toNat = some proofType := by
          cases proofType <;> rfl
        cases td <;> simp [ereBlockOfArgs, ereBlockArgs, Option.mapM, U256.ofNat?_toNat,
          notZero, roundtrip, bind, pure, Except.bind, Except.pure] <;> rfl

/-- The writer rebuilds blocks whose proofs match their numbers, each with a difficulty of 0. -/
private theorem mapIdxM_ereBlockOfArgs (start : Nat) (blocks : List EreBlock)
    (validProofs : ∀ k (inBounds : k < blocks.length), ProofAt (start + k) blocks[k].proof) :
    (blocks.map ereBlockArgs).mapIdxM (ereBlockOfArgs start) =
      .ok (blocks.map fun b => { b with difficulty := 0 }) := by
  have go (bs : List EreBlock) (acc : Array EreBlock)
      (valid : ∀ k (inBounds : k < bs.length), ProofAt (start + (acc.size + k)) bs[k].proof) :
      List.mapIdxM.go (ereBlockOfArgs start) (bs.map ereBlockArgs) acc =
        .ok (acc.toList ++ bs.map fun b => { b with difficulty := 0 }) := by
    induction bs generalizing acc with
    | nil => simp [List.mapIdxM.go, pure, Except.pure]
    | cons b bs ih =>
      have first := valid 0 (by simp)
      rw [List.getElem_cons_zero, Nat.add_zero] at first
      simp only [List.map_cons, List.mapIdxM.go, ereBlockOfArgs_ereBlockArgs _ _ _ first,
        bind, Except.bind]
      rw [ih _ (fun k hk => by
        have step := valid (k + 1) (by simpa using hk)
        rw [List.getElem_cons_succ] at step
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using step)]
      simp [List.append_assoc]
  simpa [List.mapIdxM] using go blocks #[] (fun k hk => by simpa using validProofs k hk)

/-- The public ere writer accepts every decoded file and writes the bytes of the internal writer. -/
theorem encodeEreOf_eq_of_decodeEre
    -- The input bytes and the decoded ere file.
    {bytes : ByteArray} {ere : Ere}
    -- The input bytes decode as that ere file.
    (decoded : decodeEre bytes = .ok ere) :
    -- Writing its plain values gives the result of writing the decoded file directly.
    encodeEreOf (encodeEreArgs ere) = toResult "ere file not written" (encodeEre ere) := by
  have startingLt := decodeEre_startingNumber_lt decoded
  -- All blocks hold the same parts, since one list of parts describes them.
  have uniformParts (b c : EreBlock) (hb : b ∈ ere.blocks) (hc : c ∈ ere.blocks) :
      b.receipts.isSome = c.receipts.isSome ∧
      b.totalDifficulty.isSome = c.totalDifficulty.isSome ∧
      b.proof.isSome = c.proof.isSome := by
    have same := (decodeEre_components decoded hb).symm.trans (decodeEre_components decoded hc)
    exact componentTypes_injective same
  -- No other record has a type of the ere document.
  have noReservedOther : (ere.others.map fun r => (r.type, r.data)).find?
      (fun r => ERE_TYPES.contains r.1) = none := by
    apply List.find?_eq_none.mpr
    intro entry memEntry
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp memEntry
    simpa using decodeEre_others decoded hr
  have othersId : (ere.others.map fun r => (r.type, r.data)).map
      (fun (type, data) => ({ type, data } : Record)) = ere.others := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_id _
  -- After the first block, no block holds other parts than the first.
  have noMismatch : ∀ first ∈ (ere.blocks.map fun b => { b with difficulty := 0 }).head?,
      (ere.blocks.map fun b => { b with difficulty := 0 }).findIdx? (fun b =>
        (b.receipts.isSome, b.totalDifficulty.isSome, b.proof.isSome) !=
        (first.receipts.isSome, first.totalDifficulty.isSome, first.proof.isSome)) = none := by
    intro first headEq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_of_head? headEq)
    apply List.findIdx?_eq_none_iff.mpr
    intro b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
    obtain ⟨r, t, p⟩ := uniformParts d c hd hc
    simp [r, t, p]
  simp only [encodeEreOf, encodeEreArgs, startingLt, ↓reduceIte,
    mapIdxM_ereBlockOfArgs _ _ (decodeEre_proofAt decoded), bind, Except.bind, noReservedOther,
    othersId]
  cases headEq : (ere.blocks.map fun b => { b with difficulty := 0 }).head? with
  | none =>
    exact congrArg (toResult "ere file not written") (encodeEre_components_difficulty ere [] 0)
  | some first =>
    simp only [noMismatch first headEq]
    exact congrArg (toResult "ere file not written") (encodeEre_components_difficulty ere [] 0)

/-- Bytes that the public ere writer makes of a decoded file read back as that file. -/
private theorem decodeEre_of_encodeEreOf {original out : ByteArray} {ere : Ere}
    -- The original bytes decode as that ere file.
    (decoded : decodeEre original = .ok ere)
    -- The public writer makes the written bytes of the plain values of that file.
    (written : encodeEreOf (encodeEreArgs ere) = .ok out)
    -- The written bytes are fewer than `2^63`.
    (fits : out.size < 2 ^ 63) :
    -- Only the offsets of the index change.
    ∃ offsets, decodeEre out = .ok { ere with offsets } := by
  rw [encodeEreOf_eq_of_decodeEre decoded] at written
  have encoded : encodeEre ere = .ok out := by
    cases h : encodeEre ere with
    | error _ => simp [h, toResult, Except.mapError] at written
    | ok bytes => simpa [h, toResult, Except.mapError] using written
  obtain ⟨runs, runsOk⟩ := ereRuns_ok_iff.mpr (encodeEre_ok_iff.mp ⟨out, encoded⟩).2.1
  exact ⟨_, decodeEre_encodeEre decoded encoded runsOk fits⟩

/-- Writing a decoded file through the public ere writer keeps the public readout of its bytes. -/
theorem decodeEreOf_eq_of_encodeEreOf
    -- The original bytes, the written bytes and the decoded ere file.
    {original out : ByteArray} {ere : Ere}
    -- The original bytes decode as that ere file.
    (decoded : decodeEre original = .ok ere)
    -- The public writer makes the written bytes of the plain values of that file.
    (written : encodeEreOf (encodeEreArgs ere) = .ok out)
    -- The written bytes are fewer than `2^63`, so each offset fits in 8 signed bytes.
    (fits : out.size < 2 ^ 63) :
    -- The public reader returns the same result on both byte arrays.
    decodeEreOf out = decodeEreOf original := by
  obtain ⟨offsets, roundtrip⟩ := decodeEre_of_encodeEreOf decoded written fits
  simp only [decodeEreOf, roundtrip, decoded]
  rfl

/-- Writing a decoded file through the public ere writer keeps the name of the file. -/
theorem ereFileNameOf_eq_of_encodeEreOf
    -- The network name, the original bytes, the written bytes and the decoded ere file.
    (network : String) {original out : ByteArray} {ere : Ere}
    -- The original bytes decode as that ere file.
    (decoded : decodeEre original = .ok ere)
    -- The public writer makes the written bytes of the plain values of that file.
    (written : encodeEreOf (encodeEreArgs ere) = .ok out)
    -- The written bytes are fewer than `2^63`, so each offset fits in 8 signed bytes.
    (fits : out.size < 2 ^ 63) :
    -- The name of the file on that network is the same for both byte arrays.
    ereFileNameOf (network, out) = ereFileNameOf (network, original) := by
  obtain ⟨offsets, roundtrip⟩ := decodeEre_of_encodeEreOf decoded written fits
  simp only [ereFileNameOf, roundtrip, decoded]
  rfl

end EthLib.Execution.History.Exports
