module

public import EthLib.Execution.Exports.Ere
import all EthLib.Execution.Exports.Ere
import all EthLib.Base.Exports.Result
import EthLib.Base.Proofs.U256
import EthLib.Execution.Proofs.History.Ere
import EthLib.Execution.Proofs.History.EreWrite

/-!
# Proofs: the ere archive exports

Writing a decoded ere file through the public export matches the internal writer.

When those bytes fit in `2^63 - 1`, reading them back gives the same export readout and filename.
-/

@[expose] public section

namespace EthLib.Execution.History.Exports

open EthLib.Base (U256 bind_ok_iff)
open EthLib.Exports (Result rejectArgument toResult)
open EthLib.Serialization.E2store (Record)

/-- The plain tuple of one block that the public ere writer takes. -/
def exportBlock (block : EreBlock) :
    ByteArray × ByteArray × Option ByteArray × Option Nat × Option (Option Nat × ByteArray) :=
  (block.header, block.body, block.receipts, block.totalDifficulty.map (·.toNat),
    block.proof.map fun
      | .typed proofType object => (some proofType.toNat, object)
      | .genesis data => (none, data))

/-- Rebuild one block from its plain writer tuple, matching the loop in the public writer. -/
private def rebuildBlock (startingNumber i : Nat) :
    ByteArray × ByteArray × Option ByteArray × Option Nat × Option (Option Nat × ByteArray) →
      Result EreBlock
  | (header, body, receipts, td, proof) => do
    let totalDifficulty ← td.mapM fun td => match U256.ofNat? td with
      | some v => pure v
      | none => rejectArgument none s!"a total difficulty of {td}, not below 2^256"
    let genesis := startingNumber + i = 0
    let proof ← proof.mapM fun
      | (none, data) => if genesis then pure (EreProof.genesis data)
        else rejectArgument none
          s!"a proof without a type at block {i}, not block 0 of a file that starts at 0"
      | (some type, object) => if genesis then
          rejectArgument none "a proof with a type at block 0 of a file that starts at 0"
        else match ProofType.ofNat? type with
          | some proofType => pure (EreProof.typed proofType object)
          | none => rejectArgument none s!"a proof type of {type}, not 0 to 4"
    return { header, body, receipts, totalDifficulty, proof, difficulty := 0 }

/-- A proof matches its block number: untyped only at block 0, typed only after block 0. -/
private def ProofAt (number : Nat) : Option EreProof → Prop
  | none => True
  | some (.genesis _) => number = 0
  | some (.typed _ _) => number ≠ 0

/-- Reading a proof record always yields a typed proof. -/
private theorem readProof_typed {i : Nat} {record : Record} {proof : EreProof}
    (read : readProof i record = .ok proof) :
    ∃ proofType object, proof = .typed proofType object := by
  unfold readProof at read
  obtain ⟨_, _, read⟩ := bind_ok_iff.mp read
  obtain ⟨item, _, read⟩ := bind_ok_iff.mp read
  obtain ⟨fields, _, read⟩ := bind_ok_iff.mp read
  cases fields with
  | nil => cases read
  | cons t ts =>
    cases ts with
    | nil => cases read
    | cons o rest =>
      cases rest with
      | cons _ _ => cases read
      | nil =>
        obtain ⟨type, _, read⟩ := bind_ok_iff.mp read
        obtain ⟨object, _, read⟩ := bind_ok_iff.mp read
        cases parsed : ProofType.ofNat? type with
        | none =>
          rw [parsed] at read
          cases read
        | some proofType =>
          rw [parsed] at read
          exact ⟨proofType, object, (Except.ok.inj read).symm⟩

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

/-- Rebuilding an exported block whose proof matches its block number zeroes only its difficulty. -/
private theorem rebuildBlock_exportBlock (start i : Nat) (block : EreBlock)
    (validProof : ProofAt (start + i) block.proof) :
    rebuildBlock start i (exportBlock block) = .ok { block with difficulty := 0 } := by
  cases block with
  | mk header body receipts td proof difficulty =>
    change ProofAt (start + i) proof at validProof
    cases proof with
    | none =>
      cases td <;> simp [rebuildBlock, exportBlock, Option.mapM, U256.ofNat?_toNat,
        bind, pure, Except.bind, Except.pure] <;> rfl
    | some proof =>
      cases proof with
      | genesis data =>
        change start + i = 0 at validProof
        cases td <;> simp [rebuildBlock, exportBlock, Option.mapM, U256.ofNat?_toNat, validProof,
          bind, pure, Except.bind, Except.pure] <;> rfl
      | typed proofType object =>
        change start + i ≠ 0 at validProof
        have notZero : ¬ (start = 0 ∧ i = 0) := by omega
        have roundtrip : ProofType.ofNat? proofType.toNat = some proofType := by
          cases proofType <;> rfl
        cases td <;> simp [rebuildBlock, exportBlock, Option.mapM, U256.ofNat?_toNat, notZero,
          roundtrip, bind, pure, Except.bind, Except.pure] <;> rfl

/-- Rebuilding every exported block of a list zeroes only each block's difficulty. -/
private theorem rebuildBlock_mapIdxM (start : Nat) (blocks : List EreBlock)
    (validProofs : ∀ k (inBounds : k < blocks.length), ProofAt (start + k) blocks[k].proof) :
    (blocks.map exportBlock).mapIdxM (rebuildBlock start) =
      .ok (blocks.map fun b => { b with difficulty := 0 }) := by
  have go (bs : List EreBlock) (acc : Array EreBlock)
      (valid : ∀ k (inBounds : k < bs.length), ProofAt (start + (acc.size + k)) bs[k].proof) :
      List.mapIdxM.go (rebuildBlock start) (bs.map exportBlock) acc =
        .ok (acc.toList ++ bs.map fun b => { b with difficulty := 0 }) := by
    induction bs generalizing acc with
    | nil => simp [List.mapIdxM.go, pure, Except.pure]
    | cons b bs ih =>
      have first := valid 0 (by simp)
      rw [List.getElem_cons_zero, Nat.add_zero] at first
      simp only [List.map_cons, List.mapIdxM.go, rebuildBlock_exportBlock _ _ _ first,
        bind, Except.bind]
      rw [ih _ (fun k hk => by
        have step := valid (k + 1) (by simpa using hk)
        rw [List.getElem_cons_succ] at step
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using step)]
      simp [List.append_assoc]
  simpa [List.mapIdxM] using go blocks #[] (fun k hk => by simpa using validProofs k hk)

/-- The public writer agrees with the internal writer on any decoded ere file. -/
theorem encodeEreOf_of_decodeEre
    -- The input bytes and the decoded ere file.
    {bytes : ByteArray} {ere : Ere}
    -- The input bytes decode as that ere file.
    (decoded : decodeEre bytes = .ok ere) :
    -- Writing its exported fields gives the same result as writing the decoded file directly.
    encodeEreOf (ere.startingNumber, ere.blocks.map exportBlock,
      ere.others.map fun r => (r.type, r.data), ere.accumulator) =
      toResult "ere file not written" (encodeEre ere) := by
  have startingLt := decodeEre_startingNumber_lt decoded
  have uniformParts (b c : EreBlock) (hb : b ∈ ere.blocks) (hc : c ∈ ere.blocks) :
      b.receipts.isSome = c.receipts.isSome ∧
      b.totalDifficulty.isSome = c.totalDifficulty.isSome ∧
      b.proof.isSome = c.proof.isSome := by
    have same := (decodeEre_components decoded hb).symm.trans (decodeEre_components decoded hc)
    exact componentTypes_injective same
  have noReservedOther : (ere.others.map fun r => (r.type, r.data)).find?
      (fun r => ERE_TYPES.contains r.1) = none := by
    apply List.find?_eq_none.mpr
    intro entry memEntry
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp memEntry
    simpa using decodeEre_others decoded hr
  let zeroedBlocks := ere.blocks.map fun b => { b with difficulty := 0 }
  have matchingParts : (zeroedBlocks.head?.map fun first =>
      zeroedBlocks.findIdx? (fun b =>
        (b.receipts.isSome, b.totalDifficulty.isSome, b.proof.isSome) !=
        (first.receipts.isSome, first.totalDifficulty.isSome, first.proof.isSome))).join =
      none := by
    cases headEq : zeroedBlocks.head? with
    | none => rfl
    | some first =>
      have memFirst : first ∈ zeroedBlocks := List.mem_of_head? headEq
      change first ∈ ere.blocks.map (fun c => { c with difficulty := 0 }) at memFirst
      obtain ⟨c, hc, heq⟩ := List.mem_map.mp memFirst
      subst first
      simp only [Option.map_some, Option.join_some]
      apply List.findIdx?_eq_none_iff.mpr
      intro b hb
      change b ∈ ere.blocks.map (fun b => { b with difficulty := 0 }) at hb
      obtain ⟨d, hd, heq⟩ := List.mem_map.mp hb
      subst b
      obtain ⟨r, t, p⟩ := uniformParts d c hd hc
      simp [r, t, p]
  unfold encodeEreOf
  simp only [startingLt, ↓reduceIte]
  change ((do
    let blocks ← (ere.blocks.map exportBlock).mapIdxM (rebuildBlock ere.startingNumber)
    if let some first := blocks.head? then
      if let some i := blocks.findIdx? (fun b =>
          (b.receipts.isSome, b.totalDifficulty.isSome, b.proof.isSome) !=
          (first.receipts.isSome, first.totalDifficulty.isSome, first.proof.isSome)) then
        rejectArgument none s!"block {i} holds other parts than block 0"
    if let some (type, _) := (ere.others.map fun r => (r.type, r.data)).find?
        (fun r => ERE_TYPES.contains r.1) then
      rejectArgument none s!"an other record of the type {type}, a type of the ere document"
    let normalized : Ere := {
      startingNumber := ere.startingNumber
      components := []
      offsets := []
      blocks := blocks
      others := (ere.others.map fun r => (r.type, r.data)).map
        (fun (type, data) => ({ type, data } : Record))
      accumulator := ere.accumulator }
    toResult "ere file not written" (encodeEre normalized)) : Result ByteArray) = _
  rw [rebuildBlock_mapIdxM _ _ (decodeEre_proofAt decoded)]
  -- The validation checks above rule out both argument-rejection branches.
  simp only [bind, Except.bind]
  have othersId : (ere.others.map fun r => (r.type, r.data)).map
      (fun (type, data) => ({ type, data } : Record)) = ere.others := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_id _
  rw [noReservedOther, othersId]
  cases headEq : zeroedBlocks.head? with
  | none =>
    simp only [← show zeroedBlocks = ere.blocks.map (fun b => { b with difficulty := 0 }) from rfl]
    exact congrArg (toResult "ere file not written") (encodeEre_components_difficulty ere [] 0)
  | some first =>
    have noMismatch : zeroedBlocks.findIdx? (fun b =>
        (b.receipts.isSome, b.totalDifficulty.isSome, b.proof.isSome) !=
        (first.receipts.isSome, first.totalDifficulty.isSome, first.proof.isSome)) = none := by
      simpa [headEq] using matchingParts
    simp only [← show zeroedBlocks = ere.blocks.map (fun b => { b with difficulty := 0 }) from rfl,
      noMismatch]
    exact congrArg (toResult "ere file not written") (encodeEre_components_difficulty ere [] 0)

/-- Rewriting a decoded ere file within `2^63 - 1` bytes keeps its public reader output. -/
theorem decodeEreOf_of_encodeEre
    -- The original bytes, the rewritten bytes and the decoded ere file.
    {original out : ByteArray} {ere : Ere}
    -- The original bytes decode as that ere file.
    (decoded : decodeEre original = .ok ere)
    -- Writing the decoded file produces the rewritten bytes.
    (encoded : encodeEre ere = .ok out)
    -- The rewritten bytes stay below `2^63`.
    (fits : out.size < 2 ^ 63) :
    -- The public reader returns the same result on both byte arrays.
    decodeEreOf out = decodeEreOf original := by
  obtain ⟨runs, runsOk⟩ := ereRuns_ok_iff.mpr (encodeEre_ok_iff.mp ⟨out, encoded⟩).2.1
  have roundtrip := decodeEre_encodeEre decoded encoded runsOk fits
  unfold decodeEreOf
  rw [roundtrip, decoded]
  rfl

/-- Rewriting a decoded ere file within `2^63 - 1` bytes keeps its exported filename. -/
theorem ereFileNameOf_of_encodeEre
    -- The network name, the original bytes, the rewritten bytes and the decoded ere file.
    (network : String) {original out : ByteArray} {ere : Ere}
    -- The original bytes decode as that ere file.
    (decoded : decodeEre original = .ok ere)
    -- Writing the decoded file produces the rewritten bytes.
    (encoded : encodeEre ere = .ok out)
    -- The rewritten bytes stay below `2^63`.
    (fits : out.size < 2 ^ 63) :
    -- The exported filename for that network is unchanged.
    ereFileNameOf (network, out) = ereFileNameOf (network, original) := by
  obtain ⟨runs, runsOk⟩ := ereRuns_ok_iff.mpr (encodeEre_ok_iff.mp ⟨out, encoded⟩).2.1
  have roundtrip := decodeEre_encodeEre decoded encoded runsOk fits
  simp only [ereFileNameOf, roundtrip, decoded]
  rfl

end EthLib.Execution.History.Exports
