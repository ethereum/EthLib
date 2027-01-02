module

import EthLib.Base.Hex
import EthLib.Consensus.Shuffle
import EthLib.Cryptography.Hash.Sha256
import EthLib.Cryptography.Kzg.Polynomials
import EthLib.Cryptography.Kzg.TrustedSetup
import EthLib.Engine.Node
import EthLib.Execution.Blocks.Genesis

/-!
# Known answers through the compiled specification

Run pinned test vectors through the specification, with no export and no binding in between.

The Python suite reaches the specification through the C exports and the Python extension.

This program calls the definitions that the theorems are about, compiled.

So a disagreement lies in the specification, in the compiler or in how this program reads files.

The shuffling and SHA-256 families read their vectors from `tests/`.

`tests/sources.toml` records their pinned origins.

The trusted setup and the Engine node with a custom builder need no file.
-/

open EthLib

namespace KnownAnswers

/-- The text split at each occurrence of `sep`, as lists of characters. -/
def splitChars (sep : Char) (text : List Char) : List (List Char) :=
  text.foldr (fun c acc => if c = sep then [] :: acc else
    match acc with
    | first :: rest => (c :: first) :: rest
    | [] => [[c]]) [[]]

/-- The bytes of a hex string, with or without `0x`, or none for a malformed string. -/
def hexBytes (text : String) : Option ByteArray :=
  let chars := text.toList
  Base.hexBytes? (if chars.take 2 == ['0', 'x'] then chars.drop 2 else chars)

/-- The value of the first line that starts with `key` and a colon, after leading spaces.

Single quotes and spaces are dropped, and a key that no line starts with gives none. -/
def field (yaml : String) (key : String) : Option String :=
  let label := key.toList ++ [':']
  (splitChars '\n' yaml.toList).findSome? fun line =>
    let line := line.dropWhile (· = ' ')
    if line.take label.length == label then
      some (String.ofList ((line.drop label.length).filter fun c => c ≠ '\'' ∧ c ≠ ' '))
    else none

/-- The numbers of the first YAML flow list in the text, such as `[6, 9, 2]`.

A malformed list gives none, and text with no list gives the empty list.

A long list wraps onto several lines, so the line breaks and spaces between items are dropped. -/
def numbers (text : String) : Option (List Nat) :=
  let inner := (text.toList.dropWhile (· ≠ '[')).drop 1 |>.takeWhile (· ≠ ']')
  if inner.isEmpty then some [] else
  (splitChars ',' inner).mapM fun item =>
    (String.ofList (item.filter fun c => c ≠ ' ' ∧ c ≠ '\n')).toNat?

/-- The subdirectories of a directory, in name order. -/
def caseDirs (dir : System.FilePath) : IO (Array System.FilePath) := do
  let entries ← dir.readDir
  let dirs ← entries.filterM fun e => e.path.isDir
  return (dirs.map (·.path)).qsort (·.toString < ·.toString)

/-- The counts of one family: cases run, cases that disagree, and the paths of the first five. -/
structure Tally where
  run : Nat := 0
  failed : Nat := 0
  names : Array String := #[]

/-- Count one case, and keep its name when it fails. -/
def Tally.add (t : Tally) (name : String) (ok : Bool) : Tally :=
  { run := t.run + 1, failed := t.failed + (if ok then 0 else 1),
    names := if ok || t.names.size ≥ 5 then t.names else t.names.push name }

/-! ## Families -/

/-- The shuffling vectors of consensus-specs: each case gives a seed, a count and a list.

The list holds the shuffled index of every index below the count.

It runs the vectors of the minimal and the mainnet presets.

The [format of consensus-specs][format] describes the files.

[format]: https://github.com/ethereum/consensus-specs/blob/aa16bb4c156184e9548a997d53efaf2a228a6304/tests/formats/shuffling/README.md
-/
def shuffling (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for (presetName, preset) in [("minimal", Consensus.Preset.minimal),
      ("mainnet", Consensus.Preset.mainnet)] do
    let dir := root / "tests/consensus/shuffling" / presetName / "phase0/shuffling/core/shuffle"
    for case in ← caseDirs dir do
      let yaml ← IO.FS.readFile (case / "mapping.yaml")
      let ok := Id.run do
        let some seedHex := field yaml "seed" | return false
        let some count := (field yaml "count").bind (·.toNat?) | return false
        let some seed := hexBytes seedHex | return false
        -- A seed of another length cannot reach the shuffle, so the case fails.
        if h : seed.size = 32 then
          -- The list is the only one in the file, and it can span several lines.
          let some expected := numbers yaml | return false
          let seed : Base.Bytes32 := ⟨seed.data, h⟩
          -- A count that the shuffle refuses is a disagreement, since every vector has an answer.
          match Consensus.computeShuffledPermutation preset count.toUInt64 seed with
          | .ok permutation => return permutation.toList == expected.map UInt64.ofNat
          | .error _ => return false
        else return false
      tally := tally.add case.toString ok
  return tally

/-- The SHA-256 vectors: NIST CAVP short and long messages, and the FIPS 180-2 examples. -/
def sha256 (root : System.FilePath) : IO Tally := do
  let mut tally : Tally := {}
  for case in ← caseDirs (root / "tests/cryptography/sha256/hash") do
    -- Each case is a directory with a `data.yaml`; `format.md` beside them is not a case.
    let yaml ← IO.FS.readFile (case / "data.yaml")
    let ok := match (field yaml "message").bind hexBytes, (field yaml "output").bind hexBytes with
      | some message, some expected => Cryptography.Hash.Sha256.hash message == expected
      | _, _ => false
    tally := tally.add case.toString ok
  return tally

/-- The embedded KZG setup decodes, lies in the subgroup, and its two bases of `G1` agree.

Every monomial `G1` point, Lagrange `G1` point and `G2` point is checked in the subgroup.

The Lagrange points are checked equal to the inverse 4096-point DFT of the monomial points.

Both sides are in bit-reversed order. -/
def kzgTrustedSetup : IO Tally := do
  let mut tally : Tally := {}
  match Cryptography.Kzg.TrustedSetup.ofHex with
  | .error _ => return tally.add "TrustedSetup.ofHex" false
  | .ok setup =>
    tally := tally.add "TrustedSetup.ofHex" true
    let n := Cryptography.Kzg.Constants.FIELD_ELEMENTS_PER_BLOB
    for i in [:n] do
      let p := setup.g1Monomial.toArray[i]!
      tally := tally.add s!"g1Monomial[{i}].inSubgroup" (Cryptography.Bls.G1.inSubgroup p)
    for i in [:n] do
      let p := setup.g1LagrangeBrp.toArray[i]!
      tally := tally.add s!"g1LagrangeBrp[{i}].inSubgroup" (Cryptography.Bls.G1.inSubgroup p)
    for i in [:Cryptography.Kzg.Constants.KZG_SETUP_G2_LENGTH] do
      let p := setup.g2Monomial.toArray[i]!
      tally := tally.add s!"g2Monomial[{i}].inSubgroup" (Cryptography.Bls.G2.inSubgroup p)
    let roots := Cryptography.Kzg.computeRootsOfUnity n
    let invRoots := Array.ofFn (n := n) fun i => roots[(n - i.val) % n]!
    let invN := (Cryptography.Bls.Fr.ofNat n).inverse
    let raw := Cryptography.Kzg.fftG1 setup.g1Monomial.toArray invRoots
    let scaled := raw.map fun p => Cryptography.Bls.G1.mul p invN
    let expectedBrp := Cryptography.Kzg.BitReversal.bitReversalPermutation scaled
      (by
        simp only [scaled, raw, Array.size_map, Cryptography.Kzg.size_fftG1, Vector.size_toArray]
        decide)
    for i in [:n] do
      let actual := Cryptography.Bls.G1.compress setup.g1LagrangeBrp.toArray[i]!
      let expected := Cryptography.Bls.G1.compress expectedBrp[i]!
      tally := tally.add s!"g1LagrangeBrp[{i}].idft" (actual == expected)
    return tally

open Base Engine Execution.Blocks in
/-- A Paris node with a custom builder, which the Python export cannot supply.

[EIP-3675][cap] limits extra data to 32 bytes.

[Steps 7 to 10][fcu] keep the applied update and require an error if building cannot start.

[cap]: https://eips.ethereum.org/EIPS/eip-3675#block-structure
[fcu]: https://github.com/ethereum/execution-apis/blob/074c220c6a19b89f5c75642c23a44e036c35a60c/src/engine/paris.md#engine_forkchoiceupdatedv1 -/
def engineBuild : IO Tally := do
  let config : ChainConfig :=
    { chainId := 1, depositContractAddress := 0, activations := [(.paris, .block 0)] }
  let state : Execution.State.State := { accounts := ∅, code := ∅, storage := ∅ }
  let .ok block := genesis .paris
    { coinbase := 0, difficulty := 0, gasLimit := 30000000, timestamp := 0,
      extraData := .empty, prevRandao := 0, nonce := 0 } state
    | throw (IO.userError "Paris genesis failed")
  let some node := Node.ofAnchor config
    { terminalTotalDifficulty := 0, terminalBlockHash := 0, terminalBlockNumber := 0 }
    { fork := .paris, header := block.header, ommers := [] } state 0
    | throw (IO.userError "Paris anchor failed")
  let head := node.forkchoice.headBlockHash
  let fc := { node.forkchoice with safeBlockHash := head, finalizedBlockHash := head }
  let attrs : PayloadAttributes .paris :=
    { timestamp := 12, prevRandao := 0, suggestedFeeRecipient := 0, withdrawals := fun _ => [],
      parentBeaconBlockRoot := fun _ => 0, slotNumber := fun _ => 0, targetGasLimit := fun _ => 0 }
  let params := forkchoiceUpdatedParamsJson 1 fc (some attrs) none
  let builder (size : Nat) (txs : List ByteArray) : Node.Builder := fun _ =>
    ({ feeRecipient := 0, extraData := ⟨Array.replicate size 42⟩, targetGasLimit := 30000000 }, txs)
  -- With 32 bytes the same head and attributes must start a build.
  let (.ok { payloadId := some id, .. }, good) :=
    node.forkchoiceUpdatedBuildStep (builder 32 []) 1 params
    | throw (IO.userError "no ID at the extra data limit")
  let t := Tally.add {} "32 bytes" (good.payloadStore id).isSome
  -- An empty transaction fails to decode, so only the build without it can succeed.
  let (.ok { payloadId := some retry, .. }, built) :=
    node.forkchoiceUpdatedBuildStep (builder 32 [.empty]) 1 params
    | throw (IO.userError "no ID from the empty fallback")
  let some stored := built.payloadStore id | throw (IO.userError "missing empty fallback")
  let t := t.add "32 bytes and a rejected transaction" (retry == id &&
    stored.built.block.transactions.isEmpty && stored.built.block.header.extraData.size == 32)
  -- A repeat request keeps the first build even if the new choices would fail.
  let (again, kept) := built.forkchoiceUpdatedBuildStep (builder 33 []) 1 params
  let t := t.add "reuse" (again.toOption.bind (·.payloadId) == some id && kept.builds.length == 1)
  -- The same request on the fresh node fails both builds because both keep the extra data.
  let (answer, next) := node.forkchoiceUpdatedBuildStep (builder 33 []) 1 params
  return t.add "33 bytes" ((answer matches .error .internalError) && next.builds.isEmpty &&
    next.forkchoice == fc && next.finalized == some head)

/-- Run one family, print its counts and its time, and say whether it ran a case and all agreed. -/
def report (name : String) (family : IO Tally) : IO Bool := do
  let start ← IO.monoNanosNow
  let tally ← family
  let stop ← IO.monoNanosNow
  let millis := (stop - start).toFloat / 1000000
  -- One line per family, then the paths of up to five cases that disagree.
  IO.println s!"{name}: {tally.run} cases, {tally.failed} disagree, {millis} ms"
  for n in tally.names do IO.println s!"  disagrees: {n}"
  -- A family fails when any case disagrees, or when it finds no case.
  return tally.failed == 0 && tally.run > 0

end KnownAnswers

public def main (args : List String) : IO UInt32 := do
  -- Run it as `lake exe known-answers`, optionally followed by the repository root.
  let root : System.FilePath := args.headD "."
  let a ← KnownAnswers.report "shuffling" (KnownAnswers.shuffling root)
  let b ← KnownAnswers.report "sha256" (KnownAnswers.sha256 root)
  let c ← KnownAnswers.report "kzg-trusted-setup" KnownAnswers.kzgTrustedSetup
  let d ← KnownAnswers.report "engine-build" KnownAnswers.engineBuild
  return if a && b && c && d then 0 else 1
