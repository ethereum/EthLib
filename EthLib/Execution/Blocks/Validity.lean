module

public import EthLib.Base.Except
public import EthLib.Execution.Blocks.Difficulty
public import EthLib.Execution.Blocks.Errors
public import EthLib.Execution.Blocks.ProofOfWork
public import EthLib.Execution.Fees.BaseFee
public import EthLib.Execution.Fees.BlobBaseFee
public import EthLib.Execution.Fees.GasLimit

/-!
# `Blocks.Validity`

The checks that a header must pass against the header of its parent, at every fork.

Each check reads only the two headers.

The checks that need the body or the state of the parent are elsewhere.

Section 4.4.4 of the Yellow Paper, Shanghai version, states the checks: [`Paper.tex`][yp].

Before Paris, the difficulty and the proof of work also count.

Section 4.3.4 of the Berlin version states them: [`Paper.tex`][yp-berlin].

The EIPs that change the checks:

- [EIP-1559][eip-1559] adds the base fee at London, and sets it at the first London block
- [EIP-3675][eip-3675] fixes the difficulty, the nonce and the ommers hash from Paris
- [EIP-4844][eip-4844] adds the excess blob gas at Dencun

The step comments write the relations of `V(H)` in ASCII.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[yp-berlin]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
[eip-3675]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3675.md#block-structure
[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#header-extension
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The hash of no ommers: `H_o = KEC(RLP(()))` in §4.4.4 of the [Yellow Paper][yp].

The RLP form of the empty list is the single byte `c0`.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex -/
def EMPTY_OMMER_HASH : Hash32 := keccak256 ⟨#[0xc0]⟩

/-- The base fee of the first London block, whose parent has none.

It is `INITIAL_BASE_FEE` of [EIP-1559][eip-1559].

It is also the base fee at `H_i = F_London` in §4.4.4 of the [Yellow Paper][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip-1559]: https://eips.ethereum.org/EIPS/eip-1559#specification -/
def INITIAL_BASE_FEE : Nat := 1000000000

/-- The most bytes of the extra data of a header.

It is the 32 of `‖H_x‖ ≤ 32` in §4.4.4 of the [Yellow Paper][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex -/
def MAX_EXTRA_DATA_BYTES : Nat := 32

/-- The excess blob gas of a parent, or 0 for a parent before Dencun. -/
def parentExcessBlobGas {parentFork : Fork} (parent : Header parentFork) : Nat :=
  -- EIP-4844: for the first block after the fork, the excess blob gas of the parent counts as 0.
  if h : .dencun ≤ parentFork then (parent.excessBlobGas h).toNat else 0

/-- The blob gas that a parent used, or 0 for a parent before Dencun. -/
def parentBlobGasUsed {parentFork : Fork} (parent : Header parentFork) : Nat :=
  -- EIP-4844: for the first block after the fork, the blob gas used by the parent counts as 0.
  if h : .dencun ≤ parentFork then (parent.blobGasUsed h).toNat else 0

/-- The excess blob gas that a parent gives to a header at `fork`, from Dencun on.

The blob schedule is the header's, by default the blob schedule of the fork. -/
def expectedExcessBlobGas {parentFork fork : Fork} (hLondon : .london ≤ parentFork)
    (h : .dencun ≤ fork) (parent : Header parentFork)
    (blobSchedule : Since .dencun fork BlobSchedule := BlobBaseFee.blobSchedule fork) : Nat :=
  -- EIP-4844: the excess blob gas follows from the excess blob gas and blob gas used of the parent.
  --
  -- From Osaka it also reads the base fee of the parent, by EIP-7918, under the blob schedule.
  BlobBaseFee.calcExcessBlobGas fork (blobSchedule h)
    (parentExcessBlobGas parent) (parentBlobGasUsed parent) (parent.baseFeePerGas hLondon)

/-- The excess blob gas that a parent gives to a child at `fork`, number and time, from Dencun.

It is 0 before Dencun, where a header has no excess, and on a parent before London.

A parent before London has no base fee, and so no blob gas fields.

The blob schedule is that of the chain at the number and the time of the child. -/
def childExcessBlobGas (config : ChainConfig) (fork : Fork) {parentFork : Fork}
    (parent : Header parentFork) (number time : Nat) : Nat :=
  if h : .dencun ≤ fork then
    if hLondon : .london ≤ parentFork then
      expectedExcessBlobGas hLondon h parent
        (BlobBaseFee.chainBlobSchedule config fork number time)
    else 0
  else 0

/-- The base fee that a parent gives to its child. -/
def expectedBaseFee {parentFork : Fork} (hLondon : .london ≤ parentFork)
    (parent : Header parentFork) : Nat :=
  -- EIP-1559: the base fee follows from the gas limit, the gas used and the base fee of the parent.
  --
  -- The check of the gas limit is a check of its own, run just before.
  BaseFee.calculateBaseFeePerGas parent.gasLimit parent.gasUsed (parent.baseFeePerGas hLondon)

/-- The base fee that a parent gives to a header at London or later.

The parent of the first London block has no base fee, and the header takes the initial base fee.
-/
def expectedBaseFeeAcross {parentFork : Fork} (parent : Header parentFork) : Nat :=
  -- EIP-1559: the first block of the fork has the base fee `INITIAL_BASE_FEE`.
  --
  -- That block is the one whose parent is before London, which has no base fee.
  if hLondon : .london ≤ parentFork then expectedBaseFee hLondon parent else INITIAL_BASE_FEE

/-- The difficulty that a parent gives to a header at `fork`, before Paris.

A parent has ommers when its ommers hash is not the hash of the empty list. -/
def expectedDifficulty {parentFork fork : Fork} (parent : Header parentFork)
    (header : Header fork) : Nat :=
  -- `H_d = D(H)`, from the number and time of the header, and the time and difficulty of `P(H)`.
  --
  -- From Byzantium, `D(H)` also reads whether `P(H)` has ommers, by EIP-100.
  blockDifficulty fork header.number header.timestamp.toNat parent.timestamp.toNat
    parent.difficulty (parent.ommersHash != EMPTY_OMMER_HASH)

/-- The checks of a header at `fork` against its parent, in order, each with its error.

From Paris on, the parent must be from London on, as the base fee and the blob gas need.

Before Paris, the difficulty follows its rule; from Paris on, the proof-of-work fields are fixed.

The blob schedule is the header's, by default the blob schedule of the fork. -/
def headerChecks {parentFork fork : Fork} (_hFork : parentFork ≤ fork)
    (parent : Header parentFork) (header : Header fork)
    (blobSchedule : Since .dencun fork BlobSchedule := BlobBaseFee.blobSchedule fork) :
    List (Bool × BlockError) :=
  -- From Paris, a parent before London has no base fee to read.
  --
  -- It runs first, before every other check.
  let parentCheck :=
    if .paris ≤ fork then
      [(decide (.london ≤ parentFork), BlockError.parentBeforeLondon parentFork)]
    else []
  -- From Dencun, EIP-4844: the excess blob gas of the header is the one its parent gives.
  let excessCheck :=
    if h : .dencun ≤ fork then
      if hLondon : .london ≤ parentFork then
        let expected := expectedExcessBlobGas hLondon h parent blobSchedule
        let actual := (header.excessBlobGas h).toNat
        [(decide (actual = expected), BlockError.wrongExcessBlobGas expected actual)]
      else []
    else []
  -- From London, `H_f = F(H)`, the base fee that the parent gives.
  let baseFeeCheck :=
    if h : .london ≤ fork then
      let baseFee := header.baseFeePerGas h
      [(decide (baseFee = expectedBaseFeeAcross parent),
        BlockError.wrongBaseFee (expectedBaseFeeAcross parent) baseFee)]
    else []
  let workChecks :=
    -- Before Paris, `H_d = D(H)`.
    if fork < .paris then
      [(decide (header.difficulty = expectedDifficulty parent header),
        BlockError.wrongDifficulty (expectedDifficulty parent header) header.difficulty)]
    -- From Paris, EIP-3675: `H_d = 0`, then `H_n = 0x0000000000000000`, then `H_o = KEC(RLP(()))`.
    --
    -- `H_a = PREVRANDAO()` is not checked here: the value comes from the beacon chain.
    else
      [(decide (header.difficulty = 0), BlockError.nonzeroDifficulty header.difficulty),
        (decide (header.nonce = Vector.replicate 8 0), .nonzeroNonce header.nonce),
        (decide (header.ommersHash = EMPTY_OMMER_HASH), .wrongOmmersHash header.ommersHash)]
  -- `H_p = KEC(RLP(P(H)))`.
  --
  -- A parent header with no RLP form fails here.
  let parentHashCheck :=
    match parent.hash with
    | .ok parentHash =>
      (decide (header.parentHash = parentHash),
        BlockError.wrongParentHash (some parentHash) header.parentHash)
    | .error e => (false, BlockError.encoding e)
  -- The fork of the parent, then `H_i >= 1`, then the excess blob gas.
  parentCheck ++ [(decide (1 ≤ header.number), .genesisNumber)] ++ excessCheck ++
    -- `H_g <= H_l`.
    [(decide (header.gasUsed ≤ header.gasLimit),
        .gasUsedAboveLimit header.gasUsed header.gasLimit),
      -- `|H_l - P(H)_H_l'| < floor(P(H)_H_l' / 1024)` and `H_l >= 5000`.
      --
      -- They run right after the gas used, at every fork.
      --
      -- At the first London block, EIP-1559 checks them against twice the parent's limit.
      (GasLimit.checkGasLimitAcross parentFork fork header.gasLimit parent.gasLimit,
        .invalidGasLimit header.gasLimit parent.gasLimit)] ++ baseFeeCheck ++
    -- `H_s > P(H)_H_s`.
    [(decide (parent.timestamp.toNat < header.timestamp.toNat),
        .timestampNotAfterParent header.timestamp.toNat parent.timestamp.toNat),
      -- `H_i = P(H)_H_i + 1`.
      (decide (header.number = parent.number + 1), .wrongNumber (parent.number + 1) header.number),
      -- `||H_x|| <= 32`.
      (decide (header.extraData.size ≤ MAX_EXTRA_DATA_BYTES),
        .extraDataTooLong header.extraData.size)] ++
    workChecks ++ [parentHashCheck]

/-- Check a header against its parent, every check but the proof of work.

The parent can be at an earlier fork, when the header is the first of a fork.

The blob schedule is the header's, by default the blob schedule of the fork. -/
def checkHeaderWithoutSeal {parentFork fork : Fork} (hFork : parentFork ≤ fork)
    (parent : Header parentFork) (header : Header fork)
    (blobSchedule : Since .dencun fork BlobSchedule := BlobBaseFee.blobSchedule fork) :
    Except BlockError Unit :=
  -- The header checks run in a fixed order, and the first that fails gives the error of the header.
  firstFailure (headerChecks hFork parent header blobSchedule)

/-- Check a header at `fork` against its parent at `parentFork`, at every fork.

Before Paris, the proof of work is checked last, after every other check passes.

The blob schedule is the header's, by default the blob schedule of the fork. -/
def validateHeader {parentFork fork : Fork} (hFork : parentFork ≤ fork)
    (parent : Header parentFork) (header : Header fork)
    (blobSchedule : Since .dencun fork BlobSchedule := BlobBaseFee.blobSchedule fork) :
    Except BlockError Unit := do
  checkHeaderWithoutSeal hFork parent header blobSchedule
  -- Before Paris, last, the proof of work: `n <= 2^256 / H_d` and `m = H_m`.
  if fork < .paris then (checkProofOfWork header).mapError .proofOfWork

end EthLib.Execution.Blocks
