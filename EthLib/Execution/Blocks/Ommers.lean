module

public import EthLib.Execution.Blocks.Block
public import EthLib.Execution.Blocks.DaoFork
public import EthLib.Execution.Blocks.Validity

/-!
# `Blocks.Ommers`

The ommers of a block before Paris: valid headers of recent blocks that the chain left out.

Section 11.1 of the [Yellow Paper][yp], Berlin version, defines the rule.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Serialization.Rlp
open EthLib.Cryptography.Hash.Keccak (keccak256)

/-- The most ommers of a block.

It is the 2 of `‖B_U‖ ≤ 2` in §11.1 of the [Yellow Paper][yp], Berlin version.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex -/
def MAX_OMMERS : Nat := 2

/-- The most blocks by which an ommer can be older than the block that holds it.

It is the 6 of `k(U, P(B_H)_H, 6)` in §11.1 of the [Yellow Paper][yp], Berlin version.

[yp]: https://github.com/ethereum/yellowpaper/blob/beacfbd29ccc04dfd790f2282d4c4b1c0afc9b5a/Paper.tex -/
def MAX_OMMER_DEPTH : Nat := 6

/-- A block of the recent chain: its fork, its header and its ommers. -/
structure RecentBlock where
  /-- The fork of the block. -/
  fork : Fork
  /-- The header of the block. -/
  header : Header fork
  /-- The headers of the ommers of the block, each with the fork of its number and timestamp. -/
  ommers : List ((f : Fork) × Header f)

/-- The hash of a header, with its encoding error as an ommer error. -/
def headerHash {fork : Fork} (h : Header fork) : Except OmmerError Hash32 :=
  h.hash.mapError .encoding

/-- Check one ommer as a header at its own fork, against its parent, the recent block one below it.

An ommer in the first ten blocks of the DAO Fork also carries the extra data of that fork.

[EIP-779][eip-779] states that rule for every block header.

It cites the [specification][dao] of the fork.

[eip-779]: https://eips.ethereum.org/EIPS/eip-779#specification
[dao]: https://web.archive.org/web/20180310140717/https://blog.slock.it/hard-fork-specification-24b889e70703
-/
def checkOmmerHeader (config : ChainConfig) (checkSeal : Bool) (recent : List RecentBlock)
    (ommer : (f : Fork) × Header f) : Except OmmerError Unit := do
  -- The fork of the ommer is the one that the chain activates at its number and timestamp.
  --
  -- §11.1 asks each ommer to be a valid header, and the rules of a header are those of its fork.
  --
  -- So the fork is not the caller's choice.
  --
  -- It is also before Paris: from Paris a header has no proof of work, and no block has ommers.
  let active := config.activeFork ommer.2.number ommer.2.timestamp.toNat
  ensure (active = some ommer.1 ∧ ommer.1 < .paris) (.invalidHeader (.wrongFork active ommer.1))
  -- The parent is the recent block one below the ommer's number.
  let some parent := recent.find? (·.header.number + 1 = ommer.2.number)
    | .error (.parentMissing ommer.2.number)
  -- The fork of the ommer can be a fork before the block's.
  if hFork : parent.fork ≤ ommer.1 then
    -- The header rules of the ommer's fork, with or without the proof of work.
    --
    -- With the seal check off, the proof of work is left out, as for chains that run without one.
    let check := if checkSeal then validateHeader hFork parent.header ommer.2
      else checkHeaderWithoutSeal hFork parent.header ommer.2
    check.mapError .invalidHeader
  -- A parent at a later fork than the ommer cannot be its parent.
  else .error (.invalidHeader
    (.wrongParentHash parent.header.hash.toOption ommer.2.parentHash))
  -- The chain configuration gives the block of the DAO Fork.
  --
  -- The extra data rule of the DAO Fork holds for every block header.
  --
  -- So clients with headers only can tell the chains apart, and an ommer is such a header.
  ensure (daoExtraDataValid config ommer.2) (.wrongDaoExtraData ommer.2.extraData)

/-- Check the ommers of a block, as section 11.1 of the Yellow Paper asks.

The checks run in a fixed order, and the first that fails gives the error.

The recent chain ends with the parent of the block, oldest first, and the checks read all of it.

They are stricter than the Yellow Paper, as clients are. -/
def validateOmmers {fork : Fork} (config : ChainConfig) (checkSeal : Bool)
    (recent : List RecentBlock) (header : Header fork) (ommers : List ((f : Fork) × Header f)) :
    Except OmmerError Unit := do
  -- The header commits to its ommers by the hash of their list.
  let encoded ← (encode (ommersItem ommers)).mapError .encoding
  ensure (keccak256 encoded == header.ommersHash)
    (.wrongOmmersHash header.ommersHash (keccak256 encoded))
  -- §11.1: `V(U)` for each `U` in `B_U`, and its number is below the block's.
  ommers.forM fun ommer => do
    ensure (1 ≤ ommer.2.number && ommer.2.number < header.number)
      (.numberOutOfRange ommer.2.number header.number)
    checkOmmerHeader config checkSeal recent ommer
  -- §11.1: `||B_U|| ≤ 2`.
  ensure (ommers.length ≤ MAX_OMMERS) (.tooManyOmmers ommers.length)
  let ommerHashes ← ommers.mapM (headerHash ·.2)
  -- At most two ommers are left, so two equal hashes make the first hash the repeated one.
  ensure ommerHashes.Nodup (.duplicateOmmer (ommerHashes.headD 0))
  -- The hashes of the block, of the recent chain and of its ommers.
  let blockHash ← headerHash header
  let recentHashes ← recent.mapM fun b => headerHash b.header
  let recentOmmerHashes ← (recent.flatMap fun b => b.ommers.map (headerHash ·.2)).mapM id
  (ommers.zip ommerHashes).forM fun (ommer, hash) => do
    -- `H ≠ U` of `s(U, H)`: no ommer is the block or a block of the recent chain.
    ensure (hash != blockHash && !recentHashes.contains hash) (.ommerInChain hash)
    -- No ommer is an ommer of a recent block, which is stricter than the Yellow Paper.
    --
    -- The Yellow Paper excludes only the ommers of the block whose sibling the ommer is.
    ensure (!recentOmmerHashes.contains hash) (.ommerAlreadyIncluded hash)
    -- §11.1: `k(U, P(B_H)_H, 6)` makes `U` a sibling of one of the block's six nearest ancestors.
    --
    -- So its number is one to six below the block's.
    let age := header.number - ommer.2.number
    ensure (1 ≤ age && age ≤ MAX_OMMER_DEPTH) (.wrongAge hash age)
    -- Its parent is a recent block of the chain.
    ensure (recentHashes.contains ommer.2.parentHash) (.parentNotRecent hash ommer.2.parentHash)
    -- Its parent is not the block's parent: `k` starts at `P(B_H)_H`, so `U` is no sibling of `B`.
    ensure (ommer.2.parentHash != header.parentHash) (.siblingOfBlock hash)

end EthLib.Execution.Blocks
