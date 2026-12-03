module

public import EthLib.Cryptography.Proofs.Xmss.Security.XmssSecurity.Proof.IdealStatement
public import EthLib.Cryptography.Proofs.Xmss.Security.Fresh.Generic
public import Mathlib.Tactic.DeriveFintype

/-!
# Fresh leanXMSS proof: positions, the table and the honest graph

The honest graph of key generation, read from one table of uniform cells.

Each value of the graph is one cell, so the graph is written for any reader of cells.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.HashSig (joinDigest sequenceFin)

namespace XmssSecurity.Fresh

/-! ## Positions and slots -/

/-- A chain of either layer: a bottom key and chain, or a top key and chain. -/
abbrev ChainId := (LeafIndex × ChainIndex) ⊕ (TopIndex × ChainIndex)

/-- A cell of the honest graph off the chains: a leaf, a node, or a trial of a top search.

`node level j` is `X(level + 1, j)`, under the address of `level`. -/
inductive OffPos where
  | leaf (e : LeafIndex)
  | node (level : MerkleLevel) (j : MerkleNode)
  | topLeaf (b : TopIndex)
  | topNode (level : MerkleLevel) (j : TopNode)
  | trial (b : TopIndex) (c : Fin signingAttemptLimit)
  deriving DecidableEq, Fintype

/-- A position of the honest graph: a chain step, or a cell off the chains. -/
inductive Pos where
  | chain (c : ChainId) (step : ChainStep)
  | off (p : OffPos)
  deriving DecidableEq, Fintype

/-- The slot of a chain step. -/
def ChainId.domain : ChainId → ChainStep → HashDomain
  | .inl (e, i), step => .chain e i step
  | .inr (b, i), step => .topChain b i step

/-- The slot of a position: a trial of top search `b` lies in the slot of top digest `b`. -/
def Pos.slot : Pos → HashDomain
  | .chain c step => c.domain step
  | .off (.leaf e) => .leaf e
  | .off (.node level j) => .merkle level j
  | .off (.topLeaf b) => .topLeaf b
  | .off (.topNode level j) => .topMerkle level j
  | .off (.trial b _) => .topEncoding b

/-- The slot and the payload bytes of an oracle input, if it is a model hash input. -/
noncomputable def parse (P : PublicParameter) (x : HashInput) : Option (HashDomain × HashInput) :=
  @dite _ (∃ y : HashDomain × HashInput, tweakableHashInput P y.1 y.2 = x)
    (Classical.propDecidable _) (fun h => some h.choose) fun _ => none

/-- The chain step and the value of an input in a chain slot. -/
noncomputable def chainSlot (P : PublicParameter) (x : HashInput) :
    Option ((ChainId × ChainStep) × Digest) :=
  @dite _ (∃ c : ChainId, ∃ step : ChainStep, ∃ v : Digest,
      tweakableHashInput P (c.domain step) (Concrete.digestBytes v) = x) (Classical.propDecidable _)
    (fun h => some ((h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.choose))
    fun _ => none

/-- The bottom-digest cell `(m, rho)` of an input in slot `bd(a)`. -/
noncomputable def encodingCell (P : PublicParameter) (a : LeafIndex) (x : HashInput) :
    Option (Message × Randomness) :=
  @dite _ (∃ u : Message × Randomness,
      tweakableHashInput P (.encoding a) (Concrete.encodingPayload u.1 u.2) = x)
    (Classical.propDecidable _) (fun h => some h.choose) fun _ => none

/-- The input of cell `(m, rho)` of slot `bd(a)`. -/
def encodingInput (P : PublicParameter) (a : LeafIndex) (u : Message × Randomness) : HashInput :=
  tweakableHashInput P (.encoding a) (Concrete.encodingPayload u.1 u.2)

/-! ## The table -/

/-- A hidden cell `(c, mu)`, `mu <= 2`: the chain value `C(c, mu)`. -/
abbrev HidDom := ChainId × ChainStep

/-- The cells of the table that are not hidden.

`chainHigh c mu` is the high half of the answer at chain step `mu`.

`chainEndLow c` is the low half of the answer at step 2, the chain end `C(c, 3)`. -/
inductive RestCell where
  | parameter
  | topBase (b : TopIndex)
  | chainHigh (c : ChainId) (step : ChainStep)
  | chainEndLow (c : ChainId)
  | off (p : OffPos)
  deriving DecidableEq, Fintype

/-- The value type of a remaining cell. -/
@[reducible] def RestRange : RestCell → Type
  | .parameter => PublicParameter
  | .topBase _ => Randomness
  | .chainHigh .. => Digest
  | .chainEndLow _ => Digest
  | .off _ => HashOutput

/-- The domain of the table: the hidden cells, then the others. -/
abbrev TabDom := HidDom ⊕ RestCell

/-- The value type of a cell of the table. -/
@[reducible] def TabRange : TabDom → Type
  | .inl _ => Digest
  | .inr r => RestRange r

/-- Each remaining cell has finitely many values. -/
instance (r : RestCell) : Fintype (RestRange r) := by
  cases r <;> unfold RestRange <;> infer_instance

/-- The values of a remaining cell have decidable equality. -/
instance (r : RestCell) : DecidableEq (RestRange r) := by
  cases r <;> unfold RestRange <;> infer_instance

/-- Each remaining cell has a value. -/
instance (r : RestCell) : Nonempty (RestRange r) := by
  cases r <;> unfold RestRange <;> infer_instance

/-- Each cell of the table has finitely many values. -/
instance (d : TabDom) : Fintype (TabRange d) := by
  cases d <;> unfold TabRange <;> infer_instance

/-- The values of a cell of the table have decidable equality. -/
instance (d : TabDom) : DecidableEq (TabRange d) := by
  cases d <;> unfold TabRange <;> infer_instance

/-- Each cell of the table has a value. -/
instance (d : TabDom) : Nonempty (TabRange d) := by
  cases d <;> unfold TabRange <;> infer_instance

/-- A cell of the table is sampled uniformly. -/
noncomputable instance (d : TabDom) : SampleableType (TabRange d) :=
  SampleableType.ofFintype _

/-- The oracle of table cells. -/
abbrev TabSpec : OracleSpec TabDom := OracleSpec.ofFn TabRange

/-- A full table of cells. -/
abbrev Table := (d : TabDom) → TabRange d

/-- The hidden part of a table. -/
abbrev HidTable := HidDom → Digest

/-- The remaining part of a table. -/
abbrev RestTable := (r : RestCell) → RestRange r

/-- A full table is sampled cell by cell, each uniformly. -/
noncomputable instance : SampleableType Table := SampleableType.piOfFintype _

/-- The hidden part of a table is sampled uniformly. -/
noncomputable instance : SampleableType HidTable := inferInstance

/-- The remaining part of a table is sampled cell by cell, each uniformly. -/
noncomputable instance : SampleableType RestTable := SampleableType.piOfFintype _

/-- The table with hidden part `gH` and remaining part `gR`. -/
def joinTable (gH : HidTable) (gR : RestTable) : Table
  | .inl h => gH h
  | .inr r => gR r

/-- The hidden part of a table. -/
def Table.hid (g : Table) : HidTable := fun h => g (.inl h)

/-- The remaining part of a table. -/
def Table.rest (g : Table) : RestTable := fun r => g (.inr r)

/-! ## Digits -/

/-- A chain step as the digit it starts from. -/
def stepDigit (step : ChainStep) : Digit :=
  ⟨step.val, Nat.lt_of_lt_of_le step.isLt (Nat.sub_le _ _)⟩

/-- A chain step as the digit it reaches. -/
def stepNext (step : ChainStep) : Digit :=
  ⟨step.val + 1, by have := step.isLt; omega⟩

/-- The digit of a chain end. -/
def lastDigit : Digit := ⟨chainLength - 1, Nat.sub_lt (by decide) (by decide)⟩

/-- The digit `0` of a chain start. -/
def startStep : ChainStep := ⟨0, by decide⟩

/-! ## The honest graph, for any reader of cells -/

section Reader

variable {M : Type → Type} [Monad M] (read : (d : TabDom) → M (TabRange d))

/-- `P`. -/
def readParameter : M PublicParameter := read (.inr .parameter)

/-- `R0top[b]`. -/
def readTopBase (b : TopIndex) : M Randomness := read (.inr (.topBase b))

/-- The hidden value `C(c, mu)`, `mu <= 2`. -/
def readHid (h : HidDom) : M Digest := read (.inl h)

/-- `T(pos)`: a chain step joins its high half to the next chain value. -/
def readCell : Pos → M HashOutput
  | .chain c step => do
      let high : Digest ← read (.inr (.chainHigh c step))
      let low : Digest ←
        if h : step.val + 1 < chainLength - 1 then readHid read (c, ⟨step.val + 1, h⟩)
        else read (.inr (.chainEndLow c))
      pure (joinDigest high low)
  | .off p => read (.inr (.off p))

/-- `C(c, mu)`: the hidden value for `mu <= 2`, the chain end for `mu = 3`. -/
def chainValue (c : ChainId) (μ : Digit) : M Digest :=
  if h : μ.val < chainLength - 1 then readHid read (c, ⟨μ.val, h⟩)
  else read (.inr (.chainEndLow c))

/-- The chain ends of bottom key `e`. -/
def chainEnds (e : LeafIndex) : M (ChainIndex → Digest) :=
  sequenceFin fun i => chainValue read (.inl (e, i)) lastDigit

/-- The chain ends of top key `b`. -/
def topChainEnds (b : TopIndex) : M (ChainIndex → Digest) :=
  sequenceFin fun i => chainValue read (.inr (b, i)) lastDigit

/-- `X(0, height, j)`: a leaf at height 0, a node above, and 0 above the root. -/
def nodeValue : Nat → MerkleNode → M Digest
  | 0, j => truncateHash <$> readCell read (.off (.leaf j))
  | height + 1, j =>
      if h : height < treeHeight then truncateHash <$> readCell read (.off (.node ⟨height, h⟩ j))
      else pure 0

/-- `X(1, height, j)` of the top tree. -/
def topNodeValue : Nat → TopNode → M Digest
  | 0, j => truncateHash <$> readCell read (.off (.topLeaf j))
  | height + 1, j =>
      if h : height < treeHeight then
        truncateHash <$> readCell read (.off (.topNode ⟨height, h⟩ j))
      else pure 0

/-- The root `X(0, 16, b)` of bottom tree `b`. -/
def bottomRoot (b : TopIndex) : M Digest :=
  nodeValue read treeHeight (Concrete.bottomRootNode b)

/-- The top search of key `b` from trial `t`: the first trial whose digest is a codeword. -/
def searchFrom (b : TopIndex) : Nat → Nat → M (Option (Nat × Encoding))
  | 0, _ => pure none
  | fuel + 1, t =>
      if ht : t < signingAttemptLimit then do
        let u ← readCell read (.off (.trial b ⟨t, ht⟩))
        match TargetSum.decodeDigest (truncateHash u) with
        | some x => pure (some (t, x))
        | none => searchFrom b fuel (t + 1)
      else pure none

/-- `c*_b` and `x^top_b`: the least codeword trial of top search `b`, if any. -/
def topSearch (b : TopIndex) : M (Option (Nat × Encoding)) :=
  searchFrom read b signingAttemptLimit 0

/-- `topSigned[b]`: the randomizer and codeword of top search `b`, if it succeeded. -/
def topSigned (b : TopIndex) : M (Option (Randomness × Encoding)) := do
  let found ← topSearch read b
  let base ← readTopBase read b
  pure (found.map fun tx => (base + BitVec.ofNat randomnessBits tx.1, tx.2))

/-- `in(pos)`: the input of a position, from the honest values of its payload. -/
def honestInput : Pos → M HashInput
  | .chain (.inl (e, i)) step => do
      let P ← readParameter read
      let v ← chainValue read (.inl (e, i)) (stepDigit step)
      pure (tweakableHashInput P (.chain e i step) (Concrete.digestBytes v))
  | .chain (.inr (b, i)) step => do
      let P ← readParameter read
      let v ← chainValue read (.inr (b, i)) (stepDigit step)
      pure (tweakableHashInput P (.topChain b i step) (Concrete.digestBytes v))
  | .off (.leaf e) => do
      let P ← readParameter read
      let ends ← chainEnds read e
      pure (tweakableHashInput P (.leaf e) (Concrete.leafPayload ends))
  | .off (.node level j) => do
      let P ← readParameter read
      let left ← nodeValue read level.val (Concrete.childNode j false)
      let right ← nodeValue read level.val (Concrete.childNode j true)
      pure (tweakableHashInput P (.merkle level j) (Concrete.nodePayload left right))
  | .off (.topLeaf b) => do
      let P ← readParameter read
      let ends ← topChainEnds read b
      pure (tweakableHashInput P (.topLeaf b) (Concrete.leafPayload ends))
  | .off (.topNode level j) => do
      let P ← readParameter read
      let left ← topNodeValue read level.val (Concrete.topChildNode j false)
      let right ← topNodeValue read level.val (Concrete.topChildNode j true)
      pure (tweakableHashInput P (.topMerkle level j) (Concrete.nodePayload left right))
  | .off (.trial b c) => do
      let P ← readParameter read
      let root ← bottomRoot read b
      let base ← readTopBase read b
      pure (tweakableHashInput P (.topEncoding b)
        (Concrete.topEncodingPayload root (base + BitVec.ofNat randomnessBits c.val)))

/-- Key generation queries the position: a node within its level, or a trial up to `c*_b`. -/
def isKeygen : Pos → M Bool
  | .off (.node level j) => pure (decide (j.val < 2 ^ (2 * treeHeight - (level.val + 1))))
  | .off (.topNode level j) => pure (decide (j.val < 2 ^ (treeHeight - (level.val + 1))))
  | .off (.trial b c) => do
      let found ← topSearch read b
      pure (match found with
        | some (t, _) => decide (c.val ≤ t)
        | none => true)
  | _ => pure true

/-- The position an input would have, from its slot; a trial needs `R0top[b]`.

A chain-slot input is a candidate only if its payload is one digest, as `chainSlot` requires.

So deciding `KI` never reads a hidden value for a malformed input. -/
noncomputable def candidate (x : HashInput) : M (Option Pos) := by
  classical
  exact do
    let P ← readParameter read
    match parse P x with
    | none => pure none
    | some (.chain _ _ _, _) => pure ((chainSlot P x).map fun hv => .chain hv.1.1 hv.1.2)
    | some (.topChain _ _ _, _) => pure ((chainSlot P x).map fun hv => .chain hv.1.1 hv.1.2)
    | some (.leaf e, _) => pure (some (.off (.leaf e)))
    | some (.merkle level j, _) => pure (some (.off (.node level j)))
    | some (.topLeaf b, _) => pure (some (.off (.topLeaf b)))
    | some (.topMerkle level j, _) => pure (some (.off (.topNode level j)))
    | some (.encoding _, _) => pure none
    | some (.topEncoding b, payload) =>
        @dite _ (∃ r ρ, payload = Concrete.topEncodingPayload r ρ) (Classical.propDecidable _)
          (fun h => do
            let base ← readTopBase read b
            let c := (h.choose_spec.choose - base).toNat
            pure (if hc : c < signingAttemptLimit then some (.off (.trial b ⟨c, hc⟩)) else none))
          fun _ => pure none

/-- Case 3 of the hash handler: the answer `T(pos)` if `x` is keygen's input `in(pos)`.

Membership in `KI` is decided by the slot of `x` and reads of the table. -/
noncomputable def keygenAnswer (x : HashInput) : M (Option HashOutput) := do
  match ← candidate read x with
  | none => pure none
  | some pos => do
      let honest ← honestInput read pos
      let keygen ← isKeygen read pos
      if honest = x ∧ keygen = true then some <$> readCell read pos else pure none

/-- The target `v(d)` of a slot, other than a bottom digest.

A top digest has a target only if its search succeeded. -/
def slotTarget : HashDomain → M (Option Digest)
  | .chain e i step => some <$> chainValue read (.inl (e, i)) (stepNext step)
  | .topChain b i step => some <$> chainValue read (.inr (b, i)) (stepNext step)
  | .leaf e => some <$> nodeValue read 0 e
  | .merkle level j => some <$> nodeValue read (level.val + 1) j
  | .topLeaf b => some <$> topNodeValue read 0 b
  | .topMerkle level j => some <$> topNodeValue read (level.val + 1) j
  | .encoding _ => pure none
  | .topEncoding b => do
      match ← topSearch read b with
      | some (t, _) =>
          if ht : t < signingAttemptLimit then
            (fun u => some (truncateHash u)) <$> readCell read (.off (.trial b ⟨t, ht⟩))
          else pure none
      | none => pure none

/-- `pk = (X(1, 16, 0), P)`: it reads only remaining cells. -/
def publicKeyOf : M PublicKey := do
  let root ← topNodeValue read treeHeight Concrete.rootNode
  let P ← readParameter read
  pure ⟨root, P⟩

end Reader

/-! ## The pure graph of a table -/

/-- The public key of a table. -/
def Table.publicKey (g : Table) : PublicKey := publicKeyOf (M := Id) g

/-- The public key reads only the remaining part. -/
def publicKeyOfRest (gR : RestTable) : PublicKey :=
  publicKeyOf (M := Id) (joinTable (fun _ => 0) gR)

/-- `cacheOf KI`: the cache of keygen's inputs and answers. -/
noncomputable def keygenCache (g : Table) : QueryCache HashSpec :=
  QueryCache.ofFn fun x => Id.run (keygenAnswer (M := Id) g x)

/-- The secret key replayed from keygen's cache, as `precomputedKeygen` stores it. -/
noncomputable def Table.secretKey (g : Table) : SecretKey :=
  Concrete.precomputedSecretKey (readParameter (M := Id) g)
    (fun e i => chainValue (M := Id) g (.inl (e, i)) ⟨0, by decide⟩)
    (fun b i => chainValue (M := Id) g (.inr (b, i)) ⟨0, by decide⟩)
    (fun b => topSigned (M := Id) g b) (keygenCache g)

/-! ## Coins and the table of answers -/

/-- The coins of key generation: `P`, the chain starts of both layers, and `R0top`. -/
structure Coins where
  parameter : PublicParameter
  secret : LeafIndex → ChainIndex → Digest
  topSecret : TopIndex → ChainIndex → Digest
  topBase : TopIndex → Randomness

/-- Read in a table, the public parameter is the table's parameter cell. -/
theorem readParameter_table (g : Table) : readParameter (M := Id) g = g (.inr .parameter) := rfl

/-- The coins of a table. -/
def Table.coins (g : Table) : Coins where
  parameter := readParameter (M := Id) g
  secret e i := chainValue (M := Id) g (.inl (e, i)) ⟨0, by decide⟩
  topSecret b i := chainValue (M := Id) g (.inr (b, i)) ⟨0, by decide⟩
  topBase b := readTopBase (M := Id) g b

/-- The answers `T` of a table. -/
def Table.answers (g : Table) : Pos → HashOutput :=
  fun pos => readCell (M := Id) g pos

/-- `posOf`: the position of a keygen input under coins, with a default for other inputs. -/
noncomputable def posOf (κ : Coins) (x : HashInput) : Pos := by
  classical
  exact
    match parse κ.parameter x with
    | some (.chain e i step, _) => .chain (.inl (e, i)) step
    | some (.topChain b i step, _) => .chain (.inr (b, i)) step
    | some (.leaf e, _) => .off (.leaf e)
    | some (.merkle level j, _) => .off (.node level j)
    | some (.topLeaf b, _) => .off (.topLeaf b)
    | some (.topMerkle level j, _) => .off (.topNode level j)
    | some (.topEncoding b, payload) =>
        @dite _ (∃ r ρ, payload = Concrete.topEncodingPayload r ρ) (Classical.propDecidable _)
          (fun h =>
            let c := (h.choose_spec.choose - κ.topBase b).toNat
            if hc : c < signingAttemptLimit then .off (.trial b ⟨c, hc⟩)
            else .off (.leaf ⟨0, by decide⟩))
          fun _ => .off (.leaf ⟨0, by decide⟩)
    | _ => .off (.leaf ⟨0, by decide⟩)

/-- Key generation from coins, with the oracle as a free query: `Pkg(coins)` without its log. -/
def keygenProgram (κ : Coins) :
    OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
  Concrete.honestKeygen κ.parameter κ.secret κ.topSecret fun b _ => pure (κ.topBase b)

end XmssSecurity.Fresh
