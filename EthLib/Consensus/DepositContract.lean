module

public import EthLib.Base.Ether
public import EthLib.Consensus.DepositTree

/-!
# `Consensus.DepositContract`

The deposit contract, which takes the deposits of validators on the execution chain.

Each deposit emits an event, from which the execution layer makes a deposit request.

The contract keeps the Merkle tree of its deposits in one node for each level, and a count.

Its root is the deposit root that the beacon chain votes on and checks deposits against.

The [deposit contract] at the commit `5bf2741` is the source of this file.

[deposit contract]: https://github.com/ethereum/solidity-deposit-contract/blob/5bf2741b50c58b844225f89018041c5d54726f8e/deposit_contract.sol
-/

@[expose] public section

namespace EthLib.Consensus

open Base DepositMerkleTree

-- The contract hard-codes one ether; the beacon chain reads its minimum from the preset.
/-- The smallest deposit, in wei: one ether.

The [deposit function][deposit] requires it.

[deposit]: https://github.com/ethereum/solidity-deposit-contract/blob/5bf2741b50c58b844225f89018041c5d54726f8e/deposit_contract.sol#L113 -/
def MIN_DEPOSIT_WEI : Nat := WEI_PER_ETHER

/-- The storage of the contract: one node for each level of its tree, and its count. -/
structure DepositContract where
  /-- Where the count has a bit, the root of the last full subtree there; the rest are stale. -/
  branch : Vector Root DEPOSIT_CONTRACT_TREE_DEPTH.toNat
  /-- The number of deposits. -/
  depositCount : Nat
  deriving DecidableEq

/-- The contract when it is created: every node zero, and no deposit. -/
def DepositContract.empty : DepositContract :=
  { branch := Vector.replicate _ (Vector.replicate 32 0), depositCount := 0 }

/-- The arguments of a call to deposit, with the ether that it sends in wei. -/
structure DepositCall where
  /-- The public key of the validator. -/
  pubkey : List UInt8
  /-- The withdrawal credentials of the validator. -/
  withdrawalCredentials : List UInt8
  /-- The signature of the deposit message. -/
  signature : List UInt8
  /-- The root of the deposit data that the caller computed. -/
  depositDataRoot : Root
  /-- The ether that the call sends, in wei. -/
  value : Nat

/-- The call carries the fields of the deposit data, and its value is their amount in wei. -/
def DepositCall.Carries (call : DepositCall) (data : DepositData) : Prop :=
  call.pubkey = data.pubkey.bytes.toList ∧
    call.withdrawalCredentials = data.withdrawalCredentials.toList ∧
    call.signature = data.signature.toList ∧ call.value = data.amount.toNat * GWEI_TO_WEI

/-- The event of a deposit: the four fields of its data and its index, each as bytes. -/
structure DepositEvent where
  /-- The public key of the validator. -/
  pubkey : Vector UInt8 48
  /-- The withdrawal credentials of the validator. -/
  withdrawalCredentials : Bytes32
  /-- The amount in Gwei, as 8 little-endian bytes. -/
  amount : Bytes8
  /-- The signature of the deposit message. -/
  signature : Vector UInt8 96
  /-- The index of the deposit, as 8 little-endian bytes. -/
  index : Bytes8
  deriving DecidableEq

/-- Why a call to deposit reverts, in the order of the checks of the contract. -/
inductive DepositContractError where
  /-- The public key does not have 48 bytes. -/
  | invalidPubkeyLength (length : Nat)
  /-- The withdrawal credentials do not have 32 bytes. -/
  | invalidWithdrawalCredentialsLength (length : Nat)
  /-- The signature does not have 96 bytes. -/
  | invalidSignatureLength (length : Nat)
  /-- The value is below one ether. -/
  | valueTooLow (value : Nat)
  /-- The value is not a whole number of Gwei. -/
  | valueNotGwei (value : Nat)
  /-- The amount in Gwei does not fit in 64 bits. -/
  | valueTooHigh (amount : Nat)
  /-- The root that the contract computes is not the one that the call gives. -/
  | rootMismatch (computed supplied : Root)
  /-- The tree holds the most deposits that the contract takes. -/
  | treeFull
  /-- The climb of a new leaf ends without a level, which the contract asserts never happens. -/
  | noLevel
  deriving DecidableEq, Repr

/-- The root of a deposit data that the contract computes from its four fields.

The amount is its 8 little-endian bytes. -/
def DepositContract.depositDataNode (pubkey : Vector UInt8 48) (withdrawalCredentials : Bytes32)
    (amount : Bytes8) (signature : Vector UInt8 96) : Root :=
  -- The SHA-256 digest of some bytes, as a root.
  let sha256Root (bytes : List UInt8) : Root := Cryptography.Hash.Sha256.hash32 ⟨bytes.toArray⟩
  -- The key padded with 16 zero bytes, hashed.
  let pubkeyRoot := sha256Root (pubkey.toList ++ List.replicate 16 0)
  -- The first 64 bytes of the signature, then its last 32 padded with 32 zero bytes.
  let signatureRoot := hashPair (sha256Root (signature.toList.take 64))
    (sha256Root (signature.toList.drop 64 ++ List.replicate 32 0))
  -- The key and the credentials, then the amount padded with 24 zero bytes and the signature.
  hashPair (hashPair pubkeyRoot withdrawalCredentials)
    (hashPair ⟨(amount.toList ++ List.replicate 24 0).toArray, by simp⟩ signatureRoot)

/-- The root that the contract computes from the fields of a deposit data. -/
def DepositData.contractNode (data : DepositData) : Root :=
  DepositContract.depositDataNode data.pubkey.bytes data.withdrawalCredentials
    (ByteOrder.toLE 8 data.amount.toNat) data.signature

/-- The branch after a leaf joins the tree, climbing from a level with what is left of the count.

At the first level where the count is odd, the node is stored and the climb stops.

At each other level, the node is hashed with the node stored there, and the count halves. -/
def DepositContract.insertFrom (branch : Vector Root DEPOSIT_CONTRACT_TREE_DEPTH.toNat)
    (height : Nat) (node : Root) (size : Nat) :
    Option (Vector Root DEPOSIT_CONTRACT_TREE_DEPTH.toNat) :=
  if level : height < DEPOSIT_CONTRACT_TREE_DEPTH.toNat then
    if size % 2 = 1 then some (branch.set height node level)
    else insertFrom branch (height + 1) (hashPair branch[height] node) (size / 2)
  -- The climb passes every level, which the contract asserts never happens.
  else none
termination_by DEPOSIT_CONTRACT_TREE_DEPTH.toNat - height

/-- The contract after a leaf joins its tree, unless the tree is full. -/
def DepositContract.pushLeaf (contract : DepositContract) (node : Root) :
    Except DepositContractError DepositContract := do
  -- The source: at most `2^32 - 1` deposits, which also keeps the count in 64 bits.
  if MAX_DEPOSIT_COUNT ≤ contract.depositCount then throw .treeFull
  -- The count grows first, and the climb reads the new count.
  let count := contract.depositCount + 1
  let some branch := DepositContract.insertFrom contract.branch 0 node count | throw .noLevel
  return { branch, depositCount := count }

/-- The contract after a call to deposit, and the event that it emits, unless it reverts. -/
def DepositContract.deposit (contract : DepositContract) (call : DepositCall) :
    Except DepositContractError (DepositContract × DepositEvent) := do
  -- The source checks the length of each field, since the ABI gives them as bytes.
  let pubkey : Vector UInt8 48 ←
    if length : call.pubkey.length = 48 then pure ⟨call.pubkey.toArray, by simpa using length⟩
    else throw (.invalidPubkeyLength call.pubkey.length)
  let withdrawalCredentials : Bytes32 ←
    if length : call.withdrawalCredentials.length = 32 then
      pure ⟨call.withdrawalCredentials.toArray, by simpa using length⟩
    else throw (.invalidWithdrawalCredentialsLength call.withdrawalCredentials.length)
  let signature : Vector UInt8 96 ←
    if length : call.signature.length = 96 then
      pure ⟨call.signature.toArray, by simpa using length⟩
    else throw (.invalidSignatureLength call.signature.length)
  -- At least one ether, in whole Gwei.
  if call.value < MIN_DEPOSIT_WEI then throw (.valueTooLow call.value)
  if call.value % GWEI_TO_WEI ≠ 0 then throw (.valueNotGwei call.value)
  let amount := call.value / GWEI_TO_WEI
  -- The amount must fit in 64 bits.
  if 2 ^ 64 ≤ amount then throw (.valueTooHigh amount)
  -- The event carries the amount and the index of the deposit, each in 8 little-endian bytes.
  let amountBytes := ByteOrder.toLE 8 amount
  let event : DepositEvent :=
    { pubkey
      withdrawalCredentials
      amount := amountBytes
      signature
      index := ByteOrder.toLE 8 contract.depositCount }
  -- The root that the contract computes must be the one that the call gives.
  let node := DepositContract.depositDataNode pubkey withdrawalCredentials amountBytes signature
  if node ≠ call.depositDataRoot then throw (.rootMismatch node call.depositDataRoot)
  -- A revert after the event drops it, so the event comes out only with the new storage.
  return (← contract.pushLeaf node, event)

/-- The root of the tree, climbing from a level with what is left of the count.

At a level where the count is odd, the stored node is the left sibling of the node so far.

At any other level, the right sibling is the root of an empty subtree. -/
def DepositContract.rootFrom (branch : Vector Root DEPOSIT_CONTRACT_TREE_DEPTH.toNat)
    (height : Nat) (node : Root) (size : Nat) : Root :=
  if level : height < DEPOSIT_CONTRACT_TREE_DEPTH.toNat then
    rootFrom branch (height + 1)
      (if size % 2 = 1 then hashPair branch[height] node else hashPair node (zeroNode height))
      (size / 2)
  else node
termination_by DEPOSIT_CONTRACT_TREE_DEPTH.toNat - height

/-- The deposit root of the contract: the root of its tree, with its count mixed in.

The count is its 8 little-endian bytes, padded with 24 zero bytes. -/
def DepositContract.getDepositRoot (contract : DepositContract) : Root :=
  -- The climb starts from the zero leaf at level 0.
  hashPair (DepositContract.rootFrom contract.branch 0 (zeroNode 0) contract.depositCount)
    ⟨((ByteOrder.toLE 8 contract.depositCount).toList ++ List.replicate 24 0).toArray, by simp⟩

end EthLib.Consensus
