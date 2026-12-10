module

public import EthLib.Base.Address
public import EthLib.Base.Fork

/-!
# `Base.ChainConfig`

When each fork activates on an execution chain, and which blob parameters hold.
-/

@[expose] public section

namespace EthLib.Base

/-- The blob gas of one blob, from [EIP-4844][eip-4844].

[eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#parameters -/
def GAS_PER_BLOB : Nat := 2 ^ 17

/-- The blob parameters of a fork, or of a change that a chain configures.

[EIP-7892][eip-7892] makes them chain configuration, changeable at any activation.

[EIP-7840][eip-7840] names them in a client's configuration file.

[eip-7840]: https://eips.ethereum.org/EIPS/eip-7840#specification
[eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-schedule-configuration -/
structure BlobSchedule where
  /-- The blobs per block that the fee aims for, 64-bit as in EIP-7892. -/
  target : UInt64
  /-- The most blobs a block may carry, 64-bit as in EIP-7892. -/
  max : UInt64
  /-- The update fraction `F`, unbounded as in [EIP-7892][eip-7892].

  The blob base fee is about `min_fee * e^(excess / F)`.

  [eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#blob-base-fee-computations -/
  baseFeeUpdateFraction : Nat
  /-- The target is at most the maximum, so `max - target` never truncates. -/
  target_le_max : target ≤ max := by decide
  /-- The maximum is positive, so the reserve price rule never divides by 0. -/
  max_pos : 0 < max := by decide
  /-- The blob gas of a full block fits the 64-bit header field of [EIP-4844][eip-4844].

  So the blob gas of the target and of the maximum never overflows 64 bits.

  EIP-7892 does not state this bound: EthLib adds it, and SOUNDNESS.md records it.

  [eip-4844]: https://eips.ethereum.org/EIPS/eip-4844#header-extension -/
  maxBlobGas_lt : GAS_PER_BLOB * max.toNat < 2 ^ 64 := by decide
  /-- The update fraction is positive, so the exponential never divides by 0. -/
  baseFeeUpdateFraction_pos : 0 < baseFeeUpdateFraction := by decide
  deriving Repr, DecidableEq

/-- The bound of a blob schedule that three numbers break. -/
inductive BlobScheduleError where
  /-- The target is above the maximum. -/
  | targetAboveMax
  /-- The maximum is 0. -/
  | maxZero
  /-- The blob gas of the maximum reaches `2^64`. -/
  | maxBlobGasOverflow
  /-- The update fraction is 0. -/
  | fractionZero
  deriving DecidableEq, Repr

/-- The blob schedule of three numbers, or the first of its bounds that they break. -/
def BlobSchedule.ofNat (target max baseFeeUpdateFraction : Nat) :
    Except BlobScheduleError BlobSchedule :=
  -- Refuse the first bound broken, in the order of the fields of a schedule.
  if h₁ : max < target then .error .targetAboveMax else
  if h₂ : max = 0 then .error .maxZero else
  if h₃ : 2 ^ 64 ≤ GAS_PER_BLOB * max then .error .maxBlobGasOverflow else
  if h₄ : baseFeeUpdateFraction = 0 then .error .fractionZero else
  -- The four bounds, as the fields of a schedule state them.
  have target_le_max : target ≤ max := Nat.le_of_not_lt h₁
  have max_pos : 0 < max := Nat.pos_of_ne_zero h₂
  have maxBlobGas_lt : GAS_PER_BLOB * max < 2 ^ 64 := Nat.lt_of_not_le h₃
  have fraction_pos : 0 < baseFeeUpdateFraction := Nat.pos_of_ne_zero h₄
  -- The maximum is below `2^64`, since `2^17 * max` already is.
  have hmax : max < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left max (by decide)) maxBlobGas_lt
  -- So the maximum keeps its value in 64 bits.
  have toNat_max : (UInt64.ofNat max).toNat = max := UInt64.toNat_ofNat_of_lt' hmax
  -- The target is at most the maximum, so it keeps its value too.
  have toNat_target : (UInt64.ofNat target).toNat = target :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt target_le_max hmax)
  .ok {
    -- Both counts become 64-bit integers without loss.
    target := .ofNat target
    max := .ofNat max
    -- The update fraction stays unbounded.
    baseFeeUpdateFraction
    -- Each bound on the 64-bit counts is the checked bound on the numbers.
    target_le_max := by rw [UInt64.le_iff_toNat_le, toNat_target, toNat_max]; exact target_le_max
    max_pos := by rw [UInt64.lt_iff_toNat_lt, toNat_max]; exact max_pos
    maxBlobGas_lt := by rw [toNat_max]; exact maxBlobGas_lt
    baseFeeUpdateFraction_pos := fraction_pos }

/-- `2^64`: the bound that readers impose on activation block numbers and timestamps.

The fork identifier of [EIP-2124][eip-2124] and [EIP-6122][eip-6122] holds each as a `uint64`.

So no fork identifier can encode an activation of `2^64` or more, as a passed or a next fork.

No EIP bounds a fork block or time itself, so the bound is EthLib's choice, in SOUNDNESS.md.

[eip-2124]: https://eips.ethereum.org/EIPS/eip-2124#specification
[eip-6122]: https://eips.ethereum.org/EIPS/eip-6122#specification -/
abbrev ACTIVATION_BOUND : Nat := 2 ^ 64

/-- When a fork activates: by block or by time, as [EIP-6953][eip-6953] describes.

[eip-6953]: https://eips.ethereum.org/EIPS/eip-6953#specification -/
inductive Activation where
  /-- Active from the block with this number on. -/
  | block (number : Nat)
  /-- Active in each block with a timestamp of at least this many seconds, from Shapella on. -/
  | time (timestamp : Nat)
  deriving DecidableEq, Repr

namespace Activation

/-- Whether a block, given its number and timestamp, has reached the activation. -/
def reached : Activation → (number timestamp : Nat) → Bool
  -- Reached by that block and every later one.
  | block n, number, _ => n ≤ number
  -- Reached by every block at or after that time.
  | time t, _, timestamp => t ≤ timestamp

/-- One activation comes no later than another along a chain.

Every fork by timestamp comes at or after every fork by block, by [EIP-6122][eip-6122].

[eip-6122]: https://eips.ethereum.org/EIPS/eip-6122#additional-rules -/
def le : Activation → Activation → Prop
  -- Two forks by block: the lower number comes first.
  | block m, block n => m ≤ n
  -- A fork by block comes no later than every fork by timestamp.
  | block _, time _ => True
  -- A fork by timestamp never comes before a fork by block.
  | time _, block _ => False
  -- Two forks by timestamp: the earlier time comes first.
  | time s, time t => s ≤ t

instance : LE Activation := ⟨le⟩

/-- The order of activations is decidable, case by case. -/
instance : (a b : Activation) → Decidable (a ≤ b)
  -- Two forks by block compare their numbers.
  | block m, block n => Nat.decLe m n
  -- A fork by block always comes no later.
  | block _, time _ => isTrue trivial
  -- A fork by timestamp never comes before a fork by block.
  | time _, block _ => isFalse id
  -- Two forks by timestamp compare their timestamps.
  | time s, time t => Nat.decLe s t

end Activation

/-- The configuration of an execution chain. -/
structure ChainConfig where
  /-- The 64-bit chain ID that a transaction signs, from EIP-155. -/
  chainId : UInt64
  /-- The deposit contract, whose logs give a block's deposit requests from Pectra on (EIP-6110). -/
  depositContractAddress : Address
  /-- Each fork with its activation, in timeline order.

  Consensus-only forks activate by epoch, so they are absent. -/
  activations : List (Fork × Activation)
  /-- The chain's own blob schedules of [EIP-7892][eip-7892], in order, each with its activation.

  Each carries its fork, if any, as [EIP-7840][eip-7840] keys it, so forks at one time stay apart.

  [eip-7840]: https://eips.ethereum.org/EIPS/eip-7840#specification
  [eip-7892]: https://eips.ethereum.org/EIPS/eip-7892#execution-layer-configuration -/
  blobSchedules : List (Option Fork × Activation × BlobSchedule) := []
  deriving DecidableEq, Repr

namespace ChainConfig

/-- The forks and blob schedules are listed in timeline order, as [EIP-6122][eip-6122] orders them.

[eip-6122]: https://eips.ethereum.org/EIPS/eip-6122#additional-rules
-/
def Ordered (config : ChainConfig) : Prop :=
  -- Each fork activates no earlier than the forks before it.
  --
  -- So Petersburg never activates before Constantinople, a case that EIP-1716 sets apart.
  config.activations.Pairwise (fun x y => x.1 < y.1 ∧ x.2 ≤ y.2) ∧
    -- Each blob schedule activates no earlier than the previous ones.
    config.blobSchedules.Pairwise fun x y => x.2.1 ≤ y.2.1

instance (config : ChainConfig) : Decidable config.Ordered :=
  inferInstanceAs (Decidable (List.Pairwise _ _ ∧ List.Pairwise _ _))

/-- Whether no fork by timestamp precedes a fork by block, as [EIP-6122][eip-6122] requires.

[eip-6122]: https://eips.ethereum.org/EIPS/eip-6122#additional-rules -/
def activationsOrdered (activations : List (Fork × Activation)) : Bool :=
  -- Check each fork by block, and let each fork by timestamp pass.
  activations.all fun (g, b) => !(b matches .block _) ||
    -- Every fork earlier than it in the timeline must be by block too.
    activations.all fun (f, a) => a matches .block _ || !decide (f < g)

/-- The latest fork whose activation the block has reached, or none.

Of two forks at one block the later wins, as [EIP-1716][eip-1716] requires for Petersburg.

[eip-1716]: https://eips.ethereum.org/EIPS/eip-1716 -/
def activeFork (config : ChainConfig) (number timestamp : Nat) : Option Fork :=
  -- Fold from the end, keeping the latest reached fork.
  config.activations.foldr (init := none) fun (fork, activation) later =>
    if activation.reached number timestamp then
      match later with
      -- A later reached fork wins, as Petersburg wins over Constantinople.
      | some other => if fork ≤ other then some other else some fork
      | none => some fork
    else later

/-- The last blob schedule in the list whose activation the block has reached, if any.

Without one, the block's fork uses the schedule of its EIPs. -/
def blobScheduleAt (config : ChainConfig) (number timestamp : Nat) : Option BlobSchedule :=
  -- Search from the end, so of two schedules at one block the later one holds.
  (config.blobSchedules.reverse.find? fun entry => entry.2.1.reached number timestamp).map
    (·.2.2)

/-- Ethereum mainnet, from Frontier to BPO2, with no blob schedule of its own.

Sources:

- [EIP-155][eip-155]: the chain ID.
- [EIP-6110][eip-6110]: the deposit contract.
- [EIP-6953][eip-6953-pow]: the blocks from Homestead to Gray Glacier.
- [EIP-3675][eip-3675] and [EIP-7643][eip-7643]: the block of Paris.
- [EIP-6953][eip-6953-pos]: the time of Shapella.
- The meta EIP of each later fork: EIP-7569, EIP-7600, EIP-7607, EIP-8134 and EIP-8135.

[eip-155]: https://eips.ethereum.org/EIPS/eip-155#list-of-chain-ids
[eip-6110]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-6110.md#configuration
[eip-6953-pow]: https://eips.ethereum.org/EIPS/eip-6953#proof-of-work-network-upgrades
[eip-3675]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3675.md#transition-block-validity
[eip-7643]: https://eips.ethereum.org/EIPS/eip-7643#pre-pos-root
[eip-6953-pos]: https://eips.ethereum.org/EIPS/eip-6953#post-merge-upgrades
-/
def mainnet : ChainConfig where
  -- EIP-155 lists chain ID 1 for mainnet.
  chainId := 1
  -- The deposit contract that EIP-6110 configures.
  depositContractAddress := #v[0x00, 0x00, 0x00, 0x00, 0x21, 0x9a, 0xb5, 0x40, 0x35, 0x6c, 0xbb,
    0x83, 0x9c, 0xbe, 0x05, 0x30, 0x3d, 0x77, 0x05, 0xfa]
  activations := [
    -- Frontier from genesis.
    (.frontier, .block 0),
    -- Homestead to Gray Glacier activate at the blocks of EIP-6953.
    (.homestead, .block 1150000),
    (.daoFork, .block 1920000),
    (.tangerineWhistle, .block 2463000),
    (.spuriousDragon, .block 2675000),
    (.byzantium, .block 4370000),
    -- Petersburg shares the block of Constantinople and takes precedence.
    (.constantinople, .block 7280000),
    (.petersburg, .block 7280000),
    (.istanbul, .block 9069000),
    (.muirGlacier, .block 9200000),
    (.berlin, .block 12244000),
    (.london, .block 12965000),
    (.arrowGlacier, .block 13773000),
    (.grayGlacier, .block 15050000),
    -- The first block whose parent reaches the terminal total difficulty of EIP-3675.
    (.paris, .block 15537394),
    -- Shapella activates at the time of EIP-6953.
    (.shapella, .time 1681338455),
    -- Each later fork activates at the time of its meta EIP.
    (.dencun, .time 1710338135),
    (.pectra, .time 1746612311),
    (.fusaka, .time 1764798551),
    (.bpo1, .time 1765290071),
    (.bpo2, .time 1767747671)]

/-- The Hoodi test network, from Frontier to Glamsterdam, with no blob schedule of its own.

Every value comes from its [genesis file][hoodi].

The Hoodi row of [EIP-7773][eip-7773] gives Glamsterdam no time, so the genesis file does.

Fusaka keeps the blob schedule of Pectra, and Glamsterdam that of BPO2.

[hoodi]: https://github.com/eth-clients/hoodi/blob/615af5e5c734f1515f1ee1b9f935220bb2601b50/metadata/genesis.json
[eip-7773]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7773.md#activation
-/
def hoodi : ChainConfig where
  chainId := 560048
  -- The same deposit contract as on mainnet.
  depositContractAddress := #v[0x00, 0x00, 0x00, 0x00, 0x21, 0x9a, 0xb5, 0x40, 0x35, 0x6c, 0xbb,
    0x83, 0x9c, 0xbe, 0x05, 0x30, 0x3d, 0x77, 0x05, 0xfa]
  activations := [
    -- Every fork up to London at block 0, without the DAO fork and the bomb delays.
    (.frontier, .block 0),
    (.homestead, .block 0),
    (.tangerineWhistle, .block 0),
    (.spuriousDragon, .block 0),
    (.byzantium, .block 0),
    (.constantinople, .block 0),
    (.petersburg, .block 0),
    (.istanbul, .block 0),
    (.berlin, .block 0),
    (.london, .block 0),
    -- The terminal total difficulty is 0, so Paris is at block 0 too.
    (.paris, .block 0),
    -- Shapella and Dencun at time 0, so Hoodi starts under Dencun.
    (.shapella, .time 0),
    (.dencun, .time 0),
    -- The same times as the meta EIPs EIP-7600 and EIP-7607, BPO1 and BPO2 included.
    (.pectra, .time 1742999832),
    (.fusaka, .time 1761677592),
    (.bpo1, .time 1762365720),
    (.bpo2, .time 1762955544),
    -- The genesis key `amsterdamTime`.
    (.glamsterdam, .time 1797361944)]

/-- The Sepolia test network, from Frontier to Glamsterdam, with no blob schedule of its own.

Each blob schedule of its genesis file is the one of its fork's EIPs.

Fusaka keeps the blob schedule of Pectra, and Glamsterdam that of BPO2.

Sources:

- The [genesis file][genesis]: the chain ID, the deposit contract, and each activation but Paris.
- The [consensus configuration][config]: the hash of the last proof-of-work block.
- The header with that hash, which the Python tests pin and check: the number of that block.
- [EIP-3675][eip-3675]: Paris activates at the block after the last proof-of-work block.
- The Sepolia rows of [EIP-7569][eip-7569] and [EIP-7600][eip-7600]: the times of Dencun and Pectra.
- The Sepolia rows of [EIP-7607][eip-7607] and [EIP-7773][eip-7773]: the times from Fusaka on.

[genesis]: https://github.com/eth-clients/sepolia/blob/7b1b9d9549787b6bbf538f943304c4cf84f7e39e/metadata/genesis.json
[config]: https://github.com/eth-clients/sepolia/blob/7b1b9d9549787b6bbf538f943304c4cf84f7e39e/metadata/config.yaml#L28
[eip-3675]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3675.md#transition-block-validity
[eip-7569]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7569.md#activation
[eip-7600]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7600.md#activation
[eip-7607]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-7607.md#activation
[eip-7773]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7773.md#activation
-/
def sepolia : ChainConfig where
  chainId := 11155111
  -- The deposit contract of the genesis file.
  depositContractAddress := #v[0x7f, 0x02, 0xc3, 0xe3, 0xc9, 0x8b, 0x13, 0x30, 0x55, 0xb8, 0xb3,
    0x48, 0xb2, 0xac, 0x62, 0x56, 0x69, 0xed, 0x29, 0x5d]
  activations := [
    -- Every fork up to London at block 0, without the DAO fork and the bomb delays.
    (.frontier, .block 0),
    (.homestead, .block 0),
    (.tangerineWhistle, .block 0),
    (.spuriousDragon, .block 0),
    (.byzantium, .block 0),
    (.constantinople, .block 0),
    (.petersburg, .block 0),
    (.istanbul, .block 0),
    (.berlin, .block 0),
    (.london, .block 0),
    -- The last proof-of-work block is 1450408, so Paris is at the next one.
    --
    -- The genesis file's merge netsplit block enters only the fork identifier.
    (.paris, .block 1450409),
    -- Each later fork at the time of the genesis file.
    (.shapella, .time 1677557088),
    (.dencun, .time 1706655072),
    (.pectra, .time 1741159776),
    (.fusaka, .time 1760427360),
    (.bpo1, .time 1761017184),
    (.bpo2, .time 1761607008),
    (.glamsterdam, .time 1791294816)]

end ChainConfig

end EthLib.Base
