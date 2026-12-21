module

public import EthLib.Base.ChainConfig.Basic

/-!
# `Base.ChainConfig.Networks`

The configurations of mainnet, Hoodi and Sepolia.
-/

@[expose] public section

namespace EthLib.Base

namespace ChainConfig

/-- Ethereum mainnet, from Frontier to Glamsterdam, with no blob schedule of its own.

The mainnet row of [EIP-7773][eip-7773] gives Glamsterdam no time, so the genesis file does.

Sources:

- [EIP-155][eip-155], §List of Chain ID's: the chain ID.
- [EIP-6110][eip-6110], §Configuration: the deposit contract.
- [EIP-6953][eip-6953-pow], §Proof-of-Work Network Upgrades: Homestead to Gray Glacier.
- [EIP-3675][eip-3675] and [EIP-7643][eip-7643]: the block of Paris.
- [EIP-6953][eip-6953-pos], §Post-Merge Upgrades: the time of Shapella.
- The meta EIP of each fork from Dencun to BPO2, in the section that gives its time:
  - [EIP-7569][eip-7569], [EIP-7600][eip-7600] and [EIP-7607][eip-7607], §Activation;
  - [EIP-8134][eip-8134], §BPO1 Parameters, and [EIP-8135][eip-8135], §BPO2 Parameters.
- The [genesis file][genesis]: the time of Glamsterdam, under the key `amsterdamTime`.

[eip-155]: https://eips.ethereum.org/EIPS/eip-155#list-of-chain-ids
[eip-6110]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-6110.md#configuration
[eip-6953-pow]: https://eips.ethereum.org/EIPS/eip-6953#proof-of-work-network-upgrades
[eip-3675]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3675.md#transition-block-validity
[eip-7643]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7643.md#pre-pos-root
[eip-6953-pos]: https://eips.ethereum.org/EIPS/eip-6953#post-merge-upgrades
[eip-7569]: https://eips.ethereum.org/EIPS/eip-7569#activation
[eip-7600]: https://eips.ethereum.org/EIPS/eip-7600#activation
[eip-7607]: https://eips.ethereum.org/EIPS/eip-7607#activation
[eip-8134]: https://eips.ethereum.org/EIPS/eip-8134#bpo1-parameters
[eip-8135]: https://eips.ethereum.org/EIPS/eip-8135#bpo2-parameters
[eip-7773]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7773.md#activation
[genesis]: https://github.com/eth-clients/mainnet/blob/3a84741ff96881da10c59bc120a3636a3a6a5ecc/metadata/genesis.json
-/
def mainnet : ChainConfig where
  -- EIP-155, §List of Chain ID's, lists chain ID 1 for mainnet.
  chainId := 1
  -- The deposit contract of EIP-6110, §Configuration.
  depositContractAddress := #v[0x00, 0x00, 0x00, 0x00, 0x21, 0x9a, 0xb5, 0x40, 0x35, 0x6c, 0xbb,
    0x83, 0x9c, 0xbe, 0x05, 0x30, 0x3d, 0x77, 0x05, 0xfa]
  activations := [
    -- Frontier from genesis.
    (.frontier, .block 0),
    -- Homestead to Gray Glacier: the blocks of EIP-6953, §Proof-of-Work Network Upgrades.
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
    -- Shapella activates at the time of EIP-6953, §Post-Merge Upgrades.
    (.shapella, .time 1681338455),
    -- Dencun to BPO2 activate at the times of their meta EIPs.
    --
    -- EIP-7569, EIP-7600 and EIP-7607 give them in §Activation.
    --
    -- EIP-8134 and EIP-8135 give them in §BPO1 Parameters and §BPO2 Parameters.
    (.dencun, .time 1710338135),
    (.pectra, .time 1746612311),
    (.fusaka, .time 1764798551),
    (.bpo1, .time 1765290071),
    (.bpo2, .time 1767747671),
    -- The genesis key `amsterdamTime`, the first second of epoch 505600.
    (.glamsterdam, .time 1800974423)]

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
[eip-3675]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-3675.md#transition-block-validity
[eip-7569]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7569.md#activation
[eip-7600]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7600.md#activation
[eip-7607]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7607.md#activation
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
