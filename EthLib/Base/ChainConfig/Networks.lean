module

public import EthLib.Base.ChainConfig.Basic

/-!
# `Base.ChainConfig.Networks`

The configurations of mainnet, Hoodi and Sepolia.
-/

@[expose] public section

namespace EthLib.Base

namespace ChainConfig

/-- Ethereum mainnet, from Frontier to BPO2, with no blob schedule of its own.

Sources:

- [EIP-155][eip-155]: the chain ID.
- [EIP-6110][eip-6110]: the deposit contract.
- [EIP-6953][eip-6953-pow]: the blocks from Homestead to Gray Glacier.
- [EIP-3675][eip-3675] and [EIP-7643][eip-7643]: the block of Paris.
- [EIP-6953][eip-6953-pos]: the time of Shapella.
- The meta EIP of each later fork: EIP-7569, EIP-7600, EIP-7607, EIP-8134 and EIP-8135.
- [EIP-8253][eip-8253-list]: the accounts whose nonce the provisional fork sets to 1.

[eip-155]: https://eips.ethereum.org/EIPS/eip-155#list-of-chain-ids
[eip-6110]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-6110.md#configuration
[eip-6953-pow]: https://eips.ethereum.org/EIPS/eip-6953#proof-of-work-network-upgrades
[eip-3675]: https://github.com/ethereum/EIPs/blob/46976b2a9bf99f727fb87dc8c809e3a3cdc6b445/EIPS/eip-3675.md#transition-block-validity
[eip-7643]: https://eips.ethereum.org/EIPS/eip-7643#pre-pos-root
[eip-6953-pos]: https://eips.ethereum.org/EIPS/eip-6953#post-merge-upgrades
[eip-8253-list]: https://github.com/ethereum/EIPs/blob/0cc66cb8a489925c5a56ff2df112cbcd1293c148/assets/eip-8253/targeted-accounts.json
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
  -- The 28 accounts of the mainnet list of EIP-8253, in the order of its file.
  zeroNonceStorageAccounts := [
    toAddressMasked (BitVec.ofNat 256 0xf468bcbc4a0bfdb06336e773382c5202e674db71),
    toAddressMasked (BitVec.ofNat 256 0xd8253352f6044cfe55bcc0748c3fa37b7df81f98),
    toAddressMasked (BitVec.ofNat 256 0x5983c6ac846dcf85fbbc4303f43eb91c379f79ae),
    toAddressMasked (BitVec.ofNat 256 0xde425ad4b8d2d9e0e12f65cbcd6d55f447b44083),
    toAddressMasked (BitVec.ofNat 256 0x50b1497068bae652df3562eb8ea7677ff84477fa),
    toAddressMasked (BitVec.ofNat 256 0x8398ff6c618e9515468c1c4b198d53666cbe8462),
    toAddressMasked (BitVec.ofNat 256 0x6f156dbf8ed30e53f7c9df73144e69f65cbb7e94),
    toAddressMasked (BitVec.ofNat 256 0x2c081ed1949d7dd9447f9d96e509befe576d4461),
    toAddressMasked (BitVec.ofNat 256 0xdb7c577b93baeb56dab50af4d6f86f99a06b96a2),
    toAddressMasked (BitVec.ofNat 256 0x14725085d004f1b10ee07234a4ab28c5ad2a7b9e),
    toAddressMasked (BitVec.ofNat 256 0xae3703584494ade958ad27ec2d289b7a67c19e90),
    toAddressMasked (BitVec.ofNat 256 0x7d6ae067de8d44ae1a08750e7d626d61a623c44a),
    toAddressMasked (BitVec.ofNat 256 0x4d149eb99bdeefc1f858f8fd22289c6beae99f2c),
    toAddressMasked (BitVec.ofNat 256 0x361d7a60b43587c7f6bba4f9fd9642747f65210a),
    toAddressMasked (BitVec.ofNat 256 0xb619f45637c39ca49a41ac64c11637a0a194455e),
    toAddressMasked (BitVec.ofNat 256 0x5071cb62aa170b7f66b26cae8004d90e6078bb1e),
    toAddressMasked (BitVec.ofNat 256 0xadd92e0650457c5db0c4c08cbf7ca580175d33d2),
    toAddressMasked (BitVec.ofNat 256 0x3311c08066580cb906a7287b6786e504c2ebd09f),
    toAddressMasked (BitVec.ofNat 256 0x02820e4bee488c40f7455fdca53125565148708f),
    toAddressMasked (BitVec.ofNat 256 0xe62dc49c92fa799033644d2a9afd7e3babe5a80a),
    toAddressMasked (BitVec.ofNat 256 0x5cc182fabfb81a056b6080d4200bc5150673d06f),
    toAddressMasked (BitVec.ofNat 256 0xf4a835ec1364809003de3925685f24cd360bdffe),
    toAddressMasked (BitVec.ofNat 256 0xfc4465f84b29a1f8794dc753f41bef1f4b025ed2),
    toAddressMasked (BitVec.ofNat 256 0x40490c9c468622d5c89646d6f3097f8eaf80c411),
    toAddressMasked (BitVec.ofNat 256 0xa21b22389bfc1cd6bc7ba19a4fc96adc3d0fe074),
    toAddressMasked (BitVec.ofNat 256 0x59ec0410867828e3b8c23dd8a29d9796ef523b17),
    toAddressMasked (BitVec.ofNat 256 0x19272418753b90d9a3e3efc8430b1612c55fcb3a),
    toAddressMasked (BitVec.ofNat 256 0xfee7707fa4b8c0a923a0e40399db3e7ce26069c6)]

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
