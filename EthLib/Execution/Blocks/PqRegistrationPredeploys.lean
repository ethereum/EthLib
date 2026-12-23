module

public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Execution.State.Root
public import EthLib.Execution.Blocks.SystemCall.Contracts

/-!
# `Blocks.PqRegistrationPredeploys`

The contracts of EIP-8483 as a chain installs them: their code and their state.

The runtime code comes from [sys-asm][sys-asm].

It matches EIP-8483 for the [validator][validator], [builder][builder] and [verifier][verifier].

The state of each contract is the one of [genesis-generator#359][gen] for [hegota-devnet-1][devnet].

[validator]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#bytecode
[builder]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#builder-contract-bytecode
[verifier]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8483.md#verifier-bytecode
[sys-asm]: https://github.com/ethereum/sys-asm/tree/38c6ece09e771256d8b7d6bef545c100f5d2a792/bytecode
[gen]: https://github.com/ethpandaops/ethereum-genesis-generator/pull/359
[devnet]: https://notes.ethereum.org/@ethpandaops/hegota-devnet-1
-/

@[expose] public section

namespace EthLib.Execution.Blocks.PqRegistrationPredeploys

open EthLib.Base
open EthLib.Execution.State (State)

/-- The runtime code of the contract of validators as one number: 570 bytes, big-endian.

It comes in 14 chunks of 40 bytes, then one chunk of 10 bytes. -/
def VALIDATOR_CODE_NUMBER : Nat :=
  0x3373fffffffffffffffffffffffffffffffffffffffe1461017a575f547fffffffffffffffffffff * 256 ^ 530 +
  0xffffffffffffffffffffffffffffffffffffffffffff14610236576601c6bf526340003661095a14 * 256 ^ 490 +
  0x606b573660801461012457366102365734610236575f5260205ff35b341061023657603035156102 * 256 ^ 450 +
  0x36577f2fe199f0484c92004a7143682fc0a7d76126031eb8591245f6db46fed85894975f52466020 * 256 ^ 410 +
  0x5260585f60403760985f2060e45263de8f50a160e01b5f52606060045260c0602452610120604452 * 256 ^ 370 +
  0x602860645260286030608437602860c4526108d8610124526108d860826101443760205f610a245f * 256 ^ 330 +
  0x730435cdb9d078c10dd7bf49838f916c1a260c84835afa153d602018175f51600118176102365760 * 256 ^ 290 +
  0x803560f01c60f01b610133565b341061023657603035610236575f5b600354806005026004019133 * 256 ^ 250 +
  0x178255906001015f3581556001016020358155600101604035815560010160603590553360601b5f * 256 ^ 210 +
  0x5260825f60143760965fa0600101600355005b600354600254808203806104001161019157506104 * 256 ^ 170 +
  0x005b5f5b8181146101e4578281016005026004018160960281548060601b82528160940152601401 * 256 ^ 130 +
  0x81600101548152602001816002015481526020018160030154815260200190600401549052600101 * 256 ^ 90 +
  0x610193565b91018092146101f65790600255610201565b90505f6002555f6003555b3661020c575f * 256 ^ 50 +
  0x61022e565b7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5b5f * 256 ^ 10 +
  0x556096025ff35b5f5ffd

/-- The runtime code of the PQ registration contract of validators, 570 bytes.

Source: [sys-asm][code].

[code]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/bytecode/pq_validator_registrations/main.hex -/
def VALIDATOR_CODE : ByteArray := ⟨(ByteOrder.toBE 570 VALIDATOR_CODE_NUMBER).toArray⟩

/-- The runtime code of the contract of builders as one number: 504 bytes, big-endian.

It comes in 12 chunks of 40 bytes, then one chunk of 24 bytes. -/
def BUILDER_CODE_NUMBER : Nat :=
  0x3373fffffffffffffffffffffffffffffffffffffffe14610148575f547fffffffffffffffffffff * 256 ^ 464 +
  0xffffffffffffffffffffffffffffffffffffffffffff146101f4576601c6bf526340003661093014 * 256 ^ 424 +
  0x606357366101f457346101f4575f5260205ff35b34106101f4577f2fe199f0484c92004a7143682f * 256 ^ 384 +
  0xc0a7d76126031eb8591245f6db46fed85894975f524660205260585f60403760985f2060e45263de * 256 ^ 344 +
  0x8f50a160e01b5f52606060045260c0602452610120604452602860645260286030608437602860c4 * 256 ^ 304 +
  0x526108d8610124526108d860586101443760205f610a245f730435cdb9d078c10dd7bf49838f916c * 256 ^ 264 +
  0x1a260c84835afa153d602018175f51600118176101f457600354806004026004013381556001015f * 256 ^ 224 +
  0x358155600101602035815560010160403560401c60401b90553360601b5f5260585f601437606c5f * 256 ^ 184 +
  0xa0600101600355005b600354600254808203806104001161015f57506104005b5f5b8181146101a2 * 256 ^ 144 +
  0x5782810160040260040181606c02815460601b815260140181600101548152602001816002015481 * 256 ^ 104 +
  0x5260200190600301549052600101610161565b91018092146101b457906002556101bf565b90505f * 256 ^ 64 +
  0x6002555f6003555b366101ca575f6101ec565b7fffffffffffffffffffffffffffffffffffffffff * 256 ^ 24 +
  0xffffffffffffffffffffffff5b5f55606c025ff35b5f5ffd

/-- The runtime code of the PQ registration contract of builders, 504 bytes.

Source: [sys-asm][code].

[code]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/bytecode/pq_builder_registrations/main.hex -/
def BUILDER_CODE : ByteArray := ⟨(ByteOrder.toBE 504 BUILDER_CODE_NUMBER).toArray⟩

/-- The runtime code of the leanXMSS verifier as one number: 908 bytes, big-endian.

It comes in 22 chunks of 40 bytes, then one chunk of 28 bytes. -/
def LEANXMSS_VERIFIER_CODE_NUMBER : Nat :=
  0x346103885736606411610388575f3560e01c63de8f50a11861038857610a1c361061031157600435 * 256 ^ 868 +
  0x60601860243560c0181760443561012018176064356028181760c43560281817610124356108d818 * 256 ^ 828 +
  0x1760ac3560401c1761010c3560401c17610a1c3560c01c17610311576101443560e01c610148355f * 256 ^ 788 +
  0x526084358060145260601c60601b6098356028527e126c65616e584d53533a3136302d7631000000 * 256 ^ 748 +
  0x000000000000000000000000603c5260e435605052610104358260a01b1760705290607c5f208060 * 256 ^ 708 +
  0x601c7333333333333333333333333333333333333333338160021c81169116018060041c01730f0f * 256 ^ 668 +
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f16730101010101010101010101010101010101010101 * 256 ^ 628 +
  0x02600c1a60a018610380578160101c83178260f01b815f5280600260b01b17602052816050528060 * 256 ^ 588 +
  0x0160b01b176070528160a0528060c05261011052620100001760f0525f5f5b828160021c1a806001 * 256 ^ 548 +
  0x1c8116918361015c0135836040166101af57826080166101a357826040166101965760ca528060c5 * 256 ^ 508 +
  0x53603e60a0205b607a5280607553603e6050205b602a5280602553603e5f205b8461011a01526001 * 256 ^ 468 +
  0x01836101700135836010166101fc57826020166101f057826010166101e35760ca528060c553603e * 256 ^ 428 +
  0x60a0205b607a5280607553603e6050205b602a5280602553603e5f205b8461012e01526001018361 * 256 ^ 388 +
  0x0184013583600416610249578260081661023d57826004166102305760ca528060c553603e60a020 * 256 ^ 348 +
  0x5b607a5280607553603e6050205b602a5280602553603e5f205b8461014201526001018361019801 * 256 ^ 308 +
  0x3583600116610296578260021661028a578260011661027d5760ca528060c553603e60a0205b607a * 256 ^ 268 +
  0x5280607553603e6050205b602a5280602553603e5f205b8461015601526001019150509060500190 * 256 ^ 228 +
  0x8060501861015e5750505061066a60f0209162020000175f5260015b8160011c8060b01b8260d01b * 256 ^ 188 +
  0x17602052916001166014029283602a185291603e1882601402610788016014913760525f20916001 * 256 ^ 148 +
  0x01806021186102c35750506098351860601c155f5260205ff35b6004356024360381116103885760 * 256 ^ 108 +
  0x04018035906020013603811161038857602818602435602436038111610388576004018035906020 * 256 ^ 68 +
  0x01360381116103885760281817604435602436038111610388576004018035906020013603811161 * 256 ^ 28 +
  0x0388576108d8181761038057610388565b5f5f5260205ff35b5f5ffd

/-- The runtime code of the leanXMSS verifier that both contracts call, 908 bytes.

It answers `verify(bytes,bytes,bytes)` with the word 1 for a valid signature, else 0 or a revert.

Source: [sys-asm][code], which takes it from lean-xmss at `627950c6`.

[code]: https://github.com/ethereum/sys-asm/blob/38c6ece09e771256d8b7d6bef545c100f5d2a792/bytecode/lean-xmss/leanxmss.hex -/
def LEANXMSS_VERIFIER_CODE : ByteArray :=
  ⟨(ByteOrder.toBE 908 LEANXMSS_VERIFIER_CODE_NUMBER).toArray⟩

/-- A state with a deployed contract at `address`, which runs `code`.

It replaces the account and storage there with nonce 1, no ether, the code and no storage. -/
def install (address : Address) (code : ByteArray) (state : State) : State :=
  -- The code hash of an account is the Keccak-256 hash of its code.
  let codeHash := Cryptography.Hash.Keccak.keccak256 code
  -- The genesis generator gives each contract nonce 1, the nonce that EIP-161 gives a new contract.
  { accounts := state.accounts.insert address ⟨1, 0, codeHash⟩
    -- The constructors of EIP-8483 write no storage, so the inhibitor slot 0 reads 0: open.
    storage := state.storage.erase address
    code := state.code.insert codeHash code }

/-- A genesis allocation with the contracts of EIP-8483, as genesis-generator#359 installs them.

The leanXMSS verifier and the contracts of validators and of builders sit at their addresses. -/
def installAll (alloc : State) : State :=
  install BUILDER_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS BUILDER_CODE
    (install VALIDATOR_PQ_REGISTRATION_REQUEST_PREDEPLOY_ADDRESS VALIDATOR_CODE
      (install LEANXMSS_VERIFIER_ADDRESS LEANXMSS_VERIFIER_CODE alloc))

end EthLib.Execution.Blocks.PqRegistrationPredeploys
