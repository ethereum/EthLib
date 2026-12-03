module

public import EthLib.Base.Exports.PyValue
public import EthLib.Cryptography.Bip39
public import EthLib.Cryptography.Exports.PasswordKdf

/-!
# Exports: BIP-39 mnemonics and seeds

The sentence of an entropy, the entropy of a sentence and the seed, for the Python bindings.

The entropy crosses the boundary as Python bytes, and a sentence or a passphrase as a string.
-/

public section

namespace EthLib.Cryptography.Bip39.Exports

open EthLib.Exports (ExportError Result PyValue pyExport toResult)

/-- An error reaches Python with its code, and its message names the error. -/
instance : ExportError MnemonicError where
  code := MnemonicError.code
  message := fun e => s!"{repr e}"

/-- The sentence of an entropy, BIP-39 "Generating the mnemonic". -/
@[export eth_bip39_entropy_to_mnemonic]
def entropyToMnemonicExport (args : PyValue) : Result PyValue :=
  pyExport (fun entropy => toResult none (entropyToMnemonic entropy)) args

/-- The entropy of a sentence, with its words and its checksum checked. -/
@[export eth_bip39_mnemonic_to_entropy]
def mnemonicToEntropyExport (args : PyValue) : Result PyValue :=
  pyExport (fun mnemonic => toResult none (mnemonicToEntropy mnemonic)) args

/-- The 64-byte seed of a mnemonic sentence and a passphrase, BIP-39 "From mnemonic to seed". -/
@[export eth_bip39_seed]
def seedExport (args : PyValue) : Result PyValue :=
  pyExport (fun (mnemonic, passphrase) => toResult none (seed mnemonic passphrase)) args

end EthLib.Cryptography.Bip39.Exports
