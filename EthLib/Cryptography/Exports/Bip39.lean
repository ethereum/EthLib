module

public import EthLib.Base.Exports.PyValue
public import EthLib.Cryptography.Bip39
public import EthLib.Cryptography.Exports.PasswordKdf

/-!
# Exports: BIP-39 seeds

The seed of a mnemonic sentence and a passphrase, for the Python bindings.

The sentence and the passphrase cross the boundary as Python strings.
-/

public section

namespace EthLib.Cryptography.Bip39.Exports

open EthLib.Exports (Result PyValue pyExport toResult)

/-- The 64-byte seed of a mnemonic sentence and a passphrase, BIP-39 "From mnemonic to seed". -/
@[export eth_bip39_seed]
def seedExport (args : PyValue) : Result PyValue :=
  pyExport (fun (mnemonic, passphrase) => toResult none (seed mnemonic passphrase)) args

end EthLib.Cryptography.Bip39.Exports
