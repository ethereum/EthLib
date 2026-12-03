module

public import EthLib.Cryptography.Hash.Pbkdf2
public import EthLib.Cryptography.Unicode

/-!
# BIP-39 seeds

[BIP-39, From mnemonic to seed][seed] turns a mnemonic sentence and a passphrase into a seed.

ERC-2333 recommends this seed as the input of its master key derivation.

Any sentence gives a seed, so the checksum and the word list are left out.

The inputs and the seed are secret, and EthLib makes no constant-time claim (SOUNDNESS.md A3).

[seed]: https://github.com/bitcoin/bips/blob/0d1b892ddb21c22def4af4541bfed7a2a3480e4a/bip-0039.mediawiki#from-mnemonic-to-seed
-/

@[expose] public section

namespace EthLib.Cryptography.Bip39

/-- The iteration count of PBKDF2, BIP-39 "From mnemonic to seed". -/
def ITERATIONS : Nat := 2048

/-- The size of the seed, 512 bits, in bytes, BIP-39 "From mnemonic to seed". -/
def SEED_SIZE : Nat := 64

/-- The prefix of the salt, before the passphrase, BIP-39 "From mnemonic to seed". -/
def SALT_PREFIX : String := "mnemonic"

/-- The password of PBKDF2: the sentence in UTF-8 NFKD. -/
def password (mnemonic : String) : ByteArray :=
  -- The NFKD form of the sentence, then its UTF-8 bytes.
  (Unicode.nfkd mnemonic).toUTF8

/-- The salt of PBKDF2: the prefix followed by the passphrase, in UTF-8 NFKD. -/
def salt (passphrase : String) : ByteArray :=
  -- The NFKD form of the prefix followed by the passphrase, then its UTF-8 bytes.
  --
  -- The prefix is ASCII, so this is also the prefix followed by the NFKD form of the passphrase.
  (Unicode.nfkd (SALT_PREFIX ++ passphrase)).toUTF8

/-- The seed of a mnemonic sentence and a passphrase, BIP-39 "From mnemonic to seed". -/
def seed (mnemonic passphrase : String) : Except Hash.Pbkdf2.Pbkdf2Error ByteArray :=
  -- An absent passphrase is the empty string.
  --
  -- PBKDF2 with HMAC-SHA512 as the pseudo-random function and 2048 iterations.
  --
  -- The derived key has 512 bits, 64 bytes.
  --
  -- It fails only on a sentence or a passphrase too long for SHA-512.
  Hash.Pbkdf2.pbkdf2Sha512 (password mnemonic) (salt passphrase) ITERATIONS SEED_SIZE

end EthLib.Cryptography.Bip39
