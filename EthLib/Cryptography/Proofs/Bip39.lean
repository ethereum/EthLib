module

public import EthLib.Cryptography.Bip39
public import EthLib.Cryptography.Proofs.Hash.Pbkdf2
public import EthLib.Cryptography.Proofs.Unicode

/-!
# Proofs: BIP-39 seeds

A seed is 64 bytes, and it exists unless an input is too long for SHA-512.

The seed reads the sentence and the passphrase only through their NFKD forms.

The salt is the same whether NFKD is applied before or after the prefix.
-/

@[expose] public section

namespace EthLib.Cryptography.Bip39

/-- The prefix of the salt is ASCII, so NFKD leaves it in place. -/
theorem salt_eq (passphrase : String) :
    salt passphrase = (SALT_PREFIX ++ Unicode.nfkd passphrase).toUTF8 := by
  unfold salt
  rw [Unicode.nfkd_append_of_lt (by decide)]

/-- A seed exists exactly when the sentence and the salt are short enough for SHA-512.

The bounds are 2^125 bytes for the sentence, and 2^125 bytes for a block, the salt and the index.
-/
theorem seed_ok_iff {mnemonic passphrase : String} :
    (∃ s, seed mnemonic passphrase = .ok s) ↔
      (password mnemonic).size < 2 ^ 125 ∧ 128 + (salt passphrase).size + 4 < 2 ^ 125 := by
  unfold seed
  rw [Hash.Pbkdf2.pbkdf2Sha512_ok_iff]
  simp [ITERATIONS, SEED_SIZE, Hash.Pbkdf2.maxLength]

/-- Every seed has 64 bytes. -/
theorem seed_size {mnemonic passphrase : String} {s : ByteArray}
    (h : seed mnemonic passphrase = .ok s) : s.size = SEED_SIZE :=
  Hash.Pbkdf2.pbkdf2Sha512_size h

/-- Two sentences with one NFKD form, and two passphrases with one NFKD form, give one seed.

Compatibility equivalents, Unicode 16.0.0 definition D67, have one NFKD form, so one seed. -/
theorem seed_eq_of_nfkd_eq {mnemonic mnemonic' passphrase passphrase' : String}
    (sentences : Unicode.nfkd mnemonic = Unicode.nfkd mnemonic')
    (passphrases : Unicode.nfkd passphrase = Unicode.nfkd passphrase') :
    seed mnemonic passphrase = seed mnemonic' passphrase' := by
  unfold seed password
  rw [salt_eq, salt_eq, sentences, passphrases]

end EthLib.Cryptography.Bip39
