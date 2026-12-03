module

public import EthLib.Base.ByteOrder
public import EthLib.Cryptography.Bip39.Wordlist
public import EthLib.Cryptography.Hash.Pbkdf2
public import EthLib.Cryptography.Unicode

/-!
# BIP-39 mnemonics and seeds

[BIP-39, Generating the mnemonic][generate] writes entropy as English words with a checksum.

[BIP-39, From mnemonic to seed][seed] turns a sentence and a passphrase into a seed.

ERC-2333 recommends this seed as the input of its master key derivation.

The seed checks neither the checksum nor the words of the sentence.

The inputs and the outputs are secret, and EthLib makes no constant-time claim (SOUNDNESS.md A3).

[generate]: https://github.com/bitcoin/bips/blob/0d1b892ddb21c22def4af4541bfed7a2a3480e4a/bip-0039.mediawiki#generating-the-mnemonic
[seed]: https://github.com/bitcoin/bips/blob/0d1b892ddb21c22def4af4541bfed7a2a3480e4a/bip-0039.mediawiki#from-mnemonic-to-seed
-/

@[expose] public section

namespace EthLib.Cryptography.Bip39

open Base.ByteOrder (ofBE toBE)

/-- The bits of one word, BIP-39 "Generating the mnemonic": a word indexes a list of 2048. -/
def WORD_BITS : Nat := 11

/-- Whether BIP-39 allows `bits` bits of entropy: a multiple of 32 from 128 to 256. -/
def validEntropyBits (bits : Nat) : Bool :=
  bits % 32 == 0 && 128 ≤ bits && bits ≤ 256

/-- The length CS of the checksum of `bits` bits of entropy, BIP-39 "Generating the mnemonic". -/
def checksumBits (bits : Nat) : Nat := bits / 32

/-- The number of words MS for `bits` bits of entropy, BIP-39 "Generating the mnemonic". -/
def wordCount (bits : Nat) : Nat := (bits + checksumBits bits) / WORD_BITS

/-- The checksum of the entropy, as a number: the first ENT / 32 bits of its SHA-256 hash.

From 1024 bytes on, ENT / 32 is at least 256, and the checksum is the whole hash. -/
def checksum (entropy : ByteArray) : Nat :=
  -- The hash has 256 bits, read most significant first.
  --
  -- Its first CS bits are its value shifted right by 256 - CS bits.
  ofBE (Hash.sha256 entropy).toList /
    2 ^ (8 * Hash.Sha256.DIGEST_SIZE_BYTES - checksumBits (8 * entropy.size))

/-- The `count` low digits of `value` in base 2048, the most significant first. -/
def indices (count value : Nat) : List Nat :=
  -- Digit `k` from the right holds bits `11 k` to `11 k + 10`.
  (List.range count).reverse.map fun k => value / 2 ^ (WORD_BITS * k) % 2 ^ WORD_BITS

/-- The number whose digits in base 2048 these are, the most significant first. -/
def ofIndices (digits : List Nat) : Nat :=
  digits.foldl (fun acc i => 2 ^ WORD_BITS * acc + i) 0

/-- The `count` words that write `value` in base 2048, one English word per digit. -/
def wordsOf (count value : Nat) : List String :=
  -- Every digit is below 2048, so the empty default is never read.
  (indices count value).map fun i => Wordlist.english.getD i ""

/-- The sentence of a list of words: the words, separated by single spaces. -/
def sentence (words : List String) : String := " ".intercalate words

/-- The words of a sentence: the runs of characters between single spaces.

Two spaces in a row, and a space at either end, give an empty word.

The words are not normalized, so only the exact words of the English list are found. -/
def words (mnemonic : String) : List String :=
  (mnemonic.toList.splitOn ' ').map String.ofList

/-- An entropy or a sentence that BIP-39 does not allow, with the facts that show it. -/
inductive MnemonicError where
  /-- The entropy has `bits` bits, but BIP-39 takes a multiple of 32 from 128 to 256. -/
  | entropyLength (bits : Nat)
  /-- The sentence has `count` words, but BIP-39 writes 12, 15, 18, 21 or 24. -/
  | wordCount (count : Nat)
  /-- The word at `position`, from 0, is not in the English list. -/
  | unknownWord (position : Nat)
  /-- The last CS bits of the sentence are not the checksum of its entropy. -/
  | checksum
deriving DecidableEq, Repr

/-- The stable code of an error, one per constructor, for the C exports.

The code ignores the arguments of the constructor, which the message carries.

A new constructor takes a new code, so that each code keeps its meaning. -/
def MnemonicError.code : MnemonicError → UInt32
  | .entropyLength _ => 1
  | .wordCount _ => 2
  | .unknownWord _ => 3
  | .checksum => 4

/-- The index of a word in the English list, or an error that names its position. -/
def wordIndex (entry : String × Nat) : Except MnemonicError Nat :=
  match Wordlist.english.idxOf? entry.1 with
  | some i => .ok i
  | none => .error (.unknownWord entry.2)

/-- The words of the entropy, BIP-39 "Generating the mnemonic". -/
def entropyToWords (entropy : ByteArray) : Except MnemonicError (List String) := do
  -- ENT is the length of the entropy in bits.
  let bits := 8 * entropy.size
  unless validEntropyBits bits do throw (.entropyLength bits)
  -- The checksum goes after the entropy.
  --
  -- The ENT + CS bits split into groups of 11, each the index of a word.
  return wordsOf (wordCount bits) (ofBE entropy.toList * 2 ^ checksumBits bits + checksum entropy)

/-- The sentence of the entropy, BIP-39 "Generating the mnemonic". -/
def entropyToMnemonic (entropy : ByteArray) : Except MnemonicError String :=
  sentence <$> entropyToWords entropy

/-- The entropy of a list of words, after checking its length, its words and its checksum. -/
def wordsToEntropy (words : List String) : Except MnemonicError ByteArray := do
  let count := words.length
  -- ENT + CS = 33 ENT / 32 bits fill MS words of 11 bits, so ENT = 32 MS / 3.
  let bits := 32 * count / 3
  unless count % 3 == 0 && validEntropyBits bits do throw (.wordCount count)
  -- Each word gives its index in the English list.
  let digits ← words.zipIdx.mapM wordIndex
  let value := ofIndices digits
  let cs := checksumBits bits
  -- The first ENT bits are the entropy, and the last CS bits its checksum.
  let entropy : ByteArray := ⟨(toBE (bits / 8) (value / 2 ^ cs)).toArray⟩
  unless value % 2 ^ cs == checksum entropy do throw .checksum
  return entropy

/-- The entropy of a sentence, after checking its word count, its words and its checksum.

It reverses BIP-39 "Generating the mnemonic".

BIP-39 "From mnemonic to seed" requires software to warn of a wrong checksum; this rejects it. -/
def mnemonicToEntropy (mnemonic : String) : Except MnemonicError ByteArray :=
  wordsToEntropy (words mnemonic)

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
