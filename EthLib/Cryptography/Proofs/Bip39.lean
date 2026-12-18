module

public import Batteries.Data.List.Lemmas
public import EthLib.Base.Proofs.ByteList
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Base.Proofs.Bytes
public import EthLib.Cryptography.Bip39
public import EthLib.Cryptography.Proofs.Hash.Pbkdf2
public import EthLib.Cryptography.Proofs.Hash.Sha256
public import EthLib.Cryptography.Proofs.Unicode
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: BIP-39 mnemonics and seeds

A sentence of entropy has (ENT + CS) / 11 words, and reading it back gives the entropy.

Every accepted sentence is the sentence of its entropy, so a wrong checksum is rejected.

A seed is 64 bytes, and it exists unless an input is too long for SHA-512.

The seed reads the sentence and the passphrase only through their NFKD forms.

The salt is the same whether NFKD is applied before or after the prefix.
-/

@[expose] public section

namespace EthLib.Cryptography.Bip39

open Base.ByteOrder (ofBE toBE)

/-! ## The English list -/

/-- The English list has 2048 words, one for each index of 11 bits. -/
theorem size_english : Wordlist.english.size = 2 ^ WORD_BITS := by
  decide +kernel

/-- Each word of the English list is below the next one. -/
theorem english_isChain : List.IsChain (· < ·) Wordlist.english.toList := by
  -- The kernel compares the characters, since the order of strings is that of their characters.
  have h : List.IsChain (fun a b : String => a.toList < b.toList) Wordlist.english.toList := by
    decide +kernel
  simpa only [String.toList_lt_toList_iff] using h

/-- No word of the English list holds a space. -/
theorem space_not_mem_english : ∀ w ∈ Wordlist.english.toList, ' ' ∉ w.toList := by
  have h : Wordlist.english.toList.all (fun w => !w.toList.contains ' ') = true := by
    decide +kernel
  intro w hw hs
  have := List.all_eq_true.mp h w hw
  simp_all

/-- The words of the English list are in increasing order, so no word appears twice. -/
theorem english_pairwise : Wordlist.english.toList.Pairwise (· < ·) := by
  have : Trans (α := String) (· < ·) (· < ·) (· < ·) := ⟨Std.lt_trans⟩
  exact List.isChain_iff_pairwise.mp english_isChain

/-- In a strictly increasing array, the index of the element at `i` is `i`. -/
private theorem idxOf?_getElem_of_pairwise {xs : Array String}
    (increasing : xs.toList.Pairwise (· < ·)) {i : Nat} (hi : i < xs.size) :
    xs.idxOf? xs[i] = some i := by
  cases xs with
  | mk l =>
    simp only [List.size_toArray, List.getElem_toArray, List.idxOf?_toArray] at hi ⊢
    rw [List.idxOf?_eq_some_iff]
    refine ⟨hi, rfl, fun j hj same => ?_⟩
    have lt := List.pairwise_iff_getElem.mp increasing j i (Nat.lt_trans hj hi) hi hj
    rw [same] at lt
    exact Std.lt_irrefl lt

/-- The index of word `i` of the English list is `i`. -/
theorem idxOf?_english {i : Nat} (hi : i < 2 ^ WORD_BITS) :
    Wordlist.english.idxOf? (Wordlist.english.getD i "") = some i := by
  rw [← size_english] at hi
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact idxOf?_getElem_of_pairwise english_pairwise hi

/-! ## Digits in base 2048 -/

/-- Reading the digits after `acc` shifts `acc` past them and keeps the low bits of the value. -/
theorem foldl_indices (count value acc : Nat) :
    (indices count value).foldl (fun acc i => 2 ^ WORD_BITS * acc + i) acc =
      acc * 2 ^ (WORD_BITS * count) + value % 2 ^ (WORD_BITS * count) := by
  induction count generalizing acc with
  | zero => simp [indices, Nat.mod_one]
  | succ count ih =>
    -- The most significant digit comes first, then the `count` digits below it.
    have split : indices (count + 1) value =
        (value / 2 ^ (WORD_BITS * count) % 2 ^ WORD_BITS) :: indices count value := by
      simp [indices, List.range_succ]
    rw [split, List.foldl_cons, ih, Nat.mul_succ, Nat.pow_add, Nat.mod_mul]
    generalize 2 ^ (WORD_BITS * count) = a
    generalize 2 ^ WORD_BITS = b
    simp only [Nat.add_mul]
    ac_nf

/-- The digits of a value read back as its `11 count` low bits. -/
theorem ofIndices_indices (count value : Nat) :
    ofIndices (indices count value) = value % 2 ^ (WORD_BITS * count) := by
  simp [ofIndices, foldl_indices]

/-- There are `count` digits. -/
@[simp] theorem length_indices (count value : Nat) : (indices count value).length = count := by
  simp [indices]

/-- Every digit is below 2048. -/
theorem lt_of_mem_indices {count value i : Nat} (h : i ∈ indices count value) :
    i < 2 ^ WORD_BITS := by
  simp only [indices, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-! ## Words and sentences -/

/-- Looking up the words of digits below 2048, from any position, gives the digits back. -/
theorem mapM_wordIndex {digits : List Nat} (h : ∀ i ∈ digits, i < 2 ^ WORD_BITS) (start : Nat) :
    ((digits.map fun i => Wordlist.english.getD i "").zipIdx start).mapM wordIndex =
      Except.ok digits := by
  induction digits generalizing start with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, List.zipIdx_cons, List.mapM_cons, wordIndex, idxOf?_english h.1]
    rw [ih h.2]
    rfl

/-- The words of a sentence of words without spaces are those words. -/
theorem words_sentence {ws : List String} (nonempty : ws ≠ [])
    (spaces : ∀ w ∈ ws, ' ' ∉ w.toList) : words (sentence ws) = ws := by
  unfold words sentence
  rw [String.toList_intercalate]
  have space : " ".toList = [' '] := rfl
  rw [space, List.splitOn_intercalate]
  · simp
  · simpa using spaces
  · simpa using nonempty

/-- The words of the sentence of some digits are those words, since no word holds a space. -/
theorem words_sentence_wordsOf {count : Nat} (value : Nat) (positive : 0 < count) :
    words (sentence (wordsOf count value)) = wordsOf count value := by
  apply words_sentence
  · rw [← List.length_pos_iff]
    simpa [wordsOf] using positive
  · intro w hw
    simp only [wordsOf, List.mem_map] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    have lt := lt_of_mem_indices hi
    rw [← size_english] at lt
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt, Option.getD_some]
    exact space_not_mem_english _ (Array.getElem_mem_toList lt)

/-! ## Entropy and checksum -/

/-- The checksum has CS bits. -/
theorem checksum_lt (entropy : ByteArray) :
    checksum entropy < 2 ^ checksumBits (8 * entropy.size) := by
  unfold checksum
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  -- The hash reads as a number below `256 ^ 32 = 2 ^ 256`.
  have lt := Base.ByteOrder.ofBE_lt (Hash.sha256 entropy).toList
  have len : (Hash.sha256 entropy).toList.length = 32 := by
    simp [Base.toList_eq_data_toList, Hash.sha256]
  rw [len, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at lt
  refine Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) ?_)
  simp only [Hash.Sha256.DIGEST_SIZE_BYTES]
  omega

/-- Valid entropy followed by CS bits reads back as the entropy when they are its checksum.

Any other CS bits are rejected for their checksum. -/
theorem wordsToEntropy_wordsOf {entropy : ByteArray} {c : Nat}
    (valid : validEntropyBits (8 * entropy.size))
    (small : c < 2 ^ checksumBits (8 * entropy.size)) :
    wordsToEntropy (wordsOf (wordCount (8 * entropy.size))
        (ofBE entropy.toList * 2 ^ checksumBits (8 * entropy.size) + c)) =
      if c = checksum entropy then .ok entropy else .error .checksum := by
  -- The lengths: 12 to 24 words of 11 bits hold ENT + CS bits, and ENT = 32 MS / 3.
  have bounds := valid
  simp only [validEntropyBits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at bounds
  have count_mod : wordCount (8 * entropy.size) % 3 = 0 := by
    unfold wordCount checksumBits WORD_BITS; omega
  have count_bits : 32 * wordCount (8 * entropy.size) / 3 = 8 * entropy.size := by
    unfold wordCount checksumBits WORD_BITS; omega
  have word_bits : WORD_BITS * wordCount (8 * entropy.size) =
      8 * entropy.size + checksumBits (8 * entropy.size) := by
    unfold wordCount checksumBits WORD_BITS; omega
  generalize hcs : checksumBits (8 * entropy.size) = cs at *
  -- The value fits in the words.
  have entropy_lt : ofBE entropy.toList < 2 ^ (8 * entropy.size) := by
    have := Base.ByteOrder.ofBE_lt entropy.toList
    rwa [Base.length_toList_eq_size, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul] at this
  have value_lt :
      ofBE entropy.toList * 2 ^ cs + c < 2 ^ (WORD_BITS * wordCount (8 * entropy.size)) := by
    rw [word_bits, Nat.pow_add]
    have below : ofBE entropy.toList * 2 ^ cs + c < (ofBE entropy.toList + 1) * 2 ^ cs := by
      rw [Nat.succ_mul]; omega
    have room : (ofBE entropy.toList + 1) * 2 ^ cs ≤ 2 ^ (8 * entropy.size) * 2 ^ cs :=
      Nat.mul_le_mul_right _ entropy_lt
    omega
  have len : ((indices (wordCount (8 * entropy.size)) (ofBE entropy.toList * 2 ^ cs + c)).map
      fun i => Wordlist.english.getD i "").length = wordCount (8 * entropy.size) := by
    simp
  unfold wordsToEntropy wordsOf
  simp only [len, count_mod, count_bits, valid, hcs]
  simp only [mapM_wordIndex (fun _ h => lt_of_mem_indices h)]
  -- The first ENT bits are the entropy, and the last CS bits are `c`.
  have high : (ofBE entropy.toList * 2 ^ cs + c) / 2 ^ cs = ofBE entropy.toList := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt small,
      Nat.zero_add]
  have low : (ofBE entropy.toList * 2 ^ cs + c) % 2 ^ cs = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
  have same : ∀ l : List String, l.length = wordCount (8 * entropy.size) →
      ({ data := (toBE (32 * l.length / 3 / 8) (ofBE entropy.toList)).toArray } : ByteArray) =
        entropy := by
    intro l hl
    rw [hl, count_bits]
    apply Base.byteArray_eq_of_toList
    rw [List.toList_toArray, ← Base.toList_eq_data_toList]
    exact Base.ByteOrder.toList_toBE_ofBE_of_length (by rw [Base.length_toList_eq_size]; omega)
  have digits : ∀ {β} (f : List Nat → Except MnemonicError β),
      (Except.ok (indices (wordCount (8 * entropy.size)) (ofBE entropy.toList * 2 ^ cs + c)) >>= f)
        = f (indices (wordCount (8 * entropy.size)) (ofBE entropy.toList * 2 ^ cs + c)) :=
    fun _ => rfl
  simp only [digits, ofIndices_indices, Nat.mod_eq_of_lt value_lt, high, low]
  rw [same _ len]
  by_cases hc : c = checksum entropy <;> simp [hc] <;> rfl

/-! ## Generating and reading back a mnemonic -/

/-- The words of an entropy exist only for the lengths BIP-39 allows. -/
theorem validEntropyBits_of_entropyToWords {entropy : ByteArray} {ws : List String}
    (h : entropyToWords entropy = .ok ws) : validEntropyBits (8 * entropy.size) := by
  unfold entropyToWords at h
  by_cases valid : validEntropyBits (8 * entropy.size) <;> simp_all
  cases h

/-- The words of an entropy, when they exist: those of its value followed by its checksum. -/
theorem entropyToWords_eq {entropy : ByteArray} {ws : List String}
    (h : entropyToWords entropy = .ok ws) :
    ws = wordsOf (wordCount (8 * entropy.size))
      (ofBE entropy.toList * 2 ^ checksumBits (8 * entropy.size) + checksum entropy) := by
  have valid := validEntropyBits_of_entropyToWords h
  unfold entropyToWords at h
  simp only [valid] at h
  exact (Except.ok.inj h).symm

/-- The words of an entropy exist exactly when BIP-39 allows its length. -/
theorem entropyToWords_ok_iff (entropy : ByteArray) :
    (∃ ws, entropyToWords entropy = .ok ws) ↔ validEntropyBits (8 * entropy.size) := by
  refine ⟨fun ⟨_, h⟩ => validEntropyBits_of_entropyToWords h, fun valid => ⟨wordsOf (wordCount
    (8 * entropy.size)) (ofBE entropy.toList * 2 ^ checksumBits (8 * entropy.size) +
      checksum entropy), ?_⟩⟩
  unfold entropyToWords
  simp [valid]
  rfl

/-- A sentence has MS = (ENT + CS) / 11 words, BIP-39 "Generating the mnemonic". -/
theorem length_entropyToWords {entropy : ByteArray} {ws : List String}
    (h : entropyToWords entropy = .ok ws) :
    ws.length = (8 * entropy.size + checksumBits (8 * entropy.size)) / 11 := by
  rw [entropyToWords_eq h]
  simp [wordsOf, wordCount, WORD_BITS]

/-- The sentence of an entropy exists exactly when BIP-39 allows its length. -/
theorem entropyToMnemonic_ok_iff (entropy : ByteArray) :
    (∃ m, entropyToMnemonic entropy = .ok m) ↔ validEntropyBits (8 * entropy.size) := by
  rw [← entropyToWords_ok_iff]
  unfold entropyToMnemonic
  cases entropyToWords entropy <;> simp [Functor.map, Except.map]

/-- Reading back the sentence of an entropy gives the entropy. -/
theorem mnemonicToEntropy_entropyToMnemonic {entropy : ByteArray} {mnemonic : String}
    (h : entropyToMnemonic entropy = .ok mnemonic) : mnemonicToEntropy mnemonic = .ok entropy := by
  unfold entropyToMnemonic at h
  cases hw : entropyToWords entropy with
  | error e => simp [hw, Functor.map, Except.map] at h
  | ok ws =>
    simp only [hw, Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    have valid := validEntropyBits_of_entropyToWords hw
    rw [entropyToWords_eq hw]
    have bounds := valid
    simp only [validEntropyBits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at bounds
    unfold mnemonicToEntropy
    rw [words_sentence_wordsOf _ (by unfold wordCount checksumBits WORD_BITS; omega),
      wordsToEntropy_wordsOf valid (checksum_lt entropy),
      ite_eq_left_iff.mpr (fun no => absurd rfl no)]

/-- A sentence of entropy of a valid length with a wrong checksum is rejected. -/
theorem mnemonicToEntropy_of_ne_checksum {entropy : ByteArray} {c : Nat}
    (valid : validEntropyBits (8 * entropy.size))
    (small : c < 2 ^ checksumBits (8 * entropy.size)) (wrong : c ≠ checksum entropy) :
    mnemonicToEntropy (sentence (wordsOf (wordCount (8 * entropy.size))
        (ofBE entropy.toList * 2 ^ checksumBits (8 * entropy.size) + c))) = .error .checksum := by
  have bounds := valid
  simp only [validEntropyBits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at bounds
  unfold mnemonicToEntropy
  rw [words_sentence_wordsOf _ (by unfold wordCount checksumBits WORD_BITS; omega),
    wordsToEntropy_wordsOf valid small, ite_eq_right_iff.mpr (fun yes => absurd yes wrong)]

/-- The sentence of an entropy with one checksum bit flipped is rejected. -/
theorem mnemonicToEntropy_flip {entropy : ByteArray} (valid : validEntropyBits (8 * entropy.size))
    {j : Nat} (bit : j < checksumBits (8 * entropy.size)) :
    mnemonicToEntropy (sentence (wordsOf (wordCount (8 * entropy.size))
        (ofBE entropy.toList * 2 ^ checksumBits (8 * entropy.size) +
          (checksum entropy ^^^ 2 ^ j)))) = .error .checksum := by
  apply mnemonicToEntropy_of_ne_checksum valid
  · exact Nat.xor_lt_two_pow (checksum_lt entropy) (Nat.pow_lt_pow_right (by omega) bit)
  · intro same
    -- The checksum, XOR the flipped checksum, is the flipped bit, which is not zero.
    have flipped := congrArg (fun x => checksum entropy ^^^ x) same
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at flipped
    exact Nat.ne_of_gt (Nat.two_pow_pos j) flipped

/-! ## Every accepted sentence -/

/-- Reading digits after `acc` shifts `acc` past them, in front of the value of the digits. -/
theorem foldl_ofIndices (digits : List Nat) (acc : Nat) :
    digits.foldl (fun acc i => 2 ^ WORD_BITS * acc + i) acc =
      acc * 2 ^ (WORD_BITS * digits.length) + ofIndices digits := by
  induction digits generalizing acc with
  | nil => simp [ofIndices]
  | cons d rest ih =>
    simp only [ofIndices, List.foldl_cons] at ih ⊢
    rw [ih, ih (2 ^ WORD_BITS * 0 + d), List.length_cons, Nat.mul_succ, Nat.pow_add]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul]
    ac_nf

/-- The first digit counts `2048 ^ n` for the `n` digits after it. -/
theorem ofIndices_cons (d : Nat) (rest : List Nat) :
    ofIndices (d :: rest) = d * 2 ^ (WORD_BITS * rest.length) + ofIndices rest := by
  have := foldl_ofIndices rest (2 ^ WORD_BITS * 0 + d)
  simpa [ofIndices] using this

/-- The value of `n` digits below 2048 is below `2048 ^ n`. -/
theorem ofIndices_lt {digits : List Nat} (h : ∀ d ∈ digits, d < 2 ^ WORD_BITS) :
    ofIndices digits < 2 ^ (WORD_BITS * digits.length) := by
  induction digits with
  | nil => simp [ofIndices]
  | cons d rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [ofIndices_cons, List.length_cons, Nat.mul_succ, Nat.pow_add]
    have low := ih h.2
    have below : d * 2 ^ (WORD_BITS * rest.length) + ofIndices rest <
        (d + 1) * 2 ^ (WORD_BITS * rest.length) := by
      rw [Nat.succ_mul]; omega
    have room : (d + 1) * 2 ^ (WORD_BITS * rest.length) ≤
        2 ^ WORD_BITS * 2 ^ (WORD_BITS * rest.length) :=
      Nat.mul_le_mul_right _ h.1
    rw [Nat.mul_comm (2 ^ (WORD_BITS * rest.length))]
    omega

/-- A multiple of `2048 ^ n` leaves the `n` low digits unchanged. -/
theorem indices_mul_add (count a r : Nat) :
    indices count (a * 2 ^ (WORD_BITS * count) + r) = indices count r := by
  unfold indices
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_reverse, List.mem_range] at hk
  -- `2048 ^ count` is `2048 ^ k` times `2048 ^ (count - k)`, and `count - k` is at least 1.
  obtain ⟨m, rfl⟩ : ∃ m, count = k + (m + 1) := ⟨count - k - 1, by omega⟩
  rw [Nat.mul_add, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm a, Nat.mul_assoc,
    Nat.mul_comm (2 ^ (WORD_BITS * k)), Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.mul_succ, Nat.pow_add, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]

/-- Digits below 2048 are the digits of their value. -/
theorem indices_ofIndices {digits : List Nat} (h : ∀ d ∈ digits, d < 2 ^ WORD_BITS) :
    indices digits.length (ofIndices digits) = digits := by
  induction digits with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have split : indices (rest.length + 1) (ofIndices (d :: rest)) =
        (ofIndices (d :: rest) / 2 ^ (WORD_BITS * rest.length) % 2 ^ WORD_BITS) ::
          indices rest.length (ofIndices (d :: rest)) := by
      simp [indices, List.range_succ]
    rw [List.length_cons, split, ofIndices_cons, indices_mul_add, ih h.2,
      Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (ofIndices_lt h.2), Nat.zero_add, Nat.mod_eq_of_lt h.1]

/-- The index that the English list gives a word holds that word, below 2048. -/
theorem getD_of_idxOf?_english {word : String} {i : Nat}
    (h : Wordlist.english.idxOf? word = some i) :
    i < 2 ^ WORD_BITS ∧ Wordlist.english.getD i "" = word := by
  rw [← Array.toArray_toList (xs := Wordlist.english), List.idxOf?_toArray,
    List.idxOf?_eq_some_iff] at h
  obtain ⟨lt, same, -⟩ := h
  rw [Array.length_toList, size_english] at lt
  refine ⟨lt, ?_⟩
  rw [← size_english] at lt
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem lt, Option.getD_some, ← same,
    Array.getElem_toList]

/-- The indices of words that the English list finds give those words back, below 2048. -/
theorem mapM_wordIndex_ok {ws : List String} {digits : List Nat} {start : Nat}
    (h : (ws.zipIdx start).mapM wordIndex = .ok digits) :
    ws = digits.map (fun i => Wordlist.english.getD i "") ∧ ∀ d ∈ digits, d < 2 ^ WORD_BITS := by
  induction ws generalizing digits start with
  | nil =>
    cases h
    simp
  | cons w rest ih =>
    simp only [List.zipIdx_cons, List.mapM_cons] at h
    cases found : Wordlist.english.idxOf? w with
    | none => simp [wordIndex, found, bind, Except.bind] at h
    | some i =>
      simp only [wordIndex, found] at h
      cases tail : (rest.zipIdx (start + 1)).mapM wordIndex with
      | error e => simp [tail, bind, Except.bind] at h
      | ok more =>
        simp only [tail, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨lt, word⟩ := getD_of_idxOf?_english found
        obtain ⟨rest_eq, small⟩ := ih tail
        refine ⟨by rw [List.map_cons, word, ← rest_eq], ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨lt, small⟩

/-- Joining the words of a sentence by spaces gives the sentence back. -/
theorem sentence_words (mnemonic : String) : sentence (words mnemonic) = mnemonic := by
  apply String.toList_injective
  unfold sentence words
  rw [String.toList_intercalate]
  have space : " ".toList = [' '] := rfl
  simp only [space, List.map_map, Function.comp_def, String.toList_ofList, List.map_id']
  exact List.intercalate_splitOn ' '

/-- A sentence that reads back as an entropy is the sentence of that entropy.

So the accepted sentences are exactly the sentences of entropies of the lengths BIP-39 allows. -/
theorem entropyToMnemonic_of_mnemonicToEntropy {mnemonic : String} {entropy : ByteArray}
    (h : mnemonicToEntropy mnemonic = .ok entropy) : entropyToMnemonic entropy = .ok mnemonic := by
  unfold mnemonicToEntropy at h
  rw [← sentence_words mnemonic]
  generalize words mnemonic = ws at h
  unfold wordsToEntropy at h
  generalize hn : ws.length = n at h
  generalize hcs : checksumBits (32 * n / 3) = cs at h
  by_cases guard : (n % 3 == 0 && validEntropyBits (32 * n / 3)) = true
  · simp only [guard] at h
    cases hd : (ws.zipIdx.mapM wordIndex) with
    | error e => simp [hd, bind, Except.bind] at h
    | ok digits =>
      have bindOk : ∀ {β} (f : List Nat → Except MnemonicError β),
          (Except.ok digits >>= f) = f digits := fun _ => rfl
      simp only [hd, ite_true, bindOk] at h
      split at h
      · rename_i agree
        cases h
        -- The words are those of the digits, each below 2048.
        obtain ⟨rfl, small⟩ := mapM_wordIndex_ok hd
        simp only [List.length_map] at hn
        have bounds := guard
        simp only [validEntropyBits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at bounds
        have word_bits : WORD_BITS * n = 32 * n / 3 + cs := by
          rw [← hcs]; unfold checksumBits WORD_BITS; omega
        -- The value of the digits fits in ENT + CS bits.
        have value_lt : ofIndices digits < 2 ^ (32 * n / 3) * 2 ^ cs := by
          rw [← Nat.pow_add, ← word_bits, ← hn]
          exact ofIndices_lt small
        have high_lt : ofIndices digits / 2 ^ cs < 256 ^ (32 * n / 3 / 8) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), show (256 : Nat) = 2 ^ 8 from rfl,
            ← Nat.pow_mul, show 8 * (32 * n / 3 / 8) = 32 * n / 3 by omega]
          exact value_lt
        unfold entropyToMnemonic entropyToWords
        simp only [hcs] at agree ⊢
        generalize hE : ({ data := (toBE (32 * n / 3 / 8) (ofIndices digits / 2 ^ cs)).toArray } :
          ByteArray) = E at agree ⊢
        -- The entropy has ENT bits, and reads as the high bits of the value.
        have size : 8 * E.size = 32 * n / 3 := by
          have := Base.ByteOrder.length_toList_toBE (32 * n / 3 / 8) (ofIndices digits / 2 ^ cs)
          rw [← hE]
          simp only [ByteArray.size, Array.size_eq_length_toList, Vector.toList_toArray] at this ⊢
          rw [this]; omega
        have read : ofBE E.toList = ofIndices digits / 2 ^ cs := by
          rw [← hE, Base.toList_eq_data_toList]
          exact Base.ByteOrder.ofBE_toBE_of_lt high_lt
        have valid : validEntropyBits (8 * E.size) = true := by
          rw [size]; exact ((Bool.and_eq_true _ _).mp guard).2
        simp only [size, hcs, read, ← beq_iff_eq.mp agree, Nat.div_add_mod']
        -- The sentence has `n` words again, and they are the words of the digits.
        have count : wordCount (32 * n / 3) = n := by
          unfold wordCount checksumBits WORD_BITS; omega
        simp only [((Bool.and_eq_true _ _).mp guard).2, ↓reduceIte]
        rw [count, wordsOf, ← hn, indices_ofIndices small]
        rfl
      · cases h
  · simp [guard] at h
    cases h

/-! ## Seeds -/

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

/-- Two errors with one code come from one constructor. -/
theorem _root_.EthLib.Cryptography.Bip39.MnemonicError.code_injective
    (e₁ e₂ : EthLib.Cryptography.Bip39.MnemonicError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective EthLib.Cryptography.Bip39.MnemonicError.code

end EthLib.Cryptography.Bip39
