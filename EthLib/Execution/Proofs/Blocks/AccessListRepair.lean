module

public import EthLib.Execution.Proofs.Blocks.AccessListNonces
public import EthLib.Execution.Proofs.Blocks.ApplyAccessList

/-!
# Proofs: the access lists of a run of blocks repair every field that they write

A field that no list writes must be right before, and some slots have a condition on their account.

After a reorganization, EthLib takes one field as the state entry that a node fetches again.

The lists of the new fork then give each field its value at the new pivot.

Source for the lists: [EIP-7928, Recording Semantics by Change Type][eip7928].

Source for the update: [EIP-8189, Synchronization Algorithm][eip8189].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#recording-semantics-by-change-type
[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- Two states have the same value of a field.

A code counts by its hash, and an address with no account reads as the empty account. -/
def StateField.Same (state other : State) (field : StateField) : Prop :=
  let account (state : State) (address : Address) : Account :=
    (state.getAccountOptional address).getD EMPTY_ACCOUNT
  match field with
  | .nonce address => (account state address).nonce = (account other address).nonce
  | .balance address => (account state address).balance = (account other address).balance
  | .code address => (account state address).codeHash = (account other address).codeHash
  | .slot address key => state.getStorage address key = other.getStorage address key

/-- What is enough at the account of a slot, so that no list of a run deletes a word there.

A list can leave an account empty in `state`, which deletes the account with its storage.

From Dencun, no body builds a list with a nonce of 0, so a nonce above 0 in `state` is enough.

A contract from before the run fails the condition if `state` lacks its account. -/
def KeepsSlot (before state : State) (address : Address) (key : Bytes32) : Prop :=
  let old := (before.getAccountOptional address).getD EMPTY_ACCOUNT
  let held := (state.getAccountOptional address).getD EMPTY_ACCOUNT
  -- An account with a nonce above 0 in `state` needs nothing more.
  held.nonce = 0 →
    -- An account with nonce 0 there had nonce 0 before the run too.
    old.nonce = 0 ∧
      -- If it had a code before the run, it has one in `state`.
      (old.codeHash ≠ EMPTY_CODE_HASH → held.codeHash ≠ EMPTY_CODE_HASH) ∧
      -- If it had none, the slot held 0, or the account has a balance in `state`.
      (old.codeHash = EMPTY_CODE_HASH → before.getStorage address key = 0 ∨ held.balance ≠ 0)

/-! ## One list, as facts on lists and states -/

/-- The account at an address, or the empty account. -/
private abbrev read (state : State) (address : Address) : Account :=
  (state.getAccountOptional address).getD EMPTY_ACCOUNT

/-- What the list that a block builds says of the states before and after the block. -/
private structure Rebuilds (bal : BlockAccessList) (pre post : State) : Prop where
  /-- No two entries have one address. -/
  addresses : (bal.map (·.address)).Nodup
  /-- No two records of an entry have one slot. -/
  slots : ∀ changes ∈ bal, (changes.storageChanges.map (·.slot)).Nodup
  /-- The list gives each balance, nonce, code hash and word after the block. -/
  rebuilt : ∀ address,
    (read post address).balance = bal.balanceAfter address (read pre address).balance ∧
    (read post address).nonce = bal.nonceAfter address (read pre address).nonce ∧
    (read post address).codeHash = bal.codeHashAfter address (read pre address).codeHash ∧
    ∀ key, post.getStorage address key = bal.storageAfter address key (pre.getStorage address key)
  /-- The list holds no nonce of 0. -/
  positive : ∀ address base, bal.nonceAfter address base = 0 → ¬bal.writes (.nonce address)
  /-- An account left with nonce 0 and no code had both, and each word is 0 or as before. -/
  plain : ∀ address, (read post address).nonce = 0 →
    (read post address).codeHash = EMPTY_CODE_HASH →
      (read pre address).nonce = 0 ∧ (read pre address).codeHash = EMPTY_CODE_HASH ∧
        ∀ key, post.getStorage address key = 0 ∨
          post.getStorage address key = pre.getStorage address key
  /-- No empty or absent account holds a word other than 0 after the block. -/
  noStorage : ∀ address, read post address = EMPTY_ACCOUNT → ∀ key, post.getStorage address key = 0

/-- Some changes give one value on every base, and equal bases give equal values. -/
private theorem after_congr {α β γ : Type} {entry : Option α} {changes : α → List β} {value : β → γ}
    {base base' : γ}
    -- The entry holds a change, or the two bases are equal.
    (reason : (entry.any fun e => !(changes e).isEmpty) ∨ base = base') :
    ((entry.bind fun e => (changes e).getLast?).map value).getD base =
      ((entry.bind fun e => (changes e).getLast?).map value).getD base' := by
  rcases reason with filled | rfl
  · cases entry with
    | none => simp at filled
    | some e => cases found : changes e <;> simp_all [List.getLast?_cons]
  · rfl

/-- With no change, the value is the base. -/
private theorem after_of_silent {α β γ : Type} {entry : Option α} {changes : α → List β}
    {value : β → γ} {base : γ}
    -- The entry holds no change.
    (silent : ¬(entry.any fun e => !(changes e).isEmpty)) :
    ((entry.bind fun e => (changes e).getLast?).map value).getD base = base := by
  cases entry with
  | none => rfl
  | some e => cases found : changes e <;> simp_all

/-- A field that the list of a block does not write is the same before and after the block. -/
private theorem Rebuilds.same_of_silent {bal : BlockAccessList} {pre post : State}
    (h : Rebuilds bal pre post) {field : StateField} (silent : ¬bal.writes field) :
    field.Same post pre := by
  cases field with
  | nonce address => exact (h.rebuilt address).2.1.trans (after_of_silent silent)
  | balance address => exact (h.rebuilt address).1.trans (after_of_silent silent)
  | code address => exact (h.rebuilt address).2.2.1.trans (after_of_silent silent)
  | slot address key => exact ((h.rebuilt address).2.2.2 key).trans (after_of_silent silent)

/-- The list of a block keeps the condition on the account of a slot. -/
private theorem Rebuilds.keepsSlot {bal : BlockAccessList} {pre post state : State}
    -- The list is that of a block from `pre` to `post`.
    (h : Rebuilds bal pre post)
    -- The account of the slot meets the condition in `state`, from `pre`.
    {address : Address} {key : Bytes32} (held : KeepsSlot pre state address key) :
    -- After the list, it meets the condition from `post`.
    KeepsSlot post (applyAccessList state bal) address key := by
  intro zero
  rw [getD_getAccountOptional_applyAccessList h.addresses] at zero ⊢
  dsimp only at zero ⊢
  -- The list holds no nonce of 0, so it leaves the nonce of the account as it was.
  have silent := h.positive address _ zero
  obtain ⟨old, coded, bare⟩ := held ((after_of_silent silent).symm.trans zero)
  have nonce : (read post address).nonce = 0 :=
    (h.same_of_silent (field := .nonce address) silent).trans old
  refine ⟨nonce, fun code none => ?_,
    fun (code : (read post address).codeHash = EMPTY_CODE_HASH) => ?_⟩
  · -- The list writes the code, which is then the same in both states, or leaves it in both.
    by_cases writes : bal.writes (.code address)
    · exact code ((h.rebuilt address).2.2.1.trans ((after_congr (.inl writes)).trans none))
    · exact coded (fun gone => code
        ((h.same_of_silent (field := .code address) writes).trans gone))
        ((after_of_silent writes).symm.trans none)
  · obtain ⟨-, bareBefore, words⟩ := h.plain address nonce code
    refine Classical.or_iff_not_imp_left.mpr fun word poor => ?_
    -- An account with a word is not empty, so it holds a balance after the block.
    have rich : (read post address).balance ≠ 0 := fun poor => by
      refine word (h.noStorage address ?_ key)
      generalize read post address = account at nonce code poor
      cases account
      simp_all [EMPTY_ACCOUNT]
    by_cases writes : bal.writes (.balance address)
    · exact rich ((h.rebuilt address).1.trans ((after_congr (.inl writes)).trans poor))
    · exact (bare bareBefore).resolve_left ((words key).resolve_left word ▸ word)
        ((after_of_silent writes).symm.trans poor)

/-- After the list of a block, a field is right if the list writes it, or if it was right before. -/
private theorem Rebuilds.same_applyAccessList {bal : BlockAccessList} {pre post state : State}
    -- The list is that of a block from `pre` to `post`.
    (h : Rebuilds bal pre post)
    -- The list writes the field, or `state` holds its value in `pre`.
    {field : StateField} (reason : bal.writes field ∨ field.Same state pre)
    -- If the field is a slot at an address that the list names, its account keeps the slot.
    (held : ∀ address key, field = .slot address key → address ∈ bal.map (·.address) →
      KeepsSlot pre state address key) :
    -- After the list, the field has its value in `post`.
    field.Same (applyAccessList state bal) post := by
  have now := getD_getAccountOptional_applyAccessList (state := state) h.addresses
  cases field with
  | nonce address =>
    simp only [StateField.Same, now]
    exact (after_congr reason).trans (h.rebuilt address).2.1.symm
  | balance address =>
    simp only [StateField.Same, now]
    exact (after_congr reason).trans (h.rebuilt address).1.symm
  | code address =>
    simp only [StateField.Same, now]
    exact (after_congr reason).trans (h.rebuilt address).2.2.1.symm
  | slot address key =>
    have word := getStorage_applyAccessList (state := state) h.addresses h.slots address key
    simp only [StateField.Same]
    split at word
    · -- The list empties the account in `state`, so the word is 0 after the block too.
      rename_i deleted
      obtain ⟨changes, found, empty⟩ := Option.map_eq_some_iff.mp deleted
      have named : address ∈ bal.map (·.address) := List.mem_map.mpr
        ⟨changes, List.mem_of_find?_eq_some found, by simpa using List.find?_some found⟩
      have gone : read (applyAccessList state bal) address = EMPTY_ACCOUNT := by
        refine (now address).trans (Eq.trans ?_ empty)
        simp only [BlockAccessList.nonceAfter, BlockAccessList.balanceAfter,
          BlockAccessList.codeHashAfter, found, Option.bind_some, AccountChanges.accountAfter,
          valueAfter]
        cases changes.nonceChanges.getLast? <;> cases changes.balanceChanges.getLast? <;>
          cases changes.codeChanges.getLast? <;> rfl
      obtain ⟨-, coded, bare⟩ :=
        h.keepsSlot (held address key rfl named) (congrArg (·.nonce) gone)
      rw [word, (bare (Classical.byContradiction fun some => coded some
        (congrArg (·.codeHash) gone))).resolve_right fun rich => rich (congrArg (·.balance) gone)]
    · exact word.trans ((after_congr reason).trans ((h.rebuilt address).2.2.2 key).symm)

/-! ## The lists of a run, as facts on lists and states -/

/-- Each list, in order, rebuilds the next state from the one before. -/
private inductive RebuiltBy : State → List BlockAccessList → State → Prop
  | nil (state : State) : RebuiltBy state [] state
  | cons {pre post last : State} {bal : BlockAccessList} {bals : List BlockAccessList}
      (step : Rebuilds bal pre post) (tail : RebuiltBy post bals last) :
      RebuiltBy pre (bal :: bals) last

/-- The lists of a run repair every field that they write, on lists and states alone. -/
private theorem RebuiltBy.same_foldl_applyAccessList {before after state : State}
    -- The lists are those of a run from `before` to `after`.
    {bals : List BlockAccessList} (h : RebuiltBy before bals after)
    -- If no list writes the field, `state` holds its value in `before`.
    {field : StateField} (kept : (∀ bal ∈ bals, ¬bal.writes field) → field.Same state before)
    -- If the field is a slot at an address that a list names, its account keeps the slot.
    (held : ∀ address key, field = .slot address key →
      (∃ bal ∈ bals, address ∈ bal.map (·.address)) → KeepsSlot before state address key) :
    -- After the lists, the field has its value in `after`.
    field.Same (bals.foldl applyAccessList state) after := by
  induction h generalizing state with
  | nil => exact kept nofun
  | @cons _ _ _ bal _ step _ ih =>
    refine ih (fun silent => step.same_applyAccessList ?_ fun address key eq named =>
        held address key eq ⟨bal, List.mem_cons_self, named⟩)
      fun address key eq ⟨other, member, named⟩ =>
        step.keepsSlot (held address key eq ⟨other, .tail _ member, named⟩)
    by_cases writes : bal.writes field
    · exact .inl writes
    · exact .inr (kept (List.forall_mem_cons.mpr ⟨writes, silent⟩))

/-- Two equalities of one field compose. -/
private theorem StateField.Same.trans {a b c : State} {field : StateField} (hab : field.Same a b)
    (hbc : field.Same b c) : field.Same a c := by
  cases field <;> exact Eq.trans hab hbc

/-- A field that no list of a run writes is the same before and after the run. -/
private theorem RebuiltBy.same_of_silent {before after : State} {bals : List BlockAccessList}
    -- The lists are those of a run from `before` to `after`.
    (h : RebuiltBy before bals after)
    -- No list writes the field.
    {field : StateField} (silent : ∀ bal ∈ bals, ¬bal.writes field) :
    -- The field has one value in both states.
    field.Same after before := by
  induction h with
  | nil => cases field <;> rfl
  | cons step _ ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp silent
    exact (ih rest).trans (step.same_of_silent first)

/-! ## The lists of a run of blocks -/

/-- The lists of a run rebuild each state from the one before, or a list collides. -/
private theorem ChainRunTo.rebuiltBy {chain last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} {bals : List BlockAccessList}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo chain blocks last)
    -- Assumed before the run, as on mainnet: no empty or absent account holds a nonzero word.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Assumed there too: each code read has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- Assumed there too: no account with nonce 0 has the code hash of a delegation indicator.
    (hdelegations : DelegationHashesHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each block is from Glamsterdam or later, and has one list, with the hash in its header.
    (hbals : List.Forall₂ (fun bal entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash bal = .ok (entry.2.header.blockAccessListHash hFork)) bals blocks)
    -- Each block is before Hegotá, whose delegations need indicators apart from codes.
    (hlate : ∀ entry ∈ blocks, entry.1 < .hegota)
    -- Assumed of each block: a wiped account had a nonzero nonce, a code or no storage before it.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo chain (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header
            none before.verifiers) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address) :
    -- Case 1: each list rebuilds the state after its block from the state before it.
    RebuiltBy chain.state bals last.state ∨
      -- Case 2: take a position `i` of the run, with the block `block`.
      ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        bals[i]? = some bal ∧
        -- The blocks before it lead from the first chain to `before`.
        ChainRunTo chain (blocks.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal := by
  induction run generalizing bals with
  | nil => cases hbals; exact .inl (.nil _)
  | @cons chain _ _ _ post _ checkSeal transition tail ih =>
    cases hbals with
    | cons listed rest =>
      obtain ⟨hFork, hbal⟩ := listed
      have paris := Nat.le_trans (by decide : Fork.paris ≤ .glamsterdam) hFork
      have dencun := Nat.le_trans (by decide : Fork.dencun ≤ .glamsterdam) hFork
      -- Before Hegotá, the premises of Hegotá hold, and a delegation is ruled out by its hash.
      have late := hlate _ List.mem_cons_self
      have early := Nat.not_le_of_lt late
      have nonempty : Fork.hegota ≤ _ → IndicatorsNotEmpty := fun hf => absurd hf early
      have ready : RebuildReady _ _ _ :=
        .start hcode ⟨fun _ => hdelegations, fun hf => absurd hf early⟩
      obtain ⟨hashes, output, hhashes, hbody, hhash, rebuilt⟩ :=
        stateTransition_rebuild_of_wipeAllowed hFork (fun hf => absurd hf early) nonempty
          ready.code ready.delegations (hwipes 0 _ _ _ rfl (.nil _)) transition
      rcases BlockAccessList.hash_binding hbal hhash with
        rfl | ⟨bytes, built, hbytes, hbuilt, hcollide⟩
      · have empties := emptyAccountsHoldNoStorage_stateTransition paris noStorage nonempty
          transition
        have checked := check_build_itemCount .glamsterdam output.body.accessListBuilder
        have next := rebuildReady_stateTransition dencun late ready transition
        rcases ih empties next.code (next.delegations.1 late) rest
          (fun entry member => hlate entry (List.mem_cons_of_mem _ member))
          (fun i fork block before found first =>
            hwipes (i + 1) fork block before found (.cons checkSeal transition first)) with
          tail | ⟨i, _, _, _, _, found, given, first, collided⟩
        · refine .inl (.cons
            { addresses := BlockAccessList.nodup_addresses_of_check checked
              slots := fun changes member => BlockAccessList.nodup_slots_of_checkAccount
                (((BlockAccessList.check_eq_ok_iff _ _ _).mp checked).1 changes member)
              rebuilt
              positive := fun address base zero writes => ?_
              plain := fun address nonce code => ?_
              noStorage := fun address empty => empties address ?_ } tail)
          · -- The last nonce of an entry is in the list, so it is not 0.
            obtain ⟨changes, found, filled⟩ := (Option.any_eq_true ..).mp writes
            have some : changes.nonceChanges ≠ [] := by simpa using filled
            refine nonce_ne_zero_of_mem_build dencun hbody (List.mem_of_find?_eq_some found)
              (List.getLast_mem some) ?_
            simpa [BlockAccessList.nonceAfter, BlockAccessList.entry?, found,
              List.getLast?_eq_some_getLast some] using zero
          · -- The block added no nonce and no code that it then took away.
            have none : ¬HasNonceOrCode (.ofBlock ⟨post, ∅, ∅, ∅, ∅⟩) address :=
              not_hasNonceOrCode_iff.mpr ⟨nonce, code⟩
            have before := not_hasNonceOrCode_iff.mp
              (mt (hasNonceOrCode_stateTransition dencun late ready transition) none)
            refine ⟨before.1, before.2, fun key => ?_⟩
            rcases keptOrWiped_stateTransition dencun late ready transition none with kept | wiped
            · exact .inr (congrFun kept key)
            · exact .inl (congrFun wiped key)
          · exact ⟨congrArg (·.nonce) empty, congrArg (·.codeHash) empty,
              congrArg (·.balance) empty⟩
        · exact .inr ⟨i + 1, _, _, _, _, found, given, .cons checkSeal transition first, collided⟩
      · exact .inr ⟨0, _, _, _, _, rfl, rfl, .nil _, hashes, output, bytes, built, hhashes, hbody,
          hbytes, hbuilt, hcollide⟩

/-- From Glamsterdam, the lists of a run repair every field that they write.

The blocks of the run come before Hegotá.

A field that no list writes must hold its value from before the run.

A slot at an address that a list names has a condition on its account too.

After the lists, in block order, the field holds its value after the run, or a list collides. -/
theorem ChainRunTo.same_foldl_applyAccessList
    -- The chains before and after the run, its blocks, their lists, a state and a field.
    {chain last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {bals : List BlockAccessList} {state : State} {field : StateField}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo chain blocks last)
    -- The next three are assumed of the state before the run, as on mainnet.
    --
    -- No empty or absent account there holds a word of storage other than 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Each code read there has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationHashesHaveNonce (.ofBlock
      { preState := chain.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each block is from Glamsterdam or later, and has one list, with the hash in its header.
    (hbals : List.Forall₂ (fun bal entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash bal = .ok (entry.2.header.blockAccessListHash hFork)) bals blocks)
    -- Each block is before Hegotá, whose delegations need indicators apart from codes.
    (hlate : ∀ entry ∈ blocks, entry.1 < .hegota)
    -- Assumed of each block: a wiped account had a nonzero nonce, a code or no storage before it.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo chain (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header
            none before.verifiers) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- If no list writes the field, `state` holds its value from before the run.
    (kept : (∀ bal ∈ bals, ¬bal.writes field) → field.Same state chain.state)
    -- Take a slot at an address that some list names.
    --
    -- Its account in `state` keeps the slot, so no list deletes a word there.
    (held : ∀ address key, field = .slot address key →
      (∃ bal ∈ bals, address ∈ bal.map (·.address)) → KeepsSlot chain.state state address key) :
    -- Case 1: after the lists, the field has its value after the run.
    field.Same (bals.foldl applyAccessList state) last.state ∨
      -- Case 2: take a position `i` of the run, with the block `block`.
      ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        bals[i]? = some bal ∧
        -- The blocks before it lead from the first chain to `before`.
        ChainRunTo chain (blocks.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal :=
  (run.rebuiltBy noStorage hcode hdelegations hbals hlate hwipes).imp_left fun lists =>
    lists.same_foldl_applyAccessList kept held

/-! ## A reorganization past the pivot block -/

/-- A field that the fetch rule names is written by some list of the old fork. -/
private theorem exists_writes_of_needsFetch {old new : List BlockAccessList} {field : StateField}
    (needed : needsFetch old new field) : ∃ bal ∈ old, bal.writes field := by
  simp only [needsFetch, Bool.and_eq_true, List.any_eq_true] at needed
  exact needed.1

/-- The entry that a list of the old fork has for an address is an entry of the old fork. -/
private theorem mem_flatten_of_find? {old : List BlockAccessList} {bal : BlockAccessList}
    {address : Address} {changes : AccountChanges} (member : bal ∈ old)
    (found : bal.find? (·.address = address) = some changes) :
    changes ∈ old.flatten ∧ changes.address = address :=
  ⟨List.mem_flatten.mpr ⟨bal, member, List.mem_of_find?_eq_some found⟩,
    by simpa using List.find?_some found⟩

/-- An account is in the result exactly when the fetch rule names its nonce, balance or code. -/
theorem mem_fst_entriesToFetch_iff (old new : List BlockAccessList) (address : Address) :
    address ∈ (entriesToFetch old new).1 ↔
      needsFetch old new (.nonce address) ∨ needsFetch old new (.balance address) ∨
        needsFetch old new (.code address) := by
  simp only [entriesToFetch, List.mem_eraseDups, List.mem_filter, List.any_cons, List.any_nil,
    Bool.or_false, Bool.or_eq_true]
  refine and_iff_right_of_imp fun needed => ?_
  rcases needed with needed | needed | needed
  all_goals
    obtain ⟨bal, member, writes⟩ := exists_writes_of_needsFetch needed
    obtain ⟨changes, found, -⟩ := (Option.any_eq_true _ _).mp writes
    exact List.mem_map.mpr ⟨changes, mem_flatten_of_find? member found⟩

/-- A slot is in the result exactly when the fetch rule names it. -/
theorem mem_snd_entriesToFetch_iff (old new : List BlockAccessList) (address : Address)
    (key : Bytes32) :
    (address, key) ∈ (entriesToFetch old new).2 ↔ needsFetch old new (.slot address key) := by
  simp only [entriesToFetch, List.mem_eraseDups, List.mem_filter]
  refine and_iff_right_of_imp fun needed => ?_
  obtain ⟨bal, member, writes⟩ := exists_writes_of_needsFetch needed
  obtain ⟨slotChanges, bound, -⟩ := (Option.any_eq_true _ _).mp writes
  obtain ⟨changes, found, held⟩ := Option.bind_eq_some_iff.mp bound
  obtain ⟨inOld, rfl⟩ := mem_flatten_of_find? member found
  -- The number of the key in the list gives back its 32 bytes.
  have same : slotChanges.slot = U256.fromBeBytes key := by simpa using List.find?_some held
  refine List.mem_flatMap.mpr ⟨changes, inOld,
    List.mem_map.mpr ⟨slotChanges, List.mem_of_find?_eq_some held, ?_⟩⟩
  rw [same, U256.toBeBytes_fromBeBytes]

/-- Each account in the result comes once. -/
theorem nodup_fst_entriesToFetch (old new : List BlockAccessList) :
    (entriesToFetch old new).1.Nodup :=
  (nodup_eraseDups _).filter _

/-- Each slot in the result comes once. -/
theorem nodup_snd_entriesToFetch (old new : List BlockAccessList) :
    (entriesToFetch old new).2.Nodup :=
  (nodup_eraseDups _).filter _

/-- From Glamsterdam, the lists of the new fork give a field its value at the new pivot.

The blocks of both forks come before Hegotá.

A field that none of them writes must come from the old pivot, the ancestor or the new pivot.

If it comes from the old pivot, the fetch rule of EthLib must not name it.

A slot at an address that a new list names has a condition on its account.

The only other case is a collision of a list. -/
theorem ChainRunTo.same_foldl_applyAccessList_of_reorg
    -- The common ancestor, the old pivot and the new one.
    {ancestor pivot last : BlockChain}
    -- The blocks of the old fork and of the new one, their lists, a state and a field.
    {oldBlocks blocks : List ((fork : Fork) × Block fork Transaction)}
    {oldBals bals : List BlockAccessList} {state : State} {field : StateField}
    -- The old fork is a run of blocks from the ancestor, which each pass their transition.
    (old : ChainRunTo ancestor oldBlocks pivot)
    -- The new fork is such a run too.
    (new : ChainRunTo ancestor blocks last)
    -- The next three are assumed of the state of the ancestor, as on mainnet.
    --
    -- No empty or absent account there holds a word of storage other than 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := ancestor.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Each code read there has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := ancestor.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationHashesHaveNonce (.ofBlock
      { preState := ancestor.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each block of the old fork is from Glamsterdam or later, with one list, hashed in its header.
    (hold : List.Forall₂ (fun bal entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash bal = .ok (entry.2.header.blockAccessListHash hFork)) oldBals oldBlocks)
    -- Each block of the new fork is from Glamsterdam or later, with one list, hashed in its header.
    (hbals : List.Forall₂ (fun bal entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash bal = .ok (entry.2.header.blockAccessListHash hFork)) bals blocks)
    -- Each block of both forks is before Hegotá, whose delegations need indicators apart.
    (hlate : ∀ run ∈ [oldBlocks, blocks], ∀ entry ∈ run, entry.1 < .hegota)
    -- Assumed of each block: a wiped account had a nonzero nonce, a code or no storage before it.
    (hwipes : ∀ run ∈ [oldBlocks, blocks], ∀ i fork (block : Block fork Transaction) before,
      run[i]? = some ⟨fork, block⟩ → ChainRunTo ancestor (run.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header
            none before.verifiers) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- Take a field that no list of the new fork writes.
    --
    -- `state` holds it from the old pivot, and the fetch rule of EthLib does not name it.
    (kept : (∀ bal ∈ bals, ¬bal.writes field) →
      field.Same state pivot.state ∧ needsFetch oldBals bals field = false ∨
        -- Or `state` holds it from the ancestor or from the new pivot, where a node fetches it.
        field.Same state ancestor.state ∨ field.Same state last.state)
    -- Take a slot at an address that some list of the new fork names.
    --
    -- Its account in `state` keeps the slot, so no list of the new fork deletes a word there.
    (held : ∀ address key, field = .slot address key →
      (∃ bal ∈ bals, address ∈ bal.map (·.address)) →
        KeepsSlot ancestor.state state address key) :
    -- Case 1: after the new lists, the field has its value at the new pivot.
    field.Same (bals.foldl applyAccessList state) last.state ∨
      -- Case 2: take one of the forks, and a position `i` of it, with the block `block`.
      ∃ run ∈ [(oldBlocks, oldBals), (blocks, bals)], ∃ (i : Nat) (fork : Fork)
        (block : Block fork Transaction) (bal : BlockAccessList) (before : BlockChain),
        run.1[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        run.2[i]? = some bal ∧
        -- The blocks before it lead from the ancestor to `before`.
        ChainRunTo ancestor (run.1.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal := by
  rcases old.rebuiltBy noStorage hcode hdelegations hold (hlate _ List.mem_cons_self)
      (hwipes _ List.mem_cons_self) with oldLists | collided
  · rcases new.rebuiltBy noStorage hcode hdelegations hbals (hlate _ (.tail _ List.mem_cons_self))
      (hwipes _ (.tail _ List.mem_cons_self)) with
      lists | collided
    · refine .inl (lists.same_foldl_applyAccessList (fun silent => ?_) held)
      -- No new list writes the field, so its value at the ancestor is the one at the new pivot.
      rcases kept silent with ⟨same, known⟩ | same | same
      · refine same.trans (oldLists.same_of_silent fun bal member writes => ?_)
        obtain ⟨other, mem, fetched⟩ :=
          (by simpa [needsFetch] using known : ∀ bal ∈ oldBals, bal.writes field →
            ∃ other ∈ bals, other.writes field) bal member writes
        exact silent other mem fetched
      · exact same
      · exact same.trans (lists.same_of_silent silent)
    · exact .inr ⟨_, .tail _ List.mem_cons_self, collided⟩
  · exact .inr ⟨_, List.mem_cons_self, collided⟩

end EthLib.Execution.Blocks
