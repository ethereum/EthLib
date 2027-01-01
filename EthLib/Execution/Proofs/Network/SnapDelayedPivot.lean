module

public import EthLib.Execution.Proofs.Network.SnapSync

/-!
# Proofs: delayed snap/2 downloads across pivot advances

A snap/2 download may come from an earlier pivot than the block where it is delivered.

Looking backward to the source pivot for each field's last write tests whether it still fits.

When every delayed part fits, `snapSync` agrees with the last pivot unless a list collides.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- The account stored at an address, defaulting to the empty account when absent. -/
private abbrev accAt (state : State) (address : Address) : Account :=
  (state.getAccountOptional address).getD EMPTY_ACCOUNT

/-- The newest access list in a reversed slice that writes to a given state field. -/
private abbrev lastWriter (recent : List BlockAccessList) (field : StateField) : BlockAccessList :=
  (recent.find? (fun bal => bal.writes field)).getD []

/-- A newer write ignores the old value, and a list with no write leaves it alone. -/
private theorem last_write {Entry Change Val : Type} (entry : BlockAccessList → Option Entry)
    (changes : Entry → List Change) (value : Change → Val) (field : StateField)
    -- The field is written exactly when its entry has a change.
    (writes : ∀ bal : BlockAccessList, bal.writes field =
      (entry bal).any fun item => !(changes item).isEmpty)
    -- An empty list has no such entry.
    (empty : entry [] = none) (recent : List BlockAccessList) (bal : BlockAccessList) (base : Val) :
    -- The lists in recent go from newest to oldest.
    let update := fun list old => ((entry list).bind fun item =>
      (changes item).getLast?).map value |>.getD old
    update (lastWriter recent field) (update bal base) =
      update (lastWriter (recent ++ [bal]) field) base := by
  intro update
  unfold lastWriter
  rw [List.find?_append]
  cases hit : recent.find? (fun list => list.writes field) with
  | none =>
    rw [List.find?_singleton, writes]
    cases found : entry bal with
    | none => simp [update, empty, found]
    | some item => cases log : changes item <;> simp [update, empty, found, log]
  | some newer =>
    have wrote := List.find?_some hit
    rw [writes] at wrote
    cases found : entry newer with
    | none => simp [found] at wrote
    | some item => cases log : changes item <;> simp_all [update, List.getLast?_cons]

/-- Every field of the post state equals the last write applied to the pre state. -/
private abbrev Rebuilt (write : StateField → BlockAccessList) (pre post : State) : Prop :=
  ∀ address, (accAt post address).balance =
      (write (.balance address)).balanceAfter address (accAt pre address).balance ∧
    (accAt post address).nonce =
      (write (.nonce address)).nonceAfter address (accAt pre address).nonce ∧
    (accAt post address).codeHash =
      (write (.code address)).codeHashAfter address (accAt pre address).codeHash ∧
    ∀ key, post.getStorage address key =
      (write (.slot address key)).storageAfter address key (pre.getStorage address key)

/-- Prepending an earlier block access list combines its rebuild with later last writes. -/
private theorem prepend {pre middle post : State} {bal : BlockAccessList}
    {recent : List BlockAccessList} (step : Rebuilt (fun _ => bal) pre middle)
    (later : Rebuilt (lastWriter recent) middle post) :
    Rebuilt (lastWriter (recent ++ [bal])) pre post := by
  intro address
  obtain ⟨balance, nonce, code, word⟩ := step address
  obtain ⟨balances, nonces, codes, words⟩ := later address
  refine ⟨balances.trans ?_, nonces.trans ?_, codes.trans ?_, fun key => (words key).trans ?_⟩
  · rw [balance]
    exact last_write (·.entry? address) (·.balanceChanges) (·.balance) (.balance address)
      (fun _ => rfl) rfl recent bal _
  · rw [nonce]
    exact last_write (·.entry? address) (·.nonceChanges) (·.nonce) (.nonce address)
      (fun _ => rfl) rfl recent bal _
  · rw [code]
    exact last_write (·.entry? address) (·.codeChanges) (fun change => keccak256 change.code)
      (.code address) (fun _ => rfl) rfl recent bal _
  · rw [word]
    exact last_write (fun list => (list.entry? address).bind fun acc =>
      acc.storageChanges.find? (·.slot = U256.fromBeBytes key)) (·.changes) (·.value)
      (.slot address key) (fun _ => rfl) rfl recent bal _

/-- A blank block state wrapping a pre-block state with no writes. -/
private abbrev blank (state : State) : BlockState :=
  { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }

variable {first pivot : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
  {moves : List (BlockAccessList × State)} {count : Nat}

/-- A supplied access list collides with the one built by the block at the same position. -/
private abbrev Collision (first : BlockChain)
    (blocks : List ((fork : Fork) × Block fork Transaction))
    (moves : List (BlockAccessList × State)) : Prop :=
  ∃ (idx : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
    (before : BlockChain), blocks[idx]? = some ⟨fork, block⟩ ∧
    (moves.map Prod.fst)[idx]? = some bal ∧ ChainRunTo first (blocks.take idx) before ∧
    CollidesWithBuilt before block bal

/-- Compare any two prefixes, including the empty prefix and equal prefixes. -/
private theorem interval
    -- The first state has no empty account.
    (noEmpty : first.state.NoEmptyAccount)
    -- Codes read there match their hashes.
    (hashed : ∀ hash code, (TransactionState.ofBlock (blank first.state)).getCode hash = .ok code →
      keccak256 code = hash)
    -- A delegation hash requires a nonce.
    (delegated : DelegationsHaveNonce (.ofBlock (blank first.state)))
    -- Each list matches its block header from Glamsterdam on.
    (listed : List.Forall₂ (fun move entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash move.1 = .ok (entry.2.header.blockAccessListHash hFork)) moves blocks)
    -- No wipe hides storage from the list.
    (wipes : ∀ idx fork (block : Block fork Transaction) before, blocks[idx]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take idx) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          (blank before.state) = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- No supplied list collides with the one its block built.
    (safe : ¬ Collision first blocks moves)
    -- The delivery prefix ends at the pivot.
    (delivery : ChainRunTo first (blocks.take count) pivot) :
    -- Take the source of the download at any earlier cut or at delivery.
    ∀ cut origin, cut ≤ count → ChainRunTo first (blocks.take cut) origin →
      -- Neither endpoint holds an empty account.
      origin.state.NoEmptyAccount ∧ pivot.state.NoEmptyAccount ∧
      -- The last intervening write to each field gives its value at delivery.
      Rebuilt (lastWriter (((moves.take count).drop cut).map Prod.fst).reverse)
        origin.state pivot.state := by
  induction listed generalizing first count with
  | nil =>
    intro cut origin _ start
    simp only [List.take_nil, List.drop_nil, List.map_nil, List.reverse_nil] at start delivery ⊢
    cases start
    cases delivery
    exact ⟨noEmpty, noEmpty, fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
  | @cons move entry moves blocks listed rest ih =>
    intro cut origin le start
    cases count with
    | zero =>
      obtain rfl := Nat.le_zero.mp le
      cases start
      cases delivery
      exact ⟨noEmpty, noEmpty, fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
    | succ count =>
      obtain ⟨fork, block⟩ := entry
      obtain ⟨bal, part⟩ := move
      obtain ⟨hFork, hbal⟩ := listed
      cases delivery with
      | @cons _ _ _ _ post _ checkSeal step tail =>
        have paris := Nat.le_trans (by decide : Fork.paris ≤ .glamsterdam) hFork
        have ready := rebuildReady_stateTransition (Nat.le_trans (by decide) hFork)
          (.start hashed delegated) step
        have suffixes := ih (count := count) (first := first.addBlock block post)
          (stateTransition_noEmptyAccount paris noEmpty step) ready.code ready.delegations
          (fun idx fork block before found run =>
            wipes (idx + 1) fork block before found (.cons checkSeal step run))
          (fun ⟨idx, _, _, _, _, found, given, run, clash⟩ =>
            safe ⟨idx + 1, _, _, _, _, found, given, .cons checkSeal step run, clash⟩) tail
        cases cut with
        | succ cut =>
          -- The two runs agree on the common block even if they choose different seal checks.
          cases start with
          | cons flag other suffix =>
            rw [stateTransition_seal_of_paris_le _ _ _ paris] at step other
            cases Except.ok.inj (step.symm.trans other)
            exact suffixes cut origin (Nat.le_of_succ_le_succ le) suffix
        | zero =>
          cases start
          obtain ⟨_, final, rebuilt⟩ := suffixes 0 _ (Nat.zero_le _) (.nil _)
          obtain ⟨hashes, output, recent, body, digest, head⟩ :=
            stateTransition_rebuild_of_wipeAllowed hFork hashed delegated
              (wipes 0 _ _ _ rfl (.nil _)) step
          change BlockAccessList.hash bal = _ at hbal
          rcases BlockAccessList.hash_binding hbal digest with rfl | ⟨_, _, left, right, clash⟩
          · simp only [List.take_succ_cons, List.drop_zero, List.map_cons, List.reverse_cons]
            exact ⟨noEmpty, final, prepend head rebuilt⟩
          · exact absurd ⟨0, _, _, _, _, rfl, rfl, .nil _, hashes, output, _, _, recent, body,
              left, right, clash⟩ safe

variable {part pre post : State} {account : Address → Prop} {slot : Address → Bytes32 → Prop}

/-- A part matches a state on its requested and supplied accounts and slots. -/
private theorem part_iff : part.PartOf account slot post ↔
    (∀ address, account address ∨ (part.getAccountOptional address).isSome →
      post.getAccountOptional address = part.getAccountOptional address) ∧
    (∀ address key, slot address key ∨ (StorageMap.slot part.storage address key).isSome →
      post.getStorage address key = part.getStorage address key) := by
  simp only [Option.isSome_iff_exists]
  constructor
  · intro included
    refine ⟨fun address asked => asked.elim (included.complete.account address)
      (fun ⟨acc, found⟩ => (included.accounts address acc found).trans found.symm),
      fun address key asked => asked.elim (included.complete.slot address key) ?_⟩
    rintro ⟨word, found⟩
    exact (included.words address key word found).trans (by simp [State.getStorage, found])
  · rintro ⟨accounts, words⟩
    refine ⟨fun address acc found => (accounts address (.inr ⟨acc, found⟩)).trans found,
      fun address key word found => ?_, fun address asked => accounts address (.inl asked),
      fun address key asked => words address key (.inl asked)⟩
    exact (words address key (.inr ⟨word, found⟩)).trans (by simp [State.getStorage, found])

/-- Non-empty optional accounts agree exactly when their three fields agree. -/
private theorem fields_iff {left right : Option Account} (clean : left ≠ some EMPTY_ACCOUNT)
    (other : right ≠ some EMPTY_ACCOUNT) :
    ((left.getD EMPTY_ACCOUNT).nonce = (right.getD EMPTY_ACCOUNT).nonce ∧
      (left.getD EMPTY_ACCOUNT).balance = (right.getD EMPTY_ACCOUNT).balance ∧
      (left.getD EMPTY_ACCOUNT).codeHash = (right.getD EMPTY_ACCOUNT).codeHash) ↔ left = right := by
  rw [← Account.mk.injEq]
  change left.getD EMPTY_ACCOUNT = right.getD EMPTY_ACCOUNT ↔ _
  cases left <;> cases right <;> simp_all [eq_comm]

/-- Whether the last intervening writes from source to delivery preserve every field of a part. -/
def delayedPartFits (moves : List (BlockAccessList × State)) (source idx : Nat)
    (account : Address → Prop) (slot : Address → Bytes32 → Prop) (part : State) : Prop :=
  let recent := (((moves.take idx.succ).drop source).map Prod.fst).reverse
  let writer := fun field => (recent.find? (fun bal => bal.writes field)).getD []
  -- The last writes must preserve the requested and supplied accounts.
  (∀ address, account address ∨ (part.getAccountOptional address).isSome →
    let acc := (part.getAccountOptional address).getD EMPTY_ACCOUNT
    (writer (.nonce address)).nonceAfter address acc.nonce = acc.nonce ∧
    (writer (.balance address)).balanceAfter address acc.balance = acc.balance ∧
    (writer (.code address)).codeHashAfter address acc.codeHash = acc.codeHash) ∧
  -- They must also preserve the requested and supplied storage words.
  (∀ address key, slot address key ∨ (StorageMap.slot part.storage address key).isSome →
    (writer (.slot address key)).storageAfter address key (part.getStorage address key) =
      part.getStorage address key)

/-- Under a rebuild between two clean states, preserving last writes characterizes agreement. -/
private theorem fits_iff {write : StateField → BlockAccessList}
    -- The download is correct at its source.
    (source : part.PartOf account slot pre)
    -- Neither endpoint stores the empty account.
    (clean : pre.NoEmptyAccount) (final : post.NoEmptyAccount)
    -- The selected lists give the four kinds of field at delivery.
    (rebuilt : Rebuilt write pre post) :
    -- Test all requested and all supplied accounts, including requested absences.
    ((∀ address, account address ∨ (part.getAccountOptional address).isSome →
      let acc := accAt part address
      (write (.nonce address)).nonceAfter address acc.nonce = acc.nonce ∧
      (write (.balance address)).balanceAfter address acc.balance = acc.balance ∧
      (write (.code address)).codeHashAfter address acc.codeHash = acc.codeHash) ∧
    -- Test the words on the same principle.
    (∀ address key, slot address key ∨ (StorageMap.slot part.storage address key).isSome →
      (write (.slot address key)).storageAfter address key (part.getStorage address key) =
        part.getStorage address key)) ↔ part.PartOf account slot post := by
  have noEmpty : part.NoEmptyAccount := fun address empty =>
    clean address (source.accounts address _ empty)
  rw [part_iff] at source ⊢
  refine and_congr (forall_congr' fun address => imp_congr_right fun asked => ?_)
    (forall_congr' fun address => forall_congr' fun key => imp_congr_right fun asked => ?_)
  · obtain ⟨balance, nonce, code, _⟩ := rebuilt address
    rw [← fields_iff (final address) (noEmpty address), nonce, balance, code]
    simp only [accAt, source.1 address asked]
  · rw [(rebuilt address).2.2.2 key, source.2 address key asked]

/-- Last writes test a delayed snap/2 part at delivery, or a list collides with its block. -/
theorem delayedPartFits_iff_partOf {first : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    {moves : List (BlockAccessList × State)} {source : Nat → Nat}
    {account : Nat → Address → Prop} {slot : Nat → Address → Bytes32 → Prop}
    -- The first state holds no empty account.
    (noEmpty : first.state.NoEmptyAccount)
    -- Each code read in that state matches its hash.
    (hashed : ∀ hash code, (TransactionState.ofBlock {
        preState := first.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }).getCode hash = .ok code →
      keccak256 code = hash)
    -- A delegation hash requires a nonce.
    (delegated : DelegationsHaveNonce (.ofBlock {
        preState := first.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }))
    -- Each block is from Glamsterdam or later and its header commits to the supplied list.
    (listed : List.Forall₂ (fun move entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash move.1 = .ok (entry.2.header.blockAccessListHash hFork)) moves blocks)
    -- Each wiped account had a nonce or code or no storage before the block.
    (wipes : ∀ idx fork (block : Block fork Transaction) before, blocks[idx]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take idx) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          {
          preState := before.state, accountWrites := ∅, storageWrites := ∅,
          codeWrites := ∅, storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- Each later part comes from a pivot no later than delivery.
    (parts : ∀ idx bal part, moves[idx]? = some (bal, part) → source idx ≤ idx.succ ∧
      ∃ origin, ChainRunTo first (blocks.take (source idx)) origin ∧
        part.PartOf (account idx.succ) (slot idx.succ) origin.state) :
    -- Every delivered part passes the last-write test exactly when it is correct at delivery.
    (∀ idx bal part pivot, moves[idx]? = some (bal, part) →
      ChainRunTo first (blocks.take idx.succ) pivot →
      (delayedPartFits moves (source idx) idx (account idx.succ) (slot idx.succ) part ↔
        part.PartOf (account idx.succ) (slot idx.succ) pivot.state)) ∨
    -- Otherwise a supplied list and the one built at that position collide.
    ∃ (idx : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
      (before : BlockChain), blocks[idx]? = some ⟨fork, block⟩ ∧
      (moves.map Prod.fst)[idx]? = some bal ∧ ChainRunTo first (blocks.take idx) before ∧
      CollidesWithBuilt before block bal := by
  refine Classical.or_iff_not_imp_right.mpr fun safe idx bal part pivot found reached => ?_
  obtain ⟨le, origin, fromFirst, included⟩ := parts idx bal part found
  obtain ⟨clean, final, rebuilt⟩ :=
    interval noEmpty hashed delegated listed wipes safe reached _ origin le fromFirst
  exact fits_iff included clean final rebuilt

/-- When every delayed part passes its last-write test, `snapSync` agrees with the last pivot. -/
theorem agreesOn_snapSync_of_delayedPartFits {first last : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)} {held : State}
    {moves : List (BlockAccessList × State)} {source : Nat → Nat}
    {account : Nat → Address → Prop} {slot : Nat → Address → Bytes32 → Prop}
    -- The blocks run from the first pivot to the last.
    (run : ChainRunTo first blocks last)
    -- The first state holds no empty account.
    (noEmpty : first.state.NoEmptyAccount)
    -- Empty or absent accounts have no nonzero storage.
    (storage : EmptyAccountsHoldNoStorage {
        preState := first.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ })
    -- Each code read in that state matches its hash.
    (hashed : ∀ hash code, (TransactionState.ofBlock {
        preState := first.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }).getCode hash = .ok code →
      keccak256 code = hash)
    -- A delegation hash requires a nonce.
    (delegated : DelegationsHaveNonce (.ofBlock {
        preState := first.state, accountWrites := ∅, storageWrites := ∅,
        codeWrites := ∅, storageClears := ∅ }))
    -- Each block is from Glamsterdam or later and its header commits to the supplied list.
    (listed : List.Forall₂ (fun move entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash move.1 = .ok (entry.2.header.blockAccessListHash hFork)) moves blocks)
    -- Each wiped account had a nonce or code or no storage before the block.
    (wipes : ∀ idx fork (block : Block fork Transaction) before, blocks[idx]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take idx) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          {
          preState := before.state, accountWrites := ∅, storageWrites := ∅,
          codeWrites := ∅, storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- The first part comes from the first pivot.
    (start : held.PartOf (account 0) (slot 0) first.state)
    -- The account of each requested slot comes before the slot or with it.
    (owned : ∀ idx ≤ blocks.length, ∀ address key, slot idx address key →
      ∃ prev ≤ idx, account prev address)
    -- Each later part comes from a pivot no later than delivery.
    (parts : ∀ idx bal part, moves[idx]? = some (bal, part) → source idx ≤ idx.succ ∧
      ∃ origin, ChainRunTo first (blocks.take (source idx)) origin ∧
        part.PartOf (account idx.succ) (slot idx.succ) origin.state)
    -- Every delivered part passes the last-write test from its source pivot to delivery.
    (pass : ∀ idx bal part, moves[idx]? = some (bal, part) →
      delayedPartFits moves (source idx) idx (account idx.succ) (slot idx.succ) part) :
    -- The node agrees with the last pivot on the union of the requested accounts and slots.
    (snapSync held moves).AgreesOn (fun address => ∃ idx ≤ blocks.length, account idx address)
      (fun address key => ∃ idx ≤ blocks.length, slot idx address key) last.state ∨
    -- Otherwise a supplied list and the one built at that position collide.
    ∃ (idx : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
      (before : BlockChain), blocks[idx]? = some ⟨fork, block⟩ ∧
      (moves.map Prod.fst)[idx]? = some bal ∧ ChainRunTo first (blocks.take idx) before ∧
      CollidesWithBuilt before block bal := by
  refine Classical.or_iff_not_imp_right.mpr fun safe => ?_
  have test :=
    (delayedPartFits_iff_partOf noEmpty hashed delegated listed wipes parts).resolve_right
    safe
  exact (agreesOn_snapSync run noEmpty storage hashed delegated listed wipes start
    (fun idx bal part pivot found reached =>
      (test idx bal part pivot found reached).mp (pass idx bal part found))
    owned).resolve_right safe

end EthLib.Execution.Network
