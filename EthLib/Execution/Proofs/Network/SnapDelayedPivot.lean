module

public import EthLib.Execution.Proofs.Network.SnapSync

/-!
# Proofs: snap/2 downloads that arrive after the pivot moved

A node on snap/2 may receive a part of the state after its pivot moved past the pivot of the part.

EthLib takes a node that tests such a part against the lists in between, then writes it as it is.

From Glamsterdam, take a part that is right at its pivot.

The test passes exactly when the part matches the state at delivery, unless a list collides.

Source: Synchronization Algorithm of [EIP-8189][eip8189], steps 3 to 6, silent on such parts.

[eip8189]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8189.md#synchronization-algorithm
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Execution.Blocks
open EthLib.Execution.Evm
open EthLib.Execution.State
open EthLib.Execution.Transactions

/-- Whether the lists of the blocks after a pivot leave each field of a part of its state as it is.

The lists come in block order, and each field is tested against the last list that writes it.

The part is tested on its requested and supplied accounts and words of storage.

A requested account that the part lacks is tested as the empty account. -/
def DelayedPartFits (lists : List BlockAccessList) (account : Address → Prop)
    (slot : Address → Bytes32 → Prop) (part : State) : Prop :=
  -- The last list that writes a field, or the empty list, which writes nothing.
  let writer := fun field => (lists.reverse.find? (·.writes field)).getD []
  -- The last writes must leave the nonce, balance and code hash of each such account.
  (∀ address, account address ∨ (part.getAccountOptional address).isSome →
    let acc := (part.getAccountOptional address).getD EMPTY_ACCOUNT
    (writer (.nonce address)).nonceAfter address acc.nonce = acc.nonce ∧
    (writer (.balance address)).balanceAfter address acc.balance = acc.balance ∧
    (writer (.code address)).codeHashAfter address acc.codeHash = acc.codeHash) ∧
  -- They must also leave each such word.
  (∀ address key, slot address key ∨ (StorageMap.slot part.storage address key).isSome →
    (writer (.slot address key)).storageAfter address key (part.getStorage address key) =
      part.getStorage address key)

/-- The account at an address, or the empty account. -/
private abbrev read (state : State) (address : Address) : Account :=
  (state.getAccountOptional address).getD EMPTY_ACCOUNT

/-- The first list, newest first, that writes a field, or the empty list. -/
private abbrev lastWriter (recent : List BlockAccessList) (field : StateField) : BlockAccessList :=
  (recent.find? (·.writes field)).getD []

/-- Updating through an older list and then the last newer writer equals the last writer of all. -/
private theorem lastWriter_append_update {Entry Change Val : Type}
    (entry : BlockAccessList → Option Entry) (changes : Entry → List Change)
    (value : Change → Val) (field : StateField)
    -- The field is written exactly when its entry has a change.
    (writes : ∀ bal : BlockAccessList, bal.writes field =
      (entry bal).any fun item => !(changes item).isEmpty)
    -- An empty list has no such entry.
    (empty : entry [] = none) (recent : List BlockAccessList) (bal : BlockAccessList) (base : Val) :
    -- The lists in `recent` go from newest to oldest, and `bal` is older than all of them.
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

/-- Every field of the post state is the value that the chosen list gives on the pre state. -/
private abbrev Rebuilt (write : StateField → BlockAccessList) (pre post : State) : Prop :=
  ∀ address, (read post address).balance =
      (write (.balance address)).balanceAfter address (read pre address).balance ∧
    (read post address).nonce =
      (write (.nonce address)).nonceAfter address (read pre address).nonce ∧
    (read post address).codeHash =
      (write (.code address)).codeHashAfter address (read pre address).codeHash ∧
    ∀ key, post.getStorage address key =
      (write (.slot address key)).storageAfter address key (pre.getStorage address key)

/-- A list that rebuilds one block, then the last writers of later lists, rebuild the whole run. -/
private theorem rebuilt_append {pre middle post : State} {bal : BlockAccessList}
    {recent : List BlockAccessList} (step : Rebuilt (fun _ => bal) pre middle)
    (later : Rebuilt (lastWriter recent) middle post) :
    Rebuilt (lastWriter (recent ++ [bal])) pre post := by
  intro address
  obtain ⟨balance, nonce, code, word⟩ := step address
  obtain ⟨balances, nonces, codes, words⟩ := later address
  refine ⟨balances.trans ?_, nonces.trans ?_, codes.trans ?_, fun key => (words key).trans ?_⟩
  · rw [balance]
    exact lastWriter_append_update (·.entry? address) (·.balanceChanges) (·.balance)
      (.balance address) (fun _ => rfl) rfl recent bal _
  · rw [nonce]
    exact lastWriter_append_update (·.entry? address) (·.nonceChanges) (·.nonce)
      (.nonce address) (fun _ => rfl) rfl recent bal _
  · rw [code]
    exact lastWriter_append_update (·.entry? address) (·.codeChanges)
      (fun change => keccak256 change.code) (.code address) (fun _ => rfl) rfl recent bal _
  · rw [word]
    exact lastWriter_append_update (fun list => (list.entry? address).bind fun acc =>
      acc.storageChanges.find? (·.slot = U256.fromBeBytes key)) (·.changes) (·.value)
      (.slot address key) (fun _ => rfl) rfl recent bal _

/-- The block state over a state, before any write. -/
private abbrev blankBlockState (state : State) : BlockState :=
  { preState := state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }

/-- At a position from `lo` to below `hi`, the given list collides with the one the block built. -/
private abbrev CollisionBetween (first : BlockChain)
    (blocks : List ((fork : Fork) × Block fork Transaction))
    (moves : List (BlockAccessList × State)) (lo hi : Nat) : Prop :=
  ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
    (before : BlockChain), lo ≤ i ∧ i < hi ∧ blocks[i]? = some ⟨fork, block⟩ ∧
    (moves.map Prod.fst)[i]? = some bal ∧ ChainRunTo first (blocks.take i) before ∧
    CollidesWithBuilt before block bal

/-- The last writes after an earlier prefix give the state at delivery, or a list collides. -/
private theorem rebuilt_lastWriter_of_chainRunTo {first pivot : BlockChain}
    {blocks : List ((fork : Fork) × Block fork Transaction)}
    {moves : List (BlockAccessList × State)} {count : Nat}
    -- No account in the first state is empty.
    (noEmpty : first.state.NoEmptyAccount)
    -- Each code read there has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock (blankBlockState first.state)).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock (blankBlockState first.state)))
    -- Each block is from Glamsterdam or later, and has one list, with the hash in its header.
    (hbals : List.Forall₂ (fun move entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash move.1 = .ok (entry.2.header.blockAccessListHash hFork)) moves blocks)
    -- A wiped account had a nonzero nonce, a code or no storage before its block.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          (blankBlockState before.state) = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- The delivery prefix ends at the pivot.
    (delivery : ChainRunTo first (blocks.take count) pivot) :
    -- Take the source of the download at any earlier cut or at delivery.
    ∀ cut origin, cut ≤ count → ChainRunTo first (blocks.take cut) origin →
      -- Neither endpoint holds an empty account.
      origin.state.NoEmptyAccount ∧ pivot.state.NoEmptyAccount ∧
      -- The last write to each field after the cut gives its value at delivery.
      (Rebuilt (lastWriter (((moves.take count).drop cut).map Prod.fst).reverse)
          origin.state pivot.state ∨
        -- Or a list between the cut and delivery collides with its block.
        CollisionBetween first blocks moves cut count) := by
  -- The run lemma of the reorganization proofs also needs a premise on storage, so it is not used.
  induction hbals generalizing first count with
  | nil =>
    intro cut origin _ start
    simp only [List.take_nil, List.drop_nil, List.map_nil, List.reverse_nil] at start delivery ⊢
    cases start
    cases delivery
    exact ⟨noEmpty, noEmpty, .inl fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
  | @cons move entry moves blocks listed rest ih =>
    intro cut origin le start
    cases count with
    | zero =>
      obtain rfl := Nat.le_zero.mp le
      cases start
      cases delivery
      exact ⟨noEmpty, noEmpty, .inl fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
    | succ count =>
      obtain ⟨fork, block⟩ := entry
      obtain ⟨bal, part⟩ := move
      obtain ⟨hFork, hbal⟩ := listed
      cases delivery with
      | @cons _ _ _ _ post _ checkSeal step tail =>
        have paris := Nat.le_trans (by decide : Fork.paris ≤ .glamsterdam) hFork
        have ready := rebuildReady_stateTransition (Nat.le_trans (by decide) hFork)
          (.start hcode hdelegations) step
        have suffixes := ih (count := count) (first := first.addBlock block post)
          (stateTransition_noEmptyAccount paris noEmpty step) ready.code ready.delegations
          (fun i fork block before found run =>
            hwipes (i + 1) fork block before found (.cons checkSeal step run)) tail
        -- A collision in the rest of the run is one position later in the whole run.
        have shift : ∀ lo, CollisionBetween (first.addBlock block post) blocks moves lo count →
            CollisionBetween first (⟨fork, block⟩ :: blocks) ((bal, part) :: moves) (lo + 1)
              (count + 1) :=
          fun _ ⟨i, _, _, _, _, low, high, found, given, run, clash⟩ =>
            ⟨i + 1, _, _, _, _, Nat.succ_le_succ low, Nat.succ_lt_succ high, found, given,
              .cons checkSeal step run, clash⟩
        cases cut with
        | succ cut =>
          -- The two runs agree on the common block even if they choose different seal checks.
          cases start with
          | cons flag other suffix =>
            rw [stateTransition_seal_of_paris_le _ _ _ paris] at step other
            cases Except.ok.inj (step.symm.trans other)
            obtain ⟨clean, final, later⟩ :=
              suffixes cut origin (Nat.le_of_succ_le_succ le) suffix
            exact ⟨clean, final, later.imp_right (shift cut)⟩
        | zero =>
          cases start
          obtain ⟨_, final, later⟩ := suffixes 0 _ (Nat.zero_le _) (.nil _)
          obtain ⟨hashes, output, recent, body, digest, head⟩ :=
            stateTransition_rebuild_of_wipeAllowed hFork hcode hdelegations
              (hwipes 0 _ _ _ rfl (.nil _)) step
          change BlockAccessList.hash bal = _ at hbal
          rcases BlockAccessList.hash_binding hbal digest with rfl | ⟨_, _, left, right, clash⟩
          · refine ⟨noEmpty, final, later.imp (fun rebuilt => ?_) fun collided => ?_⟩
            · simp only [List.take_succ_cons, List.drop_zero, List.map_cons, List.reverse_cons]
              exact rebuilt_append head rebuilt
            · obtain ⟨i, _, _, _, _, -, rest⟩ := shift 0 collided
              exact ⟨i, _, _, _, _, Nat.zero_le _, rest⟩
          · exact ⟨noEmpty, final, .inr ⟨0, _, _, _, _, Nat.le_refl 0, Nat.zero_lt_succ _, rfl,
              rfl, .nil _, hashes, output, _, _, recent, body, left, right, clash⟩⟩

/-- A part matches a state on its requested and supplied accounts and slots. -/
private theorem partOf_iff {part post : State} {account : Address → Prop}
    {slot : Address → Bytes32 → Prop} : part.PartOf account slot post ↔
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

/-- Optional accounts other than the empty one agree exactly when their three fields agree. -/
private theorem getD_fields_iff {left right : Option Account} (clean : left ≠ some EMPTY_ACCOUNT)
    (other : right ≠ some EMPTY_ACCOUNT) :
    ((left.getD EMPTY_ACCOUNT).nonce = (right.getD EMPTY_ACCOUNT).nonce ∧
      (left.getD EMPTY_ACCOUNT).balance = (right.getD EMPTY_ACCOUNT).balance ∧
      (left.getD EMPTY_ACCOUNT).codeHash = (right.getD EMPTY_ACCOUNT).codeHash) ↔ left = right := by
  rw [← Account.mk.injEq]
  change left.getD EMPTY_ACCOUNT = right.getD EMPTY_ACCOUNT ↔ _
  cases left <;> cases right <;> simp_all [eq_comm]

/-- When the last writes rebuild one clean state from another, the test is agreement at the end. -/
private theorem delayedPartFits_iff_of_rebuilt {lists : List BlockAccessList}
    {part pre post : State} {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    -- The download is correct at its source.
    (source : part.PartOf account slot pre)
    -- Neither endpoint stores the empty account.
    (clean : pre.NoEmptyAccount) (final : post.NoEmptyAccount)
    -- The last writes of the lists give the four kinds of field at delivery.
    (rebuilt : Rebuilt (lastWriter lists.reverse) pre post) :
    -- The lists pass the test exactly when the part is right at the end.
    DelayedPartFits lists account slot part ↔ part.PartOf account slot post := by
  have noEmpty : part.NoEmptyAccount := fun address empty =>
    clean address (source.accounts address _ empty)
  rw [partOf_iff] at source ⊢
  refine and_congr (forall_congr' fun address => imp_congr_right fun asked => ?_)
    (forall_congr' fun address => forall_congr' fun key => imp_congr_right fun asked => ?_)
  · obtain ⟨balance, nonce, code, _⟩ := rebuilt address
    rw [← getD_fields_iff (final address) (noEmpty address), nonce, balance, code]
    simp only [read, source.1 address asked]
  · rw [(rebuilt address).2.2.2 key, source.2 address key asked]

/-- From Glamsterdam, a part right at its pivot passes the test exactly when right at delivery.

The only other case is a collision of a list in between with the one that its block built. -/
theorem delayedPartFits_iff_partOf
    -- The first chain, the chains at the source and at delivery, the blocks and the moves.
    {first origin pivot : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {moves : List (BlockAccessList × State)}
    -- The number of blocks before the source and before delivery, and the part.
    {cut count : Nat} {part : State}
    -- The requested addresses and slots of the part.
    {account : Address → Prop} {slot : Address → Bytes32 → Prop}
    -- The next three are assumed of the state of the first pivot, as on mainnet.
    --
    -- No account there is empty.
    (noEmpty : first.state.NoEmptyAccount)
    -- Each code read there has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each block is from Glamsterdam or later, and has one list, with the hash in its header.
    (hbals : List.Forall₂ (fun move entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash move.1 = .ok (entry.2.header.blockAccessListHash hFork)) moves blocks)
    -- Assumed of each block: a wiped account had a nonzero nonce, a code or no storage before it.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- The source pivot comes no later than delivery.
    (le : cut ≤ count)
    -- The first `cut` blocks lead from the first chain to the source pivot.
    (source : ChainRunTo first (blocks.take cut) origin)
    -- The part is a part of the state at the source pivot.
    (included : part.PartOf account slot origin.state)
    -- The first `count` blocks lead from the first chain to the delivery pivot.
    (delivery : ChainRunTo first (blocks.take count) pivot) :
    -- Case 1: the lists in between pass the test exactly when the part is right at delivery.
    (DelayedPartFits (((moves.take count).drop cut).map Prod.fst) account slot part ↔
        part.PartOf account slot pivot.state) ∨
      -- Case 2: take a position `i` between the source and delivery, with the block `block`.
      ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), cut ≤ i ∧ i < count ∧ blocks[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        (moves.map Prod.fst)[i]? = some bal ∧
        -- The blocks before it lead from the first pivot to `before`.
        ChainRunTo first (blocks.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal := by
  obtain ⟨clean, final, rest⟩ := rebuilt_lastWriter_of_chainRunTo noEmpty hcode hdelegations hbals
    hwipes delivery cut origin le source
  exact rest.imp_left fun rebuilt => by
    simpa using delayedPartFits_iff_of_rebuilt included clean final rebuilt

/-- From Glamsterdam, a node that writes only right parts that pass the test agrees at the end.

Each part is right at a pivot no later than the one where the node writes it.

The only other case is a collision of a list with the one that its block built. -/
theorem agreesOn_snapSync_of_delayedPartFits
    -- The first pivot and the last one, the blocks after the first, and what the node takes in.
    {first last : BlockChain} {blocks : List ((fork : Fork) × Block fork Transaction)}
    {held : State} {moves : List (BlockAccessList × State)}
    -- The number of blocks before the pivot where the part of each move was downloaded.
    {source : Nat → Nat}
    -- The addresses and the slots that the node writes after `i` blocks.
    {account : Nat → Address → Prop} {slot : Nat → Address → Bytes32 → Prop}
    -- Each block passes its transition on the chain after the blocks before it.
    (run : ChainRunTo first blocks last)
    -- The next four are assumed of the state of the first pivot, as on mainnet.
    --
    -- No account there is empty.
    (noEmpty : first.state.NoEmptyAccount)
    -- No empty or absent account there holds a word of storage other than 0.
    (noStorage : EmptyAccountsHoldNoStorage
      { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ })
    -- Each code read there has its hash.
    (hcode : ∀ hash code,
      (TransactionState.ofBlock
        { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
          storageClears := ∅ }).getCode hash = .ok code →
        keccak256 code = hash)
    -- No account with nonce 0 there has the code hash of a delegation indicator.
    (hdelegations : DelegationsHaveNonce (.ofBlock
      { preState := first.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
        storageClears := ∅ }))
    -- Each block is from Glamsterdam or later, and has one list, with the hash in its header.
    (hbals : List.Forall₂ (fun move entry => ∃ hFork : .glamsterdam ≤ entry.1,
      BlockAccessList.hash move.1 = .ok (entry.2.header.blockAccessListHash hFork)) moves blocks)
    -- Assumed of each block: a wiped account had a nonzero nonce, a code or no storage before it.
    (hwipes : ∀ i fork (block : Block fork Transaction) before, blocks[i]? = some ⟨fork, block⟩ →
      ChainRunTo first (blocks.take i) before →
      ∀ hashes output, recentHashes before.recent = .ok hashes →
        applyBody before.config (blockEnvironment before.config hashes block.header) block
          { preState := before.state, accountWrites := ∅, storageWrites := ∅, codeWrites := ∅,
            storageClears := ∅ } = .ok output →
        ∀ address ∈ output.block.storageClears, WipeAllowed before.state address)
    -- The first download is a part of the state of the first pivot.
    (start : held.PartOf (account 0) (slot 0) first.state)
    -- Each later part is a part of the state at a pivot no later than the one where it is written.
    (parts : ∀ i bal part, moves[i]? = some (bal, part) → source i ≤ i + 1 ∧
      ∃ origin, ChainRunTo first (blocks.take (source i)) origin ∧
        part.PartOf (account (i + 1)) (slot (i + 1)) origin.state)
    -- Each later part passes the test against the lists since its pivot.
    (pass : ∀ i bal part, moves[i]? = some (bal, part) →
      DelayedPartFits (((moves.take (i + 1)).drop (source i)).map Prod.fst) (account (i + 1))
        (slot (i + 1)) part)
    -- Since EthLib applies each entry, the account of a slot comes before the slot, or with it.
    (owned : ∀ i ≤ blocks.length, ∀ address key, slot i address key →
      ∃ j ≤ i, account j address) :
    -- Case 1: what the node wrote at some block is as in the state of the last pivot.
    (snapSync held moves).AgreesOn (fun address => ∃ i ≤ blocks.length, account i address)
        (fun address key => ∃ i ≤ blocks.length, slot i address key) last.state ∨
      -- Case 2: take a position `i` of the run, with the block `block`.
      ∃ (i : Nat) (fork : Fork) (block : Block fork Transaction) (bal : BlockAccessList)
        (before : BlockChain), blocks[i]? = some ⟨fork, block⟩ ∧
        -- The list given for that block is `bal`.
        (moves.map Prod.fst)[i]? = some bal ∧
        -- The blocks before it lead from the first pivot to `before`.
        ChainRunTo first (blocks.take i) before ∧
        -- That list and the one that the block built on `before` are a Keccak-256 collision.
        CollidesWithBuilt before block bal := by
  refine Classical.or_iff_not_imp_right.mpr fun safe => ?_
  refine (agreesOn_snapSync run noEmpty noStorage hcode hdelegations hbals hwipes start
    (fun i bal part pivot found reached => ?_) owned).resolve_right safe
  obtain ⟨le, origin, fromFirst, included⟩ := parts i bal part found
  refine ((delayedPartFits_iff_partOf noEmpty hcode hdelegations hbals hwipes le fromFirst
    included reached).resolve_right ?_).mp (pass i bal part found)
  rintro ⟨j, _, _, _, _, -, -, rest⟩
  exact safe ⟨j, _, _, _, _, rest⟩

end EthLib.Execution.Network
