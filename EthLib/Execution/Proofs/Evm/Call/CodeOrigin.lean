module

public import EthLib.Execution.Proofs.Evm.Call.ReadsGrow
public import EthLib.Execution.Proofs.State.Frame

/-!
# Proofs: every code hash comes from the block or from a write

A transaction state fetches the code of an account by its code hash.

So the code that a run fetches depends only on the block and on the codes that the run wrote.

Take a state where each account has no code, a written code, or a code hash of the block.

That hash is the one of the account in the block, or of an account that the transaction read.

The last case is the code that SETCODEFROM records as pending from Hegotá, by EIP-8298.

A later write adopts a pending hash, so each one has such an origin too.

Every call and every creation keeps that, whether its frame ends with an error or not.

Source: [EIP-7928, Scope and Inclusion][eip7928].

[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#scope-and-inclusion
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Bytes32 Fork Hash32 U256)
open EthLib.Execution.State
  (Account BlockState EMPTY_CODE_HASH StateError TransactionState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## A relation of states -/

/-- A code hash in `tx'` that is empty, written, held in `tx`, or pending in `tx`.

The hash held in `tx` is at the account, or at one account that `tx'` read.

The hash of another account comes only from SETCODEFROM, so only from Hegotá.

So does a hash pending in `tx`, which a creation or the end of a top-level frame writes. -/
def HashFrom (fork : Fork) (tx tx' : TransactionState) (address : Address) (codeHash : Hash32) :
    Prop :=
  codeHash = EMPTY_CODE_HASH ∨ codeHash ∈ tx'.codeWrites ∨
    codeHash = (tx.getAccount address).codeHash ∨
    (.hegota ≤ fork ∧ ∃ source ∈ tx'.accountReads, codeHash = (tx.getAccount source).codeHash) ∨
    .hegota ≤ fork ∧ ∃ other : Address, tx.pendingCode[other]? = some codeHash

/-- A code hash in `tx'` that is empty, written, held in `tx`, or pending in `tx`.

The hash held in `tx` is at an account that `tx'` read. -/
def SourceFrom (tx tx' : TransactionState) (codeHash : Hash32) : Prop :=
  codeHash = EMPTY_CODE_HASH ∨ codeHash ∈ tx'.codeWrites ∨
    (∃ source ∈ tx'.accountReads, codeHash = (tx.getAccount source).codeHash) ∨
    ∃ other : Address, tx.pendingCode[other]? = some codeHash

/-- From Hegotá, each code hash pending in `tx'` comes from `tx`.

SETCODEFROM records it, and a deposit of code or the end of the transaction adopts it. -/
def PendingFrom (fork : Fork) (tx tx' : TransactionState) : Prop :=
  ∀ (address : Address) (codeHash : Hash32), tx'.pendingCode[address]? = some codeHash →
    .hegota ≤ fork →
    SourceFrom tx tx' codeHash

/-- Each code hash of `tx'` that changed from `tx` names code that does not start with 0xef.

It covers only a new hash that is neither written nor empty.

From Hegotá, it leaves out a hash pending in `tx`, which the state that recorded it covers.

From Hegotá, SETCODEFROM makes such a change, and its source must hold such code, by EIP-8298. -/
def AdoptedFrom (fork : Fork) (tx tx' : TransactionState) : Prop :=
  ∀ address, (tx'.getAccount address).codeHash ∉ tx'.codeWrites →
    (tx'.getAccount address).codeHash ≠ (tx.getAccount address).codeHash →
    (tx'.getAccount address).codeHash ≠ EMPTY_CODE_HASH →
    (.hegota ≤ fork →
      ∀ other : Address, tx.pendingCode[other]? ≠ some (tx'.getAccount address).codeHash) →
    ∀ code, tx'.getCode (tx'.getAccount address).codeHash = .ok code → code[0]? ≠ some 0xef

/-- From Hegotá, each code hash pending in `tx'` names code that does not start with 0xef.

It covers only a hash that is neither written, empty, nor pending in `tx`. -/
def PendingAdoptedFrom (fork : Fork) (tx tx' : TransactionState) : Prop :=
  ∀ (address : Address) (codeHash : Hash32), tx'.pendingCode[address]? = some codeHash →
    .hegota ≤ fork →
    codeHash ∉ tx'.codeWrites → codeHash ≠ EMPTY_CODE_HASH →
    (∀ other : Address, tx.pendingCode[other]? ≠ some codeHash) →
    ∀ code, tx'.getCode codeHash = .ok code → code[0]? ≠ some 0xef

/-- A state whose code hashes are those of another adopts nothing from it. -/
theorem AdoptedFrom.of_same {tx tx' : TransactionState}
    (h : ∀ address, (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash) :
    AdoptedFrom fork tx tx' :=
  fun address _ hne => absurd (h address) hne

/-- A state whose pending code hashes are pending in another takes them from it. -/
theorem PendingFrom.of_sub {tx tx' : TransactionState}
    (h : ∀ (address : Address) (codeHash : Hash32), tx'.pendingCode[address]? = some codeHash →
      tx.pendingCode[address]? = some codeHash) : PendingFrom fork tx tx' :=
  fun address _ hp _ => .inr (.inr (.inr ⟨address, h _ _ hp⟩))

/-- A state whose pending code hashes are pending in another has no new one. -/
theorem PendingAdoptedFrom.of_sub {tx tx' : TransactionState}
    (h : ∀ (address : Address) (codeHash : Hash32), tx'.pendingCode[address]? = some codeHash →
      tx.pendingCode[address]? = some codeHash) : PendingAdoptedFrom fork tx tx' :=
  fun address _ hp _ _ _ hnot => absurd (h _ _ hp) (hnot address)

/-- A code read at a hash that the second state did not write is the code of the first. -/
theorem getCode_eq_of_not_mem {tx tx' : TransactionState} (hp : tx'.parent = tx.parent)
    (hw : ∀ codeHash, codeHash ∈ tx.codeWrites → codeHash ∈ tx'.codeWrites) {codeHash : Hash32}
    (hn : codeHash ∉ tx'.codeWrites) : tx'.getCode codeHash = tx.getCode codeHash := by
  have h' : tx'.codeWrites[codeHash]? = none :=
    Option.not_isSome_iff_eq_none.mp fun h => hn (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr h)
  have h : tx.codeWrites[codeHash]? = none :=
    Option.not_isSome_iff_eq_none.mp fun h =>
      hn (hw _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr h))
  unfold TransactionState.getCode
  rw [h, h', hp]

/-- The second state has the block, the reads and every written code of the first.

The code hash of each account of the second comes from the first, and so does each pending one. -/
structure KeepsCodeOrigin (fork : Fork) (tx tx' : TransactionState) : Prop where
  /-- Every read of the first state is a read of the second. -/
  readsLe : tx.ReadsLe tx'
  /-- The block stays. -/
  parent : tx'.parent = tx.parent
  /-- Every written code stays. -/
  codeWrites : ∀ codeHash, codeHash ∈ tx.codeWrites → codeHash ∈ tx'.codeWrites
  /-- Each code hash comes from the first state. -/
  codeHash : ∀ address, HashFrom fork tx tx' address (tx'.getAccount address).codeHash
  /-- Each adopted code hash names code that does not start with 0xef. -/
  adopted : AdoptedFrom fork tx tx'
  /-- Each pending code hash comes from the first state. -/
  pending : PendingFrom fork tx tx'
  /-- Each new pending code hash names code that does not start with 0xef. -/
  pendingAdopted : PendingAdoptedFrom fork tx tx'

/-- Each account has no code, a written code, or a block code hash of it or of a read account.

From Hegotá, each pending code hash is empty, written, or the block code hash of a read account. -/
def CodeOrigin (fork : Fork) (block : BlockState) (tx : TransactionState) : Prop :=
  (∀ address, HashFrom fork (.ofBlock block) tx address (tx.getAccount address).codeHash) ∧
    PendingFrom fork (.ofBlock block) tx

/-- A hash from one state stays from it once the second state reads and writes more. -/
theorem HashFrom.mono {a b c : TransactionState} {address : Address} {codeHash : Hash32}
    (h : HashFrom fork a b address codeHash) (hr : b.ReadsLe c)
    (hw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites) :
    HashFrom fork a c address codeHash := by
  rcases h with he | hw' | heq | ⟨hfk, source, hs, heq⟩ | hp
  · exact .inl he
  · exact .inr (.inl (hw _ hw'))
  · exact .inr (.inr (.inl heq))
  · exact .inr (.inr (.inr (.inl ⟨hfk, source, hr.accountReads _ hs, heq⟩)))
  · exact .inr (.inr (.inr (.inr hp)))

/-- A source hash from one state stays from it once the second state reads and writes more. -/
theorem SourceFrom.mono {a b c : TransactionState} {codeHash : Hash32}
    (h : SourceFrom a b codeHash) (hr : b.ReadsLe c)
    (hw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites) :
    SourceFrom a c codeHash := by
  rcases h with he | hw' | ⟨source, hs, heq⟩ | hp
  · exact .inl he
  · exact .inr (.inl (hw _ hw'))
  · exact .inr (.inr (.inl ⟨source, hr.accountReads _ hs, heq⟩))
  · exact .inr (.inr (.inr hp))

/-- From Hegotá, a source hash is a hash from the same state at any account. -/
theorem SourceFrom.hashFrom {tx tx' : TransactionState} {codeHash : Hash32}
    (hfork : .hegota ≤ fork) (h : SourceFrom tx tx' codeHash) (address : Address) :
    HashFrom fork tx tx' address codeHash := by
  rcases h with he | hw | ⟨source, hs, heq⟩ | hp
  · exact .inl he
  · exact .inr (.inl hw)
  · exact .inr (.inr (.inr (.inl ⟨hfork, source, hs, heq⟩)))
  · exact .inr (.inr (.inr (.inr ⟨hfork, hp⟩)))

/-- A source hash of the second state from the first comes from any state the first comes from.

From Hegotá, the pending hashes of the first must come from that state too. -/
theorem SourceFrom.trans {a b c : TransactionState} {codeHash : Hash32}
    (hab : ∀ address, HashFrom fork a b address (b.getAccount address).codeHash)
    (hpab : PendingFrom fork a b) (hbr : b.ReadsLe c)
    (hbw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites)
    (hfork : .hegota ≤ fork) (h : SourceFrom b c codeHash) : SourceFrom a c codeHash := by
  rcases h with he | hw | ⟨source, hs, heq⟩ | ⟨other, hp⟩
  · exact .inl he
  · exact .inr (.inl hw)
  · rw [heq]
    rcases (hab source).mono hbr hbw with he | hw | heq' | ⟨-, source', hs', heq'⟩ | ⟨-, hp⟩
    · exact .inl he
    · exact .inr (.inl hw)
    · exact .inr (.inr (.inl ⟨source, hs, heq'⟩))
    · exact .inr (.inr (.inl ⟨source', hs', heq'⟩))
    · exact .inr (.inr (.inr hp))
  · exact (hpab other codeHash hp hfork).mono hbr hbw

/-- A hash of the second state from the first comes from any state that the first comes from.

From Hegotá, the pending hashes of the first must come from that state too. -/
theorem HashFrom.trans {a b c : TransactionState} {address : Address} {codeHash : Hash32}
    (hab : ∀ address, HashFrom fork a b address (b.getAccount address).codeHash)
    (hpab : PendingFrom fork a b) (hbr : b.ReadsLe c)
    (hbw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites)
    (h : HashFrom fork b c address codeHash) : HashFrom fork a c address codeHash := by
  rcases h with he | hw | heq | ⟨hfk, source, hs, heq⟩ | ⟨hfk, other, hp⟩
  · exact .inl he
  · exact .inr (.inl hw)
  · rw [heq]
    exact (hab address).mono hbr hbw
  · rw [heq]
    rcases (hab source).mono hbr hbw with he | hw | heq' | ⟨hfk', source', hs', heq'⟩ | hp
    · exact .inl he
    · exact .inr (.inl hw)
    · exact .inr (.inr (.inr (.inl ⟨hfk, source, hs, heq'⟩)))
    · exact .inr (.inr (.inr (.inl ⟨hfk', source', hs', heq'⟩)))
    · exact .inr (.inr (.inr (.inr hp)))
  · exact ((hpab other codeHash hp hfk).mono hbr hbw).hashFrom hfk address

/-- Pending hashes of the second state from the first come from any state the first comes from.
-/
theorem PendingFrom.trans {a b c : TransactionState}
    (hab : ∀ address, HashFrom fork a b address (b.getAccount address).codeHash)
    (hpab : PendingFrom fork a b) (hbr : b.ReadsLe c)
    (hbw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites)
    (hpbc : PendingFrom fork b c) : PendingFrom fork a c :=
  fun address codeHash hp hfork => (hpbc address codeHash hp hfork).trans hab hpab hbr hbw hfork

/-- A state keeps the origin of its own code hashes. -/
theorem KeepsCodeOrigin.refl (tx : TransactionState) : KeepsCodeOrigin fork tx tx :=
  ⟨.refl tx, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)), .of_same fun _ => rfl,
    .of_sub fun _ _ h => h, .of_sub fun _ _ h => h⟩

/-- A hash of a third state that neither writes nor empties names code without 0xef up front.

The second state covers it when the hash is pending there, and the third state otherwise. -/
private theorem KeepsCodeOrigin.good_of_middle {a b c : TransactionState}
    (hab : KeepsCodeOrigin fork a b) (hp : c.parent = b.parent)
    (hw : ∀ codeHash, codeHash ∈ b.codeWrites → codeHash ∈ c.codeWrites) {codeHash : Hash32}
    (hnw : codeHash ∉ c.codeWrites) (hempty : codeHash ≠ EMPTY_CODE_HASH)
    (hnp : .hegota ≤ fork → ∀ other : Address, a.pendingCode[other]? ≠ some codeHash)
    (hgood : (.hegota ≤ fork → ∀ other : Address, b.pendingCode[other]? ≠ some codeHash) →
      ∀ code, c.getCode codeHash = .ok code → code[0]? ≠ some 0xef) :
    ∀ code, c.getCode codeHash = .ok code → code[0]? ≠ some 0xef := by
  by_cases hb : ∃ other : Address, .hegota ≤ fork ∧ b.pendingCode[other]? = some codeHash
  · obtain ⟨other, hfk, ho⟩ := hb
    intro code hread
    rw [getCode_eq_of_not_mem hp hw hnw] at hread
    exact hab.pendingAdopted other codeHash ho hfk (fun hm => hnw (hw _ hm)) hempty (hnp hfk)
      code hread
  · exact hgood fun hfk other ho => hb ⟨other, hfk, ho⟩

/-- Two states in a row that each keep the origin of the code hashes keep it together. -/
theorem KeepsCodeOrigin.trans {a b c : TransactionState} (hab : KeepsCodeOrigin fork a b)
    (hbc : KeepsCodeOrigin fork b c) : KeepsCodeOrigin fork a c :=
  ⟨hab.readsLe.trans hbc.readsLe, hbc.parent.trans hab.parent,
    fun h hh => hbc.codeWrites h (hab.codeWrites h hh),
    fun x => (hbc.codeHash x).trans hab.codeHash hab.pending hbc.readsLe hbc.codeWrites,
    fun x hnw hne hempty hnp code hread => by
      by_cases hb : (c.getAccount x).codeHash = (b.getAccount x).codeHash
      -- A hash kept from the middle state names the code that it named there.
      · rw [getCode_eq_of_not_mem hbc.parent hbc.codeWrites hnw] at hread
        rw [hb] at hnw hne hempty hread hnp
        exact hab.adopted x (fun hm => hnw (hbc.codeWrites _ hm)) hne hempty hnp code hread
      · exact hab.good_of_middle hbc.parent hbc.codeWrites hnw hempty hnp
          (fun hnpb => hbc.adopted x hnw hb hempty hnpb) code hread,
    hab.pending.trans hab.codeHash hbc.readsLe hbc.codeWrites hbc.pending,
    fun x h hp hfk hnw hempty hnp code hread =>
      hab.good_of_middle hbc.parent hbc.codeWrites hnw hempty (fun _ => hnp)
        (fun hnpb => hbc.pendingAdopted x h hp hfk hnw hempty (hnpb hfk)) code hread⟩

/-- A state with the same writes and more reads keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.of_readsMore {tx tx' : TransactionState} (h : tx.ReadsMore tx') :
    KeepsCodeOrigin fork tx tx' := by
  have hw := h.rest
  have hpc : tx'.pendingCode = tx.pendingCode := by rw [hw]; rfl
  refine ⟨h.readsLe, by rw [hw]; rfl, fun _ hc => by rw [hw]; exact hc, fun x => ?_,
    .of_same fun x => by rw [hw]; rfl, .of_sub fun _ _ hp => hpc ▸ hp,
    .of_sub fun _ _ hp => hpc ▸ hp⟩
  refine .inr (.inr (.inl ?_))
  rw [hw]
  rfl

/-- The fresh state of a block has the code hashes of that block. -/
theorem CodeOrigin.ofBlock (block : BlockState) : CodeOrigin fork block (.ofBlock block) :=
  ⟨fun _ => .inr (.inr (.inl rfl)), .of_sub fun _ _ h => h⟩

/-- A later state that keeps the origin of the code hashes inherits it from an earlier state. -/
theorem CodeOrigin.of_keepsCodeOrigin {block : BlockState} {tx tx' : TransactionState}
    (hinv : CodeOrigin fork block tx) (hk : KeepsCodeOrigin fork tx tx') :
    CodeOrigin fork block tx' :=
  ⟨fun x => (hk.codeHash x).trans hinv.1 hinv.2 hk.readsLe hk.codeWrites,
    hinv.2.trans hinv.1 hk.readsLe hk.codeWrites hk.pending⟩

/-- A state with more reads and the same writes keeps the origin of the code hashes. -/
theorem CodeOrigin.of_readsMore {block : BlockState} {tx tx' : TransactionState}
    (hinv : CodeOrigin fork block tx) (h : tx.ReadsMore tx') : CodeOrigin fork block tx' :=
  hinv.of_keepsCodeOrigin (.of_readsMore h)

/-! ## Writes of a state -/

/-- A change of one account keeps the written codes. -/
theorem codeWrites_modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account} (h : tx.modifyState fork address f = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  obtain ⟨account, -, rfl⟩ := TransactionState.modifyState_eq_ok_iff.mp h
  split <;> rfl

/-- An adoption of code keeps the written codes. -/
theorem codeWrites_adoptCode (tx : TransactionState) (address : Address) (codeHash : Hash32) :
    (tx.adoptCode address codeHash).codeWrites = tx.codeWrites :=
  (TransactionState.adoptCode_fields tx address codeHash).2.2.1

/-- A move of ether keeps the written codes. -/
theorem codeWrites_moveEther {tx tx' : TransactionState} {sender recipient : Address}
    {amount : U256} (h : tx.moveEther fork sender recipient amount = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (codeWrites_modifyState h2).trans (codeWrites_modifyState h1)

/-- A touch of an account keeps the written codes. -/
theorem codeWrites_touchAccount (tx : TransactionState) (address : Address) :
    (tx.touchAccount address).codeWrites = tx.codeWrites := by
  unfold TransactionState.touchAccount
  split <;> rfl

/-- A write of storage keeps the written codes. -/
theorem codeWrites_setStorage {tx tx' : TransactionState} {address : Address} {key : Bytes32}
    {value : U256} (h : tx.setStorage address key value = .ok tx') :
    tx'.codeWrites = tx.codeWrites := by
  unfold TransactionState.setStorage at h
  split at h
  · cases h
  · cases h
    rfl

/-- A write of code keeps the written codes, or adds the code under one hash. -/
theorem codeWrites_setCode {tx tx' : TransactionState} {address : Address} {code : ByteArray}
    (h : tx.setCode fork address code = .ok tx') :
    tx'.codeWrites = tx.codeWrites ∨
      ∃ codeHash, tx'.codeWrites = tx.codeWrites.insert codeHash code := by
  dsimp only [TransactionState.setCode] at h
  split at h
  · exact .inl (codeWrites_modifyState h)
  · exact .inr ⟨_, codeWrites_modifyState h⟩

/-- A change of one account keeps the origin of the code hashes when the new hash has one.

The new hash is the empty one, a written one, the old one, or that of an account read before. -/
theorem KeepsCodeOrigin.modifyState {tx tx' : TransactionState} {address : Address}
    {f : Account → Except StateError Account}
    (hf : ∀ updated, f (tx.getAccount address) = .ok updated →
      updated.codeHash = EMPTY_CODE_HASH ∨ updated.codeHash ∈ tx.codeWrites ∨
        updated.codeHash = (tx.getAccount address).codeHash ∨
        .hegota ≤ fork ∧
          ∃ source ∈ tx.accountReads, updated.codeHash = (tx.getAccount source).codeHash)
    -- A new hash that is neither written nor empty names code that does not start with 0xef.
    (hgood : ∀ updated, f (tx.getAccount address) = .ok updated →
      updated.codeHash ∉ tx.codeWrites → updated.codeHash ≠ (tx.getAccount address).codeHash →
      updated.codeHash ≠ EMPTY_CODE_HASH →
      ∀ code, tx.getCode updated.codeHash = .ok code → code[0]? ≠ some 0xef)
    (h : tx.modifyState fork address f = .ok tx') : KeepsCodeOrigin fork tx tx' := by
  obtain ⟨updated, hupd, hself, hother⟩ := TransactionState.modifyState_eq_ok h
  have hw := codeWrites_modifyState h
  have hpc := TransactionState.pendingCode_modifyState h
  refine ⟨readsLe_modifyState h, TransactionState.parent_modifyState h, fun _ hc => hw ▸ hc,
    fun x => ?_, fun x hnw hne hempty _ code hread => ?_, .of_sub fun _ _ hp => hpc ▸ hp,
    .of_sub fun _ _ hp => hpc ▸ hp⟩
  rotate_left
  · rw [TransactionState.getCode_modifyState h] at hread
    rw [hw] at hnw
    by_cases hx : x = address
    · subst hx
      rw [hself] at hnw hne hempty hread
      exact hgood updated hupd hnw hne hempty code hread
    · rw [hother x hx] at hne
      exact absurd rfl hne
  unfold HashFrom
  rw [hw]
  by_cases hx : x = address
  · subst hx
    rw [hself]
    rcases hf updated hupd with he | hw' | heq | ⟨hfk, source, hs, heq⟩
    · exact .inl he
    · exact .inr (.inl hw')
    · exact .inr (.inr (.inl heq))
    · exact .inr (.inr (.inr (.inl
        ⟨hfk, source, (readsLe_modifyState h).accountReads _ hs, heq⟩)))
  · rw [hother x hx]
    exact .inr (.inr (.inl rfl))

/-- A change of one account that keeps its code hash keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.modifyState_of_keeps {tx tx' : TransactionState}
    {address : Address} {f : Account → Except StateError Account}
    (hf : ∀ account updated, f account = .ok updated → updated.codeHash = account.codeHash)
    (h : tx.modifyState fork address f = .ok tx') : KeepsCodeOrigin fork tx tx' :=
  .modifyState (fun _ hupd => .inr (.inr (.inl (hf _ _ hupd))))
    (fun _ hupd _ hne => absurd (hf _ _ hupd) hne) h

/-- A credit keeps the code hash of an account. -/
theorem codeHash_credit {address : Address} {amount : U256} {account updated : Account}
    (h : Account.credit address amount account = .ok updated) :
    updated.codeHash = account.codeHash := by
  rw [Account.credit_frame h]

/-- A move of ether keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.moveEther {tx tx' : TransactionState}
    {sender recipient : Address} {amount : U256}
    (h : tx.moveEther fork sender recipient amount = .ok tx') : KeepsCodeOrigin fork tx tx' := by
  unfold TransactionState.moveEther at h
  obtain ⟨mid, h1, h2⟩ := Base.bind_ok_iff.mp h
  exact (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => by
    rw [Account.debit_frame hf]) h1).trans
    (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => codeHash_credit hf) h2)

/-- A write of a balance keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.setAccountBalance {tx tx' : TransactionState}
    {address : Address} {amount : U256}
    (h : tx.setAccountBalance fork address amount = .ok tx') : KeepsCodeOrigin fork tx tx' :=
  .modifyState_of_keeps (fun _ _ hf => by cases hf; rfl) h

/-- A rise of a nonce keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.incrementNonce {tx tx' : TransactionState} {address : Address}
    (h : tx.incrementNonce fork address = .ok tx') : KeepsCodeOrigin fork tx tx' :=
  .modifyState_of_keeps (fun _ _ hf => by cases hf; rfl) h

/-- A successful move of the balance of a self-destructing account keeps the origin. -/
private theorem KeepsCodeOrigin.selfdestructTransfer {tx tx' : TransactionState}
    {originator beneficiary : Address}
    (h : selfdestructTransfer fork tx originator beneficiary = .ok tx') :
    KeepsCodeOrigin fork tx tx' := by
  unfold Evm.selfdestructTransfer at h
  split at h
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    split at h
    · exact (KeepsCodeOrigin.moveEther h1).trans (KeepsCodeOrigin.setAccountBalance h)
    · cases h
      exact KeepsCodeOrigin.moveEther h1
  · obtain ⟨mid, h1, h⟩ := Base.bind_ok_iff.mp h
    exact (KeepsCodeOrigin.modifyState_of_keeps (fun _ _ hf => codeHash_credit hf) h1).trans
      (KeepsCodeOrigin.setAccountBalance h)

/-- A write of storage keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.setStorage {tx tx' : TransactionState} {address : Address}
    {key : Bytes32} {value : U256} (h : tx.setStorage address key value = .ok tx') :
    KeepsCodeOrigin fork tx tx' := by
  have hsame : ∀ x, (tx'.getAccount x).codeHash = (tx.getAccount x).codeHash := fun x => by
    unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_setStorage h]
  have hpc : tx'.pendingCode = tx.pendingCode := by
    unfold TransactionState.setStorage at h
    split at h
    · cases h
    · cases h
      rfl
  refine ⟨readsLe_setStorage h, TransactionState.parent_setStorage h, fun _ hc => ?_,
    fun x => .inr (.inr (.inl ?_)), .of_same hsame, .of_sub fun _ _ hp => hpc ▸ hp,
    .of_sub fun _ _ hp => hpc ▸ hp⟩
  · unfold TransactionState.setStorage at h
    split at h
    · cases h
    · cases h
      exact hc
  · unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_setStorage h]

/-- A write of code keeps the origin of the code hashes.

It first records the code, unless the code is empty. -/
theorem KeepsCodeOrigin.setCode {tx tx' : TransactionState} {address : Address}
    {code : ByteArray} (h : tx.setCode fork address code = .ok tx') :
    KeepsCodeOrigin fork tx tx' := by
  dsimp only [TransactionState.setCode] at h
  split at h
  · exact .modifyState (fun _ hupd => by cases hupd; exact .inl (by assumption))
      (fun _ hupd _ _ hempty => by cases hupd; exact absurd (by assumption) hempty) h
  · have hk := KeepsCodeOrigin.modifyState (h := h) (fun _ hupd => by
      cases hupd
      exact .inr (.inl Std.ExtTreeMap.mem_insert_self))
      (fun _ hupd hnw => by cases hupd; exact absurd Std.ExtTreeMap.mem_insert_self hnw)
    refine KeepsCodeOrigin.trans ?_ hk
    exact ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ hx => Std.ExtTreeMap.mem_insert.mpr (.inr hx),
      fun _ => .inr (.inr (.inl rfl)), .of_same fun _ => rfl, .of_sub fun _ _ h => h,
      .of_sub fun _ _ h => h⟩

/-- A state that changes at most the code hash of one account, with the rest of `tx`.

Its block, reads, written codes and pending code hashes are those of `tx`. -/
private theorem KeepsCodeOrigin.of_codeHash {tx tx' : TransactionState} {address : Address}
    {codeHash : Hash32} (hp : tx'.parent = tx.parent) (hr : tx.ReadsLe tx')
    (hw : tx'.codeWrites = tx.codeWrites) (hpc : tx'.pendingCode = tx.pendingCode)
    (hother : ∀ x, x ≠ address → (tx'.getAccount x).codeHash = (tx.getAccount x).codeHash)
    (hself : (tx'.getAccount address).codeHash = (tx.getAccount address).codeHash ∨
      (tx'.getAccount address).codeHash = codeHash)
    (hfrom : HashFrom fork tx tx' address codeHash)
    (hgood : codeHash ∉ tx.codeWrites → codeHash ≠ (tx.getAccount address).codeHash →
      codeHash ≠ EMPTY_CODE_HASH →
      (.hegota ≤ fork → ∀ other : Address, tx.pendingCode[other]? ≠ some codeHash) →
      ∀ code, tx.getCode codeHash = .ok code → code[0]? ≠ some 0xef) :
    KeepsCodeOrigin fork tx tx' := by
  have hcode : tx'.getCode = tx.getCode := by
    funext h
    unfold TransactionState.getCode
    rw [hw, hp]
  refine ⟨hr, hp, fun _ hc => hw ▸ hc, fun x => ?_, fun x hnw hne hempty hnp code hread => ?_,
    .of_sub fun _ _ h => hpc ▸ h, .of_sub fun _ _ h => hpc ▸ h⟩
  · by_cases hx : x = address
    · subst hx
      rcases hself with heq | heq
      · exact .inr (.inr (.inl heq))
      · rw [heq]
        exact hfrom
    · exact .inr (.inr (.inl (hother x hx)))
  · by_cases hx : x = address
    · subst hx
      rcases hself with heq | heq
      · exact absurd heq hne
      · rw [heq] at hnw hne hempty hnp hread
        rw [hcode] at hread
        exact hgood (hw ▸ hnw) hne hempty hnp code hread
    · exact absurd (hother x hx) hne

/-- An adoption of the code hash of an account read before keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.adoptCode {tx : TransactionState} {address source : Address}
    (hfork : .hegota ≤ fork)
    -- The source holds code that does not start with 0xef.
    (hcode : ∀ code, tx.getCode (tx.getAccount source).codeHash = .ok code →
      code[0]? ≠ some 0xef)
    (hr : source ∈ tx.accountReads) :
    KeepsCodeOrigin fork tx (tx.adoptCode address (tx.getAccount source).codeHash) := by
  obtain ⟨hp, -, hw, -, -, -, hreads, hsreads, hpc⟩ :=
    TransactionState.adoptCode_fields tx address (tx.getAccount source).codeHash
  refine .of_codeHash (address := address) hp ⟨fun _ h => hreads ▸ h, fun _ _ h => hsreads ▸ h⟩
    hw hpc (fun x hx => ?_) ?_ (.inr (.inr (.inr (.inl ⟨hfork, source, hreads ▸ hr, rfl⟩))))
    (fun _ _ _ _ => hcode)
  · unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_adoptCode_of_ne tx _ hx]
  · unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_adoptCode_self]
    cases tx.getAccountOptional address
    · exact .inl rfl
    · exact .inr rfl

/-- From Hegotá, an adoption of a pending code hash keeps the origin of the code hashes. -/
theorem KeepsCodeOrigin.adoptCode_of_pending {tx : TransactionState} {address other : Address}
    {codeHash : Hash32} (hfork : .hegota ≤ fork)
    (hpending : tx.pendingCode[other]? = some codeHash) :
    KeepsCodeOrigin fork tx (tx.adoptCode address codeHash) := by
  obtain ⟨hp, -, hw, -, -, -, hreads, hsreads, hpc⟩ :=
    TransactionState.adoptCode_fields tx address codeHash
  refine .of_codeHash (address := address) hp ⟨fun _ h => hreads ▸ h, fun _ _ h => hsreads ▸ h⟩
    hw hpc (fun x hx => ?_) ?_ (.inr (.inr (.inr (.inr ⟨hfork, other, hpending⟩))))
    (fun _ _ _ hnp => absurd hpending (hnp hfork other))
  · unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_adoptCode_of_ne tx _ hx]
  · unfold TransactionState.getAccount
    rw [TransactionState.getAccountOptional_adoptCode_self]
    cases tx.getAccountOptional address
    · exact .inl rfl
    · exact .inr rfl

/-- A record of the code hash of a read source as pending keeps the origin of the code hashes.

The source holds code that does not start with 0xef. -/
theorem KeepsCodeOrigin.setPendingCode {tx : TransactionState} {address source : Address}
    (hcode : ∀ code, tx.getCode (tx.getAccount source).codeHash = .ok code →
      code[0]? ≠ some 0xef)
    (hr : source ∈ tx.accountReads) :
    KeepsCodeOrigin fork tx (tx.setPendingCode address (tx.getAccount source).codeHash) := by
  have hget : ∀ (a : Address) (h : Hash32),
      (tx.pendingCode.insert address (tx.getAccount source).codeHash)[a]? = some h →
      a = address ∧ h = (tx.getAccount source).codeHash ∨ tx.pendingCode[a]? = some h := by
    intro a h ha
    rw [Std.ExtTreeMap.getElem?_insert] at ha
    split at ha
    · next heq =>
      cases ha
      exact .inl ⟨(Std.LawfulEqCmp.compare_eq_iff_eq.mp heq).symm, rfl⟩
    · exact .inr ha
  refine ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
    .of_same fun _ => rfl, fun a h ha _ => ?_, fun a h ha _ _ _ hnp code hread => ?_⟩
  · rcases hget a h ha with ⟨-, rfl⟩ | ho
    · exact .inr (.inr (.inl ⟨source, hr, rfl⟩))
    · exact .inr (.inr (.inr ⟨a, ho⟩))
  · rcases hget a h ha with ⟨-, rfl⟩ | ho
    · exact hcode code hread
    · exact absurd ho (hnp a)

/-- An erasure of a pending code hash keeps the origin of the code hashes. -/
private theorem KeepsCodeOrigin.erasePending (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin fork tx { tx with pendingCode := tx.pendingCode.erase address } := by
  have hsub : ∀ (a : Address) (h : Hash32),
      (tx.pendingCode.erase address)[a]? = some h → tx.pendingCode[a]? = some h := by
    intro a h ha
    rw [Std.ExtTreeMap.getElem?_erase] at ha
    split at ha
    · cases ha
    · exact ha
  exact ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
    .of_same fun _ => rfl, .of_sub hsub, .of_sub hsub⟩

/-- From Hegotá, the write of the pending code hash of one address keeps the origin. -/
theorem KeepsCodeOrigin.writePendingCodeOf (hfork : .hegota ≤ fork) (tx : TransactionState)
    (address : Address) : KeepsCodeOrigin fork tx (tx.writePendingCodeOf address) := by
  unfold TransactionState.writePendingCodeOf
  split
  · next codeHash hpending =>
    have hk := KeepsCodeOrigin.adoptCode_of_pending (address := address) hfork hpending
    refine hk.trans ?_
    have he := KeepsCodeOrigin.erasePending (fork := fork) (tx.adoptCode address codeHash) address
    rw [(TransactionState.adoptCode_fields tx address codeHash).2.2.2.2.2.2.2.2] at he
    exact he
  · exact .refl tx

/-- The clear of the pending code hashes keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_clearPending (tx : TransactionState) :
    KeepsCodeOrigin fork tx { tx with pendingCode := ∅ } :=
  ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
    .of_same fun _ => rfl, .of_sub fun _ _ h => by simp at h, .of_sub fun _ _ h => by simp at h⟩

/-- The write of the pending code hashes keeps the origin of the code hashes.

Each adopted hash is pending in the state before the write. -/
theorem keepsCodeOrigin_writePendingCode (tx : TransactionState) :
    KeepsCodeOrigin fork tx (tx.writePendingCode fork) := by
  by_cases hfork : fork < .hegota
  · rw [TransactionState.writePendingCode_of_lt _ hfork]
    exact .refl tx
  have hk : .hegota ≤ fork := Nat.le_of_not_lt hfork
  unfold TransactionState.writePendingCode
  simp only [hfork, ↓reduceIte]
  refine KeepsCodeOrigin.trans ?_ (keepsCodeOrigin_clearPending _)
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  have mem : ∀ p ∈ tx.pendingCode.toList, tx.pendingCode[p.1]? = some p.2 := fun p hp =>
    Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp
  generalize tx.pendingCode.toList = l at mem
  -- Each adoption keeps the pending code hashes, so the next one is still pending.
  suffices ∀ t, KeepsCodeOrigin fork tx t → t.pendingCode = tx.pendingCode →
      KeepsCodeOrigin fork tx (l.foldl (fun t p => t.adoptCode p.1 p.2) t) from
    this tx (.refl tx) rfl
  induction l with
  | nil => exact fun t ht _ => ht
  | cons p l ih =>
    intro t ht hpc
    have hp : t.pendingCode[p.1]? = some p.2 := by
      rw [hpc]
      exact mem p List.mem_cons_self
    exact ih (fun q hq => mem q (List.mem_cons_of_mem _ hq)) _
      (ht.trans (.adoptCode_of_pending hk hp))
      ((TransactionState.adoptCode_fields t p.1 p.2).2.2.2.2.2.2.2.2.trans hpc)

/-- A rollback to a snapshot on the same block keeps the snapshot's origin of the code hashes. -/
theorem KeepsCodeOrigin.restoreTxState {tx snapshot : TransactionState}
    (hr : snapshot.ReadsLe tx) (hp : tx.parent = snapshot.parent) :
    KeepsCodeOrigin fork snapshot (tx.restoreTxState snapshot) := by
  -- The written codes never shrink, since a rollback restores those of its snapshot.
  have hs := sameWrites_restoreTxState tx snapshot
  -- The reads of the rollback are those of the frame that it undoes.
  refine ⟨⟨hr.accountReads, hr.storageReads⟩, hp, fun _ hc => hs.codeWrites ▸ hc,
    fun x => .inr (.inr (.inl ?_)), .of_same fun x => by rw [hs.getAccount hp x],
    .of_sub fun _ _ h => h, .of_sub fun _ _ h => h⟩
  rw [hs.getAccount hp x]

/-- A touch of an account keeps the origin of the code hashes. -/
private theorem KeepsCodeOrigin.touchAccount (tx : TransactionState) (address : Address) :
    KeepsCodeOrigin fork tx (tx.touchAccount address) := by
  have hw := codeWrites_touchAccount tx address
  obtain ⟨hacc, hst⟩ := TransactionState.reads_touchAccount tx address
  have hsame : ∀ x, ((tx.touchAccount address).getAccount x).codeHash =
      (tx.getAccount x).codeHash := fun x => by
    by_cases hne : x = address
    · subst hne
      rw [TransactionState.getAccount_touchAccount_self]
    · rw [TransactionState.getAccount_touchAccount hne]
  have hpc : (tx.touchAccount address).pendingCode = tx.pendingCode := by
    unfold TransactionState.touchAccount
    split <;> rfl
  exact ⟨⟨fun x hx => hacc ▸ hx, fun x k hk => hst ▸ hk⟩,
    TransactionState.parent_touchAccount tx address, fun _ hc => hw ▸ hc,
    fun x => .inr (.inr (.inl (hsame x))), .of_same hsame, .of_sub fun _ _ h => hpc ▸ h,
    .of_sub fun _ _ h => hpc ▸ h⟩

omit [GasMeter Meter] in
/-- The end of a successful SELFDESTRUCT keeps the origin of the code hashes. -/
private theorem keepsCodeOrigin_finishSelfdestruct {beneficiary : Address} {refund : Nat}
    {evm after : Evm fork Meter} (h : finishSelfdestruct fork beneficiary refund evm = .ok after) :
    KeepsCodeOrigin fork evm.state after.state := by
  obtain ⟨-, st, hst, rfl⟩ := finishSelfdestruct_eq_ok h
  exact .selfdestructTransfer hst

/-! ## Steps of a frame -/

/-- Each write of a step keeps the origin of the code hashes, in any frame.

A step changes no code hash.

From Hegotá, SETCODEFROM records the hash of an account it read as pending. -/
theorem stepRules_keepsCodeOrigin :
    StepRules fork (fun a b : Evm fork Meter => KeepsCodeOrigin fork a.state b.state) where
  trans := KeepsCodeOrigin.trans
  static h := .of_readsMore h.tracker
  sstore _ _ _ _ h _ := .setStorage h
  tstore _ _ _ _ :=
    ⟨⟨fun _ h => h, fun _ _ h => h⟩, rfl, fun _ h => h, fun _ => .inr (.inr (.inl rfl)),
      .of_same fun _ => rfl, .of_sub fun _ _ h => h, .of_sub fun _ _ h => h⟩
  log _ hs _ _ _ := by rw [hs]; exact .refl _
  selfdestruct _ _ h := keepsCodeOrigin_finishSelfdestruct h
  incrementNonce _ _ _ h := .incrementNonce h
  setPendingCode _ _ _ hv hr := .setPendingCode (fun code hread => by
    obtain ⟨-, -, stored, hstored, hef⟩ := validSource_eq_true hv
    rw [hstored, Except.ok.injEq] at hread
    exact hread ▸ hef) hr
  incorporate h := by rw [state_incorporateChild]; exact h

/-- A successful APPROVE keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_approveStep {evm after : Evm fork Meter}
    (h : approveStep evm = .ok after) : KeepsCodeOrigin fork evm.state after.state :=
  rel_approveStep KeepsCodeOrigin.refl KeepsCodeOrigin.trans KeepsCodeOrigin.incrementNonce
    KeepsCodeOrigin.setAccountBalance KeepsCodeOrigin.setStorage h

/-! ## Messages -/

/-- The state that a message enters keeps the origin of the code hashes of its sender state. -/
theorem keepsCodeOrigin_entered {message : Message fork}
    {state entry : TransactionState} {substate entrySubstate : Substate}
    (hentry : Entered fork message state substate entry entrySubstate) :
    KeepsCodeOrigin fork state entry := by
  have hstart : KeepsCodeOrigin fork state (startState fork message state) := by
    unfold startState
    split
    · exact .touchAccount state message.currentTarget
    · exact .refl state
  rcases hentry with ⟨-, rfl, -⟩ | ⟨-, hm, -⟩
  · exact hstart
  · exact hstart.trans (.moveEther hm)

/-- A rollback on error keeps the origin of the code hashes, when the frame keeps it. -/
private theorem keepsCodeOrigin_rollbackOnError {snapshot : TransactionState}
    {ended : Evm fork Meter} (hk : KeepsCodeOrigin fork snapshot ended.state) :
    KeepsCodeOrigin fork snapshot (rollbackOnError snapshot ended).state := by
  unfold rollbackOnError
  split
  -- A rollback restores a snapshot with the same block.
  · exact .restoreTxState hk.readsLe hk.parent
  · exact hk

/-- A preparation of a creation keeps the origin of the code hashes. -/
theorem keepsCodeOrigin_prepareCreation {state prepared : TransactionState}
    {address : Address} (hp : prepareCreation fork state address = .ok prepared) :
    KeepsCodeOrigin fork state prepared := by
  have hwipe :
      KeepsCodeOrigin fork state ((state.destroyStorage address).markAccountCreated address) :=
    ⟨⟨fun _ h => h, fun _ _ h => TransactionState.mem_storageReads_destroyStorage_of_mem h⟩, rfl,
      fun _ hc => hc, fun _ => .inr (.inr (.inl rfl)), .of_same fun _ => rfl,
      .of_sub fun _ _ h => h, .of_sub fun _ _ h => h⟩
  unfold prepareCreation at hp
  split at hp
  · exact hwipe.trans (.incrementNonce (Base.mapError_ok_iff.mp hp))
  · cases hp
    exact hwipe

/-- The state after a successful deposit of code, with the fork of a written pending code hash. -/
private theorem depositCode_state {snapshot : TransactionState} {evm after : Evm fork Meter}
    (h : depositCode fork snapshot evm = .ok after) :
    after.state = evm.state.restoreTxState snapshot ∨ after.state = evm.state ∨
      evm.state.setCode fork evm.message.currentTarget evm.output = .ok after.state ∨
      (.hegota ≤ fork ∧ after.state = evm.state.writePendingCodeOf evm.message.currentTarget) := by
  unfold depositCode at h
  dsimp only at h
  split at h
  · cases h
    exact .inl rfl
  split at h
  · next hp =>
    split at h
    · cases h
      exact .inl rfl
    · obtain ⟨_, -, h⟩ := Base.bind_ok_iff.mp h
      cases h
      exact .inr (.inr (.inr ⟨hp.1, rfl⟩))
  split at h
  · cases h
    exact .inl rfl
  split at h
  · cases h
    exact .inl rfl
  split at h
  · cases h
    split
    · exact .inl rfl
    · exact .inr (.inl rfl)
  split at h
  · cases h
    exact .inl rfl
  obtain ⟨st, hst, h⟩ := Base.bind_ok_iff.mp h
  cases h
  exact .inr (.inr (.inl (Base.mapError_ok_iff.mp hst)))

/-- A deposit of code keeps the origin of the code hashes of the state before the creation. -/
private theorem keepsCodeOrigin_depositCode {state prepared : TransactionState}
    {address : Address} {evm after : Evm fork Meter}
    (hp : prepareCreation fork state address = .ok prepared)
    (hk : KeepsCodeOrigin fork prepared evm.state) (hd : depositCode fork state evm = .ok after) :
    KeepsCodeOrigin fork state after.state := by
  have hprep := keepsCodeOrigin_prepareCreation hp
  rcases depositCode_state hd with hs | hs | hs | ⟨hfork, hs⟩
  · rw [hs]
    exact .restoreTxState (hprep.readsLe.trans hk.readsLe) (hk.parent.trans hprep.parent)
  · rw [hs]
    exact hprep.trans hk
  -- A creation gives its address the hash of a code that it writes first.
  · exact (hprep.trans hk).trans (.setCode hs)
  -- From Hegotá, it may instead adopt the code hash pending at its address.
  · rw [hs]
    exact (hprep.trans hk).trans (.writePendingCodeOf hfork _ _)

/-- By induction on gas, calls and creations keep the origin of the code hashes. -/
private theorem keepsCodeOrigin_induction [LawfulGasMeter Meter] (n : Nat) :
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processMessage fork message state substate meter held = .ok ended →
        KeepsCodeOrigin fork state ended.val.state) ∧
    (∀ (message : Message fork) (state : TransactionState) (substate : Substate) (meter : Meter)
      (held : GasMeter.gasHeld meter ≤ message.gas), message.gas = n →
      ∀ ended, processCreateMessage fork message state substate meter held = .ok ended →
        KeepsCodeOrigin fork state ended.val.state) :=
  stepRules_keepsCodeOrigin.processMessage_of_approve keepsCodeOrigin_approveStep
    (M := fun _ state _ _ ended => KeepsCodeOrigin fork state ended.state)
    (fun hentry hrun =>
      keepsCodeOrigin_rollbackOnError ((keepsCodeOrigin_entered hentry).trans hrun))
    (fun hp hm hd => keepsCodeOrigin_depositCode hp hm hd)
    (fun h => h) n

/-- A call that returns a frame keeps the origin of the code hashes of the state it starts from. -/
theorem keepsCodeOrigin_processMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processMessage fork message state substate meter held = .ok ended) :
    KeepsCodeOrigin fork state ended.val.state :=
  (keepsCodeOrigin_induction message.gas).1 message state substate meter held rfl ended h

/-- A creation that returns a frame keeps the origin of the code hashes of its start state. -/
theorem keepsCodeOrigin_processCreateMessage [LawfulGasMeter Meter] {message : Message fork}
    {state : TransactionState} {substate : Substate} {meter : Meter}
    {held : GasMeter.gasHeld meter ≤ message.gas}
    {ended : { evm : Evm fork Meter // GasMeter.gasHeld evm.gas ≤ message.gas }}
    (h : processCreateMessage fork message state substate meter held = .ok ended) :
    KeepsCodeOrigin fork state ended.val.state :=
  (keepsCodeOrigin_induction message.gas).2 message state substate meter held rfl ended h

end EthLib.Execution.Evm
