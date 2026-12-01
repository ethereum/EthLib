module

public import EthLib.Cryptography.Proofs.Hash.Keccak.Transcript
public import EthLib.Cryptography.Proofs.Sponge.MapGraph
import EthLib.Cryptography.Proofs.Sponge.MapGraphReplay

/-!
# Proofs: the Keccak-256 hashes of a transcript, found by digest and length

An extractor asks for the listed message of a given length with a given digest.

A store of the sponge graph answers it.

The replay of each query of the transcript writes only a few entries of the store.

The key of a node is its digest and the length of its message.

It reads them from the state, the depth and the last block of the node, not from its whole path.

That works because the padding of Keccak-256 lies in the last block.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

open EthLib.Base EthLib.Cryptography.Sponge

/--
The key of a Keccak-256 node: its digest and its message length in bytes, if its last block unpads.

The node is at depth `depth`, has the state `y`, and its last block is `B`.

The depth is at least one; at depth zero the length is not meaningful. -/
def key256 (depth : Nat) (y : SpongeState256) (B : BitVec 256 × BitVec 832) :
    Option (Vector UInt8 DIGEST_LEN_256 × Nat) :=
  match unpad RATE_256 ⟨(blockBytes B).toArray⟩ with
  | some m => some (digestEquiv y.1.1, RATE_256 * (depth - 1) + m.size)
  | none => none

/-- The keys of a store of the sponge graph of Keccak-256. -/
abbrev GraphKey256 : Type :=
  MapGraph.Key (BitVec 256) (BitVec 832) (BitVec 512) (Vector UInt8 DIGEST_LEN_256 × Nat)

variable {M : Type} [DMap M GraphKey256 MapGraph.Val]

/-- The store `g` after the replay of a transcript of Keccak states from the zero state.

The theorems start from a store `g` with no entry. -/
def transcriptGraphOn256 (g : M) (log : List (PermEntry State)) : M :=
  (MapGraph.graph (M := M) key256).run (MapGraph.initOn g ((0, 0), 0))
    (log.map (PermEntry.map spongeEquiv))

/-- **The message of `len` bytes with the digest `d` that the store resolves**, or none.

On the store of a transcript, it is the only listed message of that length with that digest. -/
def preimage256 (g : M) (d : Vector UInt8 DIGEST_LEN_256) (len : Nat) : Option ByteArray :=
  match MapGraph.resolve g (d, len) with
  | some p => unpad RATE_256 (spongeBlocksBytes p.2)
  | none => none

/-- The first forward answer that the store holds at a Keccak state. -/
def forward256 (g : M) (x : State) : Option State :=
  match MapGraph.forward g (spongeEquiv x) with
  | some y => some (spongeEquiv.symm y)
  | none => none

/-- The key of a state with a path is its digest and the length of the message the path unpads to.

It is none when the path does not unpad. -/
theorem keyOf_key256 (p : SpongeState256 × List (BitVec 256 × BitVec 832)) :
    MapGraph.keyOf key256 p =
      (unpad RATE_256 (spongeBlocksBytes p.2)).map fun m => (digestEquiv p.1.1.1, m.size) := by
  obtain ⟨y, β⟩ := p
  induction β using List.reverseRecOn with
  | nil =>
    -- The root has no key, and the empty string unpads to no message.
    simp only [MapGraph.keyOf, List.getLast?_nil]
    rw [show spongeBlocksBytes [] = ByteArray.empty from rfl, unpad_empty (by decide)]
    rfl
  | append_singleton γ B _ =>
    -- The blocks before the last are whole blocks, so the padding lies in the last block.
    have hγ : (spongeBlocksBytes γ).size % RATE_256 = 0 := by
      rw [size_spongeBlocksBytes, Nat.mul_mod_right]
    have hB : (ByteArray.mk (blockBytes B).toArray).size = RATE_256 := by
      simp [ByteArray.size, RATE_256]
    simp only [MapGraph.keyOf, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      key256, List.length_append, List.length_singleton, Nat.add_sub_cancel,
      spongeBlocksBytes_append_singleton, unpad_append_block hγ hB]
    cases unpad RATE_256 ⟨(blockBytes B).toArray⟩ with
    | none => rfl
    | some m => simp [ByteArray.size_append, size_spongeBlocksBytes]

/-- **The store finds the only listed message of `len` bytes with the digest `d`.**

The store starts from a map with no entry.

It finds `m` exactly when `m` is listed with `d`, has `len` bytes, and no other such message is. -/
theorem preimage256_transcriptGraphOn256_eq_some_iff {g0 : M} (hg0 : ∀ k, DMap.get? g0 k = none)
    (log : List (PermEntry State)) (d : Vector UInt8 DIGEST_LEN_256) (len : Nat) (m : ByteArray) :
    preimage256 (transcriptGraphOn256 g0 log) d len = some m ↔
      (m, d) ∈ transcriptPaths256 log ∧ m.size = len ∧
        ∀ m', (m', d) ∈ transcriptPaths256 log → m'.size = len → m' = m := by
  -- A state has key `(d, len)` exactly when its digest is `d` and its path unpads to `len` bytes.
  have hkey : ∀ q : SpongeState256 × List (BitVec 256 × BitVec 832),
      MapGraph.keyOf key256 q = some (d, len) ↔
        ∃ m', unpad RATE_256 (spongeBlocksBytes q.2) = some m' ∧ digestEquiv q.1.1.1 = d ∧
          m'.size = len := by
    intro q
    rw [keyOf_key256]
    constructor
    · intro h
      obtain ⟨m', hu, he⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact ⟨m', hu, h1, h2⟩
    · rintro ⟨m', hu, rfl, rfl⟩
      rw [hu]
      rfl
  unfold preimage256
  unfold transcriptGraphOn256
  constructor
  · intro h
    split at h
    · next p hp =>
      obtain ⟨hmem, hk, huniq⟩ := (MapGraph.resolve_run_initOn_eq_some_iff _ hg0 _ _ _ _).1 hp
      obtain ⟨m₀, hu, hd, hlen⟩ := (hkey p).1 hk
      obtain rfl : m₀ = m := Option.some.inj (hu.symm.trans h)
      refine ⟨mem_transcriptPaths256_iff_exists_mem_chains.2 ⟨p, hmem, hu, hd⟩, hlen,
        fun m' hm' hlen' => ?_⟩
      -- The rooted state of another such message has the key too, so it is the found one.
      obtain ⟨q, hq, hqu, hqd⟩ := mem_transcriptPaths256_iff_exists_mem_chains.1 hm'
      obtain rfl := huniq q hq ((hkey q).2 ⟨m', hqu, hqd, hlen'⟩)
      exact Option.some.inj (hqu.symm.trans hu)
    · cases h
  · rintro ⟨hm, hlen, huniq⟩
    obtain ⟨p, hp, hu, hd⟩ := mem_transcriptPaths256_iff_exists_mem_chains.1 hm
    have hres := (MapGraph.resolve_run_initOn_eq_some_iff key256 hg0 ((0, 0), 0)
      (log.map (PermEntry.map spongeEquiv)) (d, len) p).2
        ⟨hp, (hkey p).2 ⟨m, hu, hd, hlen⟩, fun q hq hqk => ?_⟩
    · rw [hres]
      exact hu
    -- Another rooted state with the key unpads to the same message, so it has the same path.
    obtain ⟨m', hqu, hqd, hqlen⟩ := (hkey q).1 hqk
    obtain rfl := huniq m' (mem_transcriptPaths256_iff_exists_mem_chains.2 ⟨q, hq, hqu, hqd⟩) hqlen
    have hpath : q.2 = p.2 := spongeBlocksBytes_injective
      ((pad_eq_of_unpad_eq_some hqu).symm.trans (pad_eq_of_unpad_eq_some hu))
    exact List.inj_on_of_nodup_map (nodup_map_snd_chains_replay _ _) hq hp hpath

/--
**The store finds none exactly when no listed message of `len` bytes has digest `d`, or two do.**

The store starts from a map with no entry. -/
theorem preimage256_transcriptGraphOn256_eq_none_iff {g0 : M} (hg0 : ∀ k, DMap.get? g0 k = none)
    (log : List (PermEntry State)) (d : Vector UInt8 DIGEST_LEN_256) (len : Nat) :
    preimage256 (transcriptGraphOn256 g0 log) d len = none ↔
      ∀ m, (m, d) ∈ transcriptPaths256 log → m.size = len →
        ∃ m', m' ≠ m ∧ (m', d) ∈ transcriptPaths256 log ∧ m'.size = len := by
  constructor
  · intro h m hm hlen
    by_contra hc
    -- Without another such message, the store would find `m`.
    have hfind := (preimage256_transcriptGraphOn256_eq_some_iff hg0 log d len m).2
      ⟨hm, hlen, fun m' hm' hlen' => by_contra fun hne => hc ⟨m', hne, hm', hlen'⟩⟩
    rw [h] at hfind
    cases hfind
  · intro h
    cases hp : preimage256 (transcriptGraphOn256 g0 log) d len with
    | none => rfl
    | some m =>
      -- A found message is listed, and the other message of the hypothesis contradicts it.
      obtain ⟨hm, hlen, huniq⟩ :=
        (preimage256_transcriptGraphOn256_eq_some_iff hg0 log d len m).1 hp
      obtain ⟨m', hne, hm', hlen'⟩ := h m hm hlen
      exact absurd (huniq m' hm' hlen') hne

/-- **The store holds the first forward answers of the transcript.**

The store starts from a map with no entry. -/
theorem forward256_transcriptGraphOn256 {g0 : M} (hg0 : ∀ k, DMap.get? g0 k = none)
    (log : List (PermEntry State)) (x : State) :
    forward256 (transcriptGraphOn256 g0 log) x = firstForward log x := by
  -- The store reads the transcript as sponge states; that change keeps each first forward answer.
  unfold forward256
  rw [transcriptGraphOn256, MapGraph.forward_run_initOn _ hg0, firstForward_map]
  cases firstForward log x <;> simp

end EthLib.Cryptography.Hash.Keccak
