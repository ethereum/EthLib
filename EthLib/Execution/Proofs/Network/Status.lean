module

public import EthLib.Execution.Network.Status
public import EthLib.Networking.Proofs.Devp2p.ForkId
import EthLib.Base.Proofs.CodeInjective

/-!
# Proofs: Status and BlockRangeUpdate

Each message reads back from its RLP item on the versions that use its form.

A Status reads from no other item.

A node accepts a Status exactly when the version matches and the fork identifier passes.

From eth/69, the range must also not start after it ends.

At every version, the network ID and the genesis hash play no part.
-/

@[expose] public section

namespace EthLib.Execution.Network

open EthLib.Base
open EthLib.Networking.Devp2p
open EthLib.Serialization.Rlp

instance : LawfulCodec BlockRange where
  ofItem_toItem r := by
    show (Codec.ofItem (.list r.items) : Except RlpError BlockRange) = _
    simp_fixed_list_roundtrip Codec.ofItem BlockRange.items
  toItem_of_ofItem {item r} h := by
    obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
    rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨x, rfl, h1⟩ := Item.field_bind_eq_ok.mp hrest
    obtain ⟨y, rfl, h2⟩ := Item.field_bind_eq_ok.mp h1
    obtain ⟨z, rfl, h3⟩ := Item.field_bind_eq_ok.mp h2
    cases h3
    rfl

namespace Status

/-- The Status of eth/68 reads back on eth/68. -/
theorem ofItem_eth68 (v n td : Nat) (h g : Hash32) (id : ForkId) :
    ofItem .eth68 (eth68 v n td h g id).toItem = .ok (eth68 v n td h g id) := by
  simp [ofItem, toItem, Item.fields, Item.toItems, Item.field_toItem, bind, Except.bind, pure,
    Except.pure]

/-- The Status of eth/69 reads back on every version from eth/69 on. -/
theorem ofItem_eth69 {version : EthVersion} (hv : version ≠ .eth68) (v n : Nat) (g : Hash32)
    (id : ForkId) (r : BlockRange) :
    ofItem version (eth69 v n g id r).toItem = .ok (eth69 v n g id r) := by
  simp [ofItem, toItem, hv, BlockRange.items, Item.fields, Item.toItems, Item.field_toItem, bind,
    Except.bind, pure, Except.pure]

/-- eth/68 rejects the Status of eth/69, which has seven fields. -/
theorem ofItem_eth68_of_eth69 (v n : Nat) (g : Hash32) (id : ForkId) (r : BlockRange) :
    ofItem .eth68 (eth69 v n g id r).toItem = .error (.wrongFieldCount 6 7) := by
  simp [ofItem, toItem, BlockRange.items, Item.fields, Item.toItems, bind, Except.bind]

/-- Every version from eth/69 on rejects the Status of eth/68, which has six fields. -/
theorem ofItem_of_eth68 {version : EthVersion} (hv : version ≠ .eth68) (v n td : Nat)
    (h g : Hash32) (id : ForkId) :
    ofItem version (eth68 v n td h g id).toItem = .error (.wrongFieldCount 7 6) := by
  simp [ofItem, toItem, hv, Item.fields, Item.toItems, bind, Except.bind]

/-- A Status reads exactly from its own RLP item, on a version that uses its form.

eth/68 reads only the six fields of its form, and every later version only the seven of its own. -/
theorem ofItem_eq_ok_iff {version : EthVersion} {item : Item} {s : Status} :
    ofItem version item = .ok s ↔
      item = s.toItem ∧ match s with
        | .eth68 .. => version = .eth68
        | .eth69 .. => version ≠ .eth68 := by
  constructor
  · intro h
    unfold ofItem at h
    split at h
    · rename_i hv
      obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
      rcases items with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hlen
      obtain ⟨x₁, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
      obtain ⟨x₂, rfl, h₂⟩ := Item.field_bind_eq_ok.mp h₁
      obtain ⟨x₃, rfl, h₃⟩ := Item.field_bind_eq_ok.mp h₂
      obtain ⟨x₄, rfl, h₄⟩ := Item.field_bind_eq_ok.mp h₃
      obtain ⟨x₅, rfl, h₅⟩ := Item.field_bind_eq_ok.mp h₄
      obtain ⟨x₆, rfl, h₆⟩ := Item.field_bind_eq_ok.mp h₅
      cases h₆
      exact ⟨rfl, hv⟩
    · rename_i hv
      obtain ⟨items, rfl, hlen, hrest⟩ := Item.fields_bind_eq_ok.mp h
      rcases items with
        _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hlen
      obtain ⟨x₁, rfl, h₁⟩ := Item.field_bind_eq_ok.mp hrest
      obtain ⟨x₂, rfl, h₂⟩ := Item.field_bind_eq_ok.mp h₁
      obtain ⟨x₃, rfl, h₃⟩ := Item.field_bind_eq_ok.mp h₂
      obtain ⟨x₄, rfl, h₄⟩ := Item.field_bind_eq_ok.mp h₃
      obtain ⟨x₅, rfl, h₅⟩ := Item.field_bind_eq_ok.mp h₄
      obtain ⟨x₆, rfl, h₆⟩ := Item.field_bind_eq_ok.mp h₅
      obtain ⟨x₇, rfl, h₇⟩ := Item.field_bind_eq_ok.mp h₆
      cases h₇
      exact ⟨rfl, hv⟩
  · rintro ⟨rfl, hs⟩
    cases s with
    | eth68 v n td h g id =>
      subst hs
      exact ofItem_eth68 v n td h g id
    | eth69 v n g id r => exact ofItem_eth69 hs v n g id r

end Status

/-- Two errors with one code come from one constructor. -/
theorem StatusError.code_injective (e₁ e₂ : StatusError) (h : e₁.code = e₂.code) :
    e₁.ctorIdx = e₂.ctorIdx := by
  code_injective StatusError.code

/--
A node accepts a Status from eth/69 on that carries three things.

They are the negotiated version, the node's own fork identifier and a range in order.

A range is in order when it does not start after it ends.

The forks of the node must fit rule 1a, and its head must be a real block.
-/
theorem checkStatus_own {version : EthVersion} {s : ForkSchedule} {number timestamp : Nat}
    (hs : s.Separated) (hn : number ≤ TIMESTAMP_THRESHOLD) (networkId : Nat) (genesis : Hash32)
    {r : BlockRange} (hr : r.earliest ≤ r.latest) :
    checkStatus version s number timestamp
      (.eth69 version.number networkId genesis (s.forkId number timestamp) r) = .ok () := by
  simp [checkStatus, Status.version, Status.forkId,
    s.validatePeerForkId_forkId_self number timestamp hs hn,
    BlockRange.Valid, hr, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- A Status of the eth/69 form gets one verdict for all the ranges in order that it may carry.

So a node rejects no peer for how far the range of its Status reaches. -/
theorem checkStatus_range {version : EthVersion} {s : ForkSchedule} {number timestamp : Nat}
    (v networkId : Nat) (genesis : Hash32) (forkId : ForkId) {r r' : BlockRange}
    (hr : r.Valid) (hr' : r'.Valid) :
    checkStatus version s number timestamp (.eth69 v networkId genesis forkId r) =
      checkStatus version s number timestamp (.eth69 v networkId genesis forkId r') := by
  simp [checkStatus, Status.version, Status.forkId, hr, hr']

/-- A node accepts a Status exactly when three conditions hold. -/
theorem checkStatus_eq_ok_iff {version : EthVersion} {s : ForkSchedule} {number timestamp : Nat}
    -- Let `status` be the Status of the peer.
    {status : Status} :
    -- The node accepts the Status, whatever its network ID and genesis hash.
    checkStatus version s number timestamp status = .ok () ↔
      -- The Status carries the version of the node.
      status.version = version.number ∧
        -- Its fork identifier passes the check of the node.
        s.validatePeerForkId number timestamp status.forkId = .ok () ∧
        -- The third condition depends on the form of the Status.
        match status with
        -- The eth/68 form carries no range, so it needs nothing more.
        | .eth68 .. => True
        -- From eth/69, the range does not start after it ends, so a range of one block passes.
        | .eth69 _ _ _ _ r => r.earliest ≤ r.latest := by
  unfold checkStatus
  by_cases hv : status.version = version.number
  · cases hf : s.validatePeerForkId number timestamp status.forkId with
    | error e => simp [hv, Except.mapError, bind, Except.bind]
    | ok u =>
      cases status with
      | eth68 => simp [hv, Except.mapError, bind, Except.bind, pure, Except.pure]
      | eth69 _ _ _ _ r =>
        by_cases hr : r.earliest ≤ r.latest <;>
          simp [BlockRange.Valid, hv, hr, Except.mapError, bind, Except.bind, pure, Except.pure,
            throw, throwThe, MonadExceptOf.throw]
  · simp [hv, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

end EthLib.Execution.Network
