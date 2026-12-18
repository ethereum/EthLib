module

public import EthLib.Networking.Encoding.Multihash
public import EthLib.Networking.Proofs.Encoding.Uvarint

/-!
# Proofs: the multihash reader accepts exactly the multihash layout

A code and a digest size below `2^63`, as unsigned varints, then a digest of that size.
-/

@[expose] public section

namespace EthLib.Networking.Encoding.Multihash

open EthLib.Networking.Proofs.Encoding

/-- The reader accepts exactly a code and a digest size below `2^63`, then a digest of that size. -/
theorem read_eq_ok_iff {bytes digest : List UInt8} {code : Nat} :
    read bytes = .ok (code, digest) ↔
      code < Uvarint.bound ∧ digest.length < Uvarint.bound ∧
        Uvarint.encode code ++ Uvarint.encode digest.length ++ digest = bytes := by
  constructor
  · intro h
    unfold read at h
    cases h1 : Uvarint.decode bytes with
    | error e => simp [h1, Except.mapError, bind, Except.bind] at h
    | ok p =>
      obtain ⟨c, rest⟩ := p
      cases h2 : Uvarint.decode rest with
      | error e => simp [h1, h2, Except.mapError, bind, Except.bind] at h
      | ok q =>
        obtain ⟨size, dg⟩ := q
        by_cases hs : size = dg.length
        · simp only [h1, h2, hs, Except.mapError, bind, Except.bind, ne_eq, not_true_eq_false,
            ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hc, hcb⟩ := Uvarint.decode_eq_ok_iff.mp h1
          obtain ⟨hsz, hsb⟩ := Uvarint.decode_eq_ok_iff.mp h2
          subst hs
          refine ⟨hc, hsz, ?_⟩
          rw [List.append_assoc, hsb, hcb]
        · simp [h1, h2, hs, Except.mapError, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw] at h
  · rintro ⟨hc, hsz, rfl⟩
    simp [read, List.append_assoc, Uvarint.decode_encode hc, Uvarint.decode_encode hsz,
      Except.mapError, bind, Except.bind, pure, Except.pure]

end EthLib.Networking.Encoding.Multihash
