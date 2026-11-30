module

public import EthLib.Cryptography.Proofs.Sponge.Duplex.Basic

/-!
# Proofs: rules of the duplex discipline, one step of an honest part at a time

The transfer asks the last honest part to keep the duplex discipline from no earlier answer.

So each of its duplexing calls starts from the initial state or from one of its own answers.

These rules check the discipline along the code, one query, bind or map at a time.

A program without coins is lifted into the oracles with coins, and the rules apply.
-/

@[expose] public section

namespace EthLib.Cryptography.Sponge

open OracleComp OracleSpec

variable {Msg Dg A α β : Type} {ok ok' : List A → A → Prop}

/-! ## One query -/

/-- A result keeps the discipline exactly when the postcondition holds of it. -/
theorem duplexCallsRomP_pure (a : α) (hist : List A) (Q : α → List A → Prop) :
    DuplexCallsRomP ok (pure a : OracleComp (DuplexRomSpec Msg Dg A) α) hist Q ↔ Q a hist :=
  Iff.rfl

/-- A coin query keeps the discipline exactly when every continuation does. -/
theorem duplexCallsRomP_coin_bind (n : ℕ)
    (k : Fin (n + 1) → OracleComp (DuplexRomSpec Msg Dg A) α) (hist : List A)
    (Q : α → List A → Prop) :
    DuplexCallsRomP ok (liftM ((DuplexRomSpec Msg Dg A).query (.inl n)) >>= k) hist Q ↔
      ∀ u, DuplexCallsRomP ok (k u) hist Q :=
  Iff.rfl

/-- A hash query keeps the discipline exactly when every continuation does. -/
theorem duplexCallsRomP_hash_bind (m : Msg) (k : Dg → OracleComp (DuplexRomSpec Msg Dg A) α)
    (hist : List A) (Q : α → List A → Prop) :
    DuplexCallsRomP ok (liftM ((DuplexRomSpec Msg Dg A).query (.inr (.inl m))) >>= k) hist Q ↔
      ∀ d, DuplexCallsRomP ok (k d) hist Q :=
  Iff.rfl

/-- A duplexing call keeps the discipline exactly when it is allowed and every continuation does. -/
theorem duplexCallsRomP_call_bind (x : A) (k : A → OracleComp (DuplexRomSpec Msg Dg A) α)
    (hist : List A) (Q : α → List A → Prop) :
    DuplexCallsRomP ok (liftM ((DuplexRomSpec Msg Dg A).query (.inr (.inr x))) >>= k) hist Q ↔
      ok hist x ∧ ∀ y, DuplexCallsRomP ok (k y) (y :: hist) Q :=
  Iff.rfl

/-! ## Weaker and stronger conditions -/

/-- The discipline still holds with a weaker postcondition. -/
theorem DuplexCallsRomP.mono {X : OracleComp (DuplexRomSpec Msg Dg A) α} {hist : List A}
    {Q R : α → List A → Prop} (hX : DuplexCallsRomP ok X hist Q) (hQR : ∀ a h, Q a h → R a h) :
    DuplexCallsRomP ok X hist R := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => exact hQR a hist hX
  | query_bind t k ih =>
    rcases t with n | m | x
    · exact fun u => ih u (hX u)
    · exact fun u => ih u (hX u)
    · exact ⟨hX.1, fun y => ih y (hX.2 y)⟩

/-- The discipline still holds when more duplexing calls are allowed. -/
theorem DuplexCallsRomP.mono_ok {X : OracleComp (DuplexRomSpec Msg Dg A) α} {hist : List A}
    {Q : α → List A → Prop} (hX : DuplexCallsRomP ok X hist Q) (hok : ∀ h x, ok h x → ok' h x) :
    DuplexCallsRomP ok' X hist Q := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => exact hX
  | query_bind t k ih =>
    rcases t with n | m | x
    · exact fun u => ih u (hX u)
    · exact fun u => ih u (hX u)
    · exact ⟨hok _ x hX.1, fun y => ih y (hX.2 y)⟩

/-- The starting answers are a suffix of each outcome's answers, as new answers go in front. -/
theorem DuplexCallsRomP.suffix {X : OracleComp (DuplexRomSpec Msg Dg A) α} {hist : List A}
    {Q : α → List A → Prop} (hX : DuplexCallsRomP ok X hist Q) :
    DuplexCallsRomP ok X hist fun a h => Q a h ∧ hist <:+ h := by
  suffices ∀ h₀ : List A, h₀ <:+ hist →
      DuplexCallsRomP ok X hist fun a h => Q a h ∧ h₀ <:+ h from
    this hist (List.suffix_refl hist)
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => exact fun h₀ hs => ⟨hX, hs⟩
  | query_bind t k ih =>
    intro h₀ hs
    rcases t with n | m | x
    · exact fun u => ih u (hX u) h₀ hs
    · exact fun u => ih u (hX u) h₀ hs
    · exact ⟨hX.1, fun y => ih y (hX.2 y) h₀ (hs.trans (List.suffix_cons y hist))⟩

/-- **More answers keep the discipline**, when `ok` and the postcondition allow more. -/
theorem DuplexCallsRomP.of_subset {X : OracleComp (DuplexRomSpec Msg Dg A) α}
    {hist hist' : List A} {Q : α → List A → Prop} (hX : DuplexCallsRomP ok X hist Q)
    (hs : hist ⊆ hist') (hok : ∀ h h' x, h ⊆ h' → ok h x → ok h' x)
    (hQ : ∀ a h h', h ⊆ h' → Q a h → Q a h') : DuplexCallsRomP ok X hist' Q := by
  induction X using OracleComp.inductionOn generalizing hist hist' with
  | pure a => exact hQ a hist hist' hs hX
  | query_bind t k ih =>
    rcases t with n | m | x
    · exact fun u => ih u (hX u) hs
    · exact fun u => ih u (hX u) hs
    · exact ⟨hok _ _ x hs hX.1, fun y => ih y (hX.2 y) (List.cons_subset_cons y hs)⟩

/-! ## Bind and map -/

/-- **A bind keeps the discipline**: the continuation starts from the answers of the first part. -/
theorem DuplexCallsRomP.bind {X : OracleComp (DuplexRomSpec Msg Dg A) α}
    {f : α → OracleComp (DuplexRomSpec Msg Dg A) β} {hist : List A}
    {Q : α → List A → Prop} {R : β → List A → Prop} (hX : DuplexCallsRomP ok X hist Q)
    (hf : ∀ a h, Q a h → DuplexCallsRomP ok (f a) h R) :
    DuplexCallsRomP ok (X >>= f) hist R := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => simpa using hf a hist hX
  | query_bind t k ih =>
    rw [bind_assoc]
    rcases t with n | m | x
    · exact fun u => ih u (hX u)
    · exact fun u => ih u (hX u)
    · exact ⟨hX.1, fun y => ih y (hX.2 y)⟩

/-- **A map keeps the discipline**, with the postcondition read through the map. -/
theorem DuplexCallsRomP.map {X : OracleComp (DuplexRomSpec Msg Dg A) α} (f : α → β)
    {hist : List A} {Q : β → List A → Prop}
    (hX : DuplexCallsRomP ok X hist fun a h => Q (f a) h) :
    DuplexCallsRomP ok (f <$> X) hist Q := by
  rw [map_eq_bind_pure_comp]
  exact hX.bind fun a h ha => ha

/-! ## Without a postcondition -/

/-- A map keeps the discipline without a postcondition. -/
theorem DuplexCallsRom.map {X : OracleComp (DuplexRomSpec Msg Dg A) α} (f : α → β)
    {hist : List A} (hX : DuplexCallsRom ok X hist) : DuplexCallsRom ok (f <$> X) hist :=
  DuplexCallsRomP.map f hX

/-- **A bind keeps the discipline without a postcondition**, for continuations that start afresh.

Each continuation keeps it from no answer, so from any answers when `ok` allows more. -/
theorem DuplexCallsRom.bind {X : OracleComp (DuplexRomSpec Msg Dg A) α}
    {f : α → OracleComp (DuplexRomSpec Msg Dg A) β} {hist : List A}
    (hX : DuplexCallsRom ok X hist) (hf : ∀ a, DuplexCallsRom ok (f a) [])
    (hok : ∀ h h' x, h ⊆ h' → ok h x → ok h' x) : DuplexCallsRom ok (X >>= f) hist :=
  DuplexCallsRomP.bind hX fun a h _ =>
    (hf a).of_subset (List.nil_subset h) hok fun _ _ _ _ _ => trivial

/-! ## A program without coins -/

/-- The rule for a hash query holds for a lifted program without coins.

The program keeps the discipline exactly when every continuation keeps it. -/
theorem duplexCallsRomP_liftComp_hash_bind (m : Msg)
    (k : Dg → OracleComp (DuplexOracleSpec Msg Dg A) α) (hist : List A)
    (Q : α → List A → Prop) :
    DuplexCallsRomP ok (liftComp (liftM ((DuplexOracleSpec Msg Dg A).query (.inl m)) >>= k)
        (DuplexRomSpec Msg Dg A)) hist Q ↔
      ∀ d, DuplexCallsRomP ok (liftComp (k d) (DuplexRomSpec Msg Dg A)) hist Q :=
  Iff.rfl

/-- The rule for a duplexing call holds for a lifted program without coins.

The program keeps the discipline exactly when the call is allowed and every continuation keeps it.
-/
theorem duplexCallsRomP_liftComp_call_bind (x : A)
    (k : A → OracleComp (DuplexOracleSpec Msg Dg A) α) (hist : List A)
    (Q : α → List A → Prop) :
    DuplexCallsRomP ok (liftComp (liftM ((DuplexOracleSpec Msg Dg A).query (.inr x)) >>= k)
        (DuplexRomSpec Msg Dg A)) hist Q ↔
      ok hist x ∧
        ∀ y, DuplexCallsRomP ok (liftComp (k y) (DuplexRomSpec Msg Dg A)) (y :: hist) Q :=
  Iff.rfl

/-- A lifted result keeps the discipline exactly when the postcondition holds of it. -/
theorem duplexCallsRomP_liftComp_pure (a : α) (hist : List A) (Q : α → List A → Prop) :
    DuplexCallsRomP ok (liftComp (pure a : OracleComp (DuplexOracleSpec Msg Dg A) α)
        (DuplexRomSpec Msg Dg A)) hist Q ↔ Q a hist :=
  Iff.rfl

/-- **A lifted bind keeps the discipline**: the continuation starts where the first part ends. -/
theorem DuplexCallsRomP.liftComp_bind {X : OracleComp (DuplexOracleSpec Msg Dg A) α}
    {f : α → OracleComp (DuplexOracleSpec Msg Dg A) β} {hist : List A}
    {Q : α → List A → Prop} {R : β → List A → Prop}
    (hX : DuplexCallsRomP ok (liftComp X (DuplexRomSpec Msg Dg A)) hist Q)
    (hf : ∀ a h, Q a h → DuplexCallsRomP ok (liftComp (f a) (DuplexRomSpec Msg Dg A)) h R) :
    DuplexCallsRomP ok (liftComp (X >>= f) (DuplexRomSpec Msg Dg A)) hist R := by
  rw [OracleComp.liftComp_bind]
  exact hX.bind hf

end EthLib.Cryptography.Sponge
