module

public import EthLib.Execution.Evm.FrameApproval

/-!
# Proofs: the authorization and payment rules of `APPROVE`

An approval succeeds only for scopes `1`, `2` and `3`, and refuses every scope outside that range.

Execution approval needs its flag, no earlier execution approval and the sender as target.

Payment approval needs its flag, no earlier payer, execution approval and enough balance.

Once both execution and payment are approved, every further approval attempt is refused.

Source: [EIP-8141][eip-8141] and [EIP-8250][eip-8250].

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#approve-instruction-0xaa
[eip-8250]: https://github.com/ethereum/EIPs/blob/bdec619add117cc7d79d21a0d6551216016b4104/EIPS/eip-8250.md#nonce-consumption
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base
open EthLib.Execution.FrameTransactions
open EthLib.Execution.State

/-! ## Scope bits -/

/-- A scope in `1` to `3` with bit `0` cleared sets bit `1`. -/
private theorem testBit_one_of_bounds {scope : Nat}
    (h1 : 1 ≤ scope) (h2 : scope ≤ 3) (h0 : scope.testBit 0 = false) :
    scope.testBit 1 = true := by
  have hcases : scope = 1 ∨ scope = 2 ∨ scope = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact absurd h0 (by decide)
  · decide
  · exact absurd h0 (by decide)

/-- Every scope in `1` to `3` sets bit `0` or bit `1`. -/
private theorem testBit_zero_or_one {scope : Nat} (h1 : 1 ≤ scope) (h2 : scope ≤ 3) :
    scope.testBit 0 = true ∨ scope.testBit 1 = true := by
  by_cases h0 : scope.testBit 0 = true
  · exact .inl h0
  · exact .inr (testBit_one_of_bounds h1 h2 (Bool.eq_false_iff.mpr h0))

/-! ## Refusal rules -/

/-- An approval with scope `0` or at least `4` is always refused. -/
theorem attemptApproval_eq_refused_of_scope {fork : Fork} (state : TransactionState)
    (view : FrameView) (pool : Nat) (st : FrameTxState) {scope : Nat}
    (hbounds : scope = 0 ∨ 4 ≤ scope) :
    attemptApproval fork state view pool st scope = .refused := by
  dsimp only [attemptApproval, Id.run, bind, pure]
  cases view.frame? with
  | none => rfl
  | some frame =>
    dsimp only
    have outOfRange : scope = 0 ∨ 4 ≤ scope ∨
        (scope.testBit 0 = true ∧ (!frame.flags.approvePayment) = true) ∨
        (scope.testBit 1 = true ∧ (!frame.flags.approveExecution) = true) := by
      rcases hbounds with h0 | h4
      · exact .inl h0
      · exact .inr (.inl h4)
    simp only [outOfRange, ↓reduceIte]

/-- Once execution is approved and a payer is recorded, every further approval is refused. -/
theorem attemptApproval_eq_refused_of_complete {fork : Fork} (state : TransactionState)
    (view : FrameView) (pool : Nat) {st : FrameTxState} (scope : Nat)
    (hsender : st.senderApproved = true) (hpayer : st.payer.isSome = true) :
    attemptApproval fork state view pool st scope = .refused := by
  dsimp only [attemptApproval, Id.run, bind, pure]
  cases view.frame? with
  | none => rfl
  | some frame =>
    dsimp only
    by_cases hscope :
        scope = 0 ∨ 4 ≤ scope ∨
        (scope.testBit 0 = true ∧ (!frame.flags.approvePayment) = true) ∨
        (scope.testBit 1 = true ∧ (!frame.flags.approveExecution) = true)
    · simp only [hscope, ↓reduceIte]
    · simp only [hscope, ↓reduceIte]
      have h1 : 1 ≤ scope := by
        have hne0 : scope ≠ 0 := fun h0 => hscope (.inl h0)
        omega
      have h2 : scope ≤ 3 := by
        have hlt4 : scope < 4 := Nat.lt_of_not_ge fun hge => hscope (.inr (.inl hge))
        omega
      rcases testBit_zero_or_one h1 h2 with hb0 | hb1
      · by_cases hexec :
            scope.testBit 1 = true ∧
            (st.senderApproved = true ∨ view.env.tx.resolveTarget frame ≠ view.env.tx.sender)
        · simp only [hexec, and_self, ↓reduceIte]
        · have hpay : scope.testBit 0 = true ∧
              (st.payer.isSome = true ∨
                ¬(st.senderApproved = true ∨ scope.testBit 1 = true) ∨
                (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat <
                  view.env.maxCost) :=
            ⟨hb0, .inl hpayer⟩
          simp only [hexec, hpay, and_self, ↓reduceIte]
      · have hexec : scope.testBit 1 = true ∧
            (st.senderApproved = true ∨ view.env.tx.resolveTarget frame ≠ view.env.tx.sender) :=
          ⟨hb1, .inl hsender⟩
        simp only [hexec, and_true, ↓reduceIte]

/-! ## Authorization, payer and state gas -/

/-- What every accepted approval guarantees, one part of its scope at a time. -/
private theorem attemptApproval_approved_rules {fork : Fork} {state state1 : TransactionState}
    {view : FrameView} {pool pool1 : Nat} {st st1 : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state1 pool1 st1) :
    ∃ frame, view.frame? = some frame ∧
      1 ≤ scope ∧ scope ≤ 3 ∧
      (scope.testBit 1 = true →
        frame.flags.approveExecution = true ∧
        st.senderApproved = false ∧
        view.env.tx.resolveTarget frame = view.env.tx.sender ∧
        st1.senderApproved = true) ∧
      (scope.testBit 0 = true →
        frame.flags.approvePayment = true ∧
        st.payer = none ∧
        (st.senderApproved = true ∨ scope.testBit 1 = true) ∧
        view.env.maxCost ≤ (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat ∧
        st1.payer = some (view.env.tx.resolveTarget frame) ∧
        nonceStateGas state view.env.tx ≤ pool ∧
        pool1 = pool - nonceStateGas state view.env.tx ∧
        ¬(view.env.tx.nonceKeys.isEmpty = true ∧
          MAX_NONCE_SEQ ≤ (state.getAccount view.env.tx.sender).nonce)) ∧
      (scope.testBit 0 = false →
        state1 = state ∧ pool1 = pool ∧
        st1 = { st with senderApproved := true }) := by
  dsimp only [attemptApproval, Id.run, bind, pure] at h
  cases hframe : view.frame? with
  | none =>
    rw [hframe] at h
    cases h
  | some frame =>
    rw [hframe] at h
    dsimp only at h
    by_cases hscope :
        scope = 0 ∨ 4 ≤ scope ∨
        (scope.testBit 0 = true ∧ (!frame.flags.approvePayment) = true) ∨
        (scope.testBit 1 = true ∧ (!frame.flags.approveExecution) = true)
    · simp only [hscope, ↓reduceIte] at h
      cases h
    · simp only [hscope, ↓reduceIte] at h
      have hne0 : scope ≠ 0 := fun h0 => hscope (.inl h0)
      have hlt4 : scope < 4 := Nat.lt_of_not_ge fun hge => hscope (.inr (.inl hge))
      have h1 : 1 ≤ scope := by omega
      have h2 : scope ≤ 3 := by omega
      by_cases hexec :
          scope.testBit 1 = true ∧
          (st.senderApproved = true ∨ view.env.tx.resolveTarget frame ≠ view.env.tx.sender)
      · simp only [hexec, ↓reduceIte] at h
        cases h
      · simp only [hexec, ↓reduceIte] at h
        by_cases hpay :
            scope.testBit 0 = true ∧
            (st.payer.isSome = true ∨
              ¬(st.senderApproved = true ∨ scope.testBit 1 = true) ∨
              (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat <
                view.env.maxCost)
        · simp only [hpay, ↓reduceIte] at h
          cases h
        · simp only [hpay, ↓reduceIte] at h
          refine ⟨frame, rfl, h1, h2, ?_, ?_, ?_⟩
          · intro hb1
            have hflag : frame.flags.approveExecution = true := by
              cases hf : frame.flags.approveExecution with
              | true => rfl
              | false => exact absurd (.inr (.inr (.inr ⟨hb1, by rw [hf]; rfl⟩))) hscope
            have hnsa : st.senderApproved = false := by
              cases hsa : st.senderApproved with
              | false => rfl
              | true => exact absurd ⟨hb1, .inl hsa⟩ hexec
            have htarget : view.env.tx.resolveTarget frame = view.env.tx.sender :=
              Classical.byContradiction fun ht => hexec ⟨hb1, .inr ht⟩
            refine ⟨hflag, hnsa, htarget, ?_⟩
            by_cases hb0 : scope.testBit 0 = true
            · simp only [hb0, ↓reduceIte] at h
              by_cases hnovf :
                  view.env.tx.nonceKeys.isEmpty = true ∧
                  MAX_NONCE_SEQ ≤ (state.getAccount view.env.tx.sender).nonce
              · simp only [hnovf, and_self, ↓reduceIte] at h
                cases h
              · simp only [hnovf, ↓reduceIte] at h
                by_cases hpool : pool < nonceStateGas state view.env.tx
                · simp only [hpool, ↓reduceIte] at h
                  cases h
                · simp only [hpool, ↓reduceIte] at h
                  cases hcons : consumeNonceSet fork state view.env.tx with
                  | error e =>
                    rw [hcons] at h
                    cases h
                  | ok s1 =>
                    rw [hcons] at h
                    dsimp only at h
                    cases hbal : s1.setAccountBalance fork (view.env.tx.resolveTarget frame)
                        (BitVec.ofNat 256
                          ((state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat -
                            view.env.maxCost)) with
                    | error e =>
                      rw [hbal] at h
                      cases h
                    | ok s2 =>
                      rw [hbal] at h
                      dsimp only at h
                      injection h with _ _ hst1
                      rw [← hst1]
                      simp only [hb1, ↓reduceIte]
            · simp only [hb0] at h
              injection h with _ _ hst1
              rw [← hst1]
              simp only [hb1, ↓reduceIte]
          · intro hb0
            have hflag : frame.flags.approvePayment = true := by
              cases hf : frame.flags.approvePayment with
              | true => rfl
              | false => exact absurd (.inr (.inr (.inl ⟨hb0, by rw [hf]; rfl⟩))) hscope
            have hpayerNone : st.payer = none := by
              cases hp : st.payer with
              | none => rfl
              | some _ => exact absurd ⟨hb0, .inl (by rw [hp]; rfl)⟩ hpay
            have hord : st.senderApproved = true ∨ scope.testBit 1 = true :=
              Classical.byContradiction fun hno => hpay ⟨hb0, .inr (.inl hno)⟩
            have hsolv : view.env.maxCost ≤
                (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat :=
              Nat.le_of_not_lt fun hlt => hpay ⟨hb0, .inr (.inr hlt)⟩
            simp only [hb0, ↓reduceIte] at h
            by_cases hnovf :
                view.env.tx.nonceKeys.isEmpty = true ∧
                MAX_NONCE_SEQ ≤ (state.getAccount view.env.tx.sender).nonce
            · simp only [hnovf, and_self, ↓reduceIte] at h
              cases h
            · simp only [hnovf, ↓reduceIte] at h
              by_cases hpool : pool < nonceStateGas state view.env.tx
              · simp only [hpool, ↓reduceIte] at h
                cases h
              · simp only [hpool, ↓reduceIte] at h
                cases hcons : consumeNonceSet fork state view.env.tx with
                | error e =>
                  rw [hcons] at h
                  cases h
                | ok s1 =>
                  rw [hcons] at h
                  dsimp only at h
                  cases hbal : s1.setAccountBalance fork (view.env.tx.resolveTarget frame)
                      (BitVec.ofNat 256
                        ((state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat -
                          view.env.maxCost)) with
                  | error e =>
                    rw [hbal] at h
                    cases h
                  | ok s2 =>
                    rw [hbal] at h
                    dsimp only at h
                    injection h with _ hpool1 hst1
                    refine ⟨hflag, hpayerNone, hord, hsolv, ?_, Nat.le_of_not_lt hpool,
                      hpool1.symm, hnovf⟩
                    rw [← hst1]
          · intro hb0f
            have hb1 : scope.testBit 1 = true := testBit_one_of_bounds h1 h2 hb0f
            simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at h
            injection h with hs1 hp1 hst1
            refine ⟨hs1.symm, hp1.symm, ?_⟩
            rw [← hst1]
            simp only [hb1, ↓reduceIte]

/-- An accepted approval has a scope in `1` to `3`. -/
theorem attemptApproval_approved_scope {fork : Fork} {state state1 : TransactionState}
    {view : FrameView} {pool pool1 : Nat} {st st1 : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state1 pool1 st1) :
    1 ≤ scope ∧ scope ≤ 3 := by
  obtain ⟨_, -, h1, h2, -⟩ := attemptApproval_approved_rules h
  exact ⟨h1, h2⟩

/-- An accepted approval of execution checks the execution flag of its frame.

The sender has not approved execution yet, and the target of the frame is the sender.

The approval records that the sender approved execution. -/
theorem attemptApproval_approved_execution {fork : Fork} {state state1 : TransactionState}
    {view : FrameView} {pool pool1 : Nat} {st st1 : FrameTxState} {scope : Nat} {frame : Frame}
    (h : attemptApproval fork state view pool st scope = .approved state1 pool1 st1)
    (hframe : view.frame? = some frame) (execution : scope.testBit 1 = true) :
    frame.flags.approveExecution = true ∧
      st.senderApproved = false ∧
      view.env.tx.resolveTarget frame = view.env.tx.sender ∧
      st1.senderApproved = true := by
  obtain ⟨frame', hframe', -, -, rules, -⟩ := attemptApproval_approved_rules h
  rw [hframe] at hframe'
  cases hframe'
  exact rules execution

/-- An accepted approval of payment checks the payment flag of its frame.

No payer is set yet, and the sender approved execution before or in the same call.

The target of the frame holds at least the maximum cost, and becomes the payer.

The approval takes the state gas of the nonce from the pool. -/
theorem attemptApproval_approved_payment {fork : Fork} {state state1 : TransactionState}
    {view : FrameView} {pool pool1 : Nat} {st st1 : FrameTxState} {scope : Nat} {frame : Frame}
    (h : attemptApproval fork state view pool st scope = .approved state1 pool1 st1)
    (hframe : view.frame? = some frame) (payment : scope.testBit 0 = true) :
    frame.flags.approvePayment = true ∧
      st.payer = none ∧
      (st.senderApproved = true ∨ scope.testBit 1 = true) ∧
      view.env.maxCost ≤ (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat ∧
      st1.payer = some (view.env.tx.resolveTarget frame) ∧
      nonceStateGas state view.env.tx ≤ pool ∧
      pool1 = pool - nonceStateGas state view.env.tx := by
  obtain ⟨frame', hframe', -, -, -, rules, -⟩ := attemptApproval_approved_rules h
  rw [hframe] at hframe'
  cases hframe'
  obtain ⟨flag, payerNone, order, solvent, payer, fits, taken, -⟩ := rules payment
  exact ⟨flag, payerNone, order, solvent, payer, fits, taken⟩

/-- An accepted approval of execution alone changes only the record of execution approval. -/
theorem attemptApproval_approved_noPayment {fork : Fork} {state state1 : TransactionState}
    {view : FrameView} {pool pool1 : Nat} {st st1 : FrameTxState} {scope : Nat}
    (h : attemptApproval fork state view pool st scope = .approved state1 pool1 st1)
    (noPayment : scope.testBit 0 = false) :
    state1 = state ∧ pool1 = pool ∧ st1 = { st with senderApproved := true } := by
  obtain ⟨_, -, -, -, -, -, rules⟩ := attemptApproval_approved_rules h
  exact rules noPayment

/-! ## Halts and constructive approvals -/

/-- An approval halts when the scope, flags and solvency hold, and the nonce or pool blocks payment.

The legacy account nonce has reached `MAX_NONCE_SEQ`, or the pool cannot pay `nonceStateGas`. -/
theorem attemptApproval_eq_halted_iff {fork : Fork} {state : TransactionState} {view : FrameView}
    {pool : Nat} {st : FrameTxState} {scope : Nat} :
    attemptApproval fork state view pool st scope = .halted ↔
      ∃ frame, view.frame? = some frame ∧
        scope ≤ 3 ∧
        scope.testBit 0 = true ∧
        frame.flags.approvePayment = true ∧
        (scope.testBit 1 = true →
          frame.flags.approveExecution = true ∧
          st.senderApproved = false ∧
          view.env.tx.resolveTarget frame = view.env.tx.sender) ∧
        st.payer = none ∧
        (st.senderApproved = true ∨ scope.testBit 1 = true) ∧
        view.env.maxCost ≤ (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat ∧
        ((view.env.tx.nonceKeys.isEmpty = true ∧
            MAX_NONCE_SEQ ≤ (state.getAccount view.env.tx.sender).nonce) ∨
          pool < nonceStateGas state view.env.tx) := by
  dsimp only [attemptApproval, Id.run, bind, pure]
  cases hf : view.frame? with
  | none =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, h, -⟩
    cases h
  | some frame =>
    dsimp only
    by_cases hscope :
        scope = 0 ∨ 4 ≤ scope ∨
        (scope.testBit 0 = true ∧ (!frame.flags.approvePayment) = true) ∨
        (scope.testBit 1 = true ∧ (!frame.flags.approveExecution) = true)
    · rw [ite_eq_left hscope]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, hfeq, h3, hpay, hpayFlag, hexec, -⟩
      cases hfeq
      rcases hscope with rfl | h4 | ⟨-, hnp⟩ | ⟨he, hne⟩
      · simp at hpay
      · omega
      · simp [hpayFlag] at hnp
      · simp [(hexec he).1] at hne
    rw [ite_eq_right hscope]
    have h3 : scope ≤ 3 := by
      have hlt4 : scope < 4 := Nat.lt_of_not_ge fun hge => hscope (.inr (.inl hge))
      omega
    by_cases hexecBad :
        scope.testBit 1 = true ∧
        (st.senderApproved = true ∨ view.env.tx.resolveTarget frame ≠ view.env.tx.sender)
    · rw [ite_eq_left hexecBad]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, hfeq, -, -, -, hexec, -⟩
      cases hfeq
      obtain ⟨-, hsa, htg⟩ := hexec hexecBad.1
      rcases hexecBad.2 with htrue | hne
      · rw [hsa] at htrue
        cases htrue
      · exact hne htg
    rw [ite_eq_right hexecBad]
    by_cases hpayBad :
        scope.testBit 0 = true ∧
        (st.payer.isSome = true ∨ ¬(st.senderApproved = true ∨ scope.testBit 1 = true) ∨
          (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat < view.env.maxCost)
    · rw [ite_eq_left hpayBad]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, hfeq, -, -, -, -, hpayer, horder, hbal, -⟩
      cases hfeq
      rcases hpayBad.2 with hsome | hno | hlt
      · simp [hpayer] at hsome
      · exact hno horder
      · omega
    rw [ite_eq_right hpayBad]
    cases hpay : scope.testBit 0
    · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, _, -, hp, -⟩
      cases hp
    simp only [↓reduceIte]
    have hpayFlag : frame.flags.approvePayment = true := by
      cases hpf : frame.flags.approvePayment
      · exact absurd (.inr (.inr (.inl ⟨hpay, by simp [hpf]⟩))) hscope
      · rfl
    have hexecOk : scope.testBit 1 = true →
        frame.flags.approveExecution = true ∧
        st.senderApproved = false ∧
        view.env.tx.resolveTarget frame = view.env.tx.sender := by
      intro he
      have hef : frame.flags.approveExecution = true := by
        cases h : frame.flags.approveExecution
        · exact absurd (.inr (.inr (.inr ⟨he, by simp [h]⟩))) hscope
        · rfl
      have hsa : st.senderApproved = false := by
        cases h : st.senderApproved
        · rfl
        · exact absurd ⟨he, .inl h⟩ hexecBad
      have htg : view.env.tx.resolveTarget frame = view.env.tx.sender := by
        by_cases h : view.env.tx.resolveTarget frame = view.env.tx.sender
        · exact h
        · exact absurd ⟨he, .inr h⟩ hexecBad
      exact ⟨hef, hsa, htg⟩
    have hpayer : st.payer = none := by
      cases hp : st.payer
      · rfl
      · exact absurd ⟨hpay, .inl (by simp [hp])⟩ hpayBad
    have horder : st.senderApproved = true ∨ scope.testBit 1 = true := by
      by_cases h : st.senderApproved = true ∨ scope.testBit 1 = true
      · exact h
      · exact absurd ⟨hpay, .inr (.inl h)⟩ hpayBad
    have hbal :
        view.env.maxCost ≤ (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat := by
      by_cases h :
          view.env.maxCost ≤ (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat
      · exact h
      · exact absurd ⟨hpay, .inr (.inr (Nat.lt_of_not_ge h))⟩ hpayBad
    by_cases hnonce :
        view.env.tx.nonceKeys.isEmpty = true ∧
        MAX_NONCE_SEQ ≤ (state.getAccount view.env.tx.sender).nonce
    · rw [ite_eq_left hnonce]
      simp only [true_iff]
      exact ⟨frame, rfl, h3, trivial, hpayFlag, hexecOk, hpayer, horder, hbal, .inl hnonce⟩
    rw [ite_eq_right hnonce]
    by_cases hpool : pool < nonceStateGas state view.env.tx
    · rw [ite_eq_left hpool]
      simp only [true_iff]
      exact ⟨frame, rfl, h3, trivial, hpayFlag, hexecOk, hpayer, horder, hbal, .inr hpool⟩
    rw [ite_eq_right hpool]
    cases consumeNonceSet fork state view.env.tx with
    | error _ =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, _, -, -, -, -, -, -, -, hbad⟩
      rcases hbad with hn | hp
      · exact hnonce hn
      · exact hpool hp
    | ok state1 =>
      dsimp only
      cases state1.setAccountBalance fork (view.env.tx.resolveTarget frame)
          (BitVec.ofNat 256
            ((state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat -
              view.env.maxCost)) with
      | error _ =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, _, -, -, -, -, -, -, -, hbad⟩
        rcases hbad with hn | hp
        · exact hnonce hn
        · exact hpool hp
      | ok _ =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, _, -, -, -, -, -, -, -, hbad⟩
        rcases hbad with hn | hp
        · exact hnonce hn
        · exact hpool hp

/-- An execution-only approval (`scope = 2`) succeeds without spending state gas or writing state.

It needs the execution flag, no earlier execution approval, and the sender as frame target. -/
theorem attemptApproval_eq_approved_of_noPayment {fork : Fork} {state : TransactionState}
    {view : FrameView} {pool : Nat} {st : FrameTxState} {frame : Frame}
    (hframe : view.frame? = some frame)
    (hflag : frame.flags.approveExecution = true)
    (hnot : st.senderApproved = false)
    (hsender : view.env.tx.resolveTarget frame = view.env.tx.sender) :
    attemptApproval fork state view pool st 2 =
      .approved state pool { st with senderApproved := true } := by
  dsimp only [attemptApproval, Id.run, bind, pure]
  rw [hframe]
  simp only [hflag, hnot, hsender, Bool.not_true, Bool.false_eq_true, ne_eq, not_true_eq_false,
    or_self, and_false, false_and, ↓reduceIte,
    show (2 : Nat).testBit 0 = false by decide,
    show (2 : Nat).testBit 1 = true by decide]
  simp

/-- A payment approval (`scope = 1` or `3`) consumes nonces, collects escrow, and sets the payer.

It takes `nonceStateGas` from the state gas pool and sets `senderApproved` when bit `1` is set. -/
theorem attemptApproval_eq_approved_of_payment {fork : Fork}
    {state state1 state2 : TransactionState} {view : FrameView} {pool : Nat}
    {st : FrameTxState} {scope : Nat} {frame : Frame}
    (hframe : view.frame? = some frame)
    (h3 : scope ≤ 3)
    (hpay : scope.testBit 0 = true)
    (hpayFlag : frame.flags.approvePayment = true)
    (hexec : scope.testBit 1 = true →
      frame.flags.approveExecution = true ∧
      st.senderApproved = false ∧
      view.env.tx.resolveTarget frame = view.env.tx.sender)
    (hpayer : st.payer = none)
    (horder : st.senderApproved = true ∨ scope.testBit 1 = true)
    (hbal : view.env.maxCost ≤
      (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat)
    (hnonce : view.env.tx.nonceKeys.isEmpty = true →
      (state.getAccount view.env.tx.sender).nonce < MAX_NONCE_SEQ)
    (hpool : nonceStateGas state view.env.tx ≤ pool)
    (hconsume : consumeNonceSet fork state view.env.tx = .ok state1)
    (hsetBal : state1.setAccountBalance fork (view.env.tx.resolveTarget frame)
      (BitVec.ofNat 256
        ((state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat -
          view.env.maxCost)) = .ok state2) :
    attemptApproval fork state view pool st scope =
      .approved state2 (pool - nonceStateGas state view.env.tx)
        { (if scope.testBit 1 then { st with senderApproved := true } else st) with
          payer := some (view.env.tx.resolveTarget frame) } := by
  dsimp only [attemptApproval, Id.run, bind, pure]
  rw [hframe]
  dsimp only
  have hscope : ¬(scope = 0 ∨ 4 ≤ scope ∨
      (scope.testBit 0 = true ∧ (!frame.flags.approvePayment) = true) ∨
      (scope.testBit 1 = true ∧ (!frame.flags.approveExecution) = true)) := by
    rintro (rfl | h4 | ⟨-, hnp⟩ | ⟨he, hne⟩)
    · simp at hpay
    · omega
    · simp [hpayFlag] at hnp
    · simp [(hexec he).1] at hne
  have hexecBad : ¬(scope.testBit 1 = true ∧
      (st.senderApproved = true ∨ view.env.tx.resolveTarget frame ≠ view.env.tx.sender)) := by
    rintro ⟨he, hsa | hne⟩
    · rw [(hexec he).2.1] at hsa
      cases hsa
    · exact hne (hexec he).2.2
  have hpayBad : ¬(scope.testBit 0 = true ∧
      (st.payer.isSome = true ∨ ¬(st.senderApproved = true ∨ scope.testBit 1 = true) ∨
        (state.getAccount (view.env.tx.resolveTarget frame)).balance.toNat <
          view.env.maxCost)) := by
    rintro ⟨-, hsome | hno | hlt⟩
    · simp [hpayer] at hsome
    · exact hno horder
    · omega
  have hnonceBad : ¬(view.env.tx.nonceKeys.isEmpty = true ∧
      MAX_NONCE_SEQ ≤ (state.getAccount view.env.tx.sender).nonce) := by
    rintro ⟨hemp, hge⟩
    have := hnonce hemp
    omega
  have hpoolBad : ¬pool < nonceStateGas state view.env.tx := Nat.not_lt.mpr hpool
  rw [ite_eq_right hscope, ite_eq_right hexecBad, ite_eq_right hpayBad, ite_eq_left hpay,
    ite_eq_right hnonceBad, ite_eq_right hpoolBad, hconsume]
  dsimp only
  rw [hsetBal]

end EthLib.Execution.Evm
