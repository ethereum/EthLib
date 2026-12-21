module

public import EthLib.Execution.Proofs.Transactions.Unfold
public import EthLib.Execution.Proofs.Evm.Call.MissingCode
public import EthLib.Execution.Proofs.Transactions.Authorization
public import EthLib.Execution.Proofs.Transactions.CodeOrigin
public import EthLib.Execution.Proofs.Transactions.Process

/-!
# Proofs: a transaction keeps the code of each account available

A block holds its codes when the code of each of its accounts is in it.

A transaction then keeps the code of each account available, from its block to its end.

Every lookup of code then succeeds, so such a transaction never aborts for a missing code.

The same holds for a call that runs on a block outside any transaction.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base (Address Fork Hash32)
open EthLib.Execution.Evm
open EthLib.Execution.State (Account BlockState StateError TransactionState)

/-- Whether the state holds the code of every account, now and before the transaction. -/
private def AllCodes (state : TransactionState) : Prop :=
  HasCodes state ∧ HasPreCodes state

/-- A change that keeps the origin of the code hashes keeps every code. -/
private theorem AllCodes.of_keeps {state state' : TransactionState}
    (h : KeepsCodeOrigin state state') (available : AllCodes state) : AllCodes state' :=
  ⟨h.availability.1 available.1, h.availability.2 available.2⟩

/-- A record of a read keeps every code. -/
private theorem AllCodes.recordAccountRead {state : TransactionState} (address : Address)
    (available : AllCodes state) : AllCodes (state.recordAccountRead address) :=
  .of_keeps (keepsCodeOrigin_recordAccountRead state address) available

/-- A transaction starts with every code before it, when its block holds every code. -/
private theorem allCodes_ofBlock {block : BlockState}
    (available : HasCodes (TransactionState.ofBlock block)) :
    AllCodes (TransactionState.ofBlock block) := by
  refine ⟨available, fun address => ?_⟩
  have account : (TransactionState.ofBlock block).getPreStateAccount address =
      (TransactionState.ofBlock block).getAccount address := by
    simp only [TransactionState.ofBlock, TransactionState.getPreStateAccount,
      TransactionState.getPreStateAccountOptional, TransactionState.getAccount,
      TransactionState.getAccountOptional, Std.ExtTreeMap.getElem?_empty]
  rw [account]
  exact available address

section

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

/-! ## No missing code -/

/-- The result is not a failure for a missing code, whatever state comes with the error. -/
private def NoMissRead {α : Type} (r : Except (EvmError × TransactionState) α) : Prop :=
  ∀ c read, r ≠ .error (.state (.missingCode c), read)

/-- The charge of an authorization on a state that holds every code has no missing code. -/
private theorem noMiss_chargeAuthorization [LawfulGasMeter Meter] {done : Delegations Meter}
    {authority : Address} {auth : Authorization} (available : HasPreCodes done.state) :
    NoMiss (chargeAuthorization done authority auth) := by
  rintro _ h c rfl
  obtain ⟨code, hcode⟩ := available authority
  unfold chargeAuthorization at h
  simp only [hcode] at h
  repeat' first
    | (rcases Base.bind_eq_error h with h | ⟨_, -, h⟩)
    | split at h
  all_goals first
    | cases h
    | cases LawfulGasMeter.charge_error h
    | cases LawfulGasMeter.chargeState_error h

/-- The payment of an authorization on a state that holds every code has no missing code. -/
private theorem noMiss_payAuthorization [LawfulGasMeter Meter] {done : Delegations Meter}
    {authority : Address} {auth : Authorization} (available : AllCodes done.state) :
    NoMiss (payAuthorization fork done authority auth) := by
  rintro _ h c rfl
  unfold payAuthorization at h
  split at h
  · rcases Base.bind_eq_error h with h | ⟨a, -, h⟩
    · exact noMiss_chargeAuthorization available.2 _ h c rfl
    · cases h
  · cases h

/-- One authorization on a state that holds every code never fails for a missing code. -/
private theorem noMissRead_applyAuthorization [LawfulGasMeter Meter] {chainId : Nat}
    {done : Delegations Meter} {auth : Authorization} (available : AllCodes done.state) :
    NoMissRead (applyAuthorization fork chainId done auth) := by
  intro c read h
  unfold applyAuthorization at h
  split at h
  · split at h
    · rename_i authority _
      have v := available.recordAccountRead authority
      obtain ⟨code, hcode⟩ := v.1 authority
      dsimp only at h
      generalize hA : authorityAccepts (done.state.recordAccountRead authority) authority auth
        = A at h
      rcases A with e | b
      · unfold authorityAccepts TransactionState.getAccountCode at hA
        dsimp only at hA
        rw [hcode] at hA
        cases hA
      · rcases Base.bind_eq_error h with h | ⟨b', -, h⟩
        · cases h
        split at h
        · rcases Base.bind_eq_error h with h | ⟨d, -, h⟩
          · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
            cases hee
            refine noMiss_payAuthorization ?_ _ he c rfl
            exact v
          · rcases Base.bind_eq_error h with h | ⟨⟨s, r⟩, -, h⟩
            · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
              cases hee
              unfold delegate at he
              rcases Base.bind_eq_error he with he | ⟨s1, -, he⟩
              · unfold TransactionState.setCode at he
                exact modifyState_ne_missingCode (fun _ _ h => by cases h) c he
              · rcases Base.bind_eq_error he with he | ⟨s2, -, he⟩
                · exact modifyState_ne_missingCode (fun _ _ h => by cases h) c he
                · cases he
            · cases h
        · cases h
    · cases h
  · cases h

/-- A list of authorizations on a state that holds every code never fails for a missing code. -/
private theorem noMissRead_foldlM_applyAuthorization [LawfulGasMeter Meter] {chainId : Nat} :
    ∀ {auths : List Authorization} {start : Delegations Meter}, AllCodes start.state →
      NoMissRead (auths.foldlM (applyAuthorization fork chainId) start)
  | [], _, _ => fun _ _ h => by cases h
  | _ :: _, _, available => by
    intro c read h
    rcases Base.bind_eq_error h with h | ⟨next, hnext, h⟩
    · exact noMissRead_applyAuthorization available c read h
    · exact noMissRead_foldlM_applyAuthorization
        (available.of_keeps (keepsCodeOrigin_applyAuthorization hnext)) c read h

/-- The first frame of a message on a state that holds every code has no missing code. -/
private theorem noMissRead_prepareFirstFrame [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} (available : AllCodes state) :
    NoMissRead (prepareFirstFrame (Meter := Meter) chainId message state substate auths paid) := by
  intro c read h
  unfold prepareFirstFrame at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · rcases Base.bind_eq_error h with h | ⟨_, -, h⟩
        · obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
          cases hee
          cases LawfulGasMeter.chargeState_error he
        · cases h
      · cases h
    · cases h
  · rename_i target _
    dsimp only at h
    rcases Base.bind_eq_error h with h | ⟨done, hdone, h⟩
    · exact noMissRead_foldlM_applyAuthorization available c read h
    have vdone := available.of_keeps (keepsCodeOrigin_applyAuthorizations hdone)
    generalize hs1 : (if message.value ≠ 0 then done.state.recordAccountRead target
      else done.state) = s1 at h
    have v1 : AllCodes s1 := by
      rw [← hs1]
      split
      · exact vdone.recordAccountRead _
      · exact vdone
    have v2 : AllCodes (s1.recordAccountRead target) := v1.recordAccountRead _
    obtain ⟨code, hcode⟩ := v2.1 target
    split at h
    all_goals
      rcases Base.bind_eq_error h with h | ⟨m, -, h⟩
      · first
          | cases h
          | (obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
             cases hee
             cases LawfulGasMeter.chargeState_error he)
      try dsimp only at h
      rcases Base.bind_eq_error h with h | ⟨code', -, h⟩
      · rw [TransactionState.getAccountCode, hcode] at h
        cases h
      generalize (if fork ≥ .pectra then delegatedAddress code' else none) = delegate at h
      rcases delegate with _ | delegate
      · cases h
      · obtain ⟨code'', hcode''⟩ := (v2.recordAccountRead delegate).1 delegate
        dsimp only at h
        split at h
        all_goals
          rcases Base.bind_eq_error h with h | ⟨m', -, h⟩
          · first
              | cases h
              | (obtain ⟨e, he, hee⟩ := Base.mapError_eq_error h
                 cases hee
                 cases LawfulGasMeter.charge_error he)
          try dsimp only at h
          rcases Base.bind_eq_error h with h | ⟨code''', -, h⟩
          · rw [TransactionState.getAccountCode, hcode''] at h
            cases h
          · cases h

/-- The message of a transaction on a state that holds every code has no missing code. -/
private theorem noMiss_processMessageCall [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {state : TransactionState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} (available : AllCodes state) :
    NoMiss (processMessageCall (Meter := Meter) chainId message state substate auths paid) := by
  rintro _ h c rfl
  rcases processMessageCall_error_cases h with ⟨read, hprep, _⟩ | ⟨first, hprep, hcase⟩
  · exact noMissRead_prepareFirstFrame available c read hprep
  have vfirst := available.of_keeps (keepsCodeOrigin_prepareFirstFrame hprep)
  rcases hcase with ⟨_, h⟩ | ⟨_, _, h⟩
  · exact processCreateMessage_ne_missingCode vfirst.1 c h
  · exact processMessage_ne_missingCode vfirst.1 c h

/-- A run of a transaction never aborts for a missing code, when its block holds every code. -/
private theorem noMiss_runTransaction [LawfulGasMeter Meter] {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    (available : HasCodes (TransactionState.ofBlock block)) :
    NoMiss (runTransaction Meter env block included tx) := by
  rintro _ h c rfl
  rcases runTransaction_state_error_cases h with he | ⟨_, _, _, -, hbought, -, hcase⟩
  · cases error_buyGas he
  have vb := (allCodes_ofBlock available).of_keeps (keepsCodeOrigin_buyGas hbought)
  rcases hcase with h | ⟨_, -, h⟩
  · exact noMiss_processMessageCall vb _ h c rfl
  · obtain ⟨_, he⟩ := error_settleGas h
    cases he

/-- A call on a block that holds every code keeps the code of each account available. -/
theorem processMessageCall_hasCodes [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {block : BlockState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address} {output : CallOutput}
    (available : HasCodes (TransactionState.ofBlock block))
    (h : processMessageCall (Meter := Meter) chainId message (.ofBlock block) substate auths
      paid = .ok output) :
    HasCodes output.state :=
  (keepsCodeOrigin_processMessageCall h).availability.1 available

/-- A call on a block that holds every code never aborts for a missing code. -/
theorem processMessageCall_ne_missingCode [LawfulGasMeter Meter] {chainId : Nat}
    {message : Message fork} {block : BlockState} {substate : Substate}
    {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    (available : HasCodes (TransactionState.ofBlock block)) (codeHash : Hash32) :
    processMessageCall (Meter := Meter) chainId message (.ofBlock block) substate auths paid ≠
      .error (.state (.missingCode codeHash)) :=
  fun h => noMiss_processMessageCall (allCodes_ofBlock available) _ h codeHash rfl

end

/-- A transaction keeps the code of each account available when its block holds every code.

That holds for the accounts at its end and for those before it. -/
theorem processTransaction_hasCodes {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    {precompiles : Address → Option Address} {lifted : LiftedRules} {output : TransactionOutput}
    (h : processTransaction env block included tx precompiles lifted = .ok output)
    (available : HasCodes (TransactionState.ofBlock block)) :
    HasCodes output.state ∧ HasPreCodes output.state :=
  (allCodes_ofBlock available).of_keeps (keepsCodeOrigin_processTransaction h)

/-- A transaction never aborts for a missing code when its block holds the code of every account.

Each lookup of code reads an account of a state that holds every code, now and before it. -/
theorem processTransaction_ne_missingCode {fork : Fork} {env : BlockEnvironment fork}
    {block : BlockState} {included : Included} {tx : Transaction}
    (available : HasCodes (TransactionState.ofBlock block)) (codeHash : Hash32) :
    processTransaction env block included tx ≠ .error (.state (.missingCode codeHash)) := by
  rw [processTransaction_unfold]
  split
  · exact fun h => noMiss_runTransaction available _ h codeHash rfl
  · exact fun h => noMiss_runTransaction available _ h codeHash rfl

/-- A failed check fails with its own error. -/
private theorem failIf_eq_error {condition : Bool} {error error' : InclusionError}
    (h : failIf condition error = .error error') : error' = error := by
  unfold failIf at h
  split at h <;> cases h
  rfl

/-- The check of the gas a transaction takes from its block never fails for a missing code. -/
private theorem checkBlockGas_ne_missingCode {fork : Fork} {env : BlockEnvironment fork}
    {used : BlockGas} {tx : Transaction} (codeHash : Hash32) :
    checkBlockGas env used tx ≠ .error (.missingCode codeHash) := by
  unfold checkBlockGas
  simp only [bind, Except.bind]
  repeat' split
  all_goals first
    | (rename_i h; cases failIf_eq_error h; nofun)
    | (intro h; nomatch failIf_eq_error h)
    | simp_all

/-- The checks of a sender never fail for a missing code when the state holds every code. -/
private theorem checkSender_ne_missingCode {fork : Fork} {state : TransactionState}
    {sender : Address} {tx : Transaction} (available : HasCodes state) (codeHash : Hash32) :
    checkSender fork state sender tx ≠ .error (.missingCode codeHash) := by
  obtain ⟨code, hcode⟩ := available sender
  unfold checkSender
  simp only [TransactionState.getAccountCode, hcode, Except.mapError, bind, Except.bind]
  repeat' split
  all_goals first
    | (rename_i h; cases failIf_eq_error h; nofun)
    | (intro h; nomatch failIf_eq_error h)
    | simp_all

/-- No transaction is kept out of its block for the missing code of its sender.

The state must hold the code of every account. -/
theorem checkInclusion_ne_missingCode {fork : Fork} {chainId : UInt64}
    {env : BlockEnvironment fork} {used : BlockGas} {state : TransactionState} {tx : Transaction}
    (available : HasCodes state) (codeHash : Hash32) :
    checkInclusion chainId env used state tx ≠ .error (.missingCode codeHash) := by
  unfold checkInclusion
  simp only [bind, Except.bind, pure, Except.pure]
  repeat' split
  all_goals first
    | (rename_i h; cases failIf_eq_error h; nofun)
    | (rename_i h; obtain ⟨_, -, rfl⟩ := EthLib.Base.mapError_eq_error h; nofun)
    | (rename_i h; rintro ⟨⟩; exact checkBlockGas_ne_missingCode codeHash h)
    | (rename_i h; rintro ⟨⟩; exact checkSender_ne_missingCode available codeHash h)
    | (intro e; cases e)

end EthLib.Execution.Transactions
