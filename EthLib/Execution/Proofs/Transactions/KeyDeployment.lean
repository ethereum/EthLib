module

public import EthLib.Execution.Proofs.Evm.Eip7997Factory
public import EthLib.Execution.Proofs.Transactions.FrameKey
public import EthLib.Execution.Proofs.Transactions.KeyInitCode
public import EthLib.Execution.Proofs.Transactions.FrameTransientStorage
public import EthLib.Execution.Proofs.Transactions.FrameInclusion
public import EthLib.Execution.Proofs.Transactions.ProofFrame
import EthLib.Base.Proofs.Bytes
import EthLib.Base.Proofs.U256
import EthLib.Execution.Proofs.Evm.Logic.Known
import EthLib.Execution.Proofs.Evm.Logic.Create
import EthLib.Execution.Proofs.Evm.Call.BlockState
import EthLib.Execution.Proofs.State.CodeAvailability
import EthLib.Execution.Proofs.State.Wiped
import EthLib.Execution.Proofs.Evm.FrameApproval

/-!
# Deploying a keyed sender before verification

The [factory][factory] runs the [key initializer][account] in the DEFAULT frame.

The [deposit][deposit] makes the stored key visible to the next VERIFY frame.

[factory]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-7997.md#specification
[account]: https://github.com/ethereum/EIPs/blob/255a0b123e449404e1fa8c732cd14a5afda3ca2b/EIPS/eip-8141.md#L1389-L1397
[deposit]: https://github.com/ethereum/EIPs/blob/870c91f28b184b0d2202b796a16a3b32ec56d355/EIPS/eip-7851.md#setselfdelegate
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base EthLib.Cryptography.Hash.Keccak
open EthLib.Execution.Evm EthLib.Execution.Evm.GasCosts
open EthLib.Execution.Evm.DeterministicFactory
open EthLib.Execution.FrameTransactions EthLib.Execution.State

/-- The sender after the deposit, before verification charges the payer. -/
structure DeployedKey (state : TransactionState) (sender verifier : Address)
    (key : ByteArray) (balance : U256) : Prop where
  /-- The account holds the disabled indicator of the default account. -/
  code : state.getAccountCode sender = .ok (ecdsaDisabledIndicator DEFAULT_ACCOUNT)
  /-- The deposit consumed the pending hash. -/
  cleared : state.pendingCode[sender]? = none
  /-- Creation raised the nonce from zero. -/
  nonce : (state.getAccount sender).nonce = 1
  /-- The zero-value deployment kept the prefunded balance. -/
  funded : (state.getAccount sender).balance = balance
  /-- Each key slot holds its packed word. -/
  words : ∀ p ∈ keyWords verifier key, state.getStorage sender p.1 = p.2

variable {sender verifier : Address} {key : ByteArray} {balance : U256}

/-- Pending writes at the end of the frame cannot overwrite the deposited key. -/
private theorem DeployedKey.finish {state : TransactionState}
    (h : DeployedKey state sender verifier key balance) :
    DeployedKey (state.writePendingCode .hegota) sender verifier key balance := by
  refine TransactionState.writePendingCode_induction
    (P := fun t => DeployedKey t sender verifier key balance) .hegota h ?_ ?_
  · intro t other hash pending ih
    have ne : sender ≠ other := by
      rintro rfl
      rw [h.cleared] at pending
      contradiction
    have acc : (t.adoptCode other hash).getAccount sender = t.getAccount sender := by
      rw [TransactionState.getAccount, TransactionState.getAccountOptional_adoptCode_of_ne _ _ ne]
      rfl
    refine ⟨?_, ?_, by rw [acc, ih.nonce], by rw [acc, ih.funded], ?_⟩
    · rw [TransactionState.getAccountCode, acc, getCode_adoptCode]
      exact ih.code
    · simp only [TransactionState.adoptCode_fields, ih.cleared]
    · intro p hp
      rw [TransactionState.getStorage_adoptCode]
      exact ih.words p hp
  · intro t ih
    exact ⟨ih.code, by simp, ih.nonce, ih.funded, ih.words⟩

/-- Adopting the pending hash changes the code and leaves the packed words in place. -/
private theorem deployedKey_adopt {written : TransactionState}
    -- The account exists after initialization.
    (present : (written.getAccountOptional sender).isSome = true)
    -- The account has the creation nonce.
    (nonce : (written.getAccount sender).nonce = 1)
    -- The initializer wrote the key slots.
    (words : ∀ p ∈ keyWords verifier key, written.getStorage sender p.1 = p.2)
    -- The default indicator does not hash to the empty code hash.
    (apart : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH) :
    -- The pending indicator names the default account.
    let pending := selfDelegateState written sender DEFAULT_ACCOUNT
    let hash : Hash32 := keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT)
    -- The deposit points the sender to the stored indicator and clears its pending hash.
    DeployedKey ((pending.adoptCode sender hash).clearPendingCode sender)
      sender verifier key (written.getAccount sender).balance := by
  intro pending hash
  have account : (pending.adoptCode sender hash).getAccount sender =
      { written.getAccount sender with codeHash := hash } := by
    rw [TransactionState.getAccount, TransactionState.getAccountOptional_adoptCode_self]
    have same : pending.getAccountOptional sender = written.getAccountOptional sender := by
      dsimp only [pending, selfDelegateState, TransactionState.storeCode]
      split <;> rfl
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp present
    rw [same, TransactionState.getAccount, ha]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [TransactionState.getAccountCode, TransactionState.getAccount_clearPendingCode, account]
    change (pending.adoptCode sender hash).getCode hash = _
    rw [getCode_adoptCode]
    exact TransactionState.getCode_storeCode_self written apart
  · simp [TransactionState.clearPendingCode]
  · rw [TransactionState.getAccount_clearPendingCode, account]
    exact nonce
  · rw [TransactionState.getAccount_clearPendingCode, account]
  · intro p hp
    change (pending.adoptCode sender hash).getStorage sender p.1 = p.2
    rw [TransactionState.getStorage_adoptCode]
    dsimp only [pending, selfDelegateState, TransactionState.storeCode]
    split <;> exact words p hp

/-- The 23-byte code deposit needs one hash word and a separate state gas charge. -/
private theorem chargeCodeDeposit_frame {meter : FrameGasMeter} (hash : 6 ≤ meter.gasLeft) :
    chargeCodeDeposit .hegota meter DELEGATION_SIZE =
      if meter.pool < DELEGATION_SIZE * CPSB then .error .outOfGas
      else .ok { meter with
        gasLeft := meter.gasLeft - 6
        pool := meter.pool - DELEGATION_SIZE * CPSB } := by
  have price : OPCODE_KECCAK256_PER_WORD * wordCount DELEGATION_SIZE = 6 := by decide
  simp only [chargeCodeDeposit, show Fork.hegota ≥ .glamsterdam by decide, ↓reduceIte,
    price, GasMeter.charge, Nat.not_lt.mpr hash, bind, Except.bind, GasMeter.chargeState,
    FrameGasMeter.chargeState]

/-- Successful creation preserves both approval flags and installs the key before the next frame. -/
private def Installed (sender verifier : Address) (key : ByteArray) (balance : U256)
    (state : TransactionState) (st : FrameTxState)
    (warm : Std.ExtTreeMap Address (Std.ExtTreeSet Bytes32)) : Prop :=
  DeployedKey state sender verifier key balance ∧ st.payer = none ∧ st.senderApproved = false ∧
    ∀ p ∈ keyWords verifier key, warm[sender]?.any (·.contains p.1) = true

/-- With enough gas to run the initializer, only the state gas for the indicator can be short. -/
private theorem createKey
    {msg : Message .hegota} {state : TransactionState} {substate : Substate}
    -- The sender has a zero nonce and empty code.
    (deploy : state.accountDeployable msg.currentTarget = true)
    -- Neither approval has been granted.
    (payer : substate.frame.payer = none) (fresh : substate.frame.senderApproved = false)
    -- The factory sent the zero-value creation in a regular frame.
    (code : msg.code = keyInitCode verifier key)
    -- The child is a nonstatic creation.
    (creating : msg.creating = true) (nonstatic : msg.isStatic = false)
    -- A regular frame runs the init code with no value or precompile.
    (regular : msg.txEnv.pure = false) (zero : msg.value = 0) (noPre : msg.codeAddress = none)
    -- The execution gas covers the stores, delegation and hash of the indicator.
    (hgas : keyInitExecutionGas verifier key ≤ msg.gas)
    -- The pool covers every new storage slot.
    (pool : keyInitStateGas verifier key ≤ msg.reservoir)
    -- The default indicator does not hash to the empty code hash.
    (apart : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH) :
    -- Charge the stores first, then the bytes of the indicator.
    let cost := keyInitStateGas verifier key + DELEGATION_SIZE * CPSB
    -- The result comes from the real creation with the message's gas pools.
    ∃ ended, processCreateMessage (Meter := FrameGasMeter) .hegota msg state substate = .ok ended ∧
      -- Failure at deposit restores the initial writes.
      (msg.reservoir < cost → ended.val.error = some .outOfGas ∧ SameWrites ended.val.state state) ∧
      -- Success installs the indicator and key at the prefunded account.
      (cost ≤ msg.reservoir → ended.val.error = none ∧
        Installed msg.currentTarget verifier key (state.getAccount msg.currentTarget).balance
          ended.val.state ended.val.substate.frame ended.val.substate.accessedStorageKeys) := by
  intro cost
  obtain ⟨prepared, prep⟩ : ∃ s, prepareCreation .hegota state msg.currentTarget = .ok s := by
    cases h : prepareCreation .hegota state msg.currentTarget with
    | error => exact absurd h prepareCreation_ne_error
    | ok s => exact ⟨s, rfl⟩
  obtain ⟨ran, executed, message, ok, empty, gas, left, hp, hf, hot, written, changed, present,
    kept, words⟩ :=
    processMessage_keyInitCode (substate := substate) deploy prep code creating nonstatic regular
      zero noPre hgas pool
  let hash : Hash32 := keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT)
  have pending : pendingIndicator .hegota ran.val = some hash := by
    rw [pendingIndicator, ite_eq_left (by decide), message, changed]
    change ((written.storeCode (ecdsaDisabledIndicator DEFAULT_ACCOUNT)).pendingCode.insert
      msg.currentTarget hash)[msg.currentTarget]? = some hash
    exact Std.ExtTreeMap.getElem?_insert_self
  -- Empty output with the pending indicator takes the special deposit path.
  have deposit : depositCode .hegota state ran.val =
      .ok (depositIndicator .hegota state ran.val hash) := by
    rw [depositCode, ok, pending]
    rfl
  have out : ran.val.output.isEmpty = true := by rw [empty]; rfl
  have cases := depositIndicator_eq (fork := .hegota) state ran.val hash
  simp only [out, Bool.true_eq_false, false_and, false_or, true_and,
    chargeCodeDeposit_frame gas] at cases
  refine ⟨⟨_, Nat.le_trans (gasHeld_depositCode_le deposit) ran.property⟩,
    processCreateMessage_eq_ok_iff.mpr ⟨prepared, ran, prep, executed, deposit⟩, ?_, ?_⟩
  · intro short
    have lt : ran.val.gas.pool < DELEGATION_SIZE * CPSB := by unfold cost at short; omega
    rw [ite_eq_left lt] at cases
    rcases cases with ⟨e, he, result⟩ | ⟨_, bad, -⟩
    · cases he
      dsimp only
      rw [result]
      exact ⟨rfl, sameWrites_restoreTxState _ _⟩
    · cases bad
  · intro enough
    have fits : ¬ran.val.gas.pool < DELEGATION_SIZE * CPSB := by unfold cost at enough; omega
    rw [ite_eq_right fits] at cases
    rcases cases with ⟨_, bad, -⟩ | ⟨_, -, result⟩
    · cases bad
    dsimp only
    rw [result]
    -- Creation increments the nonce and preserves the balance before the first instruction.
    have inc := incrementNonce_eq_of_prepareCreation (by decide) prep
    rw [(TransactionState.getAccount_incrementNonce inc).1] at kept
    have nonce : (written.getAccount msg.currentTarget).nonce = 1 := by
      rw [kept]
      change (state.getAccount msg.currentTarget).nonce + 1 = 1
      rw [TransactionState.nonce_eq_zero_of_accountDeployable deploy]
      rfl
    have funds : (written.getAccount msg.currentTarget).balance =
        (state.getAccount msg.currentTarget).balance := by rw [kept]; rfl
    refine ⟨ok, ?_, hp.trans payer, hf.trans fresh, hot⟩
    dsimp only
    rw [message, changed, ← funds]
    exact deployedKey_adopt present nonce words apart

/-- The exact amount of state gas for this initializer at a prefunded address. -/
def keyDeploymentStateGas (verifier : Address) (key : ByteArray) : Nat :=
  keyInitStateGas verifier key + DELEGATION_SIZE * CPSB

/-- Inputs of a first transaction that asks the sender to approve both execution and payment. -/
structure KeyDeployment (tx : FrameTransaction) (proof deploy verify : Frame)
    (salt : Bytes32) (verifier : Address) (key : ByteArray) : Prop where
  /-- The claim is checked before deployment and verification. -/
  frames : tx.frames = [proof, deploy, verify]
  /-- Only the leading frame proves a claim. -/
  proofMode : proof.mode = .proof
  /-- The proof frame is outside a batch. -/
  proofSingle : proof.flags.atomicBatch = false
  /-- The factory call runs as the entry point. -/
  deployMode : deploy.mode = .default
  /-- The factory call is outside a batch. -/
  deploySingle : deploy.flags.atomicBatch = false
  /-- The transaction calls the deterministic factory. -/
  factory : tx.resolveTarget deploy = FACTORY_ADDRESS
  /-- The factory forwards no value. -/
  value : deploy.value = 0
  /-- The first 32 bytes give the salt and the rest is key-writing init code. -/
  input : deploy.data = bytesOfVector salt ++ keyInitCode verifier key
  /-- The prefunded address is the CREATE2 address for those inputs. -/
  address : create2Address FACTORY_ADDRESS (U256.fromBeBytes salt) (keyInitCode verifier key) =
    tx.sender
  /-- A zero result makes the factory revert. -/
  nonzero : tx.sender.toU256 ≠ 0
  /-- The sender must reach native verification. -/
  noPrecompile : frameHasPrecompile .hegota some tx.sender = false
  /-- Protocol verifiers have priority over the default code. -/
  noVerifier : isProtocolVerifier .hegota tx.sender = false
  /-- The key fits two or three words with the header. -/
  length : 32 ≤ key.size ∧ key.size ≤ 64
  /-- A sufficient execution budget even with a cold factory and three new words. -/
  execution : 53000 ≤ deploy.limits.execution.toNat
  /-- The stores fit even in the case where the deposit does not. -/
  pool : keyInitStateGas verifier key ≤ deploy.limits.state.toNat
  /-- The last frame requests verification. -/
  verifyMode : verify.mode = .verify
  /-- The sender itself grants both approvals. -/
  target : tx.resolveTarget verify = tx.sender
  /-- The default code takes no verification data. -/
  empty : verify.data.size = 0
  /-- Creation warmed the sender and each slot of the key. -/
  reads : WARM_ACCESS * (1 + (keyWords verifier key).length) ≤ verify.limits.execution.toNat
  /-- The frame requests payment and execution with no batch. -/
  scope : verify.flags = { approvePayment := true, approveExecution := true, atomicBatch := false }

variable {tx : FrameTransaction} {proof deploy verify : Frame} {salt : Bytes32}
  {blockEnv : BlockEnvironment .hegota} {env : FrameTxEnv} {gasPrice : Nat}

/-- The fresh account can pay for the transaction and approve the sender in one step. -/
private theorem approve_deployed {run : FrameRun}
    -- The verification frame names the sender and requests both approvals.
    (plan : KeyDeployment env.tx proof deploy verify salt verifier key)
    -- No earlier frame approved, and the sender still has its prefund.
    (installed : Installed env.tx.sender verifier key balance run.state run.st run.journal.warmKeys)
    -- The balance covers the maximum fee.
    (funds : env.maxCost ≤ balance.toNat) :
    -- The approval reads the sender at frame index two.
    let state := run.state.recordAccountRead env.tx.sender
    let view : FrameView := { env, index := 2, receipts := run.receipts }
    -- The approval takes no state gas, since the account already exists.
    ∃ paid st, attemptApproval .hegota state view verify.limits.state.toNat run.st
        (verify.flags.toNat % 4) = .approved paid verify.limits.state.toNat st ∧
      -- The sender pays and approves execution.
      st.payer = some env.tx.sender ∧ st.senderApproved = true := by
  intro state view
  obtain ⟨h, payer, fresh, -⟩ := installed
  have frame : view.frame? = some verify := by
    change env.tx.frames[2]? = _
    rw [plan.frames]
    rfl
  have nonce : (state.getAccount env.tx.sender).nonce = 1 := h.nonce
  have live : state.isAccountAlive env.tx.sender = true := by
    apply Classical.byContradiction
    intro bad
    rw [Bool.not_eq_true, TransactionState.isAccountAlive_eq_false_iff_getAccount_eq_empty] at bad
    rw [bad] at nonce
    contradiction
  have charge : nonceStateGas state env.tx = 0 := by rw [nonceStateGas, ite_eq_left live]
  obtain ⟨next, inc⟩ := TransactionState.incrementNonce_isOk .hegota state env.tx.sender
  obtain ⟨paid, debit⟩ : ∃ s, next.setAccountBalance .hegota (env.tx.resolveTarget verify)
      (BitVec.ofNat 256 ((state.getAccount (env.tx.resolveTarget verify)).balance.toNat -
        env.maxCost)) = .ok s := TransactionState.modifyState_isOk rfl
  have enough : env.maxCost ≤ (state.getAccount (env.tx.resolveTarget verify)).balance.toNat := by
    rw [plan.target]
    change env.maxCost ≤ (run.state.getAccount env.tx.sender).balance.toNat
    rwa [h.funded]
  have approved := attemptApproval_eq_approved_of_payment (st := run.st) (scope := 3)
    (pool := verify.limits.state.toNat) frame (by decide) (by decide)
    (by rw [plan.scope]) (fun _ => ⟨by rw [plan.scope], fresh, plan.target⟩)
    payer (.inr (by decide)) enough
    (by change (state.getAccount env.tx.sender).nonce < MAX_NONCE; rw [nonce]; decide)
    (by change nonceStateGas state env.tx ≤ _; rw [charge]; omega) inc debit
  dsimp only [view] at approved
  rw [charge, Nat.sub_zero, plan.target] at approved
  rw [plan.scope]
  exact ⟨_, _, approved, rfl, rfl⟩

/-- The factory has ordinary code and this call has neither authorizations nor value. -/
private theorem prepare_factory {msg : Message .hegota} {state : TransactionState}
    (target : msg.target = some FACTORY_ADDRESS) (value : msg.value = 0)
    (code : state.getAccountCode FACTORY_ADDRESS = .ok runtimeCode)
    (chain : Nat) (sub : Substate) (paid : Std.ExtTreeSet Address) :
    prepareFirstFrame (Meter := FrameGasMeter) chain msg state sub [] paid =
      .ok (.ofMeter { msg with code := runtimeCode } (state.recordAccountRead FACTORY_ADDRESS)
        sub 0 (GasMeter.start msg.gas msg.reservoir)) := by
  have read : (state.recordAccountRead FACTORY_ADDRESS).getAccountCode FACTORY_ADDRESS =
      .ok runtimeCode := code
  have plain : isKeyedCode .hegota runtimeCode = false := by decide
  have direct : delegatedAddress .hegota runtimeCode = none := by decide
  simp [prepareFirstFrame, target, value, applyAuthorizations, read, firstFrameCode, plain, direct,
    bind, Except.bind, pure, Except.pure, Except.mapError]
  rfl

/-- The sender and its key slots are warm when the next frame reads them. -/
private theorem verify_deployed {run : FrameRun}
    (plan : KeyDeployment env.tx proof deploy verify salt verifier key)
    -- The preceding DEFAULT frame installed the key and warmed the new address.
    (installed : Installed env.tx.sender verifier key balance run.state run.st run.journal.warmKeys)
    -- CREATE2 added the sender to the accessed addresses.
    (warm : env.tx.sender ∈ run.journal.warmAddresses)
    -- The sender can pay the maximum fee.
    (funds : env.maxCost ≤ balance.toNat)
    (be : BlockEnvironment .hegota) (price : Nat) :
    -- Execution of VERIFY yields a receipt.
    ∃ outcome, executeFrame .hegota be env price some 2 verify run = .ok outcome ∧
      -- Only a matching claim gives the sender both approvals.
      if provesKey env verifier key then outcome.receipt.status = .success ∧
        outcome.run.st.payer = some env.tx.sender ∧ outcome.run.st.senderApproved = true
      else outcome.receipt.status = .failure := by
  have access : accountAccessCost .hegota (AccessKind.of env.tx.sender (frameWarm .hegota be run)) =
      WARM_ACCESS := by
    simp [AccessKind.of, frameWarm, Std.ExtTreeSet.mem_insertMany_list, warm, accountAccessCost]
  have budget := plan.reads
  have enter : ¬verify.limits.execution.toNat < WARM_ACCESS := by
    rw [Nat.mul_add, Nat.mul_one] at budget
    omega
  have keyed : isKeyedAccount .hegota run.state env.tx.sender = true := by
    rw [isKeyedAccount, installed.1.code]
    decide
  have hk : isKeyedAccount .hegota (run.state.recordAccountRead env.tx.sender)
      env.tx.sender = true := keyed
  have ne := codeHash_ne_empty_of_isKeyedAccount keyed
  have check := (checkAccountKey_of_keyWords (fork := .hegota)
    (written := run.state.recordAccountRead env.tx.sender) (sender := env.tx.sender)
    (verifier := verifier) (key := key) installed.1.words plan.length.1 plan.length.2 env
    (verify.limits.execution.toNat - WARM_ACCESS) run.journal.warmKeys).1
  have hot := installed.2.2.2
  have paid (p) (mem : p ∈ keyWords verifier key) :
      keyReadCost .hegota run.journal.warmKeys env.tx.sender p.1 = WARM_ACCESS := by
    rw [keyReadCost, hot p mem, ite_eq_left rfl]
    rfl
  rw [paid _ List.mem_cons_self, paid _ (List.mem_cons_of_mem _ List.mem_cons_self)] at check
  have tail : (if 43 < key.size then
      keyReadCost .hegota run.journal.warmKeys env.tx.sender (KEY_SLOT + 2).toBeBytes else 0) =
      if 43 < key.size then WARM_ACCESS else 0 := by
    split
    · rename_i long
      exact paid ((KEY_SLOT + 2).toBeBytes, keyWord (bytesOfVector verifier ++
        ByteArray.mk #[key.size.toUInt8] ++ key) 64) (by simp [keyWords, long])
    · rfl
  rw [tail, ite_eq_right (by
    by_cases long : 43 < key.size <;> simp [keyWords, long] at budget ⊢ <;> omega)] at check
  obtain ⟨_, _, approval, payer, approved⟩ := approve_deployed plan installed funds
  have scope : verify.flags.toNat % 4 ≠ 0 := by rw [plan.scope]; decide
  simp only [executeFrame, plan.verifyMode, plan.target, reduceCtorEq, ↓reduceIte, access, enter,
    plan.noPrecompile, plan.noVerifier, Bool.not_false, hk, or_true, and_self,
    TransactionState.getAccount_recordAccountRead, ne, beq_eq_false_iff_ne.mpr ne,
    verifyApproval, Bool.false_eq_true, verifyKeyCheck, false_or, scope, plan.empty, ne_eq,
    not_true_eq_false, check]
  cases holds : provesKey env verifier key
  · exact ⟨_, rfl, rfl⟩
  · rw [approval]
    exact ⟨_, rfl, rfl, payer, approved⟩

/-- CALLDATALOAD at offset zero reads the salt that the wallet used for CREATE2. -/
private theorem factorySalt (salt : Bytes32) (init : ByteArray) :
    loadWord (bytesOfVector salt ++ init) 0 32 = U256.fromBeBytes salt := by
  have long : 32 ≤ (bytesOfVector salt ++ init).size := by
    simp [size_bytesOfVector]
  have saltBytes : memoryReadBytes (bytesOfVector salt ++ init) 0 32 = bytesOfVector salt := by
    change (bytesOfVector salt ++ init).extract 0 32 = _
    simpa only [size_bytesOfVector] using byteArray_extract_append_size (bytesOfVector salt) init
  rw [← Logic.loadWord_wordBytes (loadWord _ _ _), Logic.wordBytes_loadWord long, saltBytes]
  have read := Logic.loadWord_wordBytes (U256.fromBeBytes salt)
  rw [wordBytes, U256.toBeBytes_fromBeBytes] at read
  exact read

/-- The 32-byte salt precedes exactly two or three stores and the delegation instruction. -/
private theorem factoryInput {msg : Message .hegota}
    (input : msg.calldata = bytesOfVector salt ++ keyInitCode verifier key) :
    msg.calldata.extract 32 msg.calldata.size = keyInitCode verifier key ∧
    32 ≤ msg.calldata.size ∧ msg.calldata.size < 2 ^ 256 ∧
    (maxInitCodeSize .hegota).all (msg.calldata.size - 32 ≤ ·) ∧
    gasBeforeCreate2 msg + create2Price .hegota msg ≤ 12200 ∧ gasToReturn msg ≤ 47 := by
  constructor
  · rw [input, ByteArray.size_append]
    simpa [size_bytesOfVector] using ByteArray.extract_append_size_add (a := bytesOfVector salt)
      (b := keyInitCode verifier key) (i := 0) (j := (keyInitCode verifier key).size)
  have size : msg.calldata.size = 170 ∨ msg.calldata.size = 237 := by
    rw [input, ByteArray.size_append, size_bytesOfVector, size_keyInitCode]
    unfold keyWords
    by_cases long : 43 < key.size <;> simp [long]
  rcases size with h | h <;>
    simp only [gasBeforeCreate2, create2Price, gasToReturn, h] <;> decide

/-- The initial accounts for a zero-value deployment at a prefunded address. -/
structure KeyDeploymentState (state : TransactionState) (sender : Address) : Prop where
  /-- The EIP-7997 code is available at the factory. -/
  factory : state.getAccountCode FACTORY_ADDRESS = .ok runtimeCode
  /-- The factory can increment its nonce. -/
  nonce : (state.getAccount FACTORY_ADDRESS).nonce ≠ MAX_NONCE
  /-- The prefund did not give the sender a nonce or code. -/
  deployable : state.accountDeployable sender = true
  /-- No new account charge comes out of the state gas pool. -/
  prefund : (state.getAccount sender).balance ≠ 0

/-- The prefunded address gets the full pool and all but one 64th of the remaining gas. -/
private theorem factoryRun {msg : Message .hegota} {state : TransactionState} {sub : Substate}
    -- The prefunded sender is deployable.
    {meter : FrameGasMeter} {held : GasMeter.gasHeld meter ≤ msg.gas}
    (plan : KeyDeployment tx proof deploy verify salt verifier key)
    (before : KeyDeploymentState state tx.sender)
    -- The call runs the ordinary factory code with the frame data.
    (target : msg.currentTarget = FACTORY_ADDRESS) (code : msg.code = runtimeCode)
    -- The factory receives no value.
    (input : msg.calldata = deploy.data) (zero : msg.value = 0)
    -- The precompile map is the ordinary one.
    (plain : msg.codeAddress = some FACTORY_ADDRESS) (mapping : msg.txEnv.precompiles = some)
    -- The factory runs at the top of a regular frame.
    (depth : msg.depth = 0) (static : msg.isStatic = false) (regular : msg.txEnv.pure = false)
    -- The proof granted no approval.
    (payer : sub.frame.payer = none) (fresh : sub.frame.senderApproved = false)
    -- Entry paid at most the price of a cold account access.
    (gas : 50000 ≤ meter.gasLeft) (pool : meter.pool = deploy.limits.state.toNat)
    -- The indicator does not hash to the empty code hash.
    (apart : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH) :
    -- Run the factory with the actual frame meter.
    ∃ result, processMessage .hegota msg state sub meter held = .ok result ∧
      if keyDeploymentStateGas verifier key ≤ deploy.limits.state.toNat then
        result.val.error = none ∧ result.val.output = { data := tx.sender.toArray } ∧
        -- The sender is warm for verification.
        tx.sender ∈ result.val.substate.accessedAddresses ∧
        -- The key and its warm slots survive the return.
        Installed tx.sender verifier key (state.getAccount tx.sender).balance result.val.state
          result.val.substate.frame result.val.substate.accessedStorageKeys
      else result.val.error = some .revert ∧ result.val.output = .empty := by
  obtain ⟨tail, long, size, fits, cost, ret⟩ := factoryInput (msg := msg) (input.trans plan.input)
  have address : create2Address FACTORY_ADDRESS (loadWord msg.calldata 0 32)
      (msg.calldata.extract 32 msg.calldata.size) = tx.sender := by
    rw [tail, input, plan.input, factorySalt, plan.address]
  have free : createNewAccountStateGas .hegota state tx.sender = 0 := by
    have live : state.isAccountAlive tx.sender = true := by
      apply Classical.byContradiction
      intro bad
      rw [Bool.not_eq_true, TransactionState.isAccountAlive_eq_false_iff_getAccount_eq_empty] at bad
      apply before.prefund
      rw [bad]
      rfl
    simp [createNewAccountStateGas, live]
  have other : tx.sender ≠ FACTORY_ADDRESS := by
    intro eq
    have h := before.factory
    rw [← eq, TransactionState.getAccountCode,
      (TransactionState.accountDeployable_eq_true_iff.mp before.deployable).2] at h
    rw [TransactionState.getCode, ite_eq_left rfl] at h
    exact (by decide : ByteArray.empty ≠ runtimeCode) (Except.ok.inj h)
  have ordinary : msg.codeAddress.filter (isProtocolVerifier .hegota) = none := by
    rw [plain]
    decide
  have np : precompileAddress .hegota msg = none := by
    rw [precompileAddress, plain, mapping]
    decide
  let success := decide (keyDeploymentStateGas verifier key ≤ deploy.limits.state.toNat)
  suffices run : ∃ result, processMessage .hegota msg state sub meter held = .ok result ∧
      if success then result.val.error = none ∧ result.val.output = { data := tx.sender.toArray } ∧
        tx.sender ∈ result.val.substate.accessedAddresses ∧
        Installed tx.sender verifier key (state.getAccount tx.sender).balance result.val.state
          result.val.substate.frame result.val.substate.accessedStorageKeys
      else result.val.error = some .revert ∧ result.val.output = .empty by
    simpa only [success, decide_eq_true_eq] using run
  apply processMessage_frameGas (ok := success)
    (post := Installed tx.sender verifier key (state.getAccount tx.sender).balance)
    (by decide) target code zero static (by rw [depth]; decide) ordinary np long size fits
    before.nonce address before.deployable plan.nonzero free (by omega) held
  intro child created atSender init value noPre nonstatic creating same gasChild poolChild inc
  have account : created.getAccount tx.sender = state.getAccount tx.sender := by
    rw [TransactionState.getAccount, (TransactionState.getAccount_incrementNonce inc).2 _ other]
    rfl
  have deployable : created.accountDeployable child.currentTarget = true := by
    rw [atSender, TransactionState.accountDeployable_congr account, before.deployable]
  have enough : keyInitExecutionGas verifier key ≤ child.gas := by
    rw [gasChild, Logic.createMessageGas_of_tangerineWhistle (by decide), keyInitExecutionGas_eq]
    have len : (keyWords verifier key).length ≤ 3 := by
      by_cases big : 43 < key.size <;> simp [keyWords, big]
    omega
  rw [pool] at poolChild
  obtain ⟨ended, ran, short, full⟩ := createKey
    (substate := ({ sub with accessedAddresses := sub.accessedAddresses.insert tx.sender } :
      Substate).child) deployable payer fresh (init.trans tail) creating nonstatic
    (by rw [same, regular]) value noPre enough (by rw [poolChild]; exact plan.pool) apart
  refine ⟨ended, ran, ?_⟩
  rw [atSender, account, poolChild] at full
  rw [poolChild] at short
  by_cases h : keyDeploymentStateGas verifier key ≤ deploy.limits.state.toNat
  · obtain ⟨ok, installed⟩ := full h
    exact ⟨by simp [success, h, ok], fun _ => installed⟩
  · have err := (short (Nat.lt_of_not_ge h)).1
    simp [success, h, err]

/-- The DEFAULT frame keeps the creation on success and the original writes on a revert. -/
private theorem deployFrame {run : FrameRun}
    -- The inputs select the factory in the second frame.
    (plan : KeyDeployment env.tx proof deploy verify salt verifier key)
    -- The state still contains the prefund and the factory.
    (before : KeyDeploymentState run.state env.tx.sender)
    -- The proof did not grant either approval.
    (payer : run.st.payer = none) (fresh : run.st.senderApproved = false)
    -- The indicator and empty code have distinct hashes.
    (apart : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    (be : BlockEnvironment .hegota) (price : Nat) :
    -- Execution produces the DEFAULT receipt.
    ∃ out, executeFrame .hegota be env price some 1 deploy run = .ok out ∧
      if keyDeploymentStateGas verifier key ≤ deploy.limits.state.toNat then
        -- Success leaves the new account warm.
        out.receipt.status = .success ∧ env.tx.sender ∈ out.run.journal.warmAddresses ∧
        -- The key survives the end of the frame.
        Installed env.tx.sender verifier key (run.state.getAccount env.tx.sender).balance
          out.run.state out.run.st out.run.journal.warmKeys
      -- A revert charges no state gas.
      else out.receipt.status = .failure ∧ out.receipt.gasUsed.state = 0 ∧
        -- Only the reads and the record of created accounts may change in the state.
        SameWrites out.run.state run.state ∧ out.run.state.blockState = run.state.blockState ∧
        out.run.state.pendingCode = run.state.pendingCode := by
  let addr := env.tx.resolveTarget deploy
  let state := run.state.recordAccountRead addr
  let call := frameCall .hegota be env price some 1 deploy { run with state }
  have cur : call.1.currentTarget = FACTORY_ADDRESS := plan.factory
  have tgt : call.1.target = some FACTORY_ADDRESS := congrArg some plan.factory
  have value : call.1.value = 0 := plan.value
  have code : state.getAccountCode FACTORY_ADDRESS = .ok runtimeCode := before.factory
  have ready := prepare_factory tgt value code be.chainId.toNat call.2
    ((∅ : Std.ExtTreeSet Address).insert env.tx.sender)
  have regular : call.1.txEnv.pure = false := by
    simp [call, frameCall, TransactionEnvironment.pure, FrameView.frame?, plan.frames,
      plan.deployMode]
  have static : call.1.isStatic = false := by simp [call, frameCall, plan.deployMode]
  have cost : accountAccessCost .hegota (AccessKind.of addr (frameWarm .hegota be run)) ≤ 3000 :=
    by cases AccessKind.of addr (frameWarm .hegota be run) <;> decide
  have budget := plan.execution
  have gas : 50000 ≤ call.1.gas := by
    change 50000 ≤ deploy.limits.execution.toNat -
      accountAccessCost .hegota (AccessKind.of addr (frameWarm .hegota be run))
    omega
  have enter : ¬deploy.limits.execution.toNat <
      accountAccessCost .hegota (AccessKind.of addr (frameWarm .hegota be run)) := by omega
  have initial : KeyDeploymentState (state.recordAccountRead FACTORY_ADDRESS) env.tx.sender :=
    ⟨before.factory, before.nonce, before.deployable, before.prefund⟩
  obtain ⟨result, ran, post⟩ := factoryRun
    (msg := { call.1 with code := runtimeCode }) (sub := call.2)
    (meter := GasMeter.start call.1.gas call.1.reservoir) (held := Nat.le_refl _)
    plan initial cur rfl rfl value (congrArg some plan.factory) rfl rfl static regular
    payer fresh gas rfl apart
  have sender : (FrameMode.default == .sender) = false := rfl
  simp only [executeFrame, runsDefaultOperation, runsKeyedSetDelegate, runsSetDelegate, sender,
    Bool.and_false, Bool.false_and, plan.deployMode, plan.value, reduceCtorEq, false_and,
    ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right enter, ready]
  simp only [FirstFrame.ofMeter, bind, Except.bind]
  erw [ran]
  split at post
  · rename_i full
    obtain ⟨ok, _, warm, installed, paid, approved, keys⟩ := post
    simp only [ok, Option.isNone_none, ↓reduceIte, full]
    refine ⟨_, rfl, ?_⟩
    exact ⟨rfl, warm, installed.finish, paid, approved, keys⟩
  · rename_i short
    have err := post.1
    have failed : result.val.error.isSome = true := by rw [err]; rfl
    have back := processMessage_sameWrites_of_error (evm := result.val) ran failed
    have block := blockState_processMessage ran
    have pending : result.val.state.pendingCode = run.state.pendingCode := by
      obtain ⟨last, rolled⟩ := exists_rollbackOnError_processMessage ran
      rw [rolled] at failed ⊢
      rcases rollbackOnError_cases (state.recordAccountRead FACTORY_ADDRESS) last with
        ⟨-, back⟩ | ⟨ok, kept⟩
      · rw [back]
        rfl
      · simp [kept, ok] at failed
    simp only [err, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, short]
    refine ⟨_, rfl, ?_⟩
    exact ⟨rfl, rfl, back.trans ((SameWrites.recordAccountRead _ _).trans
      (SameWrites.recordAccountRead _ _)), block, pending⟩

/-- The frame loop applies refills before appending the receipt. -/
private def finishFrame (out : FrameOutcome) : FrameRun :=
  { out.run with
    receipts := applyRefunds out.run.receipts out.run.st.refunds ++ [out.receipt]
    st := { out.run.st with refunds := ∅ }
    journal := { out.run.journal with refund := out.run.journal.refund + out.refund } }

/-- A proof that passes and a DEFAULT frame both advance the loop outside a batch. -/
private theorem advance {f : Frame} {i : Nat} {run : FrameRun} {out : FrameOutcome}
    -- A standalone frame precedes the remaining frames.
    (frames : List Frame) (single : f.flags.atomicBatch = false)
    -- Only the proof has to succeed for the loop to continue.
    (mode : f.mode = .default ∨ f.mode = .proof ∧ out.receipt.status = .success)
    -- The frame ran after the loop cleared transient storage.
    (ran : executeFrame .hegota blockEnv env gasPrice some i f run.clearTransient = .ok out) :
    -- The loop resumes with the new receipt and refund.
    runFrames .hegota blockEnv env gasPrice some (f :: frames) i
        { run, batch := none, skip := false } =
      runFrames .hegota blockEnv env gasPrice some frames (i + 1)
        { run := finishFrame out, batch := none, skip := false } := by
  unfold FrameRun.clearTransient at ran
  rw [runFrames]
  rcases mode with m | ⟨m, success⟩
  · simp only [single, m, Bool.false_eq_true, false_and, ↓reduceIte, reduceCtorEq, ran,
      Except.mapError, bind, Except.bind]
    rfl
  · simp only [single, m, Bool.false_eq_true, false_and, ↓reduceIte, reduceCtorEq, ran,
      Except.mapError, bind, Except.bind, success, and_false]
    rfl

/-- A verification failure aborts this sequence, whereas a successful approval survives the loop. -/
private theorem verifyLast {run : FrameRun}
    -- The last frame requests both approvals.
    (plan : KeyDeployment env.tx proof deploy verify salt verifier key)
    -- The previous frame deposited the indicator.
    (installed : Installed env.tx.sender verifier key balance run.state run.st run.journal.warmKeys)
    -- The sender is warm.
    (warm : env.tx.sender ∈ run.journal.warmAddresses)
    -- The balance covers the maximum fee.
    (funds : env.maxCost ≤ balance.toNat)
    (be : BlockEnvironment .hegota) (price : Nat) :
    -- Resume the loop at the last frame.
    let result := runFrames .hegota be env price some [verify] 2
      { run, batch := none, skip := false }
    -- A matching claim grants both approvals.
    if provesKey env verifier key then
      ∃ final, result = .ok final ∧ final.st.payer = some env.tx.sender ∧
        final.st.senderApproved = true
    -- A mismatch invalidates the transaction.
    else result = .error (.invalid (.verifyFailed 2)) := by
  have ready : Installed env.tx.sender verifier key balance run.clearTransient.state run.st
      run.journal.warmKeys := by
    obtain ⟨⟨code, clear, nonce, paid, slots⟩, rest⟩ := installed
    exact ⟨⟨code, clear, nonce, paid, slots⟩, rest⟩
  obtain ⟨out, ran, post⟩ :=
    verify_deployed (run := run.clearTransient) plan ready warm funds be price
  have single : verify.flags.atomicBatch = false := by rw [plan.scope]
  unfold FrameRun.clearTransient at ran
  dsimp only
  rw [runFrames]
  simp only [single, plan.verifyMode, Bool.false_eq_true, false_and, ↓reduceIte, reduceCtorEq,
    ran, Except.mapError, bind, Except.bind, true_and]
  split at post
  · rename_i holds
    obtain ⟨ok, payer, approved⟩ := post
    rw [ite_eq_left holds, ok, ite_eq_right (by decide)]
    exact ⟨_, rfl, payer, approved⟩
  · rename_i mismatch
    rw [ite_eq_right mismatch, post, ite_eq_left rfl]
    rfl

/-- A checked proof can record reads but leaves the deployment inputs in place. -/
private theorem KeyDeploymentState.transfer {s t : TransactionState}
    (before : KeyDeploymentState s sender)
    (same : SameWrites t s) (block : t.blockState = s.blockState) :
    KeyDeploymentState t sender := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TransactionState.getAccountCode, same.getAccount block, same.getCode block]
    exact before.factory
  · rw [same.getAccount block]
    exact before.nonce
  · rw [TransactionState.accountDeployable_congr (same.getAccount block sender)]
    exact before.deployable
  · rw [same.getAccount block]
    exact before.prefund

/-- Without the deposit, the sender still needs the ordinary secp256k1 claim. -/
private theorem verify_undeployed {run : FrameRun}
    -- The last frame targets the sender.
    (plan : KeyDeployment env.tx proof deploy verify salt verifier key)
    -- The sender still has no code.
    (empty : (run.state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH)
    -- The proof does not authorize the sender as an account without code.
    (missing : env.provesWordClaim SECP256K1_VERIFIER.toU256 env.tx.sender.toU256
      (U256.fromBeBytes env.signatureHash) = false)
    (be : BlockEnvironment .hegota) (price : Nat) :
    -- The last frame fails verification.
    runFrames .hegota be env price some [verify] 2 { run, batch := none, skip := false } =
      .error (.invalid (.verifyFailed 2)) := by
  have single : verify.flags.atomicBatch = false := by rw [plan.scope]
  have scope : verify.flags.toNat % 4 ≠ 0 := by rw [plan.scope]; decide
  have code : (run.clearTransient.state.getAccount env.tx.sender).codeHash = EMPTY_CODE_HASH :=
    empty
  have fails : ∃ out, executeFrame .hegota be env price some 2 verify run.clearTransient = .ok out ∧
      out.receipt.status = .failure := by
    simp only [executeFrame, plan.verifyMode, plan.target, reduceCtorEq, ↓reduceIte,
      plan.noPrecompile, plan.noVerifier, Bool.not_false,
      TransactionState.getAccount_recordAccountRead,
      code, true_or, and_self, beq_self_eq_true, verifyApproval, defaultVerifyCode, plan.empty,
      ne_eq, not_true_eq_false, scope, missing, Bool.false_eq_true]
    split <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨out, ran, failed⟩ := fails
  unfold FrameRun.clearTransient at ran
  rw [runFrames]
  simp only [single, plan.verifyMode, Bool.false_eq_true, false_and, ↓reduceIte, reduceCtorEq,
    ran, Except.mapError, bind, Except.bind, true_and, failed]
  rfl

/-- A checked deployment makes the next VERIFY use the key that the factory just installed. -/
theorem checkFrameInclusion_keyDeployment
    {chainId : UInt64} {used : BlockGas} {state checked : TransactionState}
    {included : FrameIncluded .hegota}
    -- Inclusion fixes the transaction environment and the state that starts the loop.
    (valid : checkFrameInclusion chainId blockEnv used state tx = .ok included)
    (plan : KeyDeployment tx proof deploy verify salt verifier key)
    (before : KeyDeploymentState state tx.sender)
    -- The prefunded balance covers the payment approval.
    (funds : included.fees.maxCost ≤ (state.getAccount tx.sender).balance.toNat)
    -- The default indicator and the empty code have different hashes.
    (apart : keccak256 (ecdsaDisabledIndicator DEFAULT_ACCOUNT) ≠ EMPTY_CODE_HASH)
    -- The first proof has passed in this transaction.
    (proved : proveClaim .hegota blockEnv (included.env tx) included.fees.gasPrice some 0 proof
      (FrameLoop.start tx included.state).run.clearTransient = .ok (true, checked)) :
    -- Both runs use the environment that passed inclusion.
    let env := included.env tx
    let execute := fun frames => runFrames .hegota blockEnv env included.fees.gasPrice some
      frames 0 (.start tx included.state)
    -- The first two frames run to completion, including when the factory reverts.
    ∃ deployed receipt, execute [proof, deploy] = .ok deployed ∧
      deployed.receipts.getLast? = some receipt ∧
      if keyDeploymentStateGas verifier key ≤ deploy.limits.state.toNat then
        -- The successful DEFAULT frame installed the key and the indicator.
        receipt.status = .success ∧
        DeployedKey deployed.state tx.sender verifier key (state.getAccount tx.sender).balance ∧
        -- The whole loop grants both approvals exactly for a matching claim.
        (if provesKey env verifier key then
          ∃ final, execute tx.frames = .ok final ∧ final.st.payer = some tx.sender ∧
            final.st.senderApproved = true
        else execute tx.frames = .error (.invalid (.verifyFailed 2)))
      else
        -- The deposit failed after the stores. The factory reverted all its writes.
        receipt.status = .failure ∧ receipt.gasUsed.state = 0 ∧
        SameWrites deployed.state { state with transientStorage := ∅ } ∧
        deployed.state.blockState = state.blockState ∧
        deployed.state.pendingCode = state.pendingCode ∧
        -- The empty account still needs a claim that authorizes it without code.
        (env.provesWordClaim SECP256K1_VERIFIER.toU256 tx.sender.toU256
          (U256.fromBeBytes env.signatureHash) = false →
          execute tx.frames = .error (.invalid (.verifyFailed 2))) := by
  let start := FrameLoop.start tx included.state
  let env := included.env tx
  let price := included.fees.gasPrice
  let first : FrameOutcome :=
    { receipt := { status := .success, logs := [],
                   gasUsed := { execution := proof.limits.execution.toNat, state := 0 } }
      refund := 0, run := { start.run.clearTransient with state := checked } }
  have proofRun : executeFrame .hegota blockEnv env price some 0 proof start.run.clearTransient =
      .ok first := by
    rw [executeFrame_of_proof plan.proofMode, proved]
    rfl
  obtain ⟨same, block, _⟩ := proveClaim_sameWrites proved
  have pending := proveClaim_pendingCode proved
  have includedState := checkFrameInclusion_state valid
  rw [includedState] at same block pending
  let base := { state with transientStorage := ∅ }
  let ready := (finishFrame first).clearTransient
  have writes : SameWrites ready.state base :=
    ⟨same.accountWrites, same.storageWrites, same.codeWrites, same.storageClears,
      rfl, same.vouchStorage⟩
  have unchanged : ready.state.blockState = base.blockState := block
  have account : ready.state.getAccount tx.sender = state.getAccount tx.sender :=
    writes.getAccount unchanged tx.sender
  have initial : KeyDeploymentState base tx.sender :=
    ⟨before.factory, before.nonce, before.deployable, before.prefund⟩
  obtain ⟨out, ran, result⟩ := deployFrame (env := env) (run := ready) plan
    (initial.transfer writes unchanged) rfl rfl apart blockEnv price
  have steps (rest : List Frame) :
      runFrames .hegota blockEnv env price some (proof :: deploy :: rest) 0 start =
        runFrames .hegota blockEnv env price some rest 2
          { run := finishFrame out, batch := none, skip := false } :=
    (advance (deploy :: rest) plan.proofSingle (.inr ⟨plan.proofMode, rfl⟩) proofRun).trans
      (advance (run := finishFrame first) rest plan.deploySingle (.inl plan.deployMode) ran)
  refine ⟨finishFrame out, out.receipt, steps [], by simp [finishFrame], ?_⟩
  dsimp only
  rw [plan.frames, steps [verify]]
  split at result
  · rename_i enough
    obtain ⟨ok, warm, installed⟩ := result
    rw [ite_eq_left enough]
    have money : env.maxCost ≤ (ready.state.getAccount env.tx.sender).balance.toNat := by
      change included.fees.maxCost ≤ (ready.state.getAccount tx.sender).balance.toNat
      rwa [account]
    refine ⟨ok, ?_, verifyLast (env := env) (run := finishFrame out) plan
      installed warm money blockEnv price⟩
    rw [← account]
    exact installed.1
  · rename_i short
    obtain ⟨failed, zero, back, hp, kept⟩ := result
    rw [ite_eq_right short]
    have restored := back.trans writes
    have original := hp.trans unchanged
    refine ⟨failed, zero, restored, original, kept.trans pending, fun missing => ?_⟩
    apply verify_undeployed (env := env) plan _ missing
    change (out.run.state.getAccount tx.sender).codeHash = _
    rw [restored.getAccount original]
    exact (TransactionState.accountDeployable_eq_true_iff.mp before.deployable).2

end EthLib.Execution.Transactions
