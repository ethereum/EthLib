module

public import EthLib.Execution.Evm.Call.Child
public import EthLib.Execution.Evm.Call.Instructions
public import EthLib.Execution.Evm.Call.ContractAddress

/-!
# `Evm.Call.Create`

CREATE and CREATE2, by Appendix H.2 of the [Yellow Paper][yp] (YP), and the dispatch of messages.

The comments cite these parts of the YP:

- §4.1, the world state;
- §6.2, the execution of a transaction, which defines the init code price `R`;
- §7, contract creation;
- §9.3, the execution environment;
- §9.5, the execution cycle;
- Appendix G, the fee schedule, which gives each `G_*` price;
- Appendix H.1, the gas cost of each instruction;
- Appendix H.2, the instruction set.

In Last Call: [EIP-7928][eip7928], [EIP-8037][eip8037], [EIP-8038][eip8038].

The comments write the paper's formulas in ASCII: `mu_s[i]` is the item `i` places below the top.

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex
[eip7928]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7928.md#gas-validation-before-state-access
[eip8037]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8037.md#gas-accounting-for-new-accounts
[eip8038]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8038.md#createcreate2
-/

@[expose] public section

namespace EthLib.Execution.Evm

open EthLib.Base (Address Fork U256)
open GasCosts

variable {fork : Fork} {Meter : Type} [GasMeter Meter]

open EthLib.Execution.State (MAX_NONCE)

/-- The gas `L(mu_g)` that a creation passes on, from the gas left `mu_g` (YP Appendix H.2). -/
def createMessageGas (fork : Fork) (gasLeft : Nat) : Nat :=
  -- From EIP-150, `L(n) = n - floor(n / 64)` (YP Appendix H.1); before, all of `mu_g`.
  if fork ≥ .tangerineWhistle then maxMessageCallGas gasLeft else gasLeft

/-- The base price of a creation in execution gas (YP Appendix H.1; EIP-8038). -/
def createBaseCost (fork : Fork) : Nat :=
  -- From Glamsterdam: `CREATE_ACCESS` = `ACCOUNT_WRITE` + `COLD_ACCOUNT_ACCESS` = 9000 + 3000.
  --
  -- With the state gas of the new account (EIP-8037), that 12000 replaces `G_create`.
  --
  -- EIP-8038 gives these values in its Parameters and CREATE/CREATE2 sections.
  if fork ≥ .glamsterdam then CREATE_ACCESS
  -- Before Glamsterdam: `G_create` = 32000, paid for a CREATE operation (YP Appendix G).
  else OPCODE_CREATE_BASE

/-- The state gas that a creation pays for a new account at `address` (EIP-8037). -/
def createNewAccountStateGas (fork : Fork) (state : State.TransactionState) (address : Address) :
    Nat :=
  -- From Glamsterdam, an address with no existent account takes a new one.
  --
  -- EIP-8037 states this charge in Gas accounting for new accounts.
  if fork ≥ .glamsterdam ∧ ¬state.isAccountAlive address then
    -- The state gas of a new account (EIP-8037, Gas accounting for new accounts).
    NEW_ACCOUNT_STATE_GAS
  -- Before Glamsterdam, or for a live account, none.
  else 0

/-- The two instructions that create a contract (YP Appendix H.2). -/
inductive CreateKind where
  /-- CREATE, `0xf0`: the address hashes the sender and its nonce (YP §7). -/
  | create
  /-- CREATE2, `0xf5`: the address hashes the sender, a salt and the init code (EIP-1014). -/
  | create2
  deriving DecidableEq, Repr

/-- The salt `zeta` of a creation, which only CREATE2 has (YP §7). -/
inductive CreateScheme where
  /-- CREATE: `zeta = {}`, so the address hashes the sender and its nonce (YP §7). -/
  | create
  /-- CREATE2: the salt `zeta = mu_s[3]` (YP Appendix H.2; EIP-1014). -/
  | create2 (salt : U256)
  deriving DecidableEq, Repr

/-- The instruction of a scheme: CREATE with no salt, CREATE2 with one (YP §7). -/
def CreateScheme.kind : CreateScheme → CreateKind
  -- `zeta = {}`: CREATE (YP Appendix H.2).
  | .create => .create
  -- A salt: CREATE2 (YP Appendix H.2).
  | .create2 _ => .create2

/-- The words of `scheme` on the stack after the size: the salt of CREATE2 (YP Appendix H.2). -/
def CreateScheme.words : CreateScheme → List U256
  -- CREATE takes three operands, `delta = 3` (YP Appendix H.2).
  | .create => []
  -- CREATE2 takes the salt as a fourth, `delta = 4` (YP Appendix H.2).
  | .create2 salt => [salt]

/-- The scheme of a creation of `kind`, with the salt `mu_s[3]` of CREATE2 (YP Appendix H.2). -/
def CreateKind.popScheme (kind : CreateKind) (evm : Evm fork Meter) :
    Except EvmError (CreateScheme × Evm fork Meter) :=
  -- The kind of the instruction fixes the operands.
  match kind with
  -- CREATE has `zeta = {}` and pops nothing more (YP Appendix H.2).
  | .create => .ok (.create, evm)
  -- CREATE2 pops its salt (YP Appendix H.2).
  | .create2 => do
    -- The salt `zeta = mu_s[3]`, its fourth operand (YP Appendix H.2).
    let (salt, evm) ← popWord evm
    -- The scheme of CREATE2 with that salt.
    return (.create2 salt, evm)

/-- The price of hashing `size` bytes of init code, which only CREATE2 pays (YP Appendix H.1). -/
def CreateKind.hashCost : CreateKind → Nat → Nat
  -- CREATE hashes no init code: the gas function `C` has no hash term for it (YP Appendix H.1).
  | .create, _ => 0
  -- CREATE2: `G_keccak256word * ceil(mu_s[2] / 32)` (YP Appendix H.1).
  --
  -- `G_keccak256word` = 6, the price of each hashed word (YP Appendix G).
  | .create2, size => OPCODE_KECCAK256_PER_WORD * wordCount size

/-- The address `ADDR(I_a, sigma[I_a]_n, zeta, i)` of a new account (YP §7, Appendix H.2). -/
def CreateScheme.address (scheme : CreateScheme) (sender : Address) (nonce : Nat)
    (initCode : ByteArray) : Except EvmError Address :=
  -- The salt chooses the preimage `L_A` (YP §7).
  match scheme with
  -- `zeta = {}`: the RLP of the sender and its nonce (YP §7); an encoding error is an EVM error.
  | .create => (createAddress sender nonce).mapError .encoding
  -- A salt: `0xff`, the sender, the salt and `KEC(i)` (YP §7; EIP-1014).
  | .create2 salt => .ok (create2Address sender salt initCode)

/-- The caller once the creation of `address` ends with `child`: it pushes `x` (YP Appendix H.2). -/
def resumeCreate (fork : Fork) (caller : Evm fork Meter) (newAccount : Nat) (address : Address)
    (child : Evm fork Meter) : Except EvmError (Evm fork Meter) := do
  -- `x = ADDR` and `mu'_o = ()` on success; `x = 0` and `mu'_o = o` on failure (YP Appendix H.2).
  let (word, returnData) :=
    if child.error.isNone then (address.toU256, ByteArray.empty) else (0, child.output)
  -- `mu'_g`, `sigma'` and `A'` from the child (YP Appendix H.2, §7).
  let evm := incorporateChild fork caller child
  -- A failed child refills the state gas of the account that it did not create.
  --
  -- EIP-8037 states this refill in Gas accounting for new accounts.
  let evm := if child.error.isNone then evm else refillStateGas evm newAccount
  -- The return data `mu'_o` (EIP-211), then `mu'_s[0] = x` (YP Appendix H.2).
  let evm ← pushWord { evm with returnData } word
  -- The program counter moves past the instruction (YP §9.5).
  return advance evm

/-- A paid creation, with its step and any collision passed to `finish` (YP Appendix H.2, §7). -/
@[inline] def launchCreateUsing {α : Type}
    (finish : StepResult fork Meter → Option (Address × Nat) → α)
    (evm : Evm fork Meter) (value : U256) (initCode : ByteArray)
    (scheme : CreateScheme) : Except EvmError α :=
  -- The return data `mu'_o` starts empty (YP Appendix H.2; EIP-211).
  let evm := { evm with returnData := .empty }
  -- The creator `I_a`, the account that runs the instruction (YP §9.3).
  let current := evm.message.currentTarget
  -- EIP-7928 records the read of the creator's account first (Scope and Inclusion).
  let evm := recordAccountRead evm current
  -- The account `sigma[I_a]` of the creator (YP §4.1).
  let sender := evm.state.getAccount current
  -- `x = 0`, no message, and the frame keeps all of `mu_g` (YP Appendix H.2, `g' = L(mu_g)`).
  if
      -- `mu_s[0] > sigma[I_a]_b`: the balance is below the value (YP Appendix H.2).
      sender.balance < value ∨
      -- The nonce of the creator is at its greatest (EIP-2681).
      sender.nonce = MAX_NONCE ∨
      -- `I_e = 1024`: the depth limit (YP Appendix H.2).
      evm.message.depth + 1 > STACK_DEPTH_LIMIT then
    -- The frame pushes 0 and moves on (YP Appendix H.2, `x = 0`).
    (fun after => finish (.next after) none) <$> skipCall evm 0 0
  -- Otherwise the creation goes on.
  else do
    -- `ADDR(I_a, sigma[I_a]_n, zeta, i)`, with the nonce before it grows (YP §7; EIP-1014).
    let address ← scheme.address current sender.nonce.toNat initCode
    -- The address joins `A_a` (YP §7, `A*`), and EIP-7928 records its read (Scope and Inclusion).
    let evm := recordAccountRead (accessAddress evm address).2 address
    -- A halt below keeps the reads, even of the new address (EIP-7928, Scope and Inclusion).
    keepReads evm (fun after => finish (.next after) none) do
      -- From Glamsterdam, an address with no live account pays for a new one (EIP-8037).
      let newAccount := createNewAccountStateGas fork evm.state address
      -- The charge of that state gas (EIP-8037, Gas accounting for new accounts).
      let evm ← chargeStateGas evm newAccount
      -- `L(mu_g)`, the gas of the message (YP Appendix H.2; EIP-150).
      let gas := createMessageGas fork (GasMeter.gasLeft evm.gas)
      -- The frame pays `L(mu_g)`, which the message then holds (YP Appendix H.2).
      let evm ← chargeGas evm gas
      -- A collision, code or a nonzero nonce at the address, is a case of `F` (YP §7; EIP-684).
      --
      -- Storage alone is no collision here, as no fork has EIP-7610.
      let deployable := evm.state.accountDeployable address
      -- `sigma*[I_a]_n = sigma[I_a]_n + 1` on both branches (YP Appendix H.2; EIP-684).
      let state ← (evm.state.incrementNonce fork current).mapError .state
      -- The frame with the state `sigma*` (YP Appendix H.2).
      let evm := { evm with state }
      -- No collision: the message runs the init code (YP §7, `Lambda`).
      if deployable then
        -- The message takes the whole state gas reservoir of the frame.
        --
        -- EIP-8037 states this in Transaction-level gas accounting.
        let reservoir := GasMeter.reservoir evm.gas
        -- The frame keeps no reservoir of its own (EIP-8037, Transaction-level gas accounting).
        let evm := { evm with gas := GasMeter.drain evm.gas }
        -- The message of `Lambda`, with `L(mu_g)`, `mu_s[0]`, `i` and `I_e + 1` (YP Appendix H.2).
        let message : Message fork :=
          {
            -- The block of the caller, `I_H` (YP §9.3).
            blockEnv := evm.message.blockEnv
            -- The transaction of the caller, with its origin `I_o` and price `I_p` (YP §9.3).
            txEnv := evm.message.txEnv
            -- The sender `s = I_a` (YP Appendix H.2).
            caller := current
            -- No recipient: a creation (YP §7).
            target := none
            -- The new account `a`, whose code runs (YP §7).
            currentTarget := address
            -- The gas `g = L(mu_g)` (YP Appendix H.2).
            gas
            -- The state gas reservoir (EIP-8037, Transaction-level gas accounting).
            reservoir
            -- The endowment `v = mu_s[0]` (YP Appendix H.2).
            value
            -- `I_d = ()`: the init code runs as code, not as input (YP §7).
            calldata := .empty
            -- No code address: the code is the init code.
            codeAddress := none
            -- `I_b = i`, the init code (YP §7).
            code := initCode
            -- `I_e + 1` (YP Appendix H.2).
            depth := evm.message.depth + 1
            -- The endowment moves to the new account (YP §7).
            shouldTransferValue := true
            -- Not static, so `I_w` holds: a static frame halts before it creates (EIP-214).
            isStatic := false
            -- No code address, so no precompile runs, and the switch of EIP-7702 stays off.
            disablePrecompiles := false
            -- The init code runs for the account that it creates.
            creating := true }
        -- The step sends the message, then resumes the caller with its result (YP Appendix H.2).
        .ok (finish (.child evm message (resumeCreate fork evm newAccount address)) none)
      -- A collision: the creation fails (EIP-684).
      else do
        -- `x = 0`, and the state gas of the new account comes back.
        --
        -- EIP-8037 states this refill in Gas accounting for new accounts.
        let evm ← pushWord (refillStateGas evm newAccount) 0
        -- `L(mu_g)` is burned (YP §7, `g' = 0` under `F`); the step reports the address and gas.
        return finish (.next (advance evm)) (some (address, gas))

/-- The step of a paid creation: a message runs the init code, or 0 is pushed (YP Appendix H.2). -/
def launchCreate (evm : Evm fork Meter) (value : U256) (initCode : ByteArray)
    (scheme : CreateScheme) : Except EvmError (StepResult fork Meter) :=
  -- The step alone, with no record of a collision.
  launchCreateUsing (fun result _ => result) evm value initCode scheme

/-- A paid creation after the checks of init code size (EIP-3860) and of static frame (EIP-214). -/
@[inline] def genericCreateUsing {α : Type}
    (finish : StepResult fork Meter → Option (Address × Nat) → α)
    (evm : Evm fork Meter) (value : U256) (initCode : ByteArray)
    (scheme : CreateScheme) : Except EvmError α :=
  -- Init code over the bound of the fork, from Shanghai, aborts as out of gas (EIP-3860, rule 3).
  if (maxInitCodeSize fork).any (· < initCode.size) then .error .outOfGas
  -- Before Glamsterdam, a creation in a static frame fails here (EIP-214).
  else if evm.message.isStatic then .error .writeInStaticContext
  -- Otherwise the paid creation runs.
  else launchCreateUsing finish evm value initCode scheme

/-- The step of a creation that has paid and grown memory, after its checks (EIP-3860, EIP-214). -/
def genericCreate (evm : Evm fork Meter) (value : U256) (initCode : ByteArray)
    (scheme : CreateScheme) : Except EvmError (StepResult fork Meter) :=
  -- The step alone, with no record of a collision.
  genericCreateUsing (fun result _ => result) evm value initCode scheme

/-- The step of CREATE or CREATE2, with any collision passed to `finish` (YP Appendix H.2). -/
@[inline] def createStepUsing {α : Type}
    (finish : StepResult fork Meter → Option (Address × Nat) → α)
    (kind : CreateKind) (evm : Evm fork Meter) : Except EvmError α := do
  -- A static frame halts (EIP-214); from Glamsterdam it halts before any pop, with the same result.
  if fork ≥ .glamsterdam ∧ evm.message.isStatic then throw .writeInStaticContext
  -- The endowment `mu_s[0]` (YP Appendix H.2).
  let (value, evm) ← popWord evm
  -- The offset `mu_s[1]` of the init code in memory (YP Appendix H.2).
  let (start, evm) ← popWord evm
  -- The size `mu_s[2]` of the init code (YP Appendix H.2).
  let (size, evm) ← popWord evm
  -- The salt `mu_s[3]` of CREATE2; CREATE has none (YP Appendix H.2).
  let (scheme, evm) ← kind.popScheme evm
  -- `G_keccak256word * ceil(mu_s[2] / 32)` for CREATE2 (YP Appendix H.1; EIP-1014).
  let hashCost := kind.hashCost size.toNat
  -- From Shanghai, `R(mu_s[2])` (YP §6.2), paid before the address is derived (EIP-3860).
  --
  -- `R` prices each word of init code at `G_initcodeword` = 2 (YP Appendix G).
  let initCost := if fork ≥ .shapella then initCodeCost size.toNat else 0
  -- The base price, the hash and `R(mu_s[2])`, with the memory growth `M` (YP Appendix H.1).
  let evm ← chargeGasAndMemory evm (createBaseCost fork + hashCost + initCost) [(start, size)]
  -- `i = mu_m[mu_s[1] .. mu_s[1] + mu_s[2] - 1]` (YP Appendix H.2).
  genericCreateUsing finish evm value (memoryReadBytes evm.memory start.toNat size.toNat) scheme

/-- The step of the creation instruction `kind` (YP Appendix H.2). -/
def createStep (kind : CreateKind) (evm : Evm fork Meter) :
    Except EvmError (StepResult fork Meter) :=
  -- The step alone, with no record of a collision.
  createStepUsing (fun result _ => result) kind evm

/-- The step of the creation `kind`, with the address and gas of a collision (EIP-684). -/
def createStepWithCharges (kind : CreateKind) (evm : Evm fork Meter) :
    Except EvmError (StepResult fork Meter × Option (Address × Nat)) :=
  -- The step and the collision (EIP-684), as a pair.
  createStepUsing Prod.mk kind evm

/-- The step of a creation opcode at fork `fork`, or none (YP Appendix H.2). -/
def createInstruction (fork : Fork) :
    Op → Option (Evm fork Meter → Except EvmError (StepResult fork Meter))
  -- `0xf0` CREATE (YP Appendix H.2).
  | .create => some (createStep .create)
  -- `0xf5` CREATE2, from Constantinople (EIP-1014).
  | .create2 => if .constantinople ≤ fork then some (createStep .create2) else none
  -- Any other opcode.
  | _ => none

/-- The step of a creation opcode, with the address and the gas of a collision (EIP-684). -/
def createInstructionWithCharges (fork : Fork) : Op →
    Option (Evm fork Meter → Except EvmError (StepResult fork Meter × Option (Address × Nat)))
  -- `0xf0` CREATE (YP Appendix H.2).
  | .create => some (createStepWithCharges .create)
  -- `0xf5` CREATE2, from Constantinople (EIP-1014).
  | .create2 => if .constantinople ≤ fork then some (createStepWithCharges .create2) else none
  -- Any other opcode.
  | _ => none

/-- The step of an opcode that may send a message: a call or a creation (YP Appendix H.2). -/
def messageInstruction (fork : Fork) (op : Op) :
    Option (Evm fork Meter → Except EvmError (StepResult fork Meter)) :=
  -- A call, an instruction of `W_call` (YP Appendix H.1), else a creation (YP Appendix H.2).
  callInstruction fork op <|> createInstruction fork op

/-- The instruction of an opcode that may send a message is the step of a call or of a creation. -/
theorem messageInstruction_eq_some {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)}
    (hrun : messageInstruction fork op = some run) :
    (∃ kind, run = callStep kind) ∨ ∃ kind, run = createStep kind := by
  -- The instruction is that of a call, or else that of a creation.
  simp only [messageInstruction, Option.orElse_eq_orElse, Option.orElse_eq_or,
    Option.or_eq_some_iff] at hrun
  rcases hrun with hc | ⟨-, hc⟩
  -- A call: each opcode of the table is a call step of some kind.
  · left
    cases op <;> simp only [callInstruction, callInstructionFor, Option.some.injEq,
      reduceCtorEq] at hc
    all_goals (try split at hc) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hc)
    all_goals first
      | exact ⟨_, rfl⟩
      | exact ⟨_, hc.symm⟩
      | cases hc
  -- A creation: CREATE or CREATE2.
  · right
    cases op <;> simp only [createInstruction, Option.some.injEq, reduceCtorEq] at hc
    all_goals (try split at hc) <;> (try simp only [Option.some.injEq, reduceCtorEq] at hc)
    all_goals first
      | exact ⟨_, rfl⟩
      | exact ⟨_, hc.symm⟩
      | cases hc

/-! ## Each creation lowers the measure of the frame

A creation sends a message with less gas than it has, so it lowers the measure of the frame. -/

/-- Sending a message with less gas than the frame paid, then resuming, lowers the measure. -/
private theorem child_decreases [LawfulGasMeter Meter] {before caller : Evm fork Meter}
    -- The message, the resume of the caller, and the price that the frame paid.
    {message : Message fork} {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    {cost : Nat}
    -- The frame `caller` holds at least `cost` less gas than `before`, and runs as it does.
    (paid : Pays cost before caller)
    -- The message has less gas than `cost`.
    (lt : message.gas < cost)
    -- The frame `before` runs.
    (running : before.running = true)
    -- Each resume that succeeds after a child gives a frame as below.
    (resumes : ∀ {child after}, resume child = .ok after →
      -- It holds at most the gas of the caller and the child together.
      GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas ∧
        -- It runs exactly when the caller runs.
        after.running = caller.running) :
    -- The step that sends the message and then resumes lowers the measure of `before`.
    (StepResult.child caller message resume).Decreases before := by
  -- The frame holds at least `cost` less gas than `before`.
  have := paid.gasHeld
  -- The message has less gas than `before`, and each resume is checked below.
  refine ⟨by omega, fun child after used resumed => ?_⟩
  -- The resumed frame holds at most the gas of the caller and the child, and runs as the caller.
  obtain ⟨g, r⟩ := resumes resumed
  -- So it pays at least 1 gas against `before`, and its measure is lower.
  exact Pays.measure_lt ⟨by omega, r.trans paid.running⟩ running

/-- After a creation, the caller holds at most its gas and the child's, and runs as before. -/
theorem resumeCreate_gasHeld [LawfulGasMeter Meter] {caller child after : Evm fork Meter}
    {newAccount : Nat} {address : Address}
    (h : resumeCreate fork caller newAccount address child = .ok after) :
    GasMeter.gasHeld after.gas ≤ GasMeter.gasHeld caller.gas + GasMeter.gasHeld child.gas ∧
      after.running = caller.running := by
  -- The push succeeded, and the result is the frame after it, advanced.
  obtain ⟨_, h1, h⟩ := Base.bind_ok_iff.mp h
  cases h
  -- The push keeps the gas and the running flag.
  obtain ⟨_, -, h1⟩ := Base.bind_ok_iff.mp h1
  cases h1
  -- The caller after its child holds the gas of both, and runs as the caller.
  have g := gasHeld_incorporateChild caller child
  have r := running_incorporateChild caller child
  dsimp only
  -- On success no refill; on failure the refill does not raise the gas held.
  split
  · exact ⟨Nat.le_of_eq g, r⟩
  · exact ⟨Nat.le_trans (LawfulGasMeter.gasHeld_refill _ _) (Nat.le_of_eq g), r⟩

/-- A creation that paid at least 1 gas lowers the measure of a running frame. -/
private theorem launchCreate_decreases [LawfulGasMeter Meter] {before evm : Evm fork Meter}
    {cost : Nat} {value : U256} {initCode : ByteArray} {scheme : CreateScheme}
    {result : StepResult fork Meter} (paid : Pays cost before evm) (pos : 0 < cost)
    (running : before.running = true)
    (h : launchCreate evm value initCode scheme = .ok result) : result.Decreases before := by
  -- Unfold the launch.
  unfold launchCreate launchCreateUsing at h
  dsimp only at h
  -- Emptying the return data and recording the read keep the payment.
  have start : Pays cost before
      (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) :=
    paid.congr rfl rfl
  -- The creation is skipped, or it goes on.
  split at h
  -- A skip pays nothing more, so the frame stays below `before`.
  · cases hs : skipCall
        (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget) 0 0 with
    | error => simp [hs, Functor.map, Except.map] at h
    | ok after =>
      simp only [hs, Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      exact skipCall_measure_lt start pos running hs
  -- The address is derived, and the rest runs or halts.
  · obtain ⟨address, -, h⟩ := Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok h with h | ⟨e, rfl⟩
    -- The rest runs: the state gas, the gas of the message and the nonce.
    · obtain ⟨e1, h1, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨e2, h2, h⟩ := Base.bind_ok_iff.mp h
      obtain ⟨state, -, h⟩ := Base.bind_ok_iff.mp h
      -- The access to the new address and its read pay nothing.
      have access := (accessAddress_pays
        (recordAccountRead { evm with returnData := .empty } evm.message.currentTarget)
        address).trans (recordAccountRead_pays _ address)
      -- The frame has paid `cost` and the gas of the message.
      have paid' : Pays (cost + createMessageGas fork (GasMeter.gasLeft e1.gas)) before
          { e2 with state } :=
        (((start.trans access).trans (chargeStateGas_pays h1)).trans
          (chargeGas_pays h2)).mono (by omega) |>.congr rfl rfl
      -- A message, or a collision.
      split at h
      -- A message has less gas than the frame paid, and its resume holds at most both.
      · cases h
        exact child_decreases paid'.drain (by dsimp only; omega) running resumeCreate_gasHeld
      -- A collision refills the state gas and pushes 0, and still pays at least `cost`.
      · obtain ⟨_, hp, h⟩ := Base.bind_ok_iff.mp h
        cases h
        show measure _ < measure before
        exact Pays.measure_lt
          ((((paid'.trans (refillStateGas_pays _ _)).trans (pushWord_pays hp)).mono
            (by omega)).congr rfl rfl) running
    -- A halt stops the frame, whose measure is then the lowest.
    · show measure _ < measure before
      rw [measure_exceptionalHalt]
      simp [measure, running]

/-- A creation after payment, with any handler, succeeds only in a frame that is not static.

Its init code must also fit the bound of the fork, which exists from Shanghai.

It then gives the result of the launch that follows those two checks. -/
theorem genericCreateUsing_eq_ok {α : Type}
    {finish : StepResult fork Meter → Option (Address × Nat) → α} {evm : Evm fork Meter}
    {value : U256} {initCode : ByteArray} {scheme : CreateScheme} {r : α}
    (h : genericCreateUsing finish evm value initCode scheme = .ok r) :
    (maxInitCodeSize fork).all (initCode.size ≤ ·) ∧
      evm.message.isStatic = false ∧
      launchCreateUsing finish evm value initCode scheme = .ok r := by
  -- Unfold the two checks.
  unfold genericCreateUsing at h
  -- Init code over the limit gives an error.
  split at h
  · cases h
  -- A static frame gives an error.
  split at h
  · cases h
  -- Both checks passed, and the launch gives the result.
  rename_i hlim hstatic
  refine ⟨?_, ?_, h⟩
  -- No bound is exceeded, so the init code fits every bound.
  · revert hlim
    cases maxInitCodeSize fork <;> simp
  -- The static flag is false.
  revert hstatic
  cases evm.message.isStatic <;> simp

/-- A creation that paid at least 1 gas lowers the measure of a running frame. -/
private theorem genericCreate_decreases [LawfulGasMeter Meter] {before evm : Evm fork Meter}
    {cost : Nat} {value : U256} {initCode : ByteArray} {scheme : CreateScheme}
    {result : StepResult fork Meter} (paid : Pays cost before evm) (pos : 0 < cost)
    (running : before.running = true)
    (h : genericCreate evm value initCode scheme = .ok result) : result.Decreases before := by
  -- The creation that passed both checks is the launch.
  exact launchCreate_decreases paid pos running (genericCreateUsing_eq_ok h).2.2

/-- The pop of the scheme pays nothing. -/
theorem popScheme_pays {kind : CreateKind} {evm after : Evm fork Meter} {scheme : CreateScheme}
    (h : kind.popScheme evm = .ok (scheme, after)) : Pays 0 evm after := by
  -- One case per kind.
  cases kind
  -- CREATE pops nothing, so the frame is the same.
  · cases h
    exact .of_eq rfl rfl
  -- CREATE2 pops one word, which pays nothing.
  · obtain ⟨⟨_, _⟩, hp, h⟩ := Base.bind_ok_iff.mp h
    cases h
    exact popWord_pays hp

/-- A successful step of CREATE or CREATE2 pops its operands, charges and runs the paid creation. -/
theorem createStepUsing_steps {α : Type}
    -- The handler of the result, the kind of the instruction, the frame and the result.
    {finish : StepResult fork Meter → Option (Address × Nat) → α} {kind : CreateKind}
    {evm : Evm fork Meter} {r : α}
    -- The step succeeds with the result `r`.
    (h : createStepUsing finish kind evm = .ok r) :
    -- The step goes through the parts below.
    ∃ value start size scheme e1 e2 e3 e4 paid extra,
      -- The first pop gives the value.
      popWord evm = .ok (value, e1) ∧
      -- The second pop gives the start of the init code in memory.
      popWord e1 = .ok (start, e2) ∧
      -- The third pop gives its size.
      popWord e2 = .ok (size, e3) ∧
      -- CREATE2 then pops the salt, and CREATE pops nothing.
      kind.popScheme e3 = .ok (scheme, e4) ∧
      -- The frame pays the base price of a creation, plus `extra`, and the growth of memory.
      chargeGasAndMemory e4 (createBaseCost fork + extra) [(start, size)] = .ok paid ∧
      -- The creation, with the init code read from memory, gives the result `r`.
      genericCreateUsing finish paid value (memoryReadBytes paid.memory start.toNat size.toNat)
        scheme = .ok r := by
  -- Unfold the step.
  unfold createStepUsing at h
  -- The static check of Glamsterdam fails the step, so it passed.
  by_cases hs : fork ≥ .glamsterdam ∧ evm.message.isStatic = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  rw [ite_eq_right_of_eq_false _ _ (eq_false hs)] at h
  -- The pops of the value, the start, the size and the scheme.
  obtain ⟨⟨value, e1⟩, h1, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨start, e2⟩, h2, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨size, e3⟩, h3, h⟩ := Base.bind_ok_iff.mp h
  obtain ⟨⟨scheme, e4⟩, h4, h⟩ := Base.bind_ok_iff.mp h
  -- The charge, with the hash and init code prices as `extra`.
  obtain ⟨paid, h5, h⟩ := Base.bind_ok_iff.mp h
  exact ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, by simpa only [Nat.add_assoc] using h5, h⟩

/-- Each creation lowers the measure of a running frame. -/
theorem createStep_decreases [LawfulGasMeter Meter] {kind : CreateKind} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (running : evm.running = true)
    (h : createStep kind evm = .ok result) : result.Decreases evm := by
  -- The parts of the step.
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  -- The pops pay nothing, and the charge pays at least the base price.
  have paid := ((((popWord_pays h1).trans (popWord_pays h2)).trans (popWord_pays h3)).trans
    (popScheme_pays h4)).trans (chargeGasAndMemory_pays h5)
  -- The paid creation lowers the measure once it paid at least 1 gas.
  refine genericCreate_decreases paid ?_ running h
  -- The base price is positive at every fork.
  have : 0 < createBaseCost fork := by
    unfold createBaseCost
    split <;> decide
  omega

/-- Each instruction that may send a message lowers the measure of a running frame. -/
theorem messageInstruction_decreases [LawfulGasMeter Meter] {op : Op}
    {run : Evm fork Meter → Except EvmError (StepResult fork Meter)} {evm : Evm fork Meter}
    {result : StepResult fork Meter} (hrun : messageInstruction fork op = some run)
    (h : run evm = .ok result) (running : evm.running = true) : result.Decreases evm := by
  -- The instruction is a call step or a creation step.
  rcases messageInstruction_eq_some hrun with ⟨_, rfl⟩ | ⟨_, rfl⟩
  -- A call lowers the measure.
  · exact callStep_decreases running h
  -- A creation lowers the measure.
  · exact createStep_decreases running h

end EthLib.Execution.Evm
