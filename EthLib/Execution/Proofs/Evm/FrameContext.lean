module

public import EthLib.Execution.Evm.FrameContext

/-!
# Proofs: the nonce parameters of `TXPARAM`

The four nonce parameters of `TXPARAM`, 0x0C to 0x0F, exist only from the provisional fork.

Before it, `TXPARAM` halts on each of them, whatever nonce keys the transaction holds.

Source: [EIP-8141][eip-8141] reserves the nonce keys, and [EIP-8250][eip-8250] adds the parameters.

[eip-8141]: https://github.com/ethereum/EIPs/blob/4ac9c0fd0002975c199cfdecc49f9c025d036bd6/EIPS/eip-8141.md#reserved-nonce-keys
[eip-8250]: https://github.com/ethereum/EIPs/blob/d44d2fd4d748a6b5620529e377349d865e9fc7f0/EIPS/eip-8250.md#transaction-introspection
-/

@[expose] public section

namespace EthLib.Execution.Evm.FrameTxEnv

open EthLib.Base

/-- Before the provisional fork, the four nonce parameters of `TXPARAM` are undefined. -/
theorem txParam_nonce_eq_none {fork : Fork} (early : fork < .provisional) (view : FrameView)
    (pool : Nat) {param : U256} (low : 0x0C ≤ param.toNat) (high : param.toNat ≤ 0x0F) :
    txParam fork view pool param = none := by
  have late : ¬Fork.provisional ≤ fork := Nat.not_le_of_lt early
  unfold txParam
  obtain h | h | h | h : param.toNat = 0x0C ∨ param.toNat = 0x0D ∨ param.toNat = 0x0E ∨
      param.toNat = 0x0F := by omega
  all_goals simp [h, late]

/-- From the provisional fork, the four nonce parameters of `TXPARAM` are defined. -/
theorem txParam_nonce_isSome {fork : Fork} (late : .provisional ≤ fork) (view : FrameView)
    (pool : Nat) {param : U256} (low : 0x0C ≤ param.toNat) (high : param.toNat ≤ 0x0F) :
    (txParam fork view pool param).isSome := by
  unfold txParam
  obtain h | h | h | h : param.toNat = 0x0C ∨ param.toNat = 0x0D ∨ param.toNat = 0x0E ∨
      param.toNat = 0x0F := by omega
  all_goals simp [h, late]

end EthLib.Execution.Evm.FrameTxEnv
