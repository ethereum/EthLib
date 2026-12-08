module

public import EthLib.Base.Uint64

/-!
# `Xmss.Leaves`

A counter of the leaves of a leanXMSS key, and the draw of the next leaf from it.

A leaf that signs two messages exposes the key at that leaf, so a signer uses each leaf once.
-/

@[expose] public section

namespace EthLib.Cryptography.Xmss

open Base Uint64

/-- A counter of the leaves of a leanXMSS key, above every leaf that the key signed at.

A signer keeps it across restarts, and moves it with the key. -/
structure XMSSLeafCounter where
  /-- The next leaf to sign at; every leaf below it may be used. -/
  nextLeafIndex : UInt64
  deriving DecidableEq, Repr

/-- The number of leaves of a leanXMSS key, whose tree has height 32. -/
def XMSS_KEY_LEAVES : UInt64 := 2 ^ 32

/-- Why a draw of a leaf fails. -/
inductive XmssLeafError where
  /-- The counter is past the last leaf of the key, so the signer must rotate its key. -/
  | keyExhausted (nextLeafIndex : UInt64)
  deriving DecidableEq, Repr

/-- The next unused leaf of a leanXMSS key, and the counter moved past it.

It is one way to choose leaves: a signer must never sign two messages at one leaf.

It fails once every leaf of the key is used. -/
def getNextXmssLeafIndex (counter : XMSSLeafCounter) :
    Except XmssLeafError (UInt64 × XMSSLeafCounter) :=
  -- The counter is a leaf of the key.
  if counter.nextLeafIndex < XMSS_KEY_LEAVES then
    -- The leaf is the counter, which moves on by one.
    .ok (counter.nextLeafIndex, { nextLeafIndex := counter.nextLeafIndex + 1 })
  else .error (.keyExhausted counter.nextLeafIndex)

end EthLib.Cryptography.Xmss
