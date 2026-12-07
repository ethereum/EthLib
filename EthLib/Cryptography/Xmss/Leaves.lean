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

/-- The next unused leaf of a leanXMSS key, and the counter moved past it.

It is one way to choose leaves: a signer must never sign two messages at one leaf.

The counter fails rather than wrap past the last 64-bit leaf. -/
def getNextXmssLeafIndex (counter : XMSSLeafCounter) :
    Except ArithError (UInt64 × XMSSLeafCounter) := do
  -- The leaf is the counter, which moves on by one.
  let next ← addChecked counter.nextLeafIndex 1
  return (counter.nextLeafIndex, { nextLeafIndex := next })

end EthLib.Cryptography.Xmss
