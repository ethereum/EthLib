module

/-!
# `Base.Ether`

The units of ether that both layers use.
-/

@[expose] public section

namespace EthLib.Base

/-- The Wei in one Gwei, `10^9`.

It is in the table of subdenominations in §2.1 of the [Yellow Paper][yp].

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex -/
def GWEI_TO_WEI : Nat := 10 ^ 9

/-- The Wei in one ether, `10^18`.

§2.1 of the [Yellow Paper][yp]: "One Ether is defined as being 10^18 Wei".

[yp]: https://github.com/ethereum/yellowpaper/blob/efc5f9a1f356cba376c978eedb63cb0363c2aa85/Paper.tex -/
def WEI_PER_ETHER : Nat := 10 ^ 18

end EthLib.Base
