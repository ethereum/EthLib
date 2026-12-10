module

/-!
# `Base.Denominations`

The units of ether that both layers use.
-/

@[expose] public section

namespace EthLib.Base

/-- The Wei in one Gwei. -/
def GWEI_TO_WEI : Nat := 10 ^ 9

/-- The Wei in one ether. -/
def WEI_PER_ETHER : Nat := 10 ^ 18

end EthLib.Base
