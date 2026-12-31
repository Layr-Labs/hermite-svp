/-!
# Wave-14 Locked Phase-1 Q24 Precision Constants (`W14DPConsts`)

Zero-import leaf module holding the three locked Q24 precision constants
(`EPS_DUAL_W14_Q24`, `EPS_TOP_172`, `EPS_TOP_175`) in `namespace HermiteSVP.W14.L2Helpers`,
so all `W14DPTop*` shards can compile immediately after `W13PLZDualPrimal` in parallel
with `W14L2Helpers` (instead of waiting 51s for `W14L2Helpers`).
-/

set_option autoImplicit false

namespace HermiteSVP.W14.L2Helpers

/-- Locked Mode B + nested `L0` (`1 + 2^{-14}`) squared-norm dual SVP log-epsilon (`4096 = EPS_FP_Q24`:
    covers `(1 + 2^{-14}) * ((1 + η)/(1 - η))^2` for all `η ≤ 2^{-15}` AND shares `hkzDropQ24` verbatim!). -/
def EPS_DUAL_W14_Q24 : Int := 4096

/-- Locked T1 TOP-mid (`126 ≤ s ≤ 172`, `DROP_20`, `init = tol = 70 * 2^{40}`) Q24 exit/lgs log-epsilon. -/
def EPS_TOP_172 : Nat := 44000

/-- Locked TOP-hi (`173 ≤ s ≤ 175`, `DROP_21`, `init = tol = 2^{49}`) Q24 exit/lgs log-epsilon. -/
def EPS_TOP_175 : Nat := 268359

end HermiteSVP.W14.L2Helpers
