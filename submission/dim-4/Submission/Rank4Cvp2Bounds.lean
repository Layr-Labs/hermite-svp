import Submission.Rank4Cvp2Routine
import Submission.Rank4Cycles
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
open HermiteSVP.Rank4Cycles
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

theorem W64_shift26 (x : Int) : W64 x <<< 26 = W64 (67108864*x) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 26 = W64 67108864 by decide,W64_mul,mul_comm]

theorem mu26_sign {a g : Int} (ha : 0 < a) : 0 ≤ (67108864*g).tdiv a * g := by
  by_cases hg : 0 ≤ g
  · have h : 0 ≤ 67108864*g := by omega
    rw [Int.tdiv_eq_ediv_of_nonneg h]
    exact mul_nonneg (Int.ediv_nonneg h ha.le) hg
  · have h : 0 ≤ -(67108864*g) := by omega
    have e : -(67108864*g).tdiv a = (-(67108864*g))/a := by rw [← Int.neg_tdiv,Int.tdiv_eq_ediv_of_nonneg h]
    have hn : (67108864*g).tdiv a ≤ 0 := by have := Int.ediv_nonneg h ha.le; omega
    exact mul_nonneg_of_nonpos_of_nonpos hn (by omega)

def low2IntContext (a c g x y : Int) : Low2Context := ⟨W64 a,W64 c,W64 g,W64 x,W64 y⟩

/-- Natural Gram bounds for the rank-two prefix and its target discharge every
    numeric rounding premise in the exact CVP2 machine trace. The center is
    also identified with the mathematical fixed-point nearest quotient. -/
theorem cvp2_physical_bounds {a c g x y : Int}
    (ha : 0<a) (hac : a≤c) (hc : c≤68718428164)
    (hg : 2*|g|≤a) (hx : |x|≤68718428164) (hy : |y|≤68718428164)
    (hxs : x^2≤a*68718428164) (hys : y^2≤c*68718428164) :
    let p := low2IntContext a c g x y
    let m := (67108864*g).tdiv a
    let q := roundTZ (67108864*y-m*x) (67108864*c-m*g)
    Low2EntryBounds p ∧ low2Center p = W64 q ∧
    1000*|a*y-g*x-q*(a*c-g^2)| ≤ 511*(a*c-g^2) := by
  dsimp only
  let p := low2IntContext a c g x y
  let m := (67108864*g).tdiv a
  let num := 67108864*y-m*x
  let den := 67108864*c-m*g
  let q := roundTZ num den
  have gabs : |g|≤68718428164 := by have := abs_nonneg g; omega
  have ⟨muerr,mub⟩ := mu26_spec ha hg
  change |a*m-67108864*g| < a at muerr
  change |m| ≤ 33554432 at mub
  obtain ⟨denpos,qbound⟩ := projected_round_bound ha hac hg hxs hys mub
  change 0<den at denpos
  change |q|≤524288 at qbound
  have mg := mu26_sign (g := g) ha
  change 0≤m*g at mg
  have bias := projected_word_bound (t := m) (by omega : 0≤c) hc gabs hx hy mub mg denpos.le
  change |num|+|den|/2 < (2:Int)^63 at bias
  have db : den < (2:Int)^63 := by dsimp [den]; omega
  have nb : Fits64 num := by
    have h := abs_nonneg den
    have h1 := le_abs_self num
    have h2 := neg_abs_le num
    unfold Fits64
    omega
  have df : Fits64 den := by unfold Fits64; omega
  have af : Fits64 a := by unfold Fits64; omega
  have mEq : low2Mu p = W64 m := by
    change rv64_div (W64 g <<< 26) (W64 a) = _
    rw [W64_shift26]
    have gl := neg_abs_le g
    have gu := le_abs_self g
    exact W64_rv64_div_wide ⟨by omega,by omega⟩ ⟨ha,by omega⟩
  have nEq : low2ProjNum p = W64 num := by
    unfold low2ProjNum
    rw [mEq]
    change (W64 y <<< 26) - W64 m * W64 x = _
    rw [W64_shift26,W64_mul,W64_sub]
  have dEq : low2ProjDen p = W64 den := by
    unfold low2ProjDen
    rw [mEq]
    change (W64 c <<< 26) - W64 m * W64 g = _
    rw [W64_shift26,W64_mul,W64_sub]
  have qEq : low2Center p = W64 q := by
    unfold low2Center
    rw [nEq,dEq,toInt_W64 nb,toInt_W64 df]
  have hproj : Round64Bounds (low2ProjNum p).toInt (low2ProjDen p).toInt := by
    rw [nEq,dEq,toInt_W64 nb,toInt_W64 df]
    rw [abs_of_pos denpos] at bias
    exact ⟨nb,⟨denpos,db⟩,by omega⟩
  have hleaf (j : Int) (hj : |j|≤524289) : Low2Bounds p (W64 j) := by
    have jg : |j*g|≤524289*68718428164 := by
      rw [abs_mul]
      exact mul_le_mul hj gabs (abs_nonneg g) (by decide)
    have hres : |x-j*g|≤68718428164+524289*68718428164 := (abs_sub _ _).trans (by omega)
    have hr : Fits64 (x-j*g) := by
      have := le_abs_self (x-j*g)
      have := neg_abs_le (x-j*g)
      unfold Fits64; omega
    unfold Low2Bounds low2Residual
    change Round64Bounds (W64 x-W64 j*W64 g).toInt (W64 a).toInt
    rw [W64_mul,W64_sub,toInt_W64 hr,toInt_W64 af]
    exact ⟨hr,⟨ha,by omega⟩,by omega⟩
  have startEq : low2Start p = W64 (q-1) := by
    rw [low2Start,qEq,show (1#64 : Word) = W64 1 by decide,W64_sub]
  have ql := neg_abs_le q
  have qu := le_abs_self q
  have b0 := hleaf (q-1) (abs_le.mpr ⟨by omega,by omega⟩)
  have b1 := hleaf q (by omega)
  have b2 := hleaf (q+1) (abs_le.mpr ⟨by omega,by omega⟩)
  have rem := roundTZ_rem_bound (g := num) denpos
  have e := projected_residual ha hac hg hxs muerr qbound rem
  refine ⟨?_,qEq,e⟩
  refine ⟨hproj,?_,?_,?_⟩
  · rwa [startEq]
  · rw [startEq,show (1#64 : Word) = W64 1 by decide,W64_add,show q-1+1=q by ring]
    exact b1
  · rw [startEq,show (2#64 : Word) = W64 2 by decide,W64_add,show q-1+2=q+1 by ring]
    exact b2

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp2_physical_bounds
