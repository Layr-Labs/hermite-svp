import Submission.BKZInsertCall
import Submission.BKZContractRestore
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Entire accepted block branch after expansion. This composes the
actual insertion and restoration with the compressed layout transfer,
returning to the common driver continuation at instruction 2511. -/
theorem run_bkz_insert_accepted_branch {regions : MemoryRegions} {k inL outL l a q ctrl eb cp : Nat}
    (ordinary : FPLayout regions k inL outL)
    (lay : RectLayout regions k inL outL) (hsb : lay.sb = ordinary.sb) {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D x : Nat → Int} {s : State}
    (hk : k ≤ 24) (hq : 1 ≤ q) (hb : q ≤ 19) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ fpParams32.S1^2)
    (hx : ∃ t < q, x t ≠ 0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a))
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      fpRho FP_P MU D a q y < fpRem0 (D a) →
      fpRho FP_P MU D a q x ≤ fpRho FP_P MU D a q y)
    (haccept : 1000*fpRho FP_P MU D a q x < 999*D a)
    (hlim : lay.btmpBase < 2^63) (hendlim : lay.sbEnd < 2^63)
    (hDdst : BufOk regions ordinary.dBase (7*l) true)
    (hDsrc : BufOk regions lay.dBase (7*l) false)
    (hMdst : BufOk regions ordinary.muBase (5*((l-1)*l/2)) true)
    (hMsrc : BufOk regions lay.muBase (5*((l-1)*l/2)) false)
    (hc2 : lay.ctrl2 = BitVec.ofNat 64 ctrl) (hctrl : lay.ctrl2 = ordinary.ctrl2)
    (hca : BufOk regions (ctrl+24) 1 false)
    (hcb : BufOk regions (ctrl+32) 1 false)
    (hcl : BufOk regions ctrl 1 false)
    (hhe : BufOk regions (lay.sb+240) 1 false)
    (hep : BufOk regions (eb+72) 1 false)
    (hc : BufOk regions cp q false)
    (ht : BufOk regions lay.btmpBase k true)
    (hs : BufOk regions (lay.bBase+a*lay.bStride) ((k-a)*k) false)
    (hd : BufOk regions (lay.bBase+a*lay.bStride+lay.bStride) ((k-a)*k) true)
    (hi : BufOk regions (lay.bBase+a*lay.bStride) k true)
    (hcoef : ∀ t < q, cp+8*t < lay.btmpBase ∨ lay.btmpBase+8*k ≤ cp+8*t)
    (hctrlsep : lay.btmpBase+8*k ≤ ctrl)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2429))
    (hregs : RectRegs lay s)
    (hma : rdW s (ctrl+24) = BitVec.ofNat 64 a)
    (hmb : rdW s (ctrl+32) = BitVec.ofNat 64 (a+q))
    (hml : rdW s ctrl = BitVec.ofNat 64 l)
    (hme : rdW s (lay.sb+240) = BitVec.ofNat 64 eb)
    (hmp : rdW s (eb+72) = BitVec.ofNat 64 cp)
    (hX : ∀ t < q, rdW s (cp+8*t) = BitVec.ofInt 64 (x t))
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r,hr⟩ ⟨c,hc⟩) :
    ∃ (sf : State) (E : Fin k → Fin k → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
      GuardedRunsLe regions s sf ((10*q+17)*k+6*((k-a)*k)+49+42*l+30*((l-1)*l/2)+cyRectRoutine k)
        ((10*q+17)*k+6*((k-a)*k)+49+42*l+30*((l-1)*l/2)+cyRectRoutine k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2511) ∧
      FPRegs ordinary sf ∧ sf.getReg .x2 = BitVec.ofNat 64 ctrl ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs = (Matrix.of B).det.natAbs ∧
      FPCholeskyInv E MU' D' l FP_P fpParams32.alpha ∧
      (∀ r (hr : r < k), gsSqQ E r hr ≤ fpParams32.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ E r hr ≤ fpParams32.S1^2) ∧
      (∀ t (ht : t < k), l ≤ t → E ⟨t,ht⟩ = B ⟨t,ht⟩) ∧
      getS sf (ordinary.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (ordinary.bAddr r c) FP_L_B = E ⟨r,hr⟩ ⟨c,hc⟩) ∧
      (∀ j < l, getS sf (ordinary.dAddr j) FP_L_W = D' j) ∧
      (∀ i j, i < l → j < i → getS sf (ordinary.muAddr i j) FP_L_MU = MU' i j) ∧
      (∀ u < 2^64, (u < lay.bBase+a*lay.bStride ∨ lay.btmpBase+8*k ≤ u) →
        ¬(RectEntryMod lay u ∨ RectLoopMod lay u) →
        (u < ordinary.dBase ∨ ordinary.dBase+56*l ≤ u) →
        (u < ordinary.muBase ∨ ordinary.muBase+40*((l-1)*l/2) ≤ u) →
         rdW sf u = rdW s u) ∧
      (∀ t ≤ a, bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      ((bD (gramMat E) (a+1) : ℚ) ≤ (bD (gramMat B) a : ℚ)*fpProjQForm B a q (by have := inv.hi; omega) x) ∧
      (∀ t ≤ k, a+q ≤ t → bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      (∀ t, l ≤ t → t ≤ k → bD (gramMat E) t = bD (gramMat B) t) := by
  obtain ⟨s1,E,MU',D',r1,p1,reg1,hlat,hdabs,hchol,hgsf,hrowsf,hTail,htf,hBf,hDf,hMUf,frame1,hearly,hnew,hext,heq⟩ :=
    run_bkz_insert_call lay hk hq hb hp inv hgs hrows hx htree hmin haccept hlim hc2
      hca hcb hcl hhe hep hc ht hs hd hi hcoef hctrlsep hpc hregs hma hmb hml hme hmp hX htone hB
  have hl := inv.hi
  let rect := RectAfterLayout (RectCallLayout lay l) (l+1)
  have hc3 : rect.ctrl3 = BitVec.ofNat 64 l := by simp [rect,RectAfterLayout,RectCallLayout]
  have hc4 : rect.ctrl4 = BitVec.ofNat 64 k := rfl
  obtain ⟨sf,rf,pf,hregf,h2,htonef,hBF,hDF,hMUF,framef⟩ :=
    run_bkz_contract_restore ordinary rect hsb (by omega) hl hk p1 reg1 hctrl hc3 hc4 hendlim
      hDdst hDsrc hMdst hMsrc htf hBf hDf hMUf
  exact ⟨sf,E,MU',D',(r1.thenDo rf).mono (by omega) (by omega),pf,hregf,h2.trans hc2,
    hlat,hdabs,hchol,hgsf,hrowsf,hTail,htonef,hBF,hDF,hMUF,
    fun u hu hr hmod hd hm => (framef u hu hd hm).trans (frame1 u hu hr hmod),hearly,hnew,hext,heq⟩

#print axioms run_bkz_insert_accepted_branch
end HermiteSVP.Gen
