import Submission.BKZInsertSigned
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def RectCallLayout {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (l : Nat) : RectLayout regions k inL outL :=
  {lay with ctrl3 := BitVec.ofNat 64 (l+1), ctrl4 := BitVec.ofNat 64 (k+1)}

/-- Once the ordinary register layout has been expanded, the accepted
block branch physically inserts the oracle vector and calls the actual
dependent-LLL routine. The result is a full-rank reduced prefix and
unchanged ambient suffix. Buffer permissions are stated explicitly here;
the driver-level layout construction must discharge them. -/
theorem run_bkz_insert_call {regions : MemoryRegions} {k inL outL l a q ctrl eb cp : Nat}
    (lay : RectLayout regions k inL outL) {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D x : Nat → Int} {s : State}
    (hk : k ≤ 32) (hq : 1 ≤ q) (hb : q ≤ 19) (hp : a+q ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ fpParams32.S1^2)
    (hx : ∃ t < q, x t ≠ 0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a))
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      fpRho FP_P MU D a q y < fpRem0 (D a) →
      fpRho FP_P MU D a q x ≤ fpRho FP_P MU D a q y)
    (haccept : 1000*fpRho FP_P MU D a q x < 999*D a)
    (hlim : lay.btmpBase < 2^63)
    (hc2 : lay.ctrl2 = BitVec.ofNat 64 ctrl)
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
      GuardedRunsLe regions s sf ((10*q+17)*k+6*((k-a)*k)+20+cyRectRoutine k)
        ((10*q+17)*k+6*((k-a)*k)+20+cyRectRoutine k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2475) ∧
      RectRegs (RectAfterLayout (RectCallLayout lay l) (l+1)) sf ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs = (Matrix.of B).det.natAbs ∧
      FPCholeskyInv E MU' D' l FP_P fpParams32.alpha ∧
      (∀ r (hr : r < k), gsSqQ E r hr ≤ fpParams32.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ E r hr ≤ fpParams32.S1^2) ∧
      (∀ t (ht : t < k), l ≤ t → E ⟨t,ht⟩ = B ⟨t,ht⟩) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = E ⟨r,hr⟩ ⟨c,hc⟩) ∧
      (∀ j < l, getS sf (lay.dAddr j) FP_L_W = D' j) ∧
      (∀ i j, i < l → j < i → getS sf (lay.muAddr i j) FP_L_MU = MU' i j) ∧
      (∀ u < 2^64, (u < lay.bBase+a*lay.bStride ∨ lay.btmpBase+8*k ≤ u) →
        ¬(RectEntryMod lay u ∨ RectLoopMod lay u) → rdW sf u = rdW s u) ∧
      (∀ t ≤ a, bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      ((bD (gramMat E) (a+1) : ℚ) ≤ (bD (gramMat B) a : ℚ)*fpProjQForm B a q (by have := inv.hi; omega) x) ∧
      (∀ t ≤ k, a+q ≤ t → bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      (∀ t, l ≤ t → t ≤ k → bD (gramMat E) t = bD (gramMat B) t) := by
  have hl := inv.hi
  have ha : a < k+1 := by omega
  have haq : a+q ≤ k := by omega
  have hstr : lay.bStride = 8*k := rfl
  have hbb : lay.bBase = lay.sb+1432 := by norm_num [RectLayout.bBase,RectLayout.tb,FP_L_W]
  have htmp : lay.btmpBase = lay.bBase+k*(8*k)+8*k := by
    simp [RectLayout.btmpBase,hstr]; ring
  have hbd : ∀ r c, lay.bAddr r c = lay.bBase+r*(8*k)+8*c := by
    intro r c; simp [RectLayout.bAddr,hstr,FP_L_B,Nat.mul_comm]
  have hend : lay.bBase+a*(8*k)+8*((k-a)*k) = lay.bBase+k*(8*k) := by
    have hh : k = a+(k-a) := by omega
    calc _ = lay.bBase+(a+(k-a))*(8*k) := by ring
      _ = _ := by rw [← hh]
  have hbbsep : ∀ j < k, ∀ t < q, lay.bBase+a*(8*k)+8*j+(8*k)*t < lay.btmpBase := by
    intro j hj t ht
    have hh := Nat.mul_le_mul_right (8*k) (show a+t+1 ≤ k by omega)
    rw [Nat.add_mul,one_mul,Nat.add_mul] at hh
    have he : (8*k)*t=t*(8*k) := by ring
    omega
  have hb' : ∀ j < k, ∀ t < q, BufOk regions (lay.bBase+a*(8*k)+8*j+(8*k)*t) 1 false := by
    intro j hj t ht
    have h := (lay.bAddr_ok (r := a+t) (c := j) (by omega) hj).toRead
    rw [hbd,FP_L_B] at h
    convert h using 1 <;> ring
  obtain ⟨s1,r1,p1,w1,wshift,frame1,g1⟩ := run_bkz_insert_physical
    (by omega : 0 < k) (by omega : a+q < 2^63) (by omega : 8*k < 2^63)
    hend (by omega : 8 ≤ lay.bBase+a*(8*k)) (by omega : lay.bBase+k*(8*k)+8*k < 2^64)
    (by omega : lay.bBase+k*(8*k)+8*k ≤ lay.btmpBase)
    hca hcb hhe hep hc ht ht.toRead hb' hcoef hbbsep
    (by simpa [hstr] using hs) (by simpa [hstr] using hd) (by simpa [hstr] using hi)
    hpc (hregs.hx2.trans hc2) hregs.hx21 hregs.hx19 (by simpa [hstr] using hregs.hx27)
    hregs.hx8 hregs.hx20 hma hmb hme hmp
  have hg1 : ∀ r, IsSReg r → s1.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact g1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hr1 := RectRegs.of_sregs hg1 hregs
  have hctrl : rdW s1 ctrl = BitVec.ofNat 64 l := by
    rw [frame1 _ (by have := hcl.lt_pow64; omega) (Or.inr (by omega)) (Or.inr hctrlsep),hml]
  obtain ⟨s2,r2,p2,m2,ra2,l2,k2,g2⟩ := run_bkz_lll_setup p1 (hr1.hx2.trans hc2) hr1.hx8 hcl hctrl
  have hr2 : RectRegs (RectCallLayout lay l) s2 := by
    constructor
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx2
    · exact l2
    · exact k2
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx8
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx9
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx18
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx19
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx20
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx21
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx22
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx23
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx24
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx25
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx26
    · exact (g2 _ (by decide) (by decide) (by decide)).trans hr1.hx27
  have htone2 : getS s2 ((RectCallLayout lay l).slot 20) FP_L_W = 1 := by
    change getS s2 (lay.slot 20) FP_L_W = 1
    rw [getS_of_mem_eq m2]
    have he : getS s1 (lay.slot 20) FP_L_W = getS s (lay.slot 20) FP_L_W := by
      apply getS_congr
      intro i hi
      have hh : lay.slot 20+8*i < lay.bBase := by
        norm_num [RectLayout.slot,RectLayout.tb,RectLayout.bBase,FP_L_W] at hi ⊢
        omega
      exact frame1 _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    rw [he,htone]
  have hcoef' := beta19_coeff_bound hk hq hb hp inv hgs htree
  have hrow' := insertBasis_row_bound B x haq ha hrows hcoef'
  have hB2 : ∀ r c (hr : r < k+1) (hc : c < k), getS s2 ((RectCallLayout lay l).bAddr r c) FP_L_B =
      insertBasis B ⟨a,ha⟩ (blockCoeff a q x) ⟨r,hr⟩ ⟨c,hc⟩ := by
    intro r c hr hc
    change getS s2 (lay.bAddr r c) FP_L_B = _
    rw [getS_of_mem_eq m2,hbd]
    exact inserted_memory_signed B x haq ha (by omega) (by omega)
      (fun r c hr hc => by rw [← hbd]; exact hB r c hr hc) hX hrow' w1 wshift frame1 r c hr hc
  obtain ⟨sf,E,MU',D',rf,pf,hregf,hmem,hlat,hdabs,hchol,hgsf,hrowsf,hTail,htf,hBf,hDf,hMUf,hearly,hnew,hext,heq⟩ :=
    run_bkz_accepted_restore (RectCallLayout lay l) hk hq hb hp inv hgs hrows hx htree hmin haccept
      (ret := 2475) (by decide) hlim rfl rfl p2 ra2 hr2 htone2 hB2
  refine ⟨sf,E,MU',D',((r1.thenDo r2).thenDo rf).mono (by omega) (by omega),pf,hregf,hlat,hdabs,hchol,hgsf,hrowsf,hTail,htf,hBf,hDf,hMUf,?_,hearly,hnew,hext,heq⟩
  intro u hu hsep hmod
  rw [hmem u hu (by exact hmod),rdW_of_mem_eq m2]
  rw [hstr] at hsep
  exact frame1 u hu (by omega) (by omega)

#print axioms run_bkz_insert_call
end HermiteSVP.Gen
