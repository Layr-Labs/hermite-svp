import Submission.BKZDriverLayout
import Submission.BKZTourMath
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

def cyBKZAccept (k l a q : Nat) : Nat :=
  9+(10*q+17)*k+6*((k-a)*k)+49+42*l+30*((l-1)*l/2)+cyRectRoutine k

/-- The actual accepted branch, including temporary scratch expansion,
primitive insertion, dependent LLL, and restoration to ordinary layout. -/
theorem run_bkz_accept {regions : MemoryRegions} {k inL outL l a q : Nat}
    (L : BKZLayout regions k inL outL) {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D x : Nat → Int} {s : State}
    (hq : 2≤q) (hb : q≤19) (hp : a+q≤l)
    (data : BKZData L.elay s B MU D l)
    (hx : ∃ t<q, x t≠0)
    (htree : fpRho FP_P MU D a q x < fpRem0 (D a))
    (hmin : ∀ y : Nat → Int, (∃ t<q,y t≠0) →
      fpRho FP_P MU D a q x ≤ fpRho FP_P MU D a q y)
    (haccept : 1000*fpRho FP_P MU D a q x < 999*D a)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2420))
    (hma : rdW s (L.ctrl+24) = BitVec.ofNat 64 a)
    (hmb : rdW s (L.ctrl+32) = BitVec.ofNat 64 (a+q))
    (hml : rdW s L.ctrl = BitVec.ofNat 64 l)
    (hme : rdW s (L.elay.sb+240) = BitVec.ofNat 64 L.elay.eb)
    (hmp : rdW s (L.elay.eb+72) = BitVec.ofNat 64 L.elay.bestXBase)
    (hX : ∀ t<q, rdW s (L.elay.bestXAddr t) = BitVec.ofInt 64 (x t)) :
    ∃ (sf : State) (E : Fin k → Fin k → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
      GuardedRunsLe regions s sf (cyBKZAccept k l a q) (cyBKZAccept k l a q) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2511) ∧ BKZData L.elay sf E MU' D' l ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs = (Matrix.of B).det.natAbs ∧
      (∀ i<6, rdW sf (L.ctrl+8*i) = rdW s (L.ctrl+8*i)) ∧
      (∀ t≤a, bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      ((bD (gramMat E) (a+1) : ℚ) ≤ (bD (gramMat B) a : ℚ)*fpProjQForm B a q (by have := data.chol.hi; omega) x) ∧
      (∀ t≤k, a+q≤t → bD (gramMat E) t ≤ bD (gramMat B) t) ∧
      (∀ t, l≤t → t≤k → bD (gramMat E) t = bD (gramMat B) t) := by
  let R := L.rect s
  have hl := data.chol.hi
  obtain ⟨s1,r1,p1,reg1,mem1,_⟩ := run_bkz_layout_expand L.elay.toFPLayout R rfl hpc data.regs data.regs.hx2 rfl rfl
  have hm u : rdW s1 u = rdW s u := rdW_of_mem_eq mem1 u
  have hB r c (hr : r<k) (hc : c<k) : getS s1 (R.bAddr r c) FP_L_B = B ⟨r,hr⟩ ⟨c,hc⟩ := by
    have hh := L.rect_offsets s
    rw [show R.bAddr r c = L.elay.bAddr r c by simp only [RectLayout.bAddr,FPLayout.bAddr,R,hh.1,hh.2.1]]
    rw [← data.bmem r c hr hc]; apply getS_congr; intro t ht; exact hm _
  have htone : getS s1 (R.slot 20) FP_L_W = 1 := by
    change getS s1 (L.elay.slot 20) FP_L_W = 1
    rw [← data.tone]; apply getS_congr; intro t ht; exact hm _
  have hdst : BufOk regions (R.bBase+a*R.bStride+R.bStride) ((k-a)*k) true := by
    rw [show R.bBase+a*R.bStride+R.bStride = R.bBase+(a+1)*R.bStride by ring]
    exact L.rect_rowsBuf s (a:=a+1) (n:=k-a) (by omega)
  obtain ⟨sf,E,MU',D',r2,p2,reg2,h2,lat,det,ch,gs,rows,tail,tone,bmem,dmem,mumem,frame,early,new,right,eq⟩ :=
    run_bkz_insert_accepted_branch L.elay.toFPLayout R rfl L.hk (by omega : 1≤q) hb hp data.chol data.gs data.rows
      hx htree (fun y hy _ => hmin y hy) haccept (L.rect_btmp_small s) (L.rect_small s)
      (L.ordinary_dBuf hl) (L.rect_dBuf s hl).toRead (L.ordinary_muBuf hl) (L.rect_muBuf s hl).toRead
      L.hctrl rfl (L.ctrl_ok (i:=3) (by decide)).toRead (L.ctrl_ok (i:=4) (by decide)).toRead (L.ctrl_ok (i:=0) (by decide)).toRead
      (L.elay.toFPLayout.hdr_ok.sub (off:=30) (n:=1) (by decide)).toRead
      (L.elay.ehdr_ok.sub (off:=9) (n:=1) (by decide)).toRead
      (L.elay.bestXArr_ok.sub (off:=0) (n:=q) (by norm_num [FP_MAX_Q]; omega)).toRead
      (L.rect_tempBuf s) (L.rect_rowsBuf s (a:=a) (n:=k-a) (by omega)).toRead hdst
      (by simpa using L.rect_rowsBuf s (a:=a) (n:=1) (by omega))
      (fun t ht => Or.inr (by have := L.enum_coef_sep s; dsimp only [R]; omega))
      (L.rect_btmp_sep s) p1 reg1 ((hm _).trans hma) ((hm _).trans hmb) ((hm _).trans hml)
      ((hm _).trans hme) ((hm _).trans hmp) (fun t ht => (hm _).trans (hX t ht)) htone hB
  have hEnd := L.rectEnd_lt_ctrl s
  have hC := L.ctrl_lt
  have hO := L.enumEnd_lt_ctrl
  have hOrd : L.elay.toFPLayout.sbEnd≤L.ctrl := by simp [EnumLayout.enumEnd,EnumLayout.sjBase,EnumLayout.rem0Addr,EnumLayout.bestRemAddr,
      EnumLayout.remBase,EnumLayout.nzBase,EnumLayout.hiBase,EnumLayout.bestXBase,EnumLayout.xBase,EnumLayout.eb] at hO; omega
  have hd : L.elay.dBase+56*l≤L.elay.toFPLayout.sbEnd := by
    simp [FPLayout.sbEnd,FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase,FP_L_W]; omega
  have hM : L.elay.muBase+40*((l-1)*l/2)≤L.elay.toFPLayout.sbEnd := by
    have ht : (l-1)*l/2≤k*(k-1)/2 := Nat.div_le_div_right (by rw [Nat.mul_comm (l-1) l]; exact Nat.mul_le_mul hl (by omega))
    simp [FPLayout.sbEnd,FP_L_MU]; omega
  have hctrlframe i (hi : i<6) : rdW sf (L.ctrl+8*i) = rdW s (L.ctrl+8*i) := by
    rw [frame _ (by omega) (Or.inr (by have := L.rect_btmp_sep s; dsimp only [R]; omega))
      (rect_frame_outside R (Or.inl (by dsimp only [R]; omega))) (Or.inr (by omega)) (Or.inr (by omega)),hm]
  have hmeta u (hu : u=L.elay.sb+104 ∨ u=L.elay.sb+120) : rdW sf u = rdW s u := by
    have hb : L.elay.sb+256≤R.bBase := by simp [R,BKZLayout.rect,RectLayout.bBase,RectLayout.tb]
    have hb' : L.elay.sb+256≤L.elay.dBase ∧ L.elay.sb+256≤L.elay.muBase := by
      simp [FPLayout.dBase,FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase,FPLayout.btmpBase,FPLayout.bBase,FPLayout.tb]; omega
    rw [frame _ (by have := L.elay.toFPLayout.sb_lt_pow64; omega) (Or.inl (by omega))
      (rect_frame_outside R (Or.inr hu)) (Or.inl (by omega)) (Or.inl (by omega)),hm]
  exact ⟨sf,E,MU',D',(r1.thenDo r2).mono (by unfold cyBKZAccept; omega) (by unfold cyBKZAccept; omega),p2,
    ⟨ch,gs,rows,reg2,tone,bmem,dmem,mumem,(hmeta _ (Or.inl rfl)).trans data.outL_mem,(hmeta _ (Or.inr rfl)).trans data.outBase_mem⟩,
    lat,det,hctrlframe,early,new,right,eq⟩

#print axioms run_bkz_accept
end HermiteSVP.Gen
