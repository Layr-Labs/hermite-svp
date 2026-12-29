import Submission.BKZDriverStep
import Submission.BKZScheduleEnvelope
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

def cyBKZRemaining (k l beta a : Nat) : Nat :=
  if a+1<l then cyBKZStep k l a (min beta (l-a)) + cyBKZRemaining k l beta (a+1) else 9
termination_by l-1-a

theorem rankLog_zero {k l : Nat} (B : Fin k → Fin k → Int) :
    rankLog B l 0=0 := by simp [rankLog,volSq,bD_zero]

theorem rankLog_self {k l : Nat} (B : Fin k → Fin k → Int) (hl : 1≤l) :
    rankLog B l l=0 := by
  have hn : (l:ℝ)≠0 := by exact_mod_cast (show l≠0 by omega)
  simp [rankLog,hn]

theorem run_bkz_tour_remaining {regions : MemoryRegions} {k inL outL l beta T t : Nat}
    (L : BKZLayout regions k inL outL) (R : Nat → Nat)
    (hb : 2≤beta) (hb19 : beta≤19) (hl : 1≤l) :
    ∀ (a : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
    a<l → BKZData L.elay s B MU D l → BKZCtrl L s l beta T a t →
    s.pc = BitVec.ofNat 64 (4096+4*2391) →
    (∀ j≤a, rankLog B l j ≤ bkTour l beta R j) →
    (∀ j, a+min beta (l-a)≤j → j≤l → rankLog B l j ≤ R j) →
    ∃ (sf : State) (E : Fin k → Fin k → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
      GuardedRunsLe regions s sf (cyBKZRemaining k l beta a) (cyBKZRemaining k l beta a) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2515) ∧
      BKZData L.elay sf E MU' D' l ∧ BKZCtrl L sf l beta T (l-1) t ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs=(Matrix.of B).det.natAbs ∧
      (∀ j≤l, rankLog E l j≤bkTour l beta R j) ∧
      bD (gramMat E) 1≤bD (gramMat B) 1 ∧
      (∀ j, l≤j → j≤k → bD (gramMat E) j=bD (gramMat B) j) := by
  intro a B MU D s ha data ctrl pc hV hR
  have hlk := data.chol.hi
  have hk := L.hk
  have hC := L.ctrl_lt
  by_cases hn : a+1<l
  · obtain ⟨s1,E,MU',D',r1,p1,data1,ctrl1,lat1,det1,early,right,eq,first,bound⟩ :=
      run_bkz_step L hn hb hb19 data ctrl pc
    have vol_eq : volSq E l=volSq B l := by unfold volSq; rw [eq l le_rfl hlk]
    obtain ⟨hV1,hR1⟩ := bk_tour_block_envelope R hlk hn hb data.chol.hdet data1.chol.hdet vol_eq
      early (fun j hj hjl => right j hj (by omega)) hR hV bound (by omega)
    obtain ⟨sf,F,MU'',D'',rf,pf,dataf,ctrlf,latf,detf,prof,firstf,eqf⟩ :=
      run_bkz_tour_remaining L R hb hb19 hl (a+1) E MU' D' s1 hn data1 ctrl1 p1 hV1 hR1
    rw [cyBKZRemaining,if_pos hn]
    exact ⟨sf,F,MU'',D'',r1.thenDo rf,pf,dataf,ctrlf,sameRowLat_trans latf lat1,detf.trans det1,prof,
      firstf.trans first,fun j hj hjk => (eqf j hj hjk).trans (eq j hj hjk)⟩
  · have he : a=l-1 := by omega
    obtain ⟨sf,rf,gf,mf,pf⟩ := run_bkz_block_guard hl (by omega : l≤32)
      (by omega : a≤l-1) hb hb19 (by simpa using (L.ctrl_ok (i:=0) (by decide)).toRead)
      (L.ctrl_ok (i:=1) (by decide)).toRead (L.ctrl_ok (i:=3) (by decide)).toRead
      (L.ctrl_ok (i:=4) (by decide)) pc (data.regs.hx2.trans L.hctrl) ctrl.rank ctrl.left ctrl.block
    rw [if_pos he] at pf
    have regf := FPRegs.of_sregs (fun r hr => by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact gf _ (by decide) (by decide) (by decide) (by decide)) data.regs
    have dataf := data.of_frame regf (fun u hu hp => mf u hu (Or.inl (by have := L.data_addr_lt_ctrl hp; omega)))
    have ctrlf := ctrl.of_frame (fun i hi hne => mf _ (by omega) (by omega))
    rw [cyBKZRemaining,if_neg hn]
    refine ⟨sf,B,MU,D,rf,pf,dataf,by simpa only [he] using ctrlf,sameRowLat_refl B,rfl,?_,le_rfl,fun _ _ _ => rfl⟩
    intro j hj
    by_cases hjl : j=l
    · subst j; rw [rankLog_self B hl]; positivity
    · exact hV j (by omega)
termination_by a B MU D s => l-1-a

/-- Entire rank tour, beginning with controller reset, and ending before
incrementing the tour counter. -/
theorem run_bkz_tour {regions : MemoryRegions} {k inL outL l beta T a t : Nat}
    (L : BKZLayout regions k inL outL) (R : Nat → Nat)
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int} {s : State}
    (hb : 2≤beta) (hb19 : beta≤19) (hl : 1≤l)
    (data : BKZData L.elay s B MU D l) (ctrl : BKZCtrl L s l beta T a t)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*2390))
    (hR : ∀ j≤l, rankLog B l j≤R j) :
    ∃ (sf : State) (E : Fin k → Fin k → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
      GuardedRunsLe regions s sf (1+cyBKZRemaining k l beta 0) (1+cyBKZRemaining k l beta 0) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2515) ∧
      BKZData L.elay sf E MU' D' l ∧ BKZCtrl L sf l beta T (l-1) t ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs=(Matrix.of B).det.natAbs ∧
      (∀ j≤l, rankLog E l j≤min (bkInitial l j) (bkTour l beta R j)) ∧
      bD (gramMat E) 1≤bD (gramMat B) 1 ∧
      (∀ j, l≤j → j≤k → bD (gramMat E) j=bD (gramMat B) j) := by
  have hC := L.ctrl_lt
  obtain ⟨s1,r1,p1,hleft,m1,g1⟩ := run_bkz_tour_start (L.ctrl_ok (i:=3) (by decide)) pc (data.regs.hx2.trans L.hctrl)
  have data1 := data.of_frame (FPRegs.of_sregs (fun r _ => g1 r) data.regs)
    (fun u hu hp => m1 u hu (by have := L.data_addr_lt_ctrl hp; omega))
  have ctrl1 : BKZCtrl L s1 l beta T 0 t := ⟨
    (m1 _ (by omega) (by omega)).trans ctrl.rank,(m1 _ (by omega) (by omega)).trans ctrl.block,
    (m1 _ (by omega) (by omega)).trans ctrl.tours,hleft,(m1 _ (by omega) (by omega)).trans ctrl.tour⟩
  obtain ⟨sf,E,MU',D',rf,pf,dataf,ctrlf,lat,det,prof,first,eq⟩ :=
    run_bkz_tour_remaining L R hb hb19 hl 0 B MU D s1 (by omega) data1 ctrl1 p1
      (fun j hj => by
        have hz : j=0 := by omega
        rw [hz,rankLog_zero,bkTour]
        norm_num)
      (fun j _ hj => hR j hj)
  refine ⟨sf,E,MU',D',r1.thenDo rf,pf,dataf,ctrlf,lat,det,?_,first,eq⟩
  intro j hj
  rw [Nat.cast_min]
  exact le_min (initial_rankLog_bound hl hj dataf.chol) (prof j hj)

#print axioms run_bkz_tour_remaining
#print axioms run_bkz_tour
end HermiteSVP.Gen
