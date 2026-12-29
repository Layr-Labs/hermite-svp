import Submission.BKZDriverBlock
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

namespace BKZLayout
variable {regions : MemoryRegions} {k inL outL : Nat} (L : BKZLayout regions k inL outL)
theorem ordinary_end_le_ctrl : L.elay.toFPLayout.sbEnd≤L.ctrl := by
  have h := L.enumEnd_lt_ctrl
  rw [L.elay.enumEnd_eq] at h
  change L.elay.toFPLayout.sbEnd+8*fpEnumWords≤L.ctrl at h
  omega

theorem data_addr_lt_ctrl {u : Nat}
    (hu : u=L.elay.sb+104 ∨ u=L.elay.sb+120 ∨ L.elay.slot 20≤u ∧ u<L.elay.toFPLayout.sbEnd) :
    u<L.ctrl := by
  have h := L.ordinary_end_le_ctrl
  have ht := L.slot_end_lt_ctrl
  simp [FPLayout.slot,FPLayout.tb] at ht
  omega
end BKZLayout

structure BKZCtrl {regions : MemoryRegions} {k inL outL : Nat}
    (L : BKZLayout regions k inL outL) (s : State) (l beta T a t : Nat) : Prop where
  rank : rdW s L.ctrl = BitVec.ofNat 64 l
  block : rdW s (L.ctrl+8) = BitVec.ofNat 64 beta
  tours : rdW s (L.ctrl+16) = BitVec.ofNat 64 T
  left : rdW s (L.ctrl+24) = BitVec.ofNat 64 a
  tour : rdW s (L.ctrl+40) = BitVec.ofNat 64 t

theorem BKZCtrl.of_frame {regions : MemoryRegions} {k inL outL l beta T a t : Nat}
    {L : BKZLayout regions k inL outL} {s sf : State}
    (h : BKZCtrl L s l beta T a t)
    (hm : ∀ i<6, i≠4 → rdW sf (L.ctrl+8*i)=rdW s (L.ctrl+8*i)) :
    BKZCtrl L sf l beta T a t := by
  exact ⟨by simpa using (hm 0 (by decide) (by decide)).trans h.rank,
    (hm 1 (by decide) (by decide)).trans h.block,
    (hm 2 (by decide) (by decide)).trans h.tours,
    (hm 3 (by decide) (by decide)).trans h.left,
    (hm 5 (by decide) (by decide)).trans h.tour⟩

def cyBKZStep (k l a q : Nat) : Nat :=
  9+323+cyEnBlock aBound32 q+cyBKZAccept k l a q+4

theorem run_bkz_step {regions : MemoryRegions} {k inL outL l beta T a t : Nat}
    (L : BKZLayout regions k inL outL) {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s : State}
    (ha : a+1<l) (hb : 2≤beta) (hb19 : beta≤19)
    (data : BKZData L.elay s B MU D l) (ctrl : BKZCtrl L s l beta T a t)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2391)) :
    let q := min beta (l-a)
    ∃ (sf : State) (E : Fin k → Fin k → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
      GuardedRunsLe regions s sf (cyBKZStep k l a q) (cyBKZStep k l a q) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2391) ∧
      BKZData L.elay sf E MU' D' l ∧ BKZCtrl L sf l beta T (a+1) t ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs = (Matrix.of B).det.natAbs ∧
      (∀ j≤a, volSq E j ≤ volSq B j) ∧
      (∀ j, a+q≤j → j≤k → volSq E j ≤ volSq B j) ∧
      (∀ j, l≤j → j≤k → bD (gramMat E) j = bD (gramMat B) j) ∧
      bD (gramMat E) 1 ≤ bD (gramMat B) 1 ∧
      volSq E (a+1) ≤ volSq B a*((101/100:ℝ)*((gammaMilli q:ℝ)/1000))*
        (volSq B (a+q)/volSq B a)^((1:ℝ)/q) := by
  dsimp only
  let q := min beta (l-a)
  let b := min l (a+beta)
  have hl := data.chol.hi
  have hk := L.hk
  have hab : a+q=b := by dsimp [q,b]; omega
  have hq : 2≤q := by dsimp [q]; omega
  have hq19 : q≤19 := by dsimp [q]; omega
  have hbl : b≤l := by dsimp [b]; omega
  have hC := L.ctrl_lt
  obtain ⟨s1,r1,g1,m1,p1⟩ := run_bkz_block_guard (by omega : 1≤l) (by omega : l≤32)
    (by omega : a≤l-1) hb hb19 (by simpa using (L.ctrl_ok (i:=0) (by decide)).toRead)
    (L.ctrl_ok (i:=1) (by decide)).toRead (L.ctrl_ok (i:=3) (by decide)).toRead
    (L.ctrl_ok (i:=4) (by decide)) hpc (data.regs.hx2.trans L.hctrl) ctrl.rank ctrl.left ctrl.block
  rw [if_neg (by omega : a≠l-1)] at p1
  obtain ⟨p1,h10,h11,h32⟩ := p1
  have reg1 : FPRegs L.elay.toFPLayout s1 := FPRegs.of_sregs (fun r hr => by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact g1 _ (by decide) (by decide) (by decide) (by decide)) data.regs
  have data1 := data.of_frame reg1 (fun u hu hp => m1 u hu (Or.inl (by have := L.data_addr_lt_ctrl hp; omega)))
  have ctrl1 := ctrl.of_frame (fun i hi hne => m1 _ (by omega) (by omega))
  obtain ⟨s2,x,r2,p2,data2,m2,he,hp,hx,hnz,htree,hmin⟩ :=
    run_bkz_oracle_threshold L (show a+2≤b by omega) hbl data1 p1 h10 h11 ctrl1.left
  have hba : b-a=q := by omega
  rw [hba] at r2 p2 hx hnz htree hmin
  have hctrl2 i (hi : i<6) : rdW s2 (L.ctrl+8*i)=rdW s1 (L.ctrl+8*i) :=
    m2 _ (by omega) (L.not_oracleMod_ctrl _ (by omega))
  have ctrl2 := ctrl1.of_frame (fun i hi _ => hctrl2 i hi)
  have hright : rdW s2 (L.ctrl+32)=BitVec.ofNat 64 (a+q) := by rw [hctrl2 4 (by decide),h32,hab]
  let accept := 1000*fpRho FP_P MU D a q x < 999*D a
  have hex : ∃ (s3 : State) (E : Fin k → Fin k → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
      GuardedRunsLe regions s2 s3 (cyBKZAccept k l a q) (cyBKZAccept k l a q) ∧
      s3.pc = BitVec.ofNat 64 (4096+4*2511) ∧ BKZData L.elay s3 E MU' D' l ∧ BKZCtrl L s3 l beta T a t ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs = (Matrix.of B).det.natAbs ∧
      (∀ j≤a, bD (gramMat E) j ≤ bD (gramMat B) j) ∧
      (∀ j, a+q≤j → j≤k → bD (gramMat E) j ≤ bD (gramMat B) j) ∧
      (∀ j, l≤j → j≤k → bD (gramMat E) j=bD (gramMat B) j) ∧
      volSq E (a+1) ≤ volSq B a * ((if accept then fpProjQForm B a q (by omega) x else gsSqQ B a (by omega)):ℝ) := by
    by_cases hac : accept
    · have hacc : 1000*fpRho FP_P MU D a q x < 999*D a := hac
      rw [if_pos hacc] at p2
      obtain ⟨s3,E,MU',D',r3,p3,data3,lat,det,ctrl3,early,new,right,eq⟩ :=
        run_bkz_accept L hq hq19 (by omega) data2 hnz htree hmin hacc p2 ctrl2.left hright ctrl2.rank he hp hx
      exact ⟨s3,E,MU',D',r3,p3,data3,ctrl2.of_frame (fun i hi _ => ctrl3 i hi),lat,det,early,
        fun j hj hjk => right j hjk hj,eq,by rw [if_pos hac]; unfold volSq; exact_mod_cast new⟩
    · have hacc : ¬1000*fpRho FP_P MU D a q x < 999*D a := hac
      rw [if_neg hacc] at p2
      refine ⟨s2,B,MU,D,(GuardedRunsLe.zero s2).mono (by omega) (by omega),p2,data2,ctrl2,
        ?_,rfl,fun _ _ => le_rfl,fun _ _ _ => le_rfl,fun _ _ _ => rfl,?_⟩
      · exact sameRowLat_refl B
      · rw [if_neg hac,volSq_prod B (by omega : a+1≤k),Fin.prod_univ_castSucc,volSq_prod B (by omega : a≤k)]
        simp
  obtain ⟨s3,E,MU',D',r3,p3,data3,ctrl3,lat,det,early,right,eq,new⟩ := hex
  have hfirst : bD (gramMat E) 1≤bD (gramMat B) 1 := by
    by_cases ha0 : a=0
    · subst a
      have hh := (proj_threshold_sound (by omega : k≤32) (by omega : 1≤q) (by omega : 0+q≤k)
        (by omega : 0+q≤l) data.chol data.gs htree (fun y hy _ => hmin y hy)).1
      have hproj : (if accept then fpProjQForm B 0 q (by omega) x else gsSqQ B 0 (by omega)) ≤ gsSqQ B 0 (by omega) := by
        split_ifs with h
        · exact (hh h).le
        · exact le_rfl
      have hvol0 : volSq B 0=1 := by rw [volSq_prod B (by omega)]; simp
      have hvol1 : volSq B 1=(gsSqQ B 0 (by omega):ℝ) := by rw [volSq_prod B (by omega)]; simp
      rw [hvol0,one_mul] at new
      have hprojR : ((if accept then fpProjQForm B 0 q (by omega) x else gsSqQ B 0 (by omega)):ℝ) ≤ (gsSqQ B 0 (by omega):ℝ) := by
        by_cases h : accept <;> simp only [h,ite_true,ite_false] at hproj ⊢ <;> exact_mod_cast hproj
      have h := new.trans hprojR
      rw [← hvol1] at h
      unfold volSq at h
      exact_mod_cast h
    · exact early 1 (by omega)
  have hbound := oracle_prefix_volume hk hq (by omega : a+q≤l) data.chol data.gs htree
    (fun y hy _ => hmin y hy) new
  obtain ⟨sf,rf,pf,hleft,mf,gf⟩ := run_bkz_block_next (by omega : a<32) (L.ctrl_ok (i:=3) (by decide))
    p3 (data3.regs.hx2.trans L.hctrl) ctrl3.left
  have regf := FPRegs.of_sregs (fun r hr => gf r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) data3.regs
  have dataf := data3.of_frame regf (fun u hu hp => mf u hu (Or.inl (by have := L.data_addr_lt_ctrl hp; omega)))
  have ctrlF : BKZCtrl L sf l beta T (a+1) t := ⟨
    (mf _ (by omega) (by omega)).trans ctrl3.rank,(mf _ (by omega) (by omega)).trans ctrl3.block,
    (mf _ (by omega) (by omega)).trans ctrl3.tours,hleft,(mf _ (by omega) (by omega)).trans ctrl3.tour⟩
  exact ⟨sf,E,MU',D',(((r1.thenDo r2).thenDo r3).thenDo rf).mono (by change _ ≤ cyBKZStep k l a q; unfold cyBKZStep; omega) (by change _ ≤ cyBKZStep k l a q; unfold cyBKZStep; omega),
    pf,dataf,ctrlF,lat,det,fun j hj => by unfold volSq; exact_mod_cast early j hj,
    fun j hj hjk => by unfold volSq; exact_mod_cast right j hj hjk,eq,hfirst,hbound⟩

#print axioms run_bkz_step
end HermiteSVP.Gen
