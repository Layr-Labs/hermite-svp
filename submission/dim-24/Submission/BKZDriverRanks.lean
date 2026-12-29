import Submission.BKZDriverTour
import Submission.BKZCarryAxes
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

def cyBKZOneTour (k l : Nat) := 10+cyBKZRemaining k l (bkBeta l) 0
def cyBKZRank (k l : Nat) := 21+bkTours l*cyBKZOneTour k l
def cyBKZRanks (k : Nat) : Nat → Nat
  | 0 => 21
  | l+1 => if l+1<5 then 21 else cyBKZRank k (l+1)+cyBKZRanks k l

theorem BKZData.restrict {regions : MemoryRegions} {k inL outL l m : Nat}
    {lay : EnumLayout regions k inL outL} {s : State} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (data : BKZData lay s B MU D l) (hm : m ≤ l) : BKZData lay s B MU D m := by
  have inv := data.chol
  exact ⟨⟨by have := inv.hi; omega,inv.hdet,inv.halpha_ge,inv.halpha_le,inv.hP_big,
    fun a b ha hb => inv.hmu a b (by omega) hb,fun a ha => inv.hlov a (by omega),
    fun a ha => inv.hD_err a (by omega),fun a b ha hb => inv.hMU_err a b (by omega) hb⟩,
    data.gs,data.rows,data.regs,data.tone,data.bmem,fun j hj => data.dmem j (by omega),
    fun i j hi hj => data.mumem i j (by omega) hj,data.outL_mem,data.outBase_mem⟩

theorem bkz_schedule_beta {l : Nat} (hl : 5 ≤ l) (h24 : l ≤ 24) :
    2 ≤ bkBeta l ∧ bkBeta l ≤ 19 ∧ 1 ≤ bkTours l ∧ bkTours l ≤ 3 := by
  interval_cases l <;> decide

/-- All tours of one rank, with the initial tour entering at the exact
schedule fall-through and subsequent tours entering via the reset. -/
theorem run_bkz_rank_tours {regions : MemoryRegions} {k inL outL l : Nat}
    (L : BKZLayout regions k inL outL) (hl : 5 ≤ l) (hlk : l ≤ k) :
    ∀ (t a : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
    t<bkTours l → BKZData L.elay s B MU D l → BKZCtrl L s l (bkBeta l) (bkTours l) a t →
    s.pc = BitVec.ofNat 64 (4096+4*(if t=0 then 2391 else 2390)) →
    (t=0 → a=0) →
    (∀ j ≤ l, rankLog B l j  ≤  bkProfile l (bkBeta l) t j) →
    ∃ (sf : State) (E : Fin k → Fin k → Int) (MU' : Nat → Nat → Int) (D' : Nat → Int),
      GuardedRunsLe regions s sf ((bkTours l-t)*cyBKZOneTour k l) ((bkTours l-t)*cyBKZOneTour k l) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2370) ∧ BKZData L.elay sf E MU' D' l ∧
      rdW sf L.ctrl=BitVec.ofNat 64 (l-1) ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs=(Matrix.of B).det.natAbs ∧
      (∀ j ≤ l, rankLog E l j ≤ bkRankProfile l j) ∧
      bD (gramMat E) 1 ≤ bD (gramMat B) 1 ∧
      (∀ j, l ≤ j → j ≤ k → bD (gramMat E) j=bD (gramMat B) j) := by
  intro t a B MU D s ht data ctrl pc ha hR
  have hk := L.hk
  have hc := L.ctrl_lt
  obtain ⟨hb,hb19,hT,hT3⟩ := bkz_schedule_beta hl (by omega : l ≤ 24)
  let R := bkProfile l (bkBeta l) t
  have hstart : ∃ s0 : State, GuardedRunsLe regions s s0 1 1 ∧
      s0.pc = BitVec.ofNat 64 (4096+4*2391) ∧
      BKZData L.elay s0 B MU D l ∧ BKZCtrl L s0 l (bkBeta l) (bkTours l) 0 t := by
    by_cases hz : t=0
    · have hza := ha hz
      exact ⟨s,(GuardedRunsLe.zero s).mono (by decide) (by decide),by simpa [hz] using pc,data,by simpa only [hza] using ctrl⟩
    · rw [if_neg hz] at pc
      obtain ⟨s0,r0,p0,hleft,m0,g0⟩ := run_bkz_tour_start (L.ctrl_ok (i:=3) (by decide)) pc (data.regs.hx2.trans L.hctrl)
      exact ⟨s0,r0,p0,data.of_frame (FPRegs.of_sregs (fun r _ => g0 r) data.regs)
        (fun u hu hp => m0 u hu (by have := L.data_addr_lt_ctrl hp; omega)),
        ⟨(m0 _ (by omega) (by omega)).trans ctrl.rank,(m0 _ (by omega) (by omega)).trans ctrl.block,
          (m0 _ (by omega) (by omega)).trans ctrl.tours,hleft,(m0 _ (by omega) (by omega)).trans ctrl.tour⟩⟩
  obtain ⟨s0,r0,p0,data0,ctrl0⟩ := hstart
  obtain ⟨s1,E,MU',D',r1,p1,data1,ctrl1,lat1,det1,prof1,first1,eq1⟩ :=
    run_bkz_tour_remaining L R hb hb19 (by omega) 0 B MU D s0 (by omega) data0 ctrl0 p0
      (fun j hj => by
        have hz : j=0 := by omega
        rw [hz,rankLog_zero,bkTour]
        norm_num)
      (fun j _ hj => hR j hj)
  have prof : ∀ j ≤ l, rankLog E l j ≤ bkProfile l (bkBeta l) (t+1) j := by
    intro j hj
    rw [bkProfile,Nat.cast_min]
    exact le_min (initial_rankLog_bound (by omega) hj data1.chol) (prof1 j hj)
  obtain ⟨s2,r2,g2,m2,ht2,p2⟩ := run_bkz_tour_next hl (by omega : l ≤ 24) ht hT3
    (by simpa using L.ctrl_ok (i:=0) (by decide)) (L.ctrl_ok (i:=2) (by decide)).toRead
    (L.ctrl_ok (i:=5) (by decide)) p1 (data1.regs.hx2.trans L.hctrl) ctrl1.rank ctrl1.tour ctrl1.tours
  have data2 := data1.of_frame (FPRegs.of_sregs (fun r hr => by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact g2 _ (by decide) (by decide)) data1.regs)
    (fun u hu hu' => m2 u hu (by have := L.data_addr_lt_ctrl hu'; omega))
  have rpre := (r0.thenDo r1).thenDo r2
  by_cases hn : t+1<bkTours l
  · rw [if_pos hn] at p2
    have ctrl2 : BKZCtrl L s2 l (bkBeta l) (bkTours l) (l-1) (t+1) := ⟨p2.2,
      (m2 _ (by omega) (by omega)).trans ctrl1.block,(m2 _ (by omega) (by omega)).trans ctrl1.tours,
      (m2 _ (by omega) (by omega)).trans ctrl1.left,ht2⟩
    obtain ⟨sf,F,MU'',D'',rf,pf,dataf,hml,latf,detf,proff,firstf,eqf⟩ :=
      run_bkz_rank_tours L hl hlk (t+1) (l-1) E MU' D' s2 hn data2 ctrl2 (by simpa using p2.1) (by omega) prof
    have hcost : (bkTours l-t)*cyBKZOneTour k l =
        cyBKZOneTour k l+(bkTours l-(t+1))*cyBKZOneTour k l := by
      rw [add_comm (cyBKZOneTour k l),← Nat.succ_mul]; congr 1; omega
    refine ⟨sf,F,MU'',D'',(rpre.thenDo rf).mono ?_ ?_,pf,dataf,hml,sameRowLat_trans latf lat1,
      detf.trans det1,proff,firstf.trans first1,fun j hj hjk => (eqf j hj hjk).trans (eq1 j hj hjk)⟩ <;>
      rw [hcost] <;> unfold cyBKZOneTour <;> omega
  · rw [if_neg hn] at p2
    have hTeq : t+1=bkTours l := by omega
    have hcost : bkTours l-t=1 := by omega
    refine ⟨s2,E,MU',D',rpre.mono ?_ ?_,p2.1,data2,p2.2,lat1,det1,?_,first1,eq1⟩
    · rw [hcost,one_mul]; unfold cyBKZOneTour; omega
    · rw [hcost,one_mul]; unfold cyBKZOneTour; omega
    · intro j hj
      simpa [bkRankProfile,show ¬l<5 by omega,←hTeq] using prof j hj
termination_by t a B MU D s => bkTours l-t

/-- Actual descending rank controller, carrying all higher-rank axes.
The low ranks are covered by the initial LLL envelope; no extra BKZ
blocks are executed below rank five. -/
theorem run_bkz_ranks {regions : MemoryRegions} {k inL outL : Nat}
    (L : BKZLayout regions k inL outL) :
    ∀ (l : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
    1 ≤ l → BKZData L.elay s B MU D l →
    s.pc = BitVec.ofNat 64 (4096+4*2370) → rdW s L.ctrl=BitVec.ofNat 64 l →
    (∀ (i : Nat) (hi : i < k), l  ≤  i → Real.sqrt ((gsSqQ B 0 (by have := L.elay.hk1; omega):ℝ)/(gsSqQ B i hi:ℝ))  ≤  (bkAxisMilli (i+1):ℝ)/1000) →
    ∃ (sf : State) (E : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf (cyBKZRanks k l) (cyBKZRanks k l) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2524) ∧
      (∃ MU' D', BKZData L.elay sf E MU' D' (min l 4)) ∧
      SameRowLat E B ∧ (Matrix.of E).det.natAbs=(Matrix.of B).det.natAbs ∧
      (∀ (i : Nat) (hi : i < k), Real.sqrt ((gsSqQ E 0 (by have := L.elay.hk1; omega):ℝ)/(gsSqQ E i hi:ℝ))  ≤  (bkAxisMilli (i+1):ℝ)/1000) := by
  intro l B MU D s hl data pc hm haxes
  have hlk := data.chol.hi
  have hk := L.hk
  have hC := L.ctrl_lt
  obtain ⟨s1,r1,g1,m1,p1⟩ := run_bkz_rank_schedule hl (by omega : l ≤ 24)
    (by simpa using (L.ctrl_ok (i:=0) (by decide)).toRead)
    (L.ctrl_ok (i:=1) (by decide)) (L.ctrl_ok (i:=2) (by decide)) (L.ctrl_ok (i:=3) (by decide))
    (L.ctrl_ok (i:=5) (by decide)) pc (data.regs.hx2.trans L.hctrl) hm
  have reg1 := FPRegs.of_sregs (fun r hr => by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact g1 _ (by decide) (by decide) (by decide) (by decide)) data.regs
  have data1 := data.of_frame reg1 (fun u hu hu' => m1 u hu (by have := L.data_addr_lt_ctrl hu'; omega))
  by_cases hlt : l<5
  · rw [if_pos hlt] at p1
    have hc : cyBKZRanks k l=21 := by
      cases l with
      | zero => rfl
      | succ l => rw [cyBKZRanks,if_pos hlt]
    rw [hc]
    refine ⟨s1,B,r1,p1,⟨MU,D,by simpa [Nat.min_eq_left (show l ≤ 4 by omega)] using data1⟩,sameRowLat_refl B,rfl,?_⟩
    intro i hi
    by_cases hli : l ≤ i
    · exact haxes i hi hli
    · have hsmall : i+1<5 := by omega
      have inv := (data1.restrict (m:=i+1) (by omega)).chol
      have hR : ∀ j ≤ i+1, rankLog B (i+1) j ≤ bkRankProfile (i+1) j := by
        intro j hj
        simpa [bkRankProfile,hsmall,bkProfile,bkInitial] using initial_rankLog_bound (by omega) hj inv
      have h := bk_axis_bound (l:=i+1) (by omega) (by omega) (by omega) inv.hdet hR
      simpa using h
  · rw [if_neg hlt] at p1
    obtain ⟨p1,hb,hT,ha,ht⟩ := p1
    have ctrl1 : BKZCtrl L s1 l (bkBeta l) (bkTours l) 0 0 := ⟨(m1 _ (by omega) (by omega)).trans hm,hb,hT,ha,ht⟩
    obtain ⟨s2,E,MU',D',r2,p2,data2,hm2,lat2,det2,prof,first,eq⟩ :=
      run_bkz_rank_tours L (by omega) hlk 0 0 B MU D s1 (by have := (bkz_schedule_beta (by omega : 5 ≤ l) (by omega : l ≤ 24)).2.2.1; omega)
        data1 ctrl1 (by simpa using p1) (by simp)
        (fun j hj => by simpa [bkProfile,bkInitial] using initial_rankLog_bound hl hj data1.chol)
    have axes2 : ∀ (i : Nat) (hi : i < k), l-1  ≤  i →
      Real.sqrt ((gsSqQ E 0 (by have := L.elay.hk1; omega):ℝ)/(gsSqQ E i hi:ℝ)) ≤ (bkAxisMilli (i+1):ℝ)/1000 := by
      intro i hi hli
      by_cases hli' : l ≤ i
      · exact (bkz_carry_axis hi hli' (by omega) data.chol.hdet data2.chol.hdet first eq).trans (haxes i hi hli')
      · have hei : i=l-1 := by omega
        subst i
        have h := bk_axis_bound hl (by omega) hlk data2.chol.hdet prof
        simpa [Nat.sub_add_cancel hl] using h
    obtain ⟨sf,F,rf,pf,dataf,latf,detf,axesf⟩ :=
      run_bkz_ranks L (l-1) E MU' D' s2 (by omega) (data2.restrict (by omega)) p2 hm2 axes2
    have hcy : cyBKZRanks k l=cyBKZRank k l+cyBKZRanks k (l-1) := by
      cases l with
      | zero => omega
      | succ l => rw [cyBKZRanks,if_neg hlt]; simp
    rw [hcy]
    refine ⟨sf,F,((r1.thenDo r2).thenDo rf).mono ?_ ?_,pf,?_,sameRowLat_trans latf lat2,detf.trans det2,axesf⟩
    · simp [cyBKZRank]
    · simp [cyBKZRank]
    · simpa [Nat.min_eq_right (show 4 ≤ l-1 by omega),Nat.min_eq_right (show 4 ≤ l by omega)] using dataf
termination_by l B MU D s => l

#print axioms run_bkz_rank_tours
#print axioms run_bkz_ranks
end HermiteSVP.Gen
