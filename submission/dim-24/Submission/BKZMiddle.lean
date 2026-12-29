import Submission.BKZBudget
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

def BKZLayout.initial {regions : MemoryRegions} {k inL outL : Nat} (L : BKZLayout regions k inL outL) : EnumLayout regions k inL outL :=
  {L.elay with ctrl2 := 0}

theorem BKZLayout.initial_eq {regions : MemoryRegions} {k inL outL : Nat} (L : BKZLayout regions k inL outL) :
    bkzCtrlLayout L.initial.toFPLayout = L.elay.toFPLayout := by
  have hh : L.elay.toFPLayout.ctrl2 = BitVec.ofNat 64 (bkzCtrlAddr L.elay.toFPLayout) := L.hctrl
  change bkzCtrlLayout {L.elay.toFPLayout with ctrl2 := 0} = L.elay.toFPLayout
  generalize L.elay.toFPLayout = lay at hh ⊢
  cases lay
  simp_all [bkzCtrlLayout,bkzCtrlAddr,FPLayout.sbEnd,FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase,FPLayout.dBase,
    FPLayout.btmpBase,FPLayout.bBase,FPLayout.bStride,FPLayout.tb]

theorem bkz_not_lll_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (off : Nat) (hoff : off=104 ∨ off=120) :
    ¬ FPLLLMod lay (lay.sb+off) := by
  intro h
  have hbase := lay.sbEnd_eq
  unfold FPLLLMod FPCholMod FPCholLoopMod FPGramMod FPGramLoopMod MulsHdr SdivHdr InRange at h
  simp only [FPLayout.bBase,FPLayout.tb,FPLayout.slot,FPLayout.rBase,FPLayout.dBase,FPLayout.btmpBase] at h
  rcases hoff with rfl|rfl <;> omega

def cyBKZMiddle (k : Nat) : Nat :=
  20+cyFPLLL k (2*bkMaxSwaps k+k)+cyBKZRanks k k+
    cyFPLLL k (2*bkMaxSwaps k+k)+bkFinalBudget k+10

theorem run_bkz_middle {regions : MemoryRegions} {k inL outL : Nat}
    (L : BKZLayout regions k inL outL) {B0 : Fin k → Fin k → Int} {s : State}
    (hk2 : 2 ≤ k) (hd : (Matrix.of B0).det ≠ 0)
    (hrows : ∀ r (hr : r<k), rowSqQ B0 r hr ≤ fpParams32.M_sq_0)
    (hphi : (fpParams32.d_swap_num:Int)^bkMaxSwaps k*lllPhi (gramMat B0)<(fpParams32.d_swap_den:Int)^bkMaxSwaps k)
    (hphi_gs : ∀ B : Fin k → Fin k → Int, (Matrix.of B).det ≠ 0 →
      (∀ r (hr : r<k), gsSqQ B r hr ≤ fpParams32.M_sq_0) →
      (fpParams32.d_swap_num:Int)^bkMaxSwaps k*lllPhi (gramMat B)<(fpParams32.d_swap_den:Int)^bkMaxSwaps k)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1884))
    (reg : FPRegs L.initial.toFPLayout s)
    (tone : getS s (L.initial.slot 20) FP_L_W=1)
    (bmem : ∀ r c (hr : r<k) (hc : c<k), getS s (L.initial.bAddr r c) FP_L_B=B0 ⟨r,hr⟩ ⟨c,hc⟩)
    (h104 : rdW s (L.initial.sb+104)=BitVec.ofNat 64 outL)
    (h120 : rdW s (L.initial.sb+120)=BitVec.ofNat 64 L.initial.outBase) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df bestX : Nat → Int),
      GuardedRunsLe regions s sf (cyBKZMiddle k) (cyBKZMiddle k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1888) ∧
      BKZData L.elay sf Bf MUf Df k ∧ SameRowLat Bf B0 ∧ EnumPtrs L.elay 0 k sf ∧
      (∀ j<k, rdW sf (L.elay.bestXAddr j)=BitVec.ofInt 64 (bestX j)) ∧
      (∃ j<k,bestX j ≠ 0) ∧ (∀ y : Nat → Int, (∃ j<k,y j ≠ 0) → fpRho FP_P MUf Df 0 k bestX ≤ fpRho FP_P MUf Df 0 k y) := by
  have hk := L.hk
  have hc := L.ctrl_lt
  have hs := L.elay.toFPLayout.sb_lt_pow64
  obtain ⟨s1,r1,p1,m1,g1⟩ := run_bkz_input_jump (regions:=regions) pc
  obtain ⟨s2,r2,p2,m2,ra2,reg2⟩ := run_bkz_driver_entry L.initial.toFPLayout hk p1 (FPRegs.of_sregs (fun r _ => g1 r) reg)
  rw [L.initial_eq] at reg2
  have m21 := m2.trans m1
  obtain ⟨s3,B,MU,D,r3,p3,reg3,m3,lat3,inv3,gs3,rows3,tone3,bmem3,dmem3,mumem3⟩ :=
    run_fplll_run L.elay.toFPLayout fpParams32 B0 (maxSwaps:=bkMaxSwaps k) (ret:=2369)
      hk2 (by decide) hd hrows hphi p2 ra2 reg2 (by rw [getS_of_mem_eq m21]; exact tone)
      (fun r c hr hc => by rw [getS_of_mem_eq m21]; exact bmem r c hr hc)
  have data3 : BKZData L.elay s3 B MU D k := ⟨inv3,gs3,rows3,reg3,tone3,bmem3,dmem3,mumem3,
    (m3 _ (by omega) (bkz_not_lll_hdr _ _ (Or.inl rfl))).trans ((rdW_of_mem_eq m21 _).trans h104),
    (m3 _ (by omega) (bkz_not_lll_hdr _ _ (Or.inr rfl))).trans ((rdW_of_mem_eq m21 _).trans h120)⟩
  obtain ⟨s4,r4,p4,hml,m4,g4⟩ := run_bkz_rank_init (ctrl:=L.ctrl) (by simpa using L.ctrl_ok (i:=0) (by decide)) p3
    (reg3.hx2.trans L.hctrl) reg3.hx8
  have data4 := data3.of_frame (FPRegs.of_sregs (fun r _ => g4 r) reg3)
    (fun u hu hu' => m4 u hu (by have := L.data_addr_lt_ctrl hu'; omega))
  obtain ⟨s5,E,r5,p5,⟨MU',D',data5⟩,lat5,det5,axes⟩ :=
    run_bkz_ranks L k B MU D s4 (by omega) data4 p4 hml (fun i hi h => by omega)
  obtain ⟨s6,r6,p6,ra6,m6,g6⟩ := run_bkz_final_lll_call (regions:=regions) p5
  have reg6 := FPRegs.of_sregs (fun r hr => g6 r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) data5.regs
  obtain ⟨s7,Bf,MUf,Df,r7,p7,reg7,m7,lat7,inv7,gs7,rows7,tone7,bmem7,dmem7,mumem7,trace⟩ :=
    run_fplll_run_from_gso_trace L.elay.toFPLayout fpParams32 E (maxSwaps:=bkMaxSwaps k) (ret:=2525)
      hk2 (by decide) data5.chol.hdet data5.rows data5.gs (hphi_gs E data5.chol.hdet data5.gs) p6 ra6 reg6
      (by rw [getS_of_mem_eq m6]; exact data5.tone)
      (fun r c hr hc => by rw [getS_of_mem_eq m6]; exact data5.bmem r c hr hc)
  have data7 : BKZData L.elay s7 Bf MUf Df k := ⟨inv7,gs7,rows7,reg7,tone7,bmem7,dmem7,mumem7,
    (m7 _ (by omega) (bkz_not_lll_hdr _ _ (Or.inl rfl))).trans ((rdW_of_mem_eq m6 _).trans data5.outL_mem),
    (m7 _ (by omega) (bkz_not_lll_hdr _ _ (Or.inr rfl))).trans ((rdW_of_mem_eq m6 _).trans data5.outBase_mem)⟩
  obtain ⟨s8,r8,p8,ra8,m8,h10,h11,g8⟩ := run_bkz_final_enum_call (regions:=regions) p7 reg7.hx8
  have reg8 := FPRegs.of_sregs (fun r hr => g8 r (by
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) reg7
  have data8 := data7.of_frame reg8 (fun u _ _ => rdW_of_mem_eq m8 u)
  let A := bkActualAxis Bf (gsSqQ E 0 (by omega):ℝ)
  have hfirst : (gsSqQ Bf 0 (by omega):ℝ) ≤ (gsSqQ E 0 (by omega):ℝ) := by exact_mod_cast trace_first_le (by omega : 0<k) trace
  have ha := bkz_final_axis_sound hk2 hk inv7 gs7 hfirst
  have arith : FPEnumArithOk MUf Df 0 k A :=
    { mkArithOk32_projected (a:=0) (b:=k) (l:=k) (by omega) le_rfl (by omega : k ≤ 32) inv7 gs7 with haBound_ok := by simpa [A] using ha }
  obtain ⟨s9,x,r9,p9,reg9,m9,ptr9,x9,nz,rem9,remle,min9⟩ :=
    run_fp_enum_block L.elay MUf Df (a:=0) (b:=k) (ret:=2528) le_rfl (by decide) arith p8 reg8 ra8 h10 h11
      data8.tone (by simpa using data8.dmem) (by simpa using data8.mumem)
  have r9' : GuardedRunsLe regions s8 s9 (bkFinalBudget k) (bkFinalBudget k) :=
    r9.mono (by simpa [A] using bkFinalBudget_spec (by omega) hk trace data5.chol.hdet axes)
      (by simpa [A] using bkFinalBudget_spec (by omega) hk trace data5.chol.hdet axes)
  have data9 := data8.of_enum_frame reg9 m9
  obtain ⟨sf,rf,pf,mf,gf⟩ := run_bkz_final_output_jump (regions:=regions) p9
  have dataf := data9.of_frame (FPRegs.of_sregs (fun r _ => gf r) reg9) (fun u _ _ => rdW_of_mem_eq mf u)
  have ptrf : EnumPtrs L.elay 0 k sf := by
    rcases ptr9 with ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩
    constructor <;> rw [rdW_of_mem_eq mf] <;> assumption
  have run := ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9').thenDo rf
  exact ⟨sf,Bf,MUf,Df,x,run.mono (by unfold cyBKZMiddle; omega) (by unfold cyBKZMiddle; omega),pf,dataf,
    sameRowLat_trans lat7 (sameRowLat_trans lat5 lat3),ptrf,fun j hj => by rw [rdW_of_mem_eq mf]; exact x9 j (by omega),
    by simpa using nz,by simpa using min9⟩

#print axioms run_bkz_middle
end HermiteSVP.Gen
