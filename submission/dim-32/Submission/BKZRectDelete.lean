import Submission.BKZRectZeroCheck
import Submission.BKZRemoveLoop

namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option maxHeartbeats 0

/-- Contiguous range of physical basis rows; excludes temporary scratch arrays. -/
theorem RectLayout.rows_ok {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {i m : Nat} (him : i ≤ m) (hm : m ≤ k+1) :
    BufOk regions (lay.bBase+i*lay.bStride) ((m-i)*k) true := by
  have hh : i*k + (m-i)*k ≤ (k+1)*k := by
    rw [← Nat.add_mul, Nat.add_sub_of_le him]
    exact Nat.mul_le_mul_right _ hm
  have h := lay.hsb_ok.sub (off := 32+21*FP_L_W+i*k) (n := (m-i)*k) (by
    simp only [FP_L_B,Nat.mul_one]; omega)
  convert h using 1
  simp only [RectLayout.bBase,RectLayout.bStride,RectLayout.tb,FP_L_B]
  ring

/-- Copy the rows above the zero row down by one, and decrement the
active prefix and total row counters. The caller separately proves that
the deleted row is identically zero using run_rect_zero_check. -/
theorem run_rect_delete_rows {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) {s : State} {i n m : Nat}
    (hi : i < n) (hn : n ≤ m) (hm : m ≤ k+1) (hlim : lay.btmpBase < 2^63)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2344))
    (hregs : RectRegs lay s)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 n) (hmreg : lay.ctrl4 = BitVec.ofNat 64 m)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (lay.bBase+i*lay.bStride))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (lay.bBase+(i+1)*lay.bStride)) :
    let cnt := (m-(i+1))*k
    let dst := lay.bBase+i*lay.bStride
    let src := lay.bBase+(i+1)*lay.bStride
    let lay' : RectLayout regions k inL outL :=
      {lay with ctrl3 := BitVec.ofNat 64 (n-1), ctrl4 := BitVec.ofNat 64 (m-1)}
    ∃ sf : State, GuardedRunsLe regions s sf (6*cnt+7) (6*cnt+7) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*1997) ∧
      RectRegs lay' sf ∧ MemOnlyIn s sf dst (dst+8*cnt) ∧
      (∀ j < cnt, rdW sf (dst+8*j) = rdW s (src+8*j)) := by
  intro cnt dst src lay'
  have hk := lay.hk1
  have hkN := lay.hkRows
  have hstride : lay.bStride = 8*k := by simp [RectLayout.bStride,FP_L_B]
  have hsep : dst+8 ≤ src := by
    simp only [dst,src,Nat.add_mul,one_mul,hstride]; omega
  have hsrc_end : src+8*cnt = lay.bBase+m*lay.bStride := by
    simp only [src,cnt,hstride]
    have he : i+1+(m-(i+1)) = m := by omega
    calc lay.bBase + (i+1)*(8*k) + 8*((m-(i+1))*k) =
         lay.bBase + (i+1+(m-(i+1)))*(8*k) := by ring
      _ = _ := by rw [he]
  have hend : src+8*cnt < 2^63 := by
    rw [hsrc_end]
    have hh := Nat.mul_le_mul_right lay.bStride hm
    simp only [RectLayout.btmpBase] at hlim
    omega
  have hsrc := (lay.rows_ok (i := i+1) (m := m) (by omega) hm).toRead
  have hdst : BufOk regions dst cnt true := by
    have hh := lay.rows_ok (i := i) (m := m-1) (by omega) (by omega)
    have he : m-1-i = m-(i+1) := by omega
    rw [he] at hh
    exact hh
  obtain ⟨s1,r1,p1,m1,l1,g1⟩ := step_mul_nat_ex (idx := 2344) (rd := .x28)
    (by decide) hpc dec_2344 (hregs.hx4.trans hmreg) hregs.hx27 (by decide)
  obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_add_nat_ex (idx := 2345) (rd := .x28)
    (by decide) p1 dec_2345 ((g1 .x19 (by decide)).trans hregs.hx19) l1 (by decide)
  obtain ⟨s3,r3,p3,l3d,l3s,hm3,hcopy,g3⟩ :=
    run_bkz_remove_loop cnt hsep hend hdst hsrc p2
      ((g2 .x6 (by decide)).trans ((g1 .x6 (by decide)).trans h6))
      ((g2 .x7 (by decide)).trans ((g1 .x7 (by decide)).trans h7))
      (by rw [hsrc_end]; exact l2)
  have hregs3 : RectRegs lay s3 := RectRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [g3 r hne.1 hne.2.1 hne.2.2.2,g2 r hne.2.2.1,g1 r hne.2.2.1]) hregs
  obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_addi_neg1_ex (idx := 2352) (rd := .x3)
    (by decide) p3 dec_2352 (hregs3.hx3.trans hnreg) (by omega) (by unfold FP_N at hkN; omega) (by decide)
  obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_addi_neg1_ex (idx := 2353) (rd := .x4)
    (by decide) p4 dec_2353 ((g4 .x4 (by decide)).trans (hregs3.hx4.trans hmreg))
    (by omega) (by unfold FP_N at hkN; omega) (by decide)
  obtain ⟨sf,rf,pf,mf,gf⟩ := step_j_ex (regions := regions) (s := s5)
    (idx := 2354) (target := 1997) (by decide) p5 dec_2354
    (pc_jal_bwd (idx := 2354) (off := 2095724) (target := 1997) (by decide) (by decide) (by decide) (by decide))
  have hmem2 : s2.mem = s.mem := m2.trans m1
  have hmemf : sf.mem = s3.mem := mf.trans (m5.trans m4)
  have hrun := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact rf)
  refine ⟨sf,hrun.mono (by omega) (by omega),pf,?_,?_,?_⟩
  · have hframe : ∀ r, r ≠ .x3 → r ≠ .x4 → sf.getReg r = s3.getReg r := by
      intro r h3 h4; rw [gf r,g5 r h4,g4 r h3]
    exact {
      hx2 := (hframe .x2 (by decide) (by decide)).trans hregs3.hx2
      hx3 := (gf .x3).trans ((g5 .x3 (by decide)).trans l4)
      hx4 := (gf .x4).trans l5
      hx8 := (hframe .x8 (by decide) (by decide)).trans hregs3.hx8
      hx9 := (hframe .x9 (by decide) (by decide)).trans hregs3.hx9
      hx18 := (hframe .x18 (by decide) (by decide)).trans hregs3.hx18
      hx19 := (hframe .x19 (by decide) (by decide)).trans hregs3.hx19
      hx20 := (hframe .x20 (by decide) (by decide)).trans hregs3.hx20
      hx21 := (hframe .x21 (by decide) (by decide)).trans hregs3.hx21
      hx22 := (hframe .x22 (by decide) (by decide)).trans hregs3.hx22
      hx23 := (hframe .x23 (by decide) (by decide)).trans hregs3.hx23
      hx24 := (hframe .x24 (by decide) (by decide)).trans hregs3.hx24
      hx25 := (hframe .x25 (by decide) (by decide)).trans hregs3.hx25
      hx26 := (hframe .x26 (by decide) (by decide)).trans hregs3.hx26
      hx27 := (hframe .x27 (by decide) (by decide)).trans hregs3.hx27 }
  · exact ((MemOnlyIn.of_mem_eq hmem2 _ _).trans hm3).trans (MemOnlyIn.of_mem_eq hmemf _ _)
  · intro j hj
    rw [rdW_of_mem_eq hmemf,hcopy j hj,rdW_of_mem_eq hmem2]

#print axioms RectLayout.rows_ok
#print axioms run_rect_delete_rows
end HermiteSVP.Gen
