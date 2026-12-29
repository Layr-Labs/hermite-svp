import Submission.BKZRectBridge
import Submission.BKZRectCholCert
import Submission.BKZFetch
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

/-- Mode-zero Cholesky prelude of the dependent LLL loop, including
the real call instructions and preservation of the active-prefix frame. -/
theorem run_rect_mode_zero {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B : Fin (k+1) → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi : i < k+1)
    (inv : DepCholeskyInv (padRows B) MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k+1), rowSqQ (padRows B) r hr ≤ p.S1^2)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1999))
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb+64) = BitVec.ofNat 64 i)
    (hB : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r,hr⟩ ⟨c,hc⟩)
    (hD : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyRectChol k + 3) (cyRectChol k + 3) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4*2002) ∧
      RectRegs lay sf ∧ MemExcept s sf (RectLovMod lay) ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU (padRows B) MU D i FP_P hi t) := by
  have hsb := lay.sb_lt_pow64
  have hs88w := lay.hdr_ok.word (show 11 < 32 by decide)
  obtain ⟨s3,r3,hpc3,hm3,hx5_3,hr3⟩ := step_li_nat_ex (idx := 1999) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_1999 (by decide) (by decide) (by decide)
  obtain ⟨s4,r4,hpc4,hwr4,hfr4,hr4⟩ := step_sd_ex (regions := regions) (s := s3)
    (idx := 2000) (addr := lay.sb + 88) (by omega) hpc3 dec_2000
    (by rw [(hr3 .x21 (by decide)).trans hregs.hx21,
      show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hs88w.1 hs88w.2.1 hs88w.2.2
  obtain ⟨s5,r5,hpc5,hm5,hx1_5,hr5⟩ := step_jal_ex (regions := regions) (s := s4)
    (idx := 2001) (target := 850) (rd := .x1) (by omega) hpc4 dec_2001
    (pc_jal_bwd (idx := 2001) (off := 2092548) (target := 850) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs5 : RectRegs lay s5 := RectRegs.of_sregs (fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr5 r hne.2).trans ((hr4 r).trans (hr3 r hne.1))) hregs
  have hmem5 : MemExcept s s5 (fun a => a = lay.sb + 88) :=
    ((MemExcept.of_mem_eq hm3 _).trans (fun a halt hnot => hfr4 a halt hnot)).trans (MemExcept.of_mem_eq hm5 _)
  obtain ⟨sf,rf,hpcf,hregsf,hmemf,_,hMUr⟩ := run_rect_chol_cert lay p B MU D hi (mode := 0) (ret := 2002)
    (Or.inl rfl) (by decide) inv hrows (by omega) hpc5 hx1_5 hregs5
    (by rw [hmem5 (lay.sb+64) (by omega) (by omega),h64])
    (by rw [rdW_of_mem_eq hm5 _,hwr4,hx5_3])
    (fun r c hr hc => by rw [hmem5.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [RectLayout.bAddr,RectLayout.bBase,RectLayout.tb]; omega)]; exact hB r c hr hc)
    (fun a ha => by rw [hmem5.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [RectLayout.dAddr,RectLayout.dBase,RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb]; omega)]; exact hD a ha)
    (fun a b ha hb => by rw [hmem5.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [RectLayout.muAddr,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,RectLayout.dBase,RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb]; omega)]; exact hMU a b ha hb)
  refine ⟨sf,?_,hpcf,hregsf,(hmem5.mono fun _ h => Or.inl h).trans (hmemf.mono fun _ h => Or.inr (Or.inl h)),hMUr⟩
  have hall := (((GuardedRunsLe.of_exact r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo rf
  exact hall.mono (by omega) (by omega)

#print axioms run_rect_mode_zero
end HermiteSVP.Gen
