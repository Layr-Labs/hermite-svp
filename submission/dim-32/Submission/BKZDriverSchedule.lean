import Submission.BKZDriverControl
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0

def bkBeta (l : Nat) : Nat := if l < 20 then l else if l=20 then 19 else 18
def bkTours (l : Nat) : Nat := if l < 20 then 1 else if l<23 then 2 else 3

/-- Exhaustive finite rank check, using the exact machine instructions for
the rank-dependent beta and tour schedule. Each case uses the ordinary
step lemmas and accounts for the control-word stores. -/
theorem run_bkz_rank_schedule {regions : MemoryRegions} {s : State} {ctrl l : Nat}
    (hl : 1 ≤ l) (hl24 : l ≤ 32)
    (h0 : BufOk regions ctrl 1 false) (h8 : BufOk regions (ctrl+8) 1 true)
    (h16 : BufOk regions (ctrl+16) 1 true) (h24 : BufOk regions (ctrl+24) 1 true)
    (h40 : BufOk regions (ctrl+40) 1 true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2370)) (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (hml : rdW s ctrl = BitVec.ofNat 64 l) :
    ∃ sf : State, GuardedRunsLe regions s sf 21 21 ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (fun u => u=ctrl+8 ∨ u=ctrl+16 ∨ u=ctrl+24 ∨ u=ctrl+40) ∧
      (if l<5 then sf.pc = BitVec.ofNat 64 (4096+4*2524)
       else sf.pc = BitVec.ofNat 64 (4096+4*2391) ∧
         rdW sf (ctrl+8) = BitVec.ofNat 64 (bkBeta l) ∧
         rdW sf (ctrl+16) = BitVec.ofNat 64 (bkTours l) ∧
         rdW sf (ctrl+24) = 0#64 ∧ rdW sf (ctrl+40) = 0#64) := by
  have w0 := h0.word (i := 0) (by decide)
  have w8 := h8.word (i := 0) (by decide)
  have w16 := h16.word (i := 0) (by decide)
  have w24 := h24.word (i := 0) (by decide)
  have w40 := h40.word (i := 0) (by decide)
  simp only [Nat.mul_zero,add_zero] at w0 w8 w16 w24 w40
  interval_cases l
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 1 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2524) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    refine ⟨s2372,(((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2372 r).trans ((g2371 r h6).trans (g2370 r h5))
    · intro u hu hne
      rw [rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · exact p2372
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 2 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2524) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    refine ⟨s2372,(((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2372 r).trans ((g2371 r h6).trans (g2370 r h5))
    · intro u hu hne
      rw [rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · exact p2372
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 3 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2524) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    refine ⟨s2372,(((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2372 r).trans ((g2371 r h6).trans (g2370 r h5))
    · intro u hu hne
      rw [rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · exact p2372
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 4 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2524) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    refine ⟨s2372,(((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2372 r).trans ((g2371 r h6).trans (g2370 r h5))
    · intro u hu hne
      rw [rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · exact p2372
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 5 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 5 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 5 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬5 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 6 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 6 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 6 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬6 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 7 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 7 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 7 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬7 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 8 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 8 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 8 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬8 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 9 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 9 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 9 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬9 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 10 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 10 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 10 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬10 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 11 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 11 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 11 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬11 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 12 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 12 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 12 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬12 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 13 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 13 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 13 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬13 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 14 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 14 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 14 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬14 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 15 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 15 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 15 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬15 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 16 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 16 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 16 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬16 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 17 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 17 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 17 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬17 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 18 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 18 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬18 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 19 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 19 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2384) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2376 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 19 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2376 .x6).trans ((g2375 .x6 (by decide)).trans ((g2374 .x6 (by decide)).trans e2373)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 1 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2376 .x7).trans ((g2375 .x7 (by decide)).trans e2374)))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬19 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 20 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 20 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2384) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2379 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2379 .x6).trans ((g2378 .x6 (by decide)).trans e2377))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 19 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2379 .x6).trans ((g2378 .x6 (by decide)).trans e2377))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 2 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2379 .x7).trans e2378))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬20 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 21 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 21 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2384) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2382 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 2 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2382 .x7).trans ((g2381 .x7 (by decide)).trans ((g2380 .x7 (by decide)).trans ((g2379 .x7).trans e2378)))))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬21 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 22 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 22 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2384) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2382 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 2 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans ((g2382 .x7).trans ((g2381 .x7 (by decide)).trans ((g2380 .x7 (by decide)).trans ((g2379 .x7).trans e2378)))))))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,(((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬22 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 23 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 23 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬23 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 24 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 24 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬24 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 25 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 25 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬25 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 26 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 26 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬26 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 27 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 27 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬27 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 28 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 28 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬28 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 29 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 29 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬29 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 30 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 30 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬30 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 31 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 31 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬31 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
  ·
    obtain ⟨s2370,r2370,p2370,m2370,v2370,g2370⟩ := step_ld_ex (idx := 2370) (addr := ctrl)
      (by decide) hpc dec_2370 (by rw [h2,sext12_zero,BitVec.add_zero]) w0.1 w0.2.1 w0.2.2 (by decide)
    have e2370 : s2370.getReg .x5 = BitVec.ofNat 64 32 := v2370.trans hml
    obtain ⟨s2371,r2371,p2371,m2371,e2371,g2371⟩ := step_li_nat_ex (idx := 2371) (rd := .x6) (rd_nat := 5) (by decide) p2370 dec_2371 (by decide) (by decide) (by decide)
    obtain ⟨s2372,r2372,p2372,m2372,g2372⟩ := step_br_ex (idx := 2372) (target := 2373) (by decide) p2371 dec_2372
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2371 .x5 (by decide)).trans e2370),e2371,p2371]; rfl)
    obtain ⟨s2373,r2373,p2373,m2373,v2373,g2373⟩ := step_addi_nat_ex (idx := 2373) (rd := .x6) (off := 0) (by decide) p2372 dec_2373 ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)) (by decide) (by decide) (by decide)
    have e2373 : s2373.getReg .x6 = BitVec.ofNat 64 32 := by simpa using v2373
    obtain ⟨s2374,r2374,p2374,m2374,e2374,g2374⟩ := step_li_nat_ex (idx := 2374) (rd := .x7) (rd_nat := 1) (by decide) p2373 dec_2374 (by decide) (by decide) (by decide)
    obtain ⟨s2375,r2375,p2375,m2375,e2375,g2375⟩ := step_li_nat_ex (idx := 2375) (rd := .x28) (rd_nat := 20) (by decide) p2374 dec_2375 (by decide) (by decide) (by decide)
    obtain ⟨s2376,r2376,p2376,m2376,g2376⟩ := step_br_ex (idx := 2376) (target := 2377) (by decide) p2375 dec_2376
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))),e2375,p2375]; rfl)
    obtain ⟨s2377,r2377,p2377,m2377,e2377,g2377⟩ := step_li_nat_ex (idx := 2377) (rd := .x6) (rd_nat := 19) (by decide) p2376 dec_2377 (by decide) (by decide) (by decide)
    obtain ⟨s2378,r2378,p2378,m2378,e2378,g2378⟩ := step_li_nat_ex (idx := 2378) (rd := .x7) (rd_nat := 2) (by decide) p2377 dec_2378 (by decide) (by decide) (by decide)
    obtain ⟨s2379,r2379,p2379,m2379,g2379⟩ := step_br_ex (idx := 2379) (target := 2380) (by decide) p2378 dec_2379
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370)))))))),((g2378 .x28 (by decide)).trans ((g2377 .x28 (by decide)).trans ((g2376 .x28).trans e2375))),p2378]; rfl)
    obtain ⟨s2380,r2380,p2380,m2380,e2380,g2380⟩ := step_li_nat_ex (idx := 2380) (rd := .x6) (rd_nat := 18) (by decide) p2379 dec_2380 (by decide) (by decide) (by decide)
    obtain ⟨s2381,r2381,p2381,m2381,e2381,g2381⟩ := step_li_nat_ex (idx := 2381) (rd := .x28) (rd_nat := 23) (by decide) p2380 dec_2381 (by decide) (by decide) (by decide)
    obtain ⟨s2382,r2382,p2382,m2382,g2382⟩ := step_br_ex (idx := 2382) (target := 2383) (by decide) p2381 dec_2382
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [((g2381 .x5 (by decide)).trans ((g2380 .x5 (by decide)).trans ((g2379 .x5).trans ((g2378 .x5 (by decide)).trans ((g2377 .x5 (by decide)).trans ((g2376 .x5).trans ((g2375 .x5 (by decide)).trans ((g2374 .x5 (by decide)).trans ((g2373 .x5 (by decide)).trans ((g2372 .x5).trans ((g2371 .x5 (by decide)).trans e2370))))))))))),e2381,p2381]; rfl)
    obtain ⟨s2383,r2383,p2383,m2383,e2383,g2383⟩ := step_li_nat_ex (idx := 2383) (rd := .x7) (rd_nat := 3) (by decide) p2382 dec_2383 (by decide) (by decide) (by decide)
    obtain ⟨s2384,r2384,p2384,m2384,e2384,g2384⟩ := step_li_nat_ex (idx := 2384) (rd := .x28) (rd_nat := 19) (by decide) p2383 dec_2384 (by decide) (by decide) (by decide)
    obtain ⟨s2385,r2385,p2385,m2385,g2385⟩ := step_br_ex (idx := 2385) (target := 2387) (by decide) p2384 dec_2385
      rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl (by dsimp only [execInstrBr]; rw [e2384,((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))),p2384]; rfl)
    obtain ⟨s2387,r2387,p2387,w2387,f2387,g2387⟩ := step_sd_ex (idx := 2387) (addr := ctrl+8) (by decide) p2385 dec_2387 (by rw [((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 8) (by decide)) w8.1 w8.2.1 w8.2.2
    have wv2387 : rdW s2387 (ctrl+8) = BitVec.ofNat 64 18 := w2387.trans ((g2385 .x6).trans ((g2384 .x6 (by decide)).trans ((g2383 .x6 (by decide)).trans ((g2382 .x6).trans ((g2381 .x6 (by decide)).trans e2380)))))
    obtain ⟨s2388,r2388,p2388,w2388,f2388,g2388⟩ := step_sd_ex (idx := 2388) (addr := ctrl+16) (by decide) p2387 dec_2388 (by rw [((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 16) (by decide)) w16.1 w16.2.1 w16.2.2
    have wv2388 : rdW s2388 (ctrl+16) = BitVec.ofNat 64 3 := w2388.trans ((g2387 .x7).trans ((g2385 .x7).trans ((g2384 .x7 (by decide)).trans e2383)))
    obtain ⟨s2389,r2389,p2389,w2389,f2389,g2389⟩ := step_sd_ex (idx := 2389) (addr := ctrl+40) (by decide) p2388 dec_2389 (by rw [((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 40) (by decide)) w40.1 w40.2.1 w40.2.2
    have wv2389 : rdW s2389 (ctrl+40) = 0#64 := by rw [w2389,getReg_x0]
    obtain ⟨s2390,r2390,p2390,w2390,f2390,g2390⟩ := step_sd_ex (idx := 2390) (addr := ctrl+24) (by decide) p2389 dec_2390 (by rw [((g2389 .x2).trans ((g2388 .x2).trans ((g2387 .x2).trans ((g2385 .x2).trans ((g2384 .x2 (by decide)).trans ((g2383 .x2 (by decide)).trans ((g2382 .x2).trans ((g2381 .x2 (by decide)).trans ((g2380 .x2 (by decide)).trans ((g2379 .x2).trans ((g2378 .x2 (by decide)).trans ((g2377 .x2 (by decide)).trans ((g2376 .x2).trans ((g2375 .x2 (by decide)).trans ((g2374 .x2 (by decide)).trans ((g2373 .x2 (by decide)).trans ((g2372 .x2).trans ((g2371 .x2 (by decide)).trans ((g2370 .x2 (by decide)).trans h2)))))))))))))))))))]; exact bv64_add_sext12_nat (a := ctrl) (off := 24) (by decide)) w24.1 w24.2.1 w24.2.2
    have wv2390 : rdW s2390 (ctrl+24) = 0#64 := by rw [w2390,getReg_x0]
    refine ⟨s2390,((((((((((((((((((((GuardedRunsLe.of_exact r2370).thenDo (GuardedRunsLe.of_exact r2371)).thenDo (GuardedRunsLe.of_exact r2372)).thenDo (GuardedRunsLe.of_exact r2373)).thenDo (GuardedRunsLe.of_exact r2374)).thenDo (GuardedRunsLe.of_exact r2375)).thenDo (GuardedRunsLe.of_exact r2376)).thenDo (GuardedRunsLe.of_exact r2377)).thenDo (GuardedRunsLe.of_exact r2378)).thenDo (GuardedRunsLe.of_exact r2379)).thenDo (GuardedRunsLe.of_exact r2380)).thenDo (GuardedRunsLe.of_exact r2381)).thenDo (GuardedRunsLe.of_exact r2382)).thenDo (GuardedRunsLe.of_exact r2383)).thenDo (GuardedRunsLe.of_exact r2384)).thenDo (GuardedRunsLe.of_exact r2385)).thenDo (GuardedRunsLe.of_exact r2387)).thenDo (GuardedRunsLe.of_exact r2388)).thenDo (GuardedRunsLe.of_exact r2389)).thenDo (GuardedRunsLe.of_exact r2390)).mono (by decide) (by decide),?_,?_,?_⟩
    · intro r h5 h6 h7 h28
      exact (g2390 r).trans ((g2389 r).trans ((g2388 r).trans ((g2387 r).trans ((g2385 r).trans ((g2384 r h28).trans ((g2383 r h7).trans ((g2382 r).trans ((g2381 r h28).trans ((g2380 r h6).trans ((g2379 r).trans ((g2378 r h7).trans ((g2377 r h6).trans ((g2376 r).trans ((g2375 r h28).trans ((g2374 r h7).trans ((g2373 r h6).trans ((g2372 r).trans ((g2371 r h6).trans (g2370 r h5)))))))))))))))))))
    · intro u hu hne
      rw [f2390 u hu (fun h => hne (Or.inr (Or.inr (Or.inl h)))), f2389 u hu (fun h => hne (Or.inr (Or.inr (Or.inr h)))), f2388 u hu (fun h => hne (Or.inr (Or.inl h))), f2387 u hu (fun h => hne (Or.inl h)), rdW_of_mem_eq m2385, rdW_of_mem_eq m2384, rdW_of_mem_eq m2383, rdW_of_mem_eq m2382, rdW_of_mem_eq m2381, rdW_of_mem_eq m2380, rdW_of_mem_eq m2379, rdW_of_mem_eq m2378, rdW_of_mem_eq m2377, rdW_of_mem_eq m2376, rdW_of_mem_eq m2375, rdW_of_mem_eq m2374, rdW_of_mem_eq m2373, rdW_of_mem_eq m2372, rdW_of_mem_eq m2371, rdW_of_mem_eq m2370]
    · simp only [show ¬32 < 5 by decide,if_false]
      refine ⟨p2390,?_,?_,?_,?_⟩
      · rw [f2390 _ (by have := h8.lt_pow64; omega) (by omega), f2389 _ (by have := h8.lt_pow64; omega) (by omega), f2388 _ (by have := h8.lt_pow64; omega) (by omega), wv2387]; rfl
      · rw [f2390 _ (by have := h16.lt_pow64; omega) (by omega), f2389 _ (by have := h16.lt_pow64; omega) (by omega), wv2388]; rfl
      · rw [wv2390]
      · rw [f2390 _ (by have := h40.lt_pow64; omega) (by omega), wv2389]
#print axioms run_bkz_rank_schedule
end HermiteSVP.Gen
