import Submission.BKZInsertDot
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

/-- All columns of the reconstructed integral combination. The coefficient
and old-basis words remain unchanged during the physical reconstruction. -/
theorem run_bkz_reconstruct {regions : MemoryRegions} (n : Nat)
    {s : State} {c q a cp bp dst stride : Nat} (hstr : stride = 8*(c+n))
    (hlim : stride < 2^63) (ha : a+q < 2^63) (hc : BufOk regions cp q false)
    (hd : BufOk regions (dst+8*c) n true)
    (hb : ∀ j < n, ∀ t < q, BufOk regions (bp+8*(c+j)+stride*t) 1 false)
    (hcoef : ∀ t < q, cp+8*t < dst+8*c ∨ dst+stride ≤ cp+8*t)
    (hbsep : ∀ j < n, ∀ t < q, bp+8*(c+j)+stride*t < dst+8*c ∨ dst+stride ≤ bp+8*(c+j)+stride*t)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2436))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (8*c))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 a)
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (a+q))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 cp)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 bp)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 dst) :
    ∃ sf : State, GuardedRunsLe regions s sf ((10*q+10)*n+1) ((10*q+10)*n+1) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2454) ∧
      MemOnlyIn s sf (dst+8*c) (dst+stride) ∧
      (∀ j < n, rdW sf (dst+8*(c+j)) =
        ∑ t ∈ Finset.range q, rdW s (cp+8*t)*rdW s (bp+8*(c+j)+stride*t)) ∧
      (∀ r, r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        sf.getReg r = s.getReg r) := by
  induction n generalizing s c with
  | zero =>
    have hh : stride = 8*c := by simpa using hstr
    obtain ⟨sf,rf,pf,mf,gf⟩ := step_br_ex (regions := regions) (s := s) (idx := 2436) (target := 2454)
      (by decide) hpc dec_2436 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h29,h27,hh,bv64_bge_true_of_ge le_rfl (by omega),hpc]; rfl)
    exact ⟨sf,GuardedRunsLe.of_exact rf,pf,MemOnlyIn.of_mem_eq mf _ _,by omega,fun r _ _ _ _ _ _ _ => gf r⟩
  | succ n ih =>
    let off := 8*c
    have hw := hd.word (i := 0) (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at hw
    obtain ⟨s1,r1,p1,m1,g1⟩ := step_br_ex (regions := regions) (s := s) (idx := 2436) (target := 2437)
      (by decide) hpc dec_2436 rfl (by simp) (by simp) ⟨by simp,by simp,by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [h29,h27,bv64_bge_false_of_lt (by omega : 8*c < stride) hlim,hpc,pc_add4]; rfl)
    obtain ⟨s2,r2,p2,m2,l2,g2⟩ := step_li_nat_ex (idx := 2437) (rd := .x30) (rd_nat := 0)
      (by decide) p1 dec_2437 (by decide) (by decide) (by decide)
    obtain ⟨s3,r3,p3,m3,l3,g3⟩ := step_addi_nat_ex (idx := 2438) (rd := .x31) (a := a) (off := 0)
      (by decide) p2 dec_2438 ((g2 .x5 (by decide)).trans ((g1 .x5).trans h5)) (by decide) (by decide) (by decide)
    obtain ⟨s4,r4,p4,m4,l4,g4⟩ := step_addi_nat_ex (idx := 2439) (rd := .x10) (a := cp) (off := 0)
      (by decide) p3 dec_2439 (by rw [g3 .x7 (by decide),g2 .x7 (by decide),g1 .x7,h7]) (by decide) (by decide) (by decide)
    obtain ⟨s5,r5,p5,m5,l5,g5⟩ := step_add_nat_ex (idx := 2440) (rd := .x11)
      (by decide) p4 dec_2440 (by rw [g4 .x28 (by decide),g3 .x28 (by decide),g2 .x28 (by decide),g1 .x28,h28])
      (by rw [g4 .x29 (by decide),g3 .x29 (by decide),g2 .x29 (by decide),g1 .x29,h29]) (by decide)
    have h5mem : s5.mem = s.mem := m5.trans (m4.trans (m3.trans (m2.trans m1)))
    have h5frame : ∀ r, r ≠ .x30 → r ≠ .x31 → r ≠ .x10 → r ≠ .x11 → s5.getReg r = s.getReg r := by
      intro r h30 h31 h10 h11
      rw [g5 r h11,g4 r h10,g3 r h31,g2 r h30,g1 r]
    obtain ⟨s6,r6,p6,m6,l6,g6⟩ := run_bkz_insert_dot q ha hc
      (fun t ht => by simpa using hb 0 (by omega) t ht) p5
      (by rw [g5 .x31 (by decide),g4 .x31 (by decide),l3]; simp)
      ((h5frame .x6 (by decide) (by decide) (by decide) (by decide)).trans h6)
      (by rw [g5 .x10 (by decide),l4]; simp)
      l5 ((h5frame .x27 (by decide) (by decide) (by decide) (by decide)).trans h27)
      (by rw [g5 .x30 (by decide),g4 .x30 (by decide),g3 .x30 (by decide),l2])
    have h6mem : s6.mem = s.mem := m6.trans h5mem
    have h6frame : ∀ r, r ≠ .x30 → r ≠ .x31 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s6.getReg r = s.getReg r := by
      intro r h30 h31 h10 h11 h12 h13
      rw [g6 r h31 h10 h11 h12 h13 h30,h5frame r h30 h31 h10 h11]
    obtain ⟨s7,r7,p7,m7,l7,g7⟩ := step_add_nat_ex (idx := 2450) (rd := .x12)
      (by decide) p6 dec_2450 ((h6frame .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
      ((h6frame .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h29) (by decide)
    obtain ⟨s8,r8,p8,w8,m8,g8⟩ := step_sd_ex (regions := regions) (s := s7) (idx := 2451) (addr := dst+8*c)
      (by decide) p7 dec_2451 (by rw [l7,sext12_zero,BitVec.add_zero]) hw.1 hw.2.1 hw.2.2
    have h8c : s8.getReg .x29 = BitVec.ofNat 64 (8*c) := by rw [g8 .x29,g7 .x29 (by decide),h6frame .x29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),h29]
    obtain ⟨s9,r9,p9,m9,l9,g9⟩ := step_addi_nat_ex (idx := 2452) (rd := .x29) (off := 8)
      (by decide) p8 dec_2452 h8c (by decide) (by decide) (by decide)
    obtain ⟨s10,r10,p10,m10,g10⟩ := step_j_ex (regions := regions) (s := s9) (idx := 2453) (target := 2436)
      (by decide) p9 dec_2453 (pc_jal_bwd (idx := 2453) (target := 2436) (off := 2097084) (by decide) (by decide) (by decide) (by decide))
    have h10c : s10.getReg .x29 = BitVec.ofNat 64 (8*(c+1)) := by rw [g10 .x29,l9]; congr 1
    have h10frame : ∀ r, r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → s10.getReg r = s.getReg r := by
      intro r h29 h30 h31 h10 h11 h12 h13
      rw [g10 r,g9 r h29,g8 r,g7 r h12,h6frame r h30 h31 h10 h11 h12 h13]
    have h10write : rdW s10 (dst+8*c) = ∑ t ∈ Finset.range q, rdW s (cp+8*t)*rdW s (bp+8*c+stride*t) := by
      rw [rdW_of_mem_eq m10,rdW_of_mem_eq m9,w8,g7 .x30 (by decide),l6]
      simp only [BitVec.zero_add,rdW_of_mem_eq h5mem]
    have h10rest : ∀ u < 2^64, u ≠ dst+8*c → rdW s10 u = rdW s u := by
      intro u hu hne
      rw [rdW_of_mem_eq m10,rdW_of_mem_eq m9,m8 u hu hne,rdW_of_mem_eq m7,rdW_of_mem_eq h6mem]
    have hds : BufOk regions (dst+8*(c+1)) n true := by
      have hh := hd.sub (off := 1) (n := n) (by omega)
      convert hh using 1 <;> omega
    obtain ⟨sf,rf,pf,mf,wf,gf⟩ := ih (c:=c+1) (by omega) hds
      (fun j hj t ht => by have hh := hb (j+1) (by omega) t ht; convert hh using 1 <;> omega)
      (fun t ht => by have hh := hcoef t ht; omega)
      (fun j hj t ht => by have hh := hbsep (j+1) (by omega) t ht; omega)
      p10 h10c
      ((h10frame .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
      ((h10frame .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5)
      ((h10frame .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6)
      ((h10frame .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7)
      ((h10frame .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28)
      ((h10frame .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
    have hr := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
    refine ⟨sf,(hr.thenDo rf).mono (by simp only [Nat.mul_succ]; omega) (by simp only [instructionCycles,Nat.mul_succ]; omega),pf,?_,?_,?_⟩
    · intro u hu hdisj
      rw [mf u hu (by omega),h10rest u hu (by omega)]
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero,mf _ (by have := hd.lt_pow64; omega) (by omega),h10write]
      | succ j =>
        rw [show c+(j+1)=c+1+j by omega,wf j (by omega)]
        apply Finset.sum_congr rfl
        intro t ht
        have ht' := Finset.mem_range.mp ht
        have h1 := hc.lt_pow64
        have h2 := (hb (j+1) (by omega) t ht').lt_pow64
        have h3 := hcoef t ht'
        have h4 := hbsep (j+1) (by omega) t ht'
        rw [h10rest _ (by omega) (by omega),h10rest _ (by omega) (by omega)]
    · intro r hr29 hr30 hr31 hr10 hr11 hr12 hr13
      rw [gf r hr29 hr30 hr31 hr10 hr11 hr12 hr13,h10frame r hr29 hr30 hr31 hr10 hr11 hr12 hr13]

#print axioms run_bkz_reconstruct
end HermiteSVP.Gen
