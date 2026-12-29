import Submission.BKZInsertSetup
import Submission.BKZCompressLoops
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- Compress both actual packed arrays after dependent LLL has removed
the zero row. Proves the complete copy path up to the layout contraction. -/
theorem run_bkz_compress_arrays {regions : MemoryRegions} {s : State}
    {d mu stride l : Nat}
    (hl : 1 ≤ l) (hl24 : l ≤ 32)
    (hdlim : d+stride+16+56*l < 2^63)
    (hmlim : mu+stride+184+40*((l-1)*l/2) < 2^63)
    (hsep : d+56*l ≤ mu)
    (hdst : BufOk regions d (7*l) true)
    (hdsrc : BufOk regions (d+stride+16) (7*l) false)
    (hmst : BufOk regions mu (5*((l-1)*l/2)) true)
    (hmsrc : BufOk regions (mu+stride+184) (5*((l-1)*l/2)) false)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2475))
    (hcount : s.getReg .x4 = s.getReg .x8)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 (d+stride+16))
    (h26 : s.getReg .x26 = BitVec.ofNat 64 (mu+stride+184))
    (h27 : s.getReg .x27 = BitVec.ofNat 64 stride)
    (h3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 56) :
    ∃ sf : State, GuardedRunsLe regions s sf (20+42*l+30*((l-1)*l/2))
      (20+42*l+30*((l-1)*l/2)) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2502) ∧
      (∀ j < 7*l, rdW sf (d+8*j) = rdW s (d+stride+16+8*j)) ∧
      (∀ j < 5*((l-1)*l/2), rdW sf (mu+8*j) = rdW s (mu+stride+184+8*j)) ∧
      (∀ u < 2^64, (u < d ∨ d+56*l ≤ u) →
        (u < mu ∨ mu+40*((l-1)*l/2) ≤ u) → rdW sf u = rdW s u) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → sf.getReg r = s.getReg r) := by
  obtain ⟨s1,r1,p1,m1,g1⟩ := run_bkz_lll_return_check hpc hcount
  obtain ⟨s2,r2,p2,m2,l5,l6,l7,g2⟩ := run_bkz_compress_d_setup (by omega)
    p1 ((g1 .x23).trans h23) ((g1 .x27).trans h27) ((g1 .x3).trans h3) ((g1 .x18).trans h18)
  obtain ⟨s3,r3,p3,_,_,m3,w3,g3⟩ := run_bkz_compress_d (7*l) (by omega) (by omega)
    hdst hdsrc p2 l5 l6 (by convert l7 using 2; ring)
  have f3 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → s3.getReg r = s.getReg r := by
    intro r e5 e6 e7 e28; rw [g3 r e5 e6 e28,g2 r e5 e6 e7,g1 r]
  obtain ⟨s4,r4,p4,m4,l5',l6',l7',g4⟩ := run_bkz_compress_mu_setup (by omega) hl hl24 p3
    ((f3 .x26 (by decide) (by decide) (by decide) (by decide)).trans h26)
    ((f3 .x27 (by decide) (by decide) (by decide) (by decide)).trans h27)
    ((f3 .x3 (by decide) (by decide) (by decide) (by decide)).trans h3)
  obtain ⟨sf,rf,pf,_,_,mf,wf,gf⟩ := run_bkz_compress_mu (5*((l-1)*l/2)) (by omega)
    (by omega) hmst hmsrc p4 l5' l6' (by convert l7' using 2; ring)
  refine ⟨sf,((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo rf).mono ?_ ?_,pf,?_,?_,?_,?_⟩
  · omega
  · omega
  · intro j hj
    rw [mf _ (by omega) (by omega),rdW_of_mem_eq m4,w3 j hj,rdW_of_mem_eq m2,rdW_of_mem_eq m1]
  · intro j hj
    rw [wf j hj,rdW_of_mem_eq m4,m3 _ (by omega) (by omega),rdW_of_mem_eq m2,rdW_of_mem_eq m1]
  · intro u hu h1 h2
    rw [mf u hu (by omega),rdW_of_mem_eq m4,m3 u hu (by omega),rdW_of_mem_eq m2,rdW_of_mem_eq m1]
  · intro r e5 e6 e7 e28
    rw [gf r e5 e6 e28,g4 r e5 e6 e7 e28,f3 r e5 e6 e7 e28]

#print axioms run_bkz_compress_arrays
end HermiteSVP.Gen
