import Submission.BKZInsertSetup
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

/-- Compose the actual reconstruction, overlapping backwards shift and
copy. The frame states precisely which ranges of old memory can change.
Here m is the number of words in the old suffix, and n the row length.
The result is in the expanded layout, immediately before the LLL call. -/
theorem run_bkz_insert_physical {regions : MemoryRegions} {s : State}
    {ctrl sb eb cp a q bb k n m tmp : Nat}
    (hstr : 0 < n) (ha : a+q < 2^63) (hlim : 8*n < 2^63)
    (hend : bb+a*(8*n)+8*m = bb+k*(8*n))
    (hlo : 8 ≤ bb+a*(8*n)) (hhi : bb+k*(8*n)+8*n < 2^64)
    (hsep : bb+k*(8*n)+8*n ≤ tmp)
    (hca : BufOk regions (ctrl+24) 1 false)
    (hcb : BufOk regions (ctrl+32) 1 false)
    (hhe : BufOk regions (sb+240) 1 false)
    (hep : BufOk regions (eb+72) 1 false)
    (hc : BufOk regions cp q false)
    (ht : BufOk regions tmp n true) (htr : BufOk regions tmp n false)
    (hb : ∀ j < n, ∀ t < q, BufOk regions (bb+a*(8*n)+8*j+(8*n)*t) 1 false)
    (hcoef : ∀ t < q, cp+8*t < tmp ∨ tmp+8*n ≤ cp+8*t)
    (hbsep : ∀ j < n, ∀ t < q, bb+a*(8*n)+8*j+(8*n)*t < tmp)
    (hs : BufOk regions (bb+a*(8*n)) m false)
    (hd : BufOk regions (bb+a*(8*n)+8*n) m true)
    (hi : BufOk regions (bb+a*(8*n)) n true)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2429))
    (h2 : s.getReg .x2 = BitVec.ofNat 64 ctrl)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 bb)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 (8*n))
    (h8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 tmp)
    (hma : rdW s (ctrl+24) = BitVec.ofNat 64 a)
    (hmb : rdW s (ctrl+32) = BitVec.ofNat 64 (a+q))
    (hme : rdW s (sb+240) = BitVec.ofNat 64 eb)
    (hmp : rdW s (eb+72) = BitVec.ofNat 64 cp) :
    ∃ sf : State, GuardedRunsLe regions s sf ((10*q+17)*n+6*m+16) ((10*q+17)*n+6*m+16) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2471) ∧
      (∀ j < n, rdW sf (bb+a*(8*n)+8*j) =
        ∑ t ∈ Finset.range q, rdW s (cp+8*t)*rdW s (bb+a*(8*n)+8*j+(8*n)*t)) ∧
      (∀ j < m, rdW sf (bb+a*(8*n)+8*n+8*j) = rdW s (bb+a*(8*n)+8*j)) ∧
      (∀ u < 2^64, (u < bb+a*(8*n) ∨ bb+k*(8*n)+8*n ≤ u) →
        (u < tmp ∨ tmp+8*n ≤ u) → rdW sf u = rdW s u) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 →
        r ≠ .x30 → r ≠ .x31 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
        sf.getReg r = s.getReg r) := by
  obtain ⟨s1,r1,p1,mem1,l5,l6,l7,l28,l29,g1⟩ :=
    run_bkz_reconstruct_setup hpc h2 h21 h19 h27 hca hcb hhe hep hma hmb hme hmp
  obtain ⟨s2,r2,p2,mem2,w2,g2⟩ := run_bkz_reconstruct n (c := 0)
    (by simp) hlim ha hc (by simpa using ht) (by simpa using hb)
    (by simpa using hcoef) (by simpa using fun j hj t ht => Or.inl (hbsep j hj t ht) :
      ∀ j < n, ∀ t < q, bb+a*(8*n)+8*(0+j)+(8*n)*t < tmp+8*0 ∨ tmp+8*n ≤ bb+a*(8*n)+8*(0+j)+(8*n)*t)
    p1 (by simpa using l29)
    ((g1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h27)
    l5 l6 l7 l28 ((g1 .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20)
  have f2 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 →
      r ≠ .x30 → r ≠ .x31 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 →
      s2.getReg r = s.getReg r := by
    intro r e5 e6 e7 e28 e29 e30 e31 e10 e11 e12 e13
    rw [g2 r e29 e30 e31 e10 e11 e12 e13,g1 r e5 e6 e7 e28 e29]
  obtain ⟨s3,r3,p3,mem3,l3,g3⟩ := run_bkz_shift_setup
    (by omega : 8 ≤ bb+k*(8*n)) (by omega : bb+k*(8*n) < 2^64) p2
    (by rw [f2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),h8])
    (by rw [f2 .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),h19])
    (by rw [f2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),h27])
  have p28 : s3.getReg .x28 = BitVec.ofNat 64 (bb+a*(8*n)) := by
    rw [g3 .x28 (by decide),g2 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),l28]
  have p27 : s3.getReg .x27 = BitVec.ofNat 64 (8*n) := by
    rw [g3 .x27 (by decide),f2 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),h27]
  obtain ⟨s4,r4,p4,mem4,w4,g4⟩ := run_bkz_insert_shift m hlo (by omega)
    (by omega : bb+a*(8*n)+8*n+8*m < 2^64) hs hd p3 (by rwa [hend]) p28 p27
  obtain ⟨s5,r5,p5,mem5,l5',g5⟩ := run_bkz_copy_setup p4
  have htsep : bb+a*(8*n)+8*n ≤ tmp := by omega
  obtain ⟨sf,rf,pf,memf,wf,gf⟩ := run_bkz_insert_copy n (c := 0)
    (by simp) hlim htsep (by simpa using htr) (by simpa using hi)
    p5 (by simpa using l5')
    (by rw [g5 .x27 (by decide),g4 .x27 (by decide) (by decide) (by decide),p27])
    (by rw [g5 .x20 (by decide),g4 .x20 (by decide) (by decide) (by decide),g3 .x20 (by decide),
      f2 .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),h20])
    (by rw [g5 .x28 (by decide),g4 .x28 (by decide) (by decide) (by decide),p28])
  refine ⟨sf,(((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo rf).mono ?_ ?_,pf,?_,?_,?_,?_⟩
  · rw [show (10*q+17)*n=(10*q+10)*n+7*n by ring]; omega
  · rw [show (10*q+17)*n=(10*q+10)*n+7*n by ring]; omega
  · intro j hj
    have hu : tmp+8*j < 2^64 := by have := ht.lt_pow64; omega
    have hw := wf j hj
    simp only [Nat.zero_add] at hw
    rw [hw,rdW_of_mem_eq mem5,mem4 _ hu (by omega),rdW_of_mem_eq mem3]
    simpa [rdW_of_mem_eq mem1] using w2 j hj
  · intro j hj
    rw [memf _ (by omega) (by simp <;> omega),rdW_of_mem_eq mem5,w4 j hj,rdW_of_mem_eq mem3,
      mem2 _ (by omega) (by simp <;> omega),rdW_of_mem_eq mem1]
  · intro u hu h1 h2
    rw [memf u hu (by simp <;> omega),rdW_of_mem_eq mem5,mem4 u hu (by omega),
      rdW_of_mem_eq mem3,mem2 u hu (by simpa using h2),rdW_of_mem_eq mem1]
  · intro r e5 e6 e7 e28 e29 e30 e31 e10 e11 e12 e13
    rw [gf r e5 e6 e7 e29,g5 r e29,g4 r e5 e6 e7,g3 r e5,f2 r e5 e6 e7 e28 e29 e30 e31 e10 e11 e12 e13]

#print axioms run_bkz_insert_physical
end HermiteSVP.Gen
