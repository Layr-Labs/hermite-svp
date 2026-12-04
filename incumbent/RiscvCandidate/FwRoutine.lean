import RiscvCandidate.FwRoutineB

/-!
Wide fused later-row path: the routine at word 4983. With `X`, `Y`, `V` three-word operands in the stash
and `B` at stash words 96..104, it stores `±(X·Y ± B·V) / D` canonically into slot `dst` and returns.
-/
namespace HermiteSVP.RiscvCandidate.Fw

open Fz Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

set_option maxRecDepth 200000 in
theorem run_wideRoutine (s : State) (ox oy ov dst jw sh o : Nat) (hox : ox ≤ 9) (hoy : oy ≤ 6) (hov : ov ≤ 6)
    (hd : dst < 288) (hjw : jw ≤ 1) (hsh : sh < 64) (sub s1 : Bool) (q : Int) (hq : q.natAbs < 2 ^ 180)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 4983))
    (r3 : s.getReg .x3 = wordAddress (workSlot 280) (8 * ox))
    (r4 : s.getReg .x4 = wordAddress (workSlot 280) (8 * oy))
    (r5 : s.getReg .x5 = wordAddress (workSlot 280) (8 * ov))
    (r8s : (s.getReg .x8 &&& signExtend12 2) = if sub then 2#64 else 0#64)
    (r8n : s.getReg .x8 &&& signExtend12 1 = signWordOf s1)
    (r9 : s.getReg .x9 = workSlot dst)
    (m136 : s.getMem 2195592#64 = BitVec.ofNat 64 (8 * jw)) (m144 : s.getMem 2195600#64 = BitVec.ofNat 64 sh)
    (m152 : s.getMem 2195608#64 = BitVec.ofNat 64 (63 - sh))
    (hinv : (s.getMem 2195624#64).toNat * (s.getMem 2195616#64).toNat % 2 ^ 64 = 1)
    (ho : w2v (s.getMem 2195624#64) (s.getMem 2195632#64) = o) (hodd : o % 2 = 1)
    (hZ : (((w3v (s.getMem (wordAddress (workSlot 280) (8 * ox)))
              (s.getMem (wordAddress (workSlot 280) (8 * ox) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * ox) + 16#64)) *
            w3v (s.getMem (wordAddress (workSlot 280) (8 * oy)))
              (s.getMem (wordAddress (workSlot 280) (8 * oy) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * oy) + 16#64)) : Nat) : Int) +
          (if sub then -1 else 1) *
          ((w2v (s.getMem 2195552#64) (s.getMem 2195560#64) *
            w3v (s.getMem (wordAddress (workSlot 280) (8 * ov)))
              (s.getMem (wordAddress (workSlot 280) (8 * ov) + 8#64))
              (s.getMem (wordAddress (workSlot 280) (8 * ov) + 16#64)) : Nat) : Int)) =
        ((2 ^ (64 * jw + sh) * o : Nat) : Int) * q) :
    ∃ fin k c, Runs Program.image s fin k c ∧ c ≤ 348 ∧ fin.pc = s.getReg .x1 &&& ~~~(1#64) ∧
      StoresInt fin (workSlot dst) (svi s1 q) ∧
      (∀ a, (∀ off < 4096, a ≠ wordAddress (workSlot dst) off) → (∀ k < 15, a ≠ BitVec.ofNat 64 (2195640 + 8 * k)) →
        a ≠ 2195776#64 → fin.getMem a = s.getMem a) ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → fin.getReg reg = s.getReg reg) := by
  obtain ⟨f1, k1, c1, run1, c1le, pc1, hR, m320, frame1, x15_1, x8_1, regs1⟩ :=
    run_rwA s ox oy ov hox hoy hov sub pc r3 r4 r5 r8s
  have keep : ∀ a, a = 2195592#64 ∨ a = 2195600#64 ∨ a = 2195608#64 ∨ a = 2195616#64 ∨ a = 2195624#64 ∨
      a = 2195632#64 → f1.getMem a = s.getMem a := by
    intro a ha
    apply frame1
    · intro k hk; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> intro e <;>
        have := congrArg BitVec.toNat e <;> simp at this <;> omega
    · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨f2, k2, c2, run2, c2e, pc2, hQ, mem2, regs2⟩ :=
    rwB1 f1 jw sh o q _ hjw hsh pc1 (by rw [x15_1, ST_lit])
      (by rw [keep _ (by simp), m136]) (by rw [keep _ (by simp), m144]) (by rw [keep _ (by simp), m152])
      (by rw [keep _ (by simp), keep _ (by simp)]; exact hinv)
      (by rw [keep _ (by simp), keep _ (by simp)]; exact ho) hodd (hR.trans (by rw [hZ])) rfl
  have x8_2 : f2.getReg .x8 = s.getReg .x8 := by
    rw [regs2 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x8_1]
  have x9_2 : f2.getReg .x9 = workSlot dst := by
    rw [regs2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), regs1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r9]
  obtain ⟨fin, k3, c3, run3, c3e, pc3, st, mem3, regs3⟩ :=
    rwB2 f2 dst hd q hq s1 pc2 hQ (by rw [x8_2]; exact r8n) x9_2
  refine ⟨fin, _, _, (run1.thenDo run2).thenDo run3, by omega, ?_, st, ?_, ?_⟩
  · rw [pc3, regs2 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), regs1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro a hdst h15 h320
    rw [mem3 a hdst, mem2, frame1 a h15 h320]
  · intro reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15
    rw [regs3 reg h3 h4 h5 h6 h7 h8 h13 h14, regs2 reg h3 h4 h5 h6 h7 h10 h11 h12 h13 h14,
      regs1 reg h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15]

end HermiteSVP.RiscvCandidate.Fw
