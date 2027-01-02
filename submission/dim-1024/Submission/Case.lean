import Submission.Loop

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

section Case

variable {n mi mo : Nat} {input : Nat → Nat → Word} {regions : MemoryRegions}

/-- The program counter sits on the final `ecall`, with `t0 = 1`, `a0 = 0` and every row copied. -/
def Finished (regions : MemoryRegions) (n mi mo : Nat) (input : Nat → Nat → Word) (s : State)
    (steps cycles : Nat) : Prop :=
  ∃ f, GuardedRuns regions image s f steps cycles ∧ fetch image f = some (.base .ECALL) ∧
    f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧ MemoryReady n mi mo input n 0 f

def FinishedWithin (regions : MemoryRegions) (n mi mo : Nat) (input : Nat → Nat → Word)
    (s : State) (bound : Nat) : Prop :=
  ∃ steps cycles, steps ≤ cycles ∧ cycles ≤ bound ∧ Finished regions n mi mo input s steps cycles

theorem finish_of {c steps cycles : Nat} {s m : State}
    (code : CodeAt c 3 haltInstr) (run : GuardedRuns regions image s m steps cycles)
    (pc : m.pc = word (4096 + 4 * c)) (mem : MemoryReady n mi mo input n 0 m) :
    Finished regions n mi mo input s (steps + 1 + 1) (cycles + 1 + 1) := by
  have f0 : fetch image m = some (.base (.ADDI .x5 .x0 1)) := by
    have := fetch_at code (t := 0) (by omega) (by simpa using pc)
    simpa [haltInstr] using this
  obtain ⟨m1, run1, w1⟩ := addi_spec (by decide) f0
  have pc1 : m1.pc = word (4096 + 4 * (c + 1)) := by
    rw [w1.pc, pc, word_add_four]; all_goals (congr 1 <;> omega)
  have f1 : fetch image m1 = some (.base (.ADDI .x10 .x0 0)) := by
    have := fetch_at code (t := 1) (by omega) pc1
    simpa [haltInstr] using this
  obtain ⟨m2, run2, w2⟩ := addi_spec (by decide) f1
  have pc2 : m2.pc = word (4096 + 4 * (c + 2)) := by
    rw [w2.pc, pc1, word_add_four]; all_goals (congr 1 <;> omega)
  have f2 : fetch image m2 = some (.base .ECALL) := by
    have := fetch_at code (t := 2) (by omega) pc2
    simpa [haltInstr] using this
  refine ⟨m2, (run.thenDo run1).thenDo run2, f2, ?_, ?_, ?_⟩
  · rw [w2.other .x5 (by decide), w1.dest]
    show (0 : Word) + signExtend12 1 = 1
    decide
  · rw [w2.dest]
    show (0 : Word) + signExtend12 0 = 0
    decide
  · exact mem.congr (fun a => by rw [w2.mem, w1.mem])

/-- A layout copied by a flat one-row loop. -/
theorem flat_case {c : Nat} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions) (hc : c ≤ 1000)
    (loopCode : CodeAt c (loopLen mi mo 1) (loopInstr mi mo 1 .x15))
    (haltCode : CodeAt (c + loopLen mi mo 1) 3 haltInstr)
    (pc : s.pc = word (4096 + 4 * c))
    (x6 : s.getReg .x6 = word (8 * (n * mi)))
    (x10 : s.getReg .x10 = word (source n mi 0 0))
    (x11 : s.getReg .x11 = word (destination n mi mo 0 0))
    (x15 : s.getReg .x15 = word (destination n mi mo n 0))
    (mem : MemoryReady n mi mo input 0 0 s) :
    FinishedWithin regions n mi mo input s (1 + (rowLen mi mo + 2) * n + 2) := by
  have himax := sizes.imax
  have homax := sizes.omax
  obtain ⟨f, run, pcf, -, -, -, memf⟩ := loop_run (U := 1) (q := n) (rb := 0) (er := .x15)
    sizes access (by omega) (by omega) (by unfold rowLen; omega) hc (by decide) (by decide)
    (by decide) loopCode (by omega) pc x6 x10 x11 (by simpa using x15) mem
  have fin := finish_of haltCode run pcf (by simpa using memf)
  refine ⟨_, _, ?_, ?_, fin⟩
  · omega
  · rw [Nat.one_mul]

/-- The `(5, 9)` layout: a 16-row main loop and a one-row tail loop. -/
theorem big_case {c : Nat} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions) (hc : c ≤ 500)
    (setupCode : CodeAt c 4 (bigSetup mo))
    (mainCode : CodeAt (c + 4) (loopLen mi mo 16) (loopInstr mi mo 16 .x17))
    (tailCode : CodeAt (c + 4 + loopLen mi mo 16) (loopLen mi mo 1) (loopInstr mi mo 1 .x15))
    (haltCode : CodeAt (c + 4 + loopLen mi mo 16 + loopLen mi mo 1) 3 haltInstr)
    (pc : s.pc = word (4096 + 4 * c))
    (x6 : s.getReg .x6 = word (8 * (n * mi)))
    (x10 : s.getReg .x10 = word (source n mi 0 0))
    (x11 : s.getReg .x11 = word (destination n mi mo 0 0))
    (x12 : s.getReg .x12 = word n)
    (x15 : s.getReg .x15 = word (destination n mi mo n 0))
    (mem : MemoryReady n mi mo input 0 0 s) :
    FinishedWithin regions n mi mo input s
      (4 + 1 + (1 + (16 * rowLen mi mo + 2) * (n / 16)) +
        (1 + (rowLen mi mo + 2) * (n - 16 * (n / 16))) + 2) := by
  have himax := sizes.imax
  have homax := sizes.omax
  have hn := sizes.nmax
  -- setup: x17 := x11 + 128 * mo * (n / 16)
  have fS0 : fetch image s = some (.base (.SRLI .x17 .x12 4)) := by
    have := fetch_at setupCode (t := 0) (by omega) (by simpa using pc)
    simpa [bigSetup] using this
  obtain ⟨s1, run1, w1⟩ := srli_spec (by decide) fS0
  have pc1 : s1.pc = word (4096 + 4 * (c + 1)) := by
    rw [w1.pc, pc, word_add_four]; all_goals (congr 1 <;> omega)
  have fS1 : fetch image s1 = some (.base (.ADDI .x18 .x0 (BitVec.ofNat 12 (128 * mo)))) := by
    have := fetch_at setupCode (t := 1) (by omega) pc1
    simpa [bigSetup] using this
  obtain ⟨s2, run2, w2⟩ := addi_spec (by decide) fS1
  have pc2 : s2.pc = word (4096 + 4 * (c + 2)) := by
    rw [w2.pc, pc1, word_add_four]; all_goals (congr 1 <;> omega)
  have fS2 : fetch image s2 = some (.base (.MUL .x18 .x17 .x18)) := by
    have := fetch_at setupCode (t := 2) (by omega) pc2
    simpa [bigSetup] using this
  obtain ⟨s3, run3, w3⟩ := mul_spec (by decide) fS2
  have pc3 : s3.pc = word (4096 + 4 * (c + 3)) := by
    rw [w3.pc, pc2, word_add_four]; all_goals (congr 1 <;> omega)
  have fS3 : fetch image s3 = some (.base (.ADD .x17 .x11 .x18)) := by
    have := fetch_at setupCode (t := 3) (by omega) pc3
    simpa [bigSetup] using this
  obtain ⟨s4, run4, w4⟩ := add_spec (by decide) fS3
  have pc4 : s4.pc = word (4096 + 4 * (c + 4)) := by
    rw [w4.pc, pc3, word_add_four]; all_goals (congr 1 <;> omega)
  have x17s1 : s1.getReg .x17 = word (n / 16) := by
    rw [w1.dest, x12]; exact word_shr4 n (by omega)
  have x18s2 : s2.getReg .x18 = word (128 * mo) := by
    rw [w2.dest, signExtend12_ofNat _ (by omega)]
    show (0 : Word) + word (128 * mo) = _
    simp
  have x17s2 : s2.getReg .x17 = word (n / 16) := by
    rw [w2.other .x17 (by decide), x17s1]
  have x18s3 : s3.getReg .x18 = word (n / 16 * (128 * mo)) := by
    rw [w3.dest, x17s2, x18s2, word_mul]
  have x11s3 : s3.getReg .x11 = word (destination n mi mo 0 0) := by
    rw [w3.other .x11 (by decide), w2.other .x11 (by decide), w1.other .x11 (by decide), x11]
  have x17s4 : s4.getReg .x17 = word (destination n mi mo (0 + 16 * (n / 16)) 0) := by
    rw [w4.dest, x11s3, x18s3, word_add_word, destination_shift n mi mo 0 (16 * (n / 16)) 0]
    congr 1; ring
  have mem4 : MemoryReady n mi mo input 0 0 s4 :=
    mem.congr (fun a => by rw [w4.mem a, w3.mem a, w2.mem a, w1.mem a])
  have keep (x : Reg) (h17 : x ≠ .x17) (h18 : x ≠ .x18) : s4.getReg x = s.getReg x := by
    rw [w4.other x h17, w3.other x h18, w2.other x h18, w1.other x h17]
  -- main loop over blocks of sixteen rows
  obtain ⟨f1, runL1, pcf1, x10f1, x11f1, framef1, memf1⟩ :=
    loop_run (g := c + 4) (rb := 0) (U := 16) (q := n / 16) (er := .x17) sizes access
      (by omega) (by omega) (by unfold rowLen; omega) (by omega) (by decide) (by decide)
      (by decide) mainCode (by omega) pc4
      (by rw [keep .x6 (by decide) (by decide), x6])
      (by rw [keep .x10 (by decide) (by decide), x10])
      (by rw [keep .x11 (by decide) (by decide), x11]) x17s4 mem4
  -- one-row tail loop
  have e : 0 + 16 * (n / 16) + 1 * (n - 16 * (n / 16)) = n := by omega
  obtain ⟨f2, runL2, pcf2, -, -, -, memf2⟩ :=
    loop_run (g := c + 4 + loopLen mi mo 16) (rb := 0 + 16 * (n / 16)) (U := 1)
      (q := n - 16 * (n / 16)) (er := .x15) sizes access
      (by omega) (by omega) (by unfold rowLen; omega) (by unfold loopLen rowLen; omega) (by decide)
      (by decide) (by decide) tailCode (by omega) pcf1
      (by rw [framef1 .x6 (by decide) (by decide) (by decide),
        keep .x6 (by decide) (by decide), x6])
      x10f1 x11f1
      (by rw [e, framef1 .x15 (by decide) (by decide) (by decide),
        keep .x15 (by decide) (by decide), x15])
      memf1
  rw [e] at memf2
  have fin := finish_of haltCode (((run1.thenDo run2).thenDo run3).thenDo run4 |>.thenDo runL1 |>.thenDo runL2)
    pcf2 memf2
  refine ⟨_, _, ?_, ?_, fin⟩
  · omega
  · simp only [Nat.one_mul]
    omega

end Case

end HermiteSVP.Unrolled
