import Submission.Loops

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

section Loop

variable {n mi mo : Nat} {input : Nat → Nat → Word} {regions : MemoryRegions}

theorem loop_row_code {g U : Nat} {er : Reg}
    (code : CodeAt g (loopLen mi mo U) (loopInstr mi mo U er)) {u : Nat} (hu : u < U) :
    CodeAt (g + 1 + u * rowLen mi mo) (rowLen mi mo) (rowInstr mi mo (8 * mo * u)) := by
  intro t ht
  have R0 : 0 < rowLen mi mo := by unfold rowLen; omega
  have h1 : u * rowLen mi mo + rowLen mi mo ≤ U * rowLen mi mo := by
    have := Nat.mul_le_mul_right (rowLen mi mo) (Nat.succ_le_of_lt hu)
    rwa [Nat.succ_mul] at this
  have hlen : 1 + u * rowLen mi mo + t < loopLen mi mo U := by
    unfold loopLen; omega
  have h := code (1 + u * rowLen mi mo + t) hlen
  rw [show g + (1 + u * rowLen mi mo + t) = g + 1 + u * rowLen mi mo + t by omega] at h
  have hne : ¬ (1 + u * rowLen mi mo + t = 0) := by omega
  have hle : 1 + u * rowLen mi mo + t ≤ U * rowLen mi mo := by omega
  have hdiv : (1 + u * rowLen mi mo + t - 1) / rowLen mi mo = u := by
    rw [show 1 + u * rowLen mi mo + t - 1 = t + u * rowLen mi mo by omega,
      Nat.add_mul_div_right _ _ R0, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmod : (1 + u * rowLen mi mo + t - 1) % rowLen mi mo = t := by
    rw [show 1 + u * rowLen mi mo + t - 1 = t + u * rowLen mi mo by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  simp only [loopInstr, if_neg hne, if_pos hle, hdiv, hmod] at h
  exact h

/-- The rows of one loop block, run one after the other. -/
theorem rows_run {g rb U : Nat} {er : Reg} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions)
    (hU : 8 * mo * U ≤ 2048)
    (code : CodeAt g (loopLen mi mo U) (loopInstr mi mo U er)) (hrb : rb + U ≤ n)
    (pc : s.pc = word (4096 + 4 * (g + 1)))
    (x6 : s.getReg .x6 = word (8 * (n * mi)))
    (x10 : s.getReg .x10 = word (source n mi rb 0))
    (x11 : s.getReg .x11 = word (destination n mi mo rb 0))
    (mem : MemoryReady n mi mo input rb 0 s) :
    ∀ u, u ≤ U → ∃ f, GuardedRuns regions image s f (u * rowLen mi mo) (u * rowLen mi mo) ∧
      f.pc = word (4096 + 4 * (g + 1 + u * rowLen mi mo)) ∧
      f.getReg .x10 = word (source n mi (rb + u) 0) ∧
      (∀ x, x ≠ .x9 → x ≠ .x10 → f.getReg x = s.getReg x) ∧
      MemoryReady n mi mo input (rb + u) 0 f := by
  intro u
  induction u with
  | zero =>
    intro _
    exact ⟨s, by simpa using GuardedRuns.zero regions image s, by simpa using pc,
      by simpa using x10, fun _ _ _ => rfl, by simpa using mem⟩
  | succ u ih =>
    intro hu
    obtain ⟨m, run, pcm, x10m, frame, memm⟩ := ih (by omega)
    have hmul : 8 * mo * u + 8 * mo ≤ 2048 := by
      have := Nat.mul_le_mul_left (8 * mo) (show u + 1 ≤ U by omega)
      rw [Nat.mul_succ] at this
      omega
    obtain ⟨f, runf, pcf, x10f, framef, memf⟩ :=
      row_run (b := g + 1 + u * rowLen mi mo) (base := rb) (r := u) (off := 8 * mo * u)
        sizes access rfl (by omega) rfl hmul (loop_row_code code (by omega)) pcm
        (by rw [frame .x6 (by decide) (by decide), x6])
        x10m (by rw [frame .x11 (by decide) (by decide), x11]) memm
    refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
    · have h := run.thenDo runf
      rwa [show u * rowLen mi mo + rowLen mi mo = (u + 1) * rowLen mi mo by ring] at h
    · rw [pcf]; congr 1; ring
    · exact x10f
    · intro x h9 h10
      rw [framef x h9 h10, frame x h9 h10]
    · exact memf

/-- One block: `U` rows and the output-pointer advance. -/
theorem block_run {g rb U : Nat} {er : Reg} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions)
    (hU : 8 * mo * U < 2048)
    (code : CodeAt g (loopLen mi mo U) (loopInstr mi mo U er)) (hrb : rb + U ≤ n)
    (pc : s.pc = word (4096 + 4 * (g + 1)))
    (x6 : s.getReg .x6 = word (8 * (n * mi)))
    (x10 : s.getReg .x10 = word (source n mi rb 0))
    (x11 : s.getReg .x11 = word (destination n mi mo rb 0))
    (mem : MemoryReady n mi mo input rb 0 s) :
    ∃ f, GuardedRuns regions image s f (U * rowLen mi mo + 1) (U * rowLen mi mo + 1) ∧
      f.pc = word (4096 + 4 * (g + (U * rowLen mi mo + 2))) ∧
      f.getReg .x10 = word (source n mi (rb + U) 0) ∧
      f.getReg .x11 = word (destination n mi mo (rb + U) 0) ∧
      (∀ x, x ≠ .x9 → x ≠ .x10 → x ≠ .x11 → f.getReg x = s.getReg x) ∧
      MemoryReady n mi mo input (rb + U) 0 f := by
  obtain ⟨m, run, pcm, x10m, frame, memm⟩ :=
    rows_run sizes access hU.le code hrb pc x6 x10 x11 mem U le_rfl
  have fetchA : fetch image m = some (.base (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * U)))) := by
    rw [← loopInstr_addi mi mo U er]
    exact fetch_at code (by unfold loopLen; omega) (t := U * rowLen mi mo + 1)
      (by rw [pcm]; all_goals (congr 1 <;> omega))
  obtain ⟨f, runA, wA⟩ := addi_spec (by decide) fetchA
  have x11m : m.getReg .x11 = word (destination n mi mo rb 0) := by
    rw [frame .x11 (by decide) (by decide), x11]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact run.thenDo runA
  · rw [wA.pc, pcm, word_add_four]; all_goals (congr 1 <;> omega)
  · rw [wA.other .x10 (by decide)]; exact x10m
  · rw [wA.dest, x11m, word_add_signExtend12 _ _ hU, destination_shift]
    all_goals (congr 1 <;> omega)
  · intro x h9 h10 h11
    rw [wA.other x h11, frame x h9 h10]
  · exact memm.congr wA.mem

/-- One iteration of a loop: a block and the back branch. -/
theorem iter_run {g rb rend U : Nat} {er : Reg} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions)
    (hU : 8 * mo * U < 2048) (hUR : U * rowLen mi mo + 3 ≤ 1000) (hg : g ≤ 1000)
    (hx9 : er ≠ .x9) (hx10 : er ≠ .x10) (hx11 : er ≠ .x11)
    (code : CodeAt g (loopLen mi mo U) (loopInstr mi mo U er)) (hrb : rb + U ≤ n)
    (hrend : rend ≤ n)
    (pc : s.pc = word (4096 + 4 * (g + 1)))
    (x6 : s.getReg .x6 = word (8 * (n * mi)))
    (x10 : s.getReg .x10 = word (source n mi rb 0))
    (x11 : s.getReg .x11 = word (destination n mi mo rb 0))
    (ender : s.getReg er = word (destination n mi mo rend 0))
    (mem : MemoryReady n mi mo input rb 0 s) :
    ∃ f, GuardedRuns regions image s f (U * rowLen mi mo + 2) (U * rowLen mi mo + 2) ∧
      f.pc = (if rb + U = rend then word (4096 + 4 * (g + (U * rowLen mi mo + 3)))
        else word (4096 + 4 * (g + 1))) ∧
      f.getReg .x10 = word (source n mi (rb + U) 0) ∧
      f.getReg .x11 = word (destination n mi mo (rb + U) 0) ∧
      (∀ x, x ≠ .x9 → x ≠ .x10 → x ≠ .x11 → f.getReg x = s.getReg x) ∧
      MemoryReady n mi mo input (rb + U) 0 f := by
  obtain ⟨m, run, pcm, x10m, x11m, frame, memm⟩ :=
    block_run sizes access hU code hrb pc x6 x10 x11 mem
  have fetchB : fetch image m = some (.base (.BNE .x11 er
      (BitVec.ofInt 13 (-((4 * (U * rowLen mi mo + 1) : Nat) : Int))))) := by
    rw [← loopInstr_bne mi mo U er]
    exact fetch_at code (by unfold loopLen; omega) (t := U * rowLen mi mo + 2) pcm
  obtain ⟨f, runB, pcB, regB, memB⟩ := bne_spec fetchB
  have erm : m.getReg er = word (destination n mi mo rend 0) := by
    rw [frame er hx9 hx10 hx11, ender]
  refine ⟨f, run.thenDo runB, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pcB, x11m, erm, pcm]
    by_cases heq : rb + U = rend
    · rw [if_pos heq, if_pos (by rw [heq]), word_add_four]; all_goals (congr 1 <;> omega)
    · have ne : ¬ word (destination n mi mo (rb + U) 0) = word (destination n mi mo rend 0) := by
        rw [dest_eq_iff sizes (show rb + U ≤ n by omega) hrend]; exact heq
      rw [if_neg heq, if_neg ne, word_add_signExtend13_neg (4096 + 4 * (g + (U * rowLen mi mo + 2)))
        (4 * (U * rowLen mi mo + 1)) (by omega) (by omega) (by omega) (by omega)]
      all_goals (congr 1 <;> omega)
  · rw [regB, x10m]
  · rw [regB, x11m]
  · intro x h9 h10 h11
    rw [regB, frame x h9 h10 h11]
  · exact memm.congr memB

theorem loop_run {g rb U q : Nat} {er : Reg} {s : State}
    (sizes : Sizes n mi mo) (access : CopyAccess image n mi mo regions)
    (hUpos : 0 < U) (hU : 8 * mo * U < 2048) (hUR : U * rowLen mi mo + 3 ≤ 1000) (hg : g ≤ 1000)
    (hx9 : er ≠ .x9) (hx10 : er ≠ .x10) (hx11 : er ≠ .x11)
    (code : CodeAt g (loopLen mi mo U) (loopInstr mi mo U er)) (hq : rb + U * q ≤ n)
    (pc : s.pc = word (4096 + 4 * g))
    (x6 : s.getReg .x6 = word (8 * (n * mi)))
    (x10 : s.getReg .x10 = word (source n mi rb 0))
    (x11 : s.getReg .x11 = word (destination n mi mo rb 0))
    (ender : s.getReg er = word (destination n mi mo (rb + U * q) 0))
    (mem : MemoryReady n mi mo input rb 0 s) :
    ∃ f, GuardedRuns regions image s f (1 + (U * rowLen mi mo + 2) * q)
        (1 + (U * rowLen mi mo + 2) * q) ∧
      f.pc = word (4096 + 4 * (g + (U * rowLen mi mo + 3))) ∧
      f.getReg .x10 = word (source n mi (rb + U * q) 0) ∧
      f.getReg .x11 = word (destination n mi mo (rb + U * q) 0) ∧
      (∀ x, x ≠ .x9 → x ≠ .x10 → x ≠ .x11 → f.getReg x = s.getReg x) ∧
      MemoryReady n mi mo input (rb + U * q) 0 f := by
  have fetchG : fetch image s = some (.base (.BEQ .x11 er
      (BitVec.ofNat 13 (4 * (U * rowLen mi mo + 3))))) := by
    rw [← loopInstr_beq mi mo U er]
    exact fetch_at code (by unfold loopLen; omega) (t := 0) (by simpa using pc)
  obtain ⟨s1, runG, pcG, regG, memG⟩ := beq_spec fetchG
  have hcond : (word (destination n mi mo rb 0) = word (destination n mi mo (rb + U * q) 0)) ↔
      q = 0 := by
    rw [dest_eq_iff sizes (show rb ≤ n by omega) hq]
    constructor
    · intro h
      have : U * q = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h | h
      · omega
      · exact h
    · intro h; subst h; simp
  rcases Nat.eq_zero_or_pos q with hq0 | hqpos
  · subst hq0
    refine ⟨s1, by simpa using runG, ?_, ?_, ?_, ?_, ?_⟩
    · have hc : s.getReg .x11 = s.getReg er := by rw [x11, ender]; simp
      rw [pcG, if_pos hc, pc, word_add_signExtend13 (4096 + 4 * g)
        (4 * (U * rowLen mi mo + 3)) (by omega)]
      all_goals (congr 1 <;> omega)
    · rw [regG]; simpa using x10
    · rw [regG]; simpa using x11
    · intro x _ _ _; rw [regG]
    · simpa using mem.congr memG
  · have hne : ¬ s.getReg .x11 = s.getReg er := by
      rw [x11, ender]
      intro h
      have := hcond.mp h
      omega
    have pc1 : s1.pc = word (4096 + 4 * (g + 1)) := by
      rw [pcG, if_neg hne, pc, word_add_four]; all_goals (congr 1 <;> omega)
    have x6s : s1.getReg .x6 = word (8 * (n * mi)) := by rw [regG, x6]
    have x10s : s1.getReg .x10 = word (source n mi rb 0) := by rw [regG, x10]
    have x11s : s1.getReg .x11 = word (destination n mi mo rb 0) := by rw [regG, x11]
    have ens : s1.getReg er = word (destination n mi mo (rb + U * q) 0) := by rw [regG, ender]
    have mem1 : MemoryReady n mi mo input rb 0 s1 := mem.congr memG
    have claim : ∀ i, i ≤ q → ∃ f, GuardedRuns regions image s1 f ((U * rowLen mi mo + 2) * i)
        ((U * rowLen mi mo + 2) * i) ∧
        f.pc = (if i < q then word (4096 + 4 * (g + 1))
          else word (4096 + 4 * (g + (U * rowLen mi mo + 3)))) ∧
        f.getReg .x10 = word (source n mi (rb + U * i) 0) ∧
        f.getReg .x11 = word (destination n mi mo (rb + U * i) 0) ∧
        (∀ x, x ≠ .x9 → x ≠ .x10 → x ≠ .x11 → f.getReg x = s1.getReg x) ∧
        MemoryReady n mi mo input (rb + U * i) 0 f := by
      intro i
      induction i with
      | zero =>
        intro _
        exact ⟨s1, by simpa using GuardedRuns.zero regions image s1,
          by simp only [if_pos hqpos]; exact pc1, by simpa using x10s, by simpa using x11s,
          fun _ _ _ _ => rfl, by simpa using mem1⟩
      | succ i ih =>
        intro hi
        obtain ⟨m, runm, pcm, x10m, x11m, frame, memm⟩ := ih (by omega)
        have hlt : i < q := by omega
        have step := iter_run (g := g) (rb := rb + U * i) (rend := rb + U * q) (U := U)
          (er := er) sizes access hU hUR hg hx9 hx10 hx11 code
          (by have := Nat.mul_le_mul_left U (show i + 1 ≤ q by omega)
              rw [Nat.mul_succ] at this; omega)
          hq (by rw [pcm, if_pos hlt]) (by rw [frame .x6 (by decide) (by decide) (by decide), x6s])
          x10m x11m (by rw [frame er hx9 hx10 hx11, ens]) memm
        obtain ⟨f, runf, pcf, x10f, x11f, framef, memf⟩ := step
        have hmul : rb + U * i + U = rb + U * (i + 1) := by ring
        refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h := runm.thenDo runf
          rwa [show (U * rowLen mi mo + 2) * i + (U * rowLen mi mo + 2) =
            (U * rowLen mi mo + 2) * (i + 1) by ring] at h
        · rw [pcf, hmul]
          by_cases hlast : i + 1 < q
          · have hneq : rb + U * (i + 1) ≠ rb + U * q := by
              have := Nat.mul_lt_mul_of_pos_left hlast hUpos
              omega
            rw [if_pos hlast, if_neg hneq]
          · have heq : rb + U * (i + 1) = rb + U * q := by
              have : i + 1 = q := by omega
              rw [this]
            rw [if_neg hlast, if_pos heq]
        · rw [x10f, hmul]
        · rw [x11f, hmul]
        · intro x h9 h10 h11
          rw [framef x h9 h10 h11, frame x h9 h10 h11]
        · rw [← hmul]; exact memf
    obtain ⟨f, runf, pcf, x10f, x11f, framef, memf⟩ := claim q le_rfl
    refine ⟨f, ?_, ?_, x10f, x11f, ?_, memf⟩
    · exact runG.thenDo runf
    · rw [pcf, if_neg (lt_irrefl q)]
    · intro x h9 h10 h11
      rw [framef x h9 h10 h11, regG]

end Loop

end HermiteSVP.Unrolled
