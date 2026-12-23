import Submission.Loop

/-!
# The minimum search (indices 66–81)

After the scan the program walks the columns once more, recomputing each squared
length through the same subroutine and keeping the first shortest one. The index
it settles on is `bestIdx`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

/-- The first index achieving the least squared length among the first `c` columns. -/
def bestIdx (M : Nat → Nat → Int) (k : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => if colNorm M c k < colNorm M (bestIdx M k c) k then c else bestIdx M k c

/-- The running minimum; `-1` stands for "nothing seen yet". -/
def bestVal (M : Nat → Nat → Int) (k : Nat) (c : Nat) : Int :=
  if c = 0 then -1 else colNorm M (bestIdx M k c) k

theorem bestIdx_lt (M : Nat → Nat → Int) (k : Nat) : ∀ c, bestIdx M k (c + 1) < c + 1 := by
  intro c
  induction c with
  | zero =>
    show (if colNorm M 0 k < colNorm M (bestIdx M k 0) k then 0 else bestIdx M k 0) < 0 + 1
    split <;> simp [bestIdx]
  | succ c ih =>
    show (if colNorm M (c + 1) k < colNorm M (bestIdx M k (c + 1)) k
      then c + 1 else bestIdx M k (c + 1)) < c + 1 + 1
    split <;> omega

theorem bestIdx_lt' (M : Nat → Nat → Int) (k c : Nat) (hc : 0 < c) : bestIdx M k c < c := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  exact bestIdx_lt M k c'

theorem bestIdx_le_self (M : Nat → Nat → Int) (k c : Nat) :
    colNorm M (bestIdx M k (c + 1)) k ≤ colNorm M c k := by
  simp only [bestIdx]
  split
  · next _ => exact le_refl _
  · next h => omega

theorem bestIdx_le_prev (M : Nat → Nat → Int) (k c : Nat) :
    colNorm M (bestIdx M k (c + 1)) k ≤ colNorm M (bestIdx M k c) k := by
  simp only [bestIdx]
  split
  · next h => exact le_of_lt h
  · next _ => exact le_refl _

theorem bestIdx_min (M : Nat → Nat → Int) (k : Nat) :
    ∀ c c', c' < c → colNorm M (bestIdx M k c) k ≤ colNorm M c' k
  | 0, _, h => absurd h (by omega)
  | c + 1, c', h => by
    rcases Nat.lt_or_ge c' c with hlt | hge
    · exact le_trans (bestIdx_le_prev M k c) (bestIdx_min M k c c' hlt)
    · have : c' = c := by omega
      subst this
      exact bestIdx_le_self M k c'

theorem bestVal_nonneg (M : Nat → Nat → Int) (k c : Nat) (hc : 0 < c) :
    0 ≤ bestVal M k c := by
  simp only [bestVal, if_neg (by omega : ¬ c = 0)]
  exact colNorm_nonneg M _ k

theorem bestVal_le {N : Int} (M : Nat → Nat → Int) (k c : Nat)
    (hb : ∀ c', c' < k → colNorm M c' k ≤ N)
    (hc : 0 < c) (hck : c ≤ k) : bestVal M k c ≤ N := by
  simp only [bestVal, if_neg (by omega : ¬ c = 0)]
  have := bestIdx_lt' M k c hc
  exact hb _ (by omega)

/-- State at the head of the minimum-search loop. -/
structure AtMin (k ob c : Nat) (M : Nat → Nat → Int) (st : State) : Prop where
  pc : st.pc = word (4096 + 4 * 72)
  r6 : st.getReg .x6 = word ebase
  r7 : st.getReg .x7 = val (8 * (k : Int))
  r9 : st.getReg .x9 = val (8 : Int)
  r11 : st.getReg .x11 = word ob
  r12 : st.getReg .x12 = val (k : Int)
  r13 : st.getReg .x13 = val (8 * (c : Int))
  r16 : st.getReg .x16 = val 0
  r17 : st.getReg .x17 = val 0
  r24 : st.getReg .x24 = val 0
  r29 : st.getReg .x29 = val (bestVal M k c)
  r31 : st.getReg .x31 = val (8 * (bestIdx M k c : Int))
  hc : c < k
  mem : ∀ m c', m < k → c' < k → st.getMem (word (entryAddr k m c')) = val (M m c')

/-- State at the head of the output copy. -/
structure AtOut (k ob b : Nat) (M : Nat → Nat → Int) (st : State) : Prop where
  pc : st.pc = word (4096 + 4 * 82)
  r6 : st.getReg .x6 = word ebase
  r7 : st.getReg .x7 = val (8 * (k : Int))
  r11 : st.getReg .x11 = word ob
  r12 : st.getReg .x12 = val (k : Int)
  r31 : st.getReg .x31 = val (8 * (b : Int))
  hb : b < k
  mem : ∀ m c', m < k → c' < k → st.getMem (word (entryAddr k m c')) = val (M m c')

/-- Indices 66–71: initialise the search. -/
theorem min_setup {k ob : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State} (hk0 : 0 < k)
    (inv : AtTail 66 k ob M st) :
    ∃ f : State, RunsWithin regions image st f 6 6 ∧ AtMin k ob 0 M f := by
  set s1 : State := execInstrBr st (.ADDI .x13 .x0 0) with hs1
  set s2 : State := execInstrBr s1 (.ADDI .x31 .x0 0) with hs2
  set s3 : State := execInstrBr s2 (.ADDI .x29 .x0 (-1)) with hs3
  set s4 : State := execInstrBr s3 (.ADDI .x16 .x0 0) with hs4
  set s5 : State := execInstrBr s4 (.ADDI .x17 .x0 0) with hs5
  set s6 : State := execInstrBr s5 (.ADDI .x24 .x0 0) with hs6
  have c1 : WroteReg st s1 .x13 (st.getReg .x0 + signExtend12 0) := hs1
  have c2 : WroteReg s1 s2 .x31 (s1.getReg .x0 + signExtend12 0) := hs2
  have c3 : WroteReg s2 s3 .x29 (s2.getReg .x0 + signExtend12 (-1)) := hs3
  have c4 : WroteReg s3 s4 .x16 (s3.getReg .x0 + signExtend12 0) := hs4
  have c5 : WroteReg s4 s5 .x17 (s4.getReg .x0 + signExtend12 0) := hs5
  have c6 : WroteReg s5 s6 .x24 (s5.getReg .x0 + signExtend12 0) := hs6
  have o1 : s1.pc = word (4096 + 4 * 67) := by rw [c1.pc, inv.pc]; rfl
  have o2 : s2.pc = word (4096 + 4 * 68) := by rw [c2.pc, o1]; rfl
  have o3 : s3.pc = word (4096 + 4 * 69) := by rw [c3.pc, o2]; rfl
  have o4 : s4.pc = word (4096 + 4 * 70) := by rw [c4.pc, o3]; rfl
  have o5 : s5.pc = word (4096 + 4 * 71) := by rw [c5.pc, o4]; rfl
  have o6 : s6.pc = word (4096 + 4 * 72) := by rw [c6.pc, o5]; rfl
  refine ⟨s6, ?_, ?_⟩
  · have t1 : GuardedRuns regions image st s1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 66 (.base (.ADDI .x13 .x0 0))
        (by decide) inv.pc rfl) rfl rfl
    have t2 : GuardedRuns regions image s1 s2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s1 67 (.base (.ADDI .x31 .x0 0))
        (by decide) o1 rfl) rfl rfl
    have t3 : GuardedRuns regions image s2 s3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s2 68 (.base (.ADDI .x29 .x0 (-1)))
        (by decide) o2 rfl) rfl rfl
    have t4 : GuardedRuns regions image s3 s4 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s3 69 (.base (.ADDI .x16 .x0 0))
        (by decide) o3 rfl) rfl rfl
    have t5 : GuardedRuns regions image s4 s5 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s4 70 (.base (.ADDI .x17 .x0 0))
        (by decide) o4 rfl) rfl rfl
    have t6 : GuardedRuns regions image s5 s6 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image s5 71 (.base (.ADDI .x24 .x0 0))
        (by decide) o5 rfl) rfl rfl
    exact RunsWithin.of (t1.thenDo (t2.thenDo (t3.thenDo (t4.thenDo (t5.thenDo t6)))))
      (by omega) (by omega)
  · exact
      { pc := o6
        r6 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.ne (by decide), c3.ne (by decide),
            c2.ne (by decide), c1.ne (by decide)]; exact inv.r6
        r7 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.ne (by decide), c3.ne (by decide),
            c2.ne (by decide), c1.ne (by decide)]; exact inv.r7
        r9 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.ne (by decide), c3.ne (by decide),
            c2.ne (by decide), c1.ne (by decide)]; exact inv.r9
        r11 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.ne (by decide), c3.ne (by decide),
            c2.ne (by decide), c1.ne (by decide)]; exact inv.r11
        r12 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.ne (by decide), c3.ne (by decide),
            c2.ne (by decide), c1.ne (by decide)]; exact inv.r12
        r13 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.ne (by decide), c3.ne (by decide),
            c2.ne (by decide), c1.eq (by decide), show st.getReg .x0 = 0 from rfl]
          rfl
        r16 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.eq (by decide),
            show s3.getReg .x0 = 0 from rfl]
          rfl
        r17 := by
          rw [c6.ne (by decide), c5.eq (by decide), show s4.getReg .x0 = 0 from rfl]
          rfl
        r24 := by
          rw [c6.eq (by decide), show s5.getReg .x0 = 0 from rfl]
          rfl
        r29 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.ne (by decide), c3.eq (by decide),
            show s2.getReg .x0 = 0 from rfl]
          rfl
        r31 := by
          rw [c6.ne (by decide), c5.ne (by decide), c4.ne (by decide), c3.ne (by decide),
            c2.eq (by decide), show s1.getReg .x0 = 0 from rfl]
          rfl
        hc := hk0
        mem := by
          intro m c' hm hc'
          rw [c6.mem, c5.mem, c4.mem, c3.mem, c2.mem, c1.mem]
          exact inv.mem m c' hm hc' }

/-- A signed `BLT` between two integer-valued registers. -/
theorem blt_val_step {regions : MemoryRegions} {st : State} {off : BitVec 13} {ra rb : Reg}
    {A B : Int} (hA : st.getReg ra = val A) (hB : st.getReg rb = val B)
    (hA1 : -4611686018427387904 ≤ A) (hA2 : A < 4611686018427387904)
    (hB1 : -4611686018427387904 ≤ B) (hB2 : B < 4611686018427387904)
    (hfetch : fetch image st = some (.base (.BLT ra rb off))) :
    ∃ f : State, GuardedRuns regions image st f 1 1 ∧
      (∀ rg, f.getReg rg = st.getReg rg) ∧
      (∀ x : BitVec 64, f.getMem x = st.getMem x) ∧
      f.pc = (if A < B then st.pc + signExtend13 off else st.pc + 4) := by
  have hcmp : BitVec.slt (st.getReg ra) (st.getReg rb) = decide (A < B) := by
    rw [hA, hB]
    exact slt_bridge (by rw [pow62]; omega) (by rw [pow62]; omega)
      (by rw [pow62]; omega) (by rw [pow62]; omega)
  refine ⟨execInstrBr st (.BLT ra rb off), GuardedRuns.ordinary hfetch rfl rfl, ?_, ?_, ?_⟩
  all_goals {
    by_cases hlt : A < B
    · have ht : BitVec.slt (st.getReg ra) (st.getReg rb) = true := by
        rw [hcmp]; simpa using hlt
      rw [show execInstrBr st (.BLT ra rb off) = st.setPC (st.pc + signExtend13 off) by
        show (if BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_pos ht]]
      first
        | (rw [if_pos hlt]; rfl)
        | (intro x; simp)
    · have hf : ¬ (BitVec.slt (st.getReg ra) (st.getReg rb) = true) := by
        rw [hcmp]; simp only [decide_eq_true_eq]; exact hlt
      rw [show execInstrBr st (.BLT ra rb off) = st.setPC (st.pc + 4) by
        show (if BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_neg hf]]
      first
        | (rw [if_neg hlt]; rfl)
        | (intro x; simp)
  }

theorem bestIdx_succ_zero (M : Nat → Nat → Int) (k : Nat) : bestIdx M k 1 = 0 := by
  show (if colNorm M 0 k < colNorm M (bestIdx M k 0) k then 0 else bestIdx M k 0) = 0
  split <;> rfl

theorem bestVal_succ_zero (M : Nat → Nat → Int) (k : Nat) :
    bestVal M k 1 = colNorm M 0 k := by
  simp only [bestVal, bestIdx_succ_zero]
  rfl

theorem bestVal_succ (M : Nat → Nat → Int) (k c : Nat) :
    bestVal M k (c + 1) = colNorm M (bestIdx M k (c + 1)) k := by
  simp only [bestVal, if_neg (Nat.succ_ne_zero c)]

theorem bestIdx_succ_take (M : Nat → Nat → Int) (k c : Nat)
    (h : colNorm M c k < colNorm M (bestIdx M k c) k) : bestIdx M k (c + 1) = c := by
  show (if colNorm M c k < colNorm M (bestIdx M k c) k then c else bestIdx M k c) = c
  rw [if_pos h]

theorem bestIdx_succ_keep (M : Nat → Nat → Int) (k c : Nat)
    (h : ¬ colNorm M c k < colNorm M (bestIdx M k c) k) :
    bestIdx M k (c + 1) = bestIdx M k c := by
  show (if colNorm M c k < colNorm M (bestIdx M k c) k then c else bestIdx M k c) = _
  rw [if_neg h]

/-- Indices 75–78: keep the candidate when it is strictly shorter. -/
theorem select_phase {k c : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (hbnd : ∀ c', c' < k → colNorm M c' k ≤ 51538821123) (hck : c < k)
    (hpc : st.pc = word (4096 + 4 * 75))
    (h13 : st.getReg .x13 = val (8 * (c : Int)))
    (h18 : st.getReg .x18 = val (colNorm M c k))
    (h29 : st.getReg .x29 = val (bestVal M k c))
    (h31 : st.getReg .x31 = val (8 * (bestIdx M k c : Int))) :
    ∃ f : State, RunsWithin regions image st f 4 4 ∧
      f.pc = word (4096 + 4 * 79) ∧
      (∀ rg, rg ≠ .x29 → rg ≠ .x31 → f.getReg rg = st.getReg rg) ∧
      (∀ x : BitVec 64, f.getMem x = st.getMem x) ∧
      f.getReg .x29 = val (bestVal M k (c + 1)) ∧
      f.getReg .x31 = val (8 * (bestIdx M k (c + 1) : Int)) := by
  have hcn := colNorm_nonneg M c k
  have hcb := hbnd c hck
  have hbn : -1 ≤ bestVal M k c := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [bestVal]
    · have := bestVal_nonneg M k c hc; omega
  have hbb : bestVal M k c ≤ 51538821123 := by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp [bestVal]
    · exact bestVal_le M k c hbnd hc (by omega)
  -- the two "take" instructions, shared by both taking paths
  have take_run : ∀ (u : State), u.pc = word (4096 + 4 * 77) →
      u.getReg .x18 = val (colNorm M c k) → u.getReg .x13 = val (8 * (c : Int)) →
      ∃ v : State, RunsWithin regions image u v 2 2 ∧ v.pc = word (4096 + 4 * 79) ∧
        (∀ rg, rg ≠ .x29 → rg ≠ .x31 → v.getReg rg = u.getReg rg) ∧
        (∀ x : BitVec 64, v.getMem x = u.getMem x) ∧
        v.getReg .x29 = val (colNorm M c k) ∧
        v.getReg .x31 = val (8 * (c : Int)) := by
    intro u hu h18u h13u
    set w1 : State := execInstrBr u (.ADD .x29 .x18 .x0) with hw1
    set w2 : State := execInstrBr w1 (.ADD .x31 .x13 .x0) with hw2
    have d1 : WroteReg u w1 .x29 (u.getReg .x18 + u.getReg .x0) := hw1
    have d2 : WroteReg w1 w2 .x31 (w1.getReg .x13 + w1.getReg .x0) := hw2
    have p1 : w1.pc = word (4096 + 4 * 78) := by rw [d1.pc, hu]; rfl
    have p2 : w2.pc = word (4096 + 4 * 79) := by rw [d2.pc, p1]; rfl
    refine ⟨w2, ?_, p2, ?_, ?_, ?_, ?_⟩
    · have t1 : GuardedRuns regions image u w1 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image u 77 (.base (.ADD .x29 .x18 .x0))
          (by decide) hu rfl) rfl rfl
      have t2 : GuardedRuns regions image w1 w2 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image w1 78 (.base (.ADD .x31 .x13 .x0))
          (by decide) p1 rfl) rfl rfl
      exact RunsWithin.of (t1.thenDo t2) (by omega) (by omega)
    · intro rg h29' h31'
      rw [d2.ne (Ne.symm h31'), d1.ne (Ne.symm h29')]
    · intro x; rw [d2.mem, d1.mem]
    · rw [d2.ne (by decide), d1.eq (by decide), h18u, show u.getReg .x0 = 0 from rfl]
      simp
    · rw [d2.eq (by decide), d1.ne (by decide), h13u, show w1.getReg .x0 = 0 from rfl]
      simp
  obtain ⟨f1, g1, pr1, pm1, q1⟩ :=
    blt_val_step (regions := regions) (A := bestVal M k c) (B := 0) h29
      (show st.getReg .x0 = val 0 from rfl) (by omega) (by omega) (by omega) (by omega)
      (fetch_of_code image st 75 (.base (.BLT .x29 .x0 8)) (by decide) hpc rfl)
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · -- first column: the running minimum is still `-1`, so take unconditionally
    subst hc0
    rw [if_pos (by simp [bestVal] : bestVal M k 0 < 0), hpc] at q1
    have q1' : f1.pc = word (4096 + 4 * 77) := by rw [q1]; rfl
    obtain ⟨v, gv, qv, prv, pmv, v29, v31⟩ :=
      take_run f1 q1' (by rw [pr1 .x18, h18])
        (by rw [pr1 .x13, h13])
    refine ⟨v, ((RunsWithin.of g1 le_rfl le_rfl).trans gv).mono (by omega) (by omega),
      qv, ?_, ?_, ?_, ?_⟩
    · intro rg h29' h31'; rw [prv rg h29' h31', pr1 rg]
    · intro x; rw [pmv, pm1]
    · rw [v29, bestVal_succ_zero]
    · rw [v31, bestIdx_succ_zero]
  · -- later columns: compare against the running minimum
    have hbn0 : ¬ (bestVal M k c < 0) := by
      have := bestVal_nonneg M k c hcpos; omega
    rw [if_neg hbn0, hpc] at q1
    have q1' : f1.pc = word (4096 + 4 * 76) := by rw [q1]; rfl
    have hbv : bestVal M k c = colNorm M (bestIdx M k c) k := by
      simp only [bestVal, if_neg (by omega : ¬ c = 0)]
    obtain ⟨f2, g2, pr2, pm2, q2⟩ :=
      bge_val_step (regions := regions) (A := colNorm M c k) (B := bestVal M k c)
        (by rw [pr1 .x18, h18])
        (by rw [pr1 .x29, h29])
        (by omega) (by omega) (by omega) (by omega)
        (fetch_of_code image f1 76 (.base (.BGE .x18 .x29 12)) (by decide) q1' rfl)
    by_cases himp : colNorm M c k < bestVal M k c
    · rw [if_pos himp, q1'] at q2
      have q2' : f2.pc = word (4096 + 4 * 77) := by rw [q2]; rfl
      obtain ⟨v, gv, qv, prv, pmv, v29, v31⟩ :=
        take_run f2 q2'
          (by rw [pr2 .x18, pr1 .x18, h18])
          (by rw [pr2 .x13, pr1 .x13, h13])
      refine ⟨v, (((RunsWithin.of g1 le_rfl le_rfl).trans
        (RunsWithin.of g2 le_rfl le_rfl)).trans gv).mono (by omega) (by omega),
        qv, ?_, ?_, ?_, ?_⟩
      · intro rg h29' h31'; rw [prv rg h29' h31', pr2 rg, pr1 rg]
      · intro x; rw [pmv, pm2, pm1]
      · rw [v29, bestVal_succ, bestIdx_succ_take M k c (by rw [← hbv]; exact himp)]
      · rw [v31, bestIdx_succ_take M k c (by rw [← hbv]; exact himp)]
    · rw [if_neg himp, q1'] at q2
      refine ⟨f2, ((RunsWithin.of g1 le_rfl le_rfl).trans
        (RunsWithin.of g2 le_rfl le_rfl)).mono (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
      · rw [q2]; rfl
      · intro rg h29' h31'; rw [pr2 rg, pr1 rg]
      · intro x; rw [pm2, pm1]
      · rw [pr2 .x29, pr1 .x29, h29, bestVal_succ,
          bestIdx_succ_keep M k c (by rw [← hbv]; exact himp), ← hbv]
      · rw [pr2 .x31, pr1 .x31, h31,
          bestIdx_succ_keep M k c (by rw [← hbv]; exact himp)]

theorem val_mul (A B : Int) : (val A * val B : BitVec 64) = val (A * B) := by
  rw [← BitVec.ofInt_mul]

theorem addi_eight (d : Int) : (val d + signExtend12 8 : BitVec 64) = val (d + 8) := by
  rw [show (signExtend12 8 : BitVec 64) = val 8 by decide, ← BitVec.ofInt_add]

/-- Indices 72–81: one step of the minimum search. -/
theorem min_body {p k S a b ob c : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S a b)
    (hbnd : ∀ c', c' < k → colNorm M c' k ≤ 51538821123)
    (inv : AtMin k ob c M st) :
    ∃ f : State, RunsWithin regions image st f 62 72 ∧
      ((c + 1 < k ∧ AtMin k ob (c + 1) M f) ∨
        (c + 1 = k ∧ AtOut k ob (bestIdx M k k) M f)) := by
  set a1 : State := execInstrBr st (.ADD .x14 .x13 .x0) with ha1
  set a2 : State := execInstrBr a1 (.ADD .x15 .x13 .x0) with ha2
  set a3 : State := execInstrBr a2 (.JAL .x1 (-272)) with ha3
  have c1 : WroteReg st a1 .x14 (st.getReg .x13 + st.getReg .x0) := ha1
  have c2 : WroteReg a1 a2 .x15 (a1.getReg .x13 + a1.getReg .x0) := ha2
  have c3 : WroteJump a2 a3 .x1 (a2.pc + 4) (a2.pc + signExtend21 (-272)) := ha3
  have o1 : a1.pc = word (4096 + 4 * 73) := by rw [c1.pc, inv.pc]; rfl
  have o2 : a2.pc = word (4096 + 4 * 74) := by rw [c2.pc, o1]; rfl
  have o3 : a3.pc = word (4096 + 4 * 6) := by rw [c3.pc, o2]; rfl
  have oret : a2.pc + 4 = word (4096 + 4 * 75) := by rw [o2]; rfl
  have kp : ∀ rg, rg ≠ .x14 → rg ≠ .x15 → rg ≠ .x1 → a3.getReg rg = st.getReg rg := by
    intro rg h14 h15 h1
    rw [c3.ne (Ne.symm h1), c2.ne (Ne.symm h15), c1.ne (Ne.symm h14)]
  have mp : ∀ x : BitVec 64, a3.getMem x = st.getMem x := by
    intro x; rw [c3.mem, c2.mem, c1.mem]
  have g14 : a3.getReg .x14 = val (8 * (c : Int)) := by
    rw [c3.ne (by decide), c2.ne (by decide), c1.eq (by decide), inv.r13,
      show st.getReg .x0 = 0 from rfl]
    simp
  have g15 : a3.getReg .x15 = val (8 * (c : Int)) := by
    rw [c3.ne (by decide), c2.eq (by decide), c1.ne (by decide), inv.r13,
      show a1.getReg .x0 = 0 from rfl]
    simp
  have g1 : a3.getReg .x1 = word (4096 + 4 * 75) := by rw [c3.eq (by decide), oret]
  have cfg : NormCfg p k S a b regions a3.getReg 0 0 0 c c c :=
    { hp := hp, hk0 := hk0, hk := hk, hreg := hreg
      hr := inv.hc, hs := inv.hc, ht := inv.hc
      hfl := Or.inl rfl
      hsr := fun h => absurd rfl h
      htr := fun h => absurd rfl h
      v6 := (kp .x6 (by decide) (by decide) (by decide)).trans inv.r6
      v7 := (kp .x7 (by decide) (by decide) (by decide)).trans inv.r7
      v12 := (kp .x12 (by decide) (by decide) (by decide)).trans inv.r12
      v13 := (kp .x13 (by decide) (by decide) (by decide)).trans inv.r13
      v14 := g14, v15 := g15
      v16 := (kp .x16 (by decide) (by decide) (by decide)).trans inv.r16
      v17 := (kp .x17 (by decide) (by decide) (by decide)).trans inv.r17
      v24 := (kp .x24 (by decide) (by decide) (by decide)).trans inv.r24 }
  obtain ⟨f0, gf0, qf0, prf0, x18f, memf0⟩ :=
    norm_call cfg 75 a3 o3 (fun rg _ => rfl)
      (by intro m c' hm hc'; rw [mp, inv.mem m c' hm hc']) g1 (by decide)
  obtain ⟨f1, gf1, qf1, prf1, pmf1, s29, s31⟩ :=
    select_phase (regions := regions) hbnd inv.hc qf0
      (by rw [prf0 .x13 (normSafe_of_decide _ (by decide)),
        kp .x13 (by decide) (by decide) (by decide), inv.r13])
      (by rw [x18f, normAcc_zero])
      (by rw [prf0 .x29 (normSafe_of_decide _ (by decide)),
        kp .x29 (by decide) (by decide) (by decide), inv.r29])
      (by rw [prf0 .x31 (normSafe_of_decide _ (by decide)),
        kp .x31 (by decide) (by decide) (by decide), inv.r31])
  set b1 : State := execInstrBr f1 (.ADDI .x13 .x13 8) with hb1
  set b2 : State := execInstrBr b1 (.MUL .x30 .x12 .x9) with hb2
  have e1 : WroteReg f1 b1 .x13 (f1.getReg .x13 + signExtend12 8) := hb1
  have e2 : WroteReg b1 b2 .x30 (b1.getReg .x12 * b1.getReg .x9) := hb2
  have p1 : b1.pc = word (4096 + 4 * 80) := by rw [e1.pc, qf1]; rfl
  have p2 : b2.pc = word (4096 + 4 * 81) := by rw [e2.pc, p1]; rfl
  have keepall : ∀ rg, rg ≠ .x13 → rg ≠ .x14 → rg ≠ .x15 → rg ≠ .x1 → rg ≠ .x29 →
      rg ≠ .x31 → rg ≠ .x30 → NormSafe rg → b2.getReg rg = st.getReg rg := by
    intro rg q13 q14 q15 q1 q29 q31 q30 qns
    rw [e2.ne (Ne.symm q30), e1.ne (Ne.symm q13), prf1 rg q29 q31,
      prf0 rg qns, kp rg q14 q15 q1]
  have memall : ∀ m c', m < k → c' < k →
      b2.getMem (word (entryAddr k m c')) = val (M m c') := by
    intro m c' hm hc'
    rw [e2.mem, e1.mem, pmf1, memf0 m c' hm hc', normMem_flag_zero]
  have q13 : b2.getReg .x13 = val (8 * ((c + 1 : Nat) : Int)) := by
    rw [e2.ne (by decide), e1.eq (by decide), prf1 .x13 (by decide) (by decide),
      prf0 .x13 (normSafe_of_decide _ (by decide)),
      kp .x13 (by decide) (by decide) (by decide), inv.r13, addi_eight]
    congr 1
    all_goals (push_cast; try ring)
  have q30 : b2.getReg .x30 = val (8 * (k : Int)) := by
    rw [e2.eq (by decide), e1.ne (by decide), e1.ne (by decide),
      prf1 .x12 (by decide) (by decide), prf1 .x9 (by decide) (by decide),
      prf0 .x12 (normSafe_of_decide _ (by decide)),
      prf0 .x9 (normSafe_of_decide _ (by decide)),
      kp .x12 (by decide) (by decide) (by decide),
      kp .x9 (by decide) (by decide) (by decide), inv.r12, inv.r9, val_mul]
    congr 1
    all_goals ring
  have q29 : b2.getReg .x29 = val (bestVal M k (c + 1)) := by
    rw [e2.ne (by decide), e1.ne (by decide), s29]
  have q31 : b2.getReg .x31 = val (8 * (bestIdx M k (c + 1) : Int)) := by
    rw [e2.ne (by decide), e1.ne (by decide), s31]
  have hc3 : c + 1 ≤ 3 := by have := inv.hc; omega
  obtain ⟨f2, gf2, prf2, pmf2, qf2⟩ :=
    blt_val_step (regions := regions) (A := 8 * ((c + 1 : Nat) : Int)) (B := 8 * (k : Int))
      q13 q30 (by omega) (by omega) (by omega) (by omega)
      (fetch_of_code image b2 81 (.base (.BLT .x13 .x30 (-36))) (by decide) p2 rfl)
  have hpre : RunsWithin regions image st b2 61 71 := by
    have t1 : GuardedRuns regions image st a1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 72 (.base (.ADD .x14 .x13 .x0))
        (by decide) inv.pc rfl) rfl rfl
    have t2 : GuardedRuns regions image a1 a2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a1 73 (.base (.ADD .x15 .x13 .x0))
        (by decide) o1 rfl) rfl rfl
    have t3 : GuardedRuns regions image a2 a3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a2 74 (.base (.JAL .x1 (-272)))
        (by decide) o2 rfl) rfl rfl
    have t4 : GuardedRuns regions image f1 b1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image f1 79 (.base (.ADDI .x13 .x13 8))
        (by decide) qf1 rfl) rfl rfl
    have t5 : GuardedRuns regions image b1 b2 1 2 :=
      GuardedRuns.ordinary (fetch_of_code image b1 80 (.base (.MUL .x30 .x12 .x9))
        (by decide) p1 rfl) rfl rfl
    have hnb0 : nb (0 : Int) = 0 := by simp [nb]
    have hs1 : k * (16 + nb (0 : Int)) ≤ 48 := by
      rw [hnb0]; simpa using Nat.mul_le_mul_right 16 hk
    have hs2 : k * (19 + nb (0 : Int)) ≤ 57 := by
      rw [hnb0]; simpa using Nat.mul_le_mul_right 19 hk
    exact ((((RunsWithin.of (t1.thenDo (t2.thenDo t3)) le_rfl le_rfl).trans
      (RunsWithin.of gf0 le_rfl le_rfl)).trans gf1).trans
      (RunsWithin.of (t4.thenDo t5) le_rfl le_rfl)).mono (by omega) (by omega)
  have hrun : RunsWithin regions image st f2 62 72 :=
    (hpre.trans (RunsWithin.of gf2 le_rfl le_rfl)).mono (by omega) (by omega)
  by_cases hck : c + 1 < k
  · rw [if_pos (by push_cast; omega), p2] at qf2
    refine ⟨f2, hrun, Or.inl ⟨hck, ?_⟩⟩
    exact
      { pc := by rw [qf2]; rfl
        r6 := by rw [prf2 .x6, keepall .x6 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r6]
        r7 := by rw [prf2 .x7, keepall .x7 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r7]
        r9 := by rw [prf2 .x9, keepall .x9 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r9]
        r11 := by rw [prf2 .x11, keepall .x11 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r11]
        r12 := by rw [prf2 .x12, keepall .x12 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r12]
        r13 := by rw [prf2 .x13, q13]
        r16 := by rw [prf2 .x16, keepall .x16 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r16]
        r17 := by rw [prf2 .x17, keepall .x17 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r17]
        r24 := by rw [prf2 .x24, keepall .x24 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r24]
        r29 := by rw [prf2 .x29, q29]
        r31 := by rw [prf2 .x31, q31]
        hc := hck
        mem := by intro m c' hm hc'; rw [pmf2, memall m c' hm hc'] }
  · have hceq : c + 1 = k := by have := inv.hc; omega
    rw [if_neg (by push_cast; omega), p2] at qf2
    refine ⟨f2, hrun, Or.inr ⟨hceq, ?_⟩⟩
    exact
      { pc := by rw [qf2]; rfl
        r6 := by rw [prf2 .x6, keepall .x6 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r6]
        r7 := by rw [prf2 .x7, keepall .x7 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r7]
        r11 := by rw [prf2 .x11, keepall .x11 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r11]
        r12 := by rw [prf2 .x12, keepall .x12 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (normSafe_of_decide _ (by decide)), inv.r12]
        r31 := by rw [prf2 .x31, q31, hceq]
        hb := bestIdx_lt' M k k hk0
        mem := by intro m c' hm hc'; rw [pmf2, memall m c' hm hc'] }

/-- Indices 72–81 iterated: the search ends at the shortest column. -/
theorem min_loop {p k S a b ob : Nat} {regions : MemoryRegions} {M : Nat → Nat → Int}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S a b)
    (hbnd : ∀ c', c' < k → colNorm M c' k ≤ 51538821123) :
    ∀ (mu c : Nat) (st : State), k ≤ c + mu → AtMin k ob c M st →
      ∃ f : State, RunsWithin regions image st f (mu * 62) (mu * 72) ∧
        AtOut k ob (bestIdx M k k) M f := by
  intro mu
  induction mu with
  | zero => intro c st hmu inv; exact absurd inv.hc (by omega)
  | succ mu ih =>
    intro c st hmu inv
    obtain ⟨f, gf, hcase⟩ := min_body hp hk0 hk hreg hbnd inv
    rcases hcase with ⟨hlt, inv'⟩ | ⟨heq, out⟩
    · obtain ⟨g, gg, outg⟩ := ih (c + 1) f (by omega) inv'
      exact ⟨g, (gf.trans gg).mono (by ring_nf; omega) (by ring_nf; omega), outg⟩
    · exact ⟨f, gf.mono (by omega) (by omega), out⟩

/-! ## The output buffer -/

/-- Byte address of output word `m`. -/
def outAddr (ob m : Nat) : Nat := ob + 8 * m

theorem outputLimbs_one {p : Nat} (hp : p ≤ 4) : outputLimbs p gNum gDen = 1 := by
  interval_cases p <;> decide

theorem out_lt {p k m : Nat} (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k) :
    outAddr (riscvDimensionOutputBase p k) m < 2 ^ 64 := by
  have hil : inputLimbs p = 1 := by interval_cases p <;> decide
  have : k * k ≤ 9 := Nat.mul_le_mul hk hk
  simp only [outAddr, riscvDimensionOutputBase, inputBytes, hil, DIMENSION_INPUT_BASE]
  omega

theorem out_accessValid {p k m : Nat} (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k) :
    accessValid (word (outAddr (riscvDimensionOutputBase p k) m)) 8 = true := by
  have hil : inputLimbs p = 1 := by interval_cases p <;> decide
  have hkk : k * k ≤ 9 := Nat.mul_le_mul hk hk
  have hlt := out_lt hp hk hm
  have hmod : outAddr (riscvDimensionOutputBase p k) m % 8 = 0 := by
    simp only [outAddr, riscvDimensionOutputBase, inputBytes, hil, DIMENSION_INPUT_BASE]
    omega
  simp only [accessValid, rangeValid, MEMORY_BYTES, toNat_word hlt, hmod,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, trivial⟩

theorem out_permits {p k m S : Nat} {regions : MemoryRegions} (store : Bool)
    (hreg : regions = dimensionRegions p k image S gNum gDen)
    (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k) :
    regions.permits image
      (word (outAddr (riscvDimensionOutputBase p k) m)).toNat 8 store = true := by
  have hol := outputLimbs_one hp
  have hlt := out_lt hp hk hm
  have hin : regionContains (riscvDimensionOutputBase p k, outputBytes p k gNum gDen)
      (outAddr (riscvDimensionOutputBase p k) m) 8 = true := by
    simp only [regionContains, outputBytes, hol, outAddr, decide_eq_true_eq]
    omega
  rw [toNat_word hlt, hreg]
  simp [MemoryRegions.permits, dimensionRegions, hin]

theorem out_ne_entry {p k m m' c : Nat} (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k)
    (hm' : m' < k) (hc : c < k) :
    (word (outAddr (riscvDimensionOutputBase p k) m) : BitVec 64)
      ≠ word (entryAddr k m' c) := by
  have hil : inputLimbs p = 1 := by interval_cases p <;> decide
  have hlt := out_lt hp hk hm
  have hlt' := entryAddr_lt k m' c hk hm' hc
  have hmk : m' * k + c < k * k := by
    have : m' * k + c < m' * k + k := by omega
    calc m' * k + c < (m' + 1) * k := by rw [Nat.succ_mul]; omega
      _ ≤ k * k := Nat.mul_le_mul_right k (by omega)
  intro heq
  have := congrArg BitVec.toNat heq
  rw [toNat_word hlt, toNat_word hlt'] at this
  simp only [outAddr, riscvDimensionOutputBase, inputBytes, hil, entryAddr, ebase] at this
  omega

theorem outAddr_inj {ob m m' : Nat} (h : outAddr ob m = outAddr ob m') : m = m' := by
  simp only [outAddr] at h; omega

/-- State at the head of the output-copy loop. -/
structure AtCopy (p k ob b : Nat) (M : Nat → Nat → Int) (m : Nat) (st : State) : Prop where
  pc : st.pc = word (4096 + 4 * 85)
  r7 : st.getReg .x7 = val (8 * (k : Int))
  r12 : st.getReg .x12 = val (k : Int)
  r19 : st.getReg .x19 = word (entryAddr k m b)
  r20 : st.getReg .x20 = val (m : Int)
  r21 : st.getReg .x21 = word (outAddr ob m)
  hm : m < k
  hb : b < k
  hob : ob = riscvDimensionOutputBase p k
  mem : ∀ m' c, m' < k → c < k → st.getMem (word (entryAddr k m' c)) = val (M m' c)
  out : ∀ m', m' < m → st.getMem (word (outAddr ob m')) = val (M m' b)

/-- Shape of a store: one memory word written, the program counter advanced. -/
def WroteMem (s next : State) (A v : BitVec 64) : Prop :=
  next = (s.setMem A v).setPC (s.pc + 4)

theorem WroteMem.pc {s next : State} {A v : BitVec 64} (h : WroteMem s next A v) :
    next.pc = s.pc + 4 := by rw [h]; rfl

theorem WroteMem.reg {s next : State} {A v : BitVec 64} (h : WroteMem s next A v)
    (rg : Reg) : next.getReg rg = s.getReg rg := by rw [h]; simp

theorem WroteMem.eq {s next : State} {A v : BitVec 64} (h : WroteMem s next A v) :
    next.getMem A = v := by
  rw [h]; simp

theorem WroteMem.ne {s next : State} {A v : BitVec 64} (h : WroteMem s next A v)
    {B : BitVec 64} (hB : B ≠ A) : next.getMem B = s.getMem B := by
  rw [h]
  simp only [MachineState.getMem_setPC]
  exact MachineState.getMem_setMem_ne hB

theorem entryAddr_zero (k b : Nat) : entryAddr k 0 b = ebase + 8 * b := by
  simp [entryAddr]

theorem entryAddr_step (k m b : Nat) : entryAddr k (m + 1) b = entryAddr k m b + 8 * k := by
  simp only [entryAddr]; ring

theorem word_add_val {d e : Nat} :
    (word d + val (8 * (e : Int)) : BitVec 64) = word (d + 8 * e) := by
  rw [word_eq_val, word_eq_val, ← BitVec.ofInt_add]
  congr 1
  all_goals (push_cast; try ring)

theorem word_plus_eight (d : Nat) :
    (word d + signExtend12 8 : BitVec 64) = word (d + 8) := by
  rw [show (signExtend12 8 : BitVec 64) = val 8 by decide, word_eq_val, word_eq_val,
    ← BitVec.ofInt_add]
  congr 1
  all_goals (push_cast; try ring)

theorem val_plus_one (d : Nat) :
    (val (d : Int) + signExtend12 1 : BitVec 64) = val (((d + 1 : Nat) : Int)) := by
  rw [show (signExtend12 1 : BitVec 64) = val 1 by decide, ← BitVec.ofInt_add]
  congr 1
  all_goals (push_cast; try ring)

/-- State just before the halt. -/
structure AtDone (k ob b : Nat) (M : Nat → Nat → Int) (st : State) : Prop where
  pc : st.pc = word (4096 + 4 * 91)
  out : ∀ m', m' < k → st.getMem (word (outAddr ob m')) = val (M m' b)

/-- Indices 82–84: aim the copy at column `b`. -/
theorem copy_setup {p k ob b : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State} (hk0 : 0 < k)
    (hob : ob = riscvDimensionOutputBase p k)
    (inv : AtOut k ob b M st) :
    ∃ f : State, RunsWithin regions image st f 3 3 ∧ AtCopy p k ob b M 0 f := by
  set a1 : State := execInstrBr st (.ADD .x19 .x6 .x31) with ha1
  set a2 : State := execInstrBr a1 (.ADDI .x20 .x0 0) with ha2
  set a3 : State := execInstrBr a2 (.ADD .x21 .x11 .x0) with ha3
  have c1 : WroteReg st a1 .x19 (st.getReg .x6 + st.getReg .x31) := ha1
  have c2 : WroteReg a1 a2 .x20 (a1.getReg .x0 + signExtend12 0) := ha2
  have c3 : WroteReg a2 a3 .x21 (a2.getReg .x11 + a2.getReg .x0) := ha3
  have o1 : a1.pc = word (4096 + 4 * 83) := by rw [c1.pc, inv.pc]; rfl
  have o2 : a2.pc = word (4096 + 4 * 84) := by rw [c2.pc, o1]; rfl
  have o3 : a3.pc = word (4096 + 4 * 85) := by rw [c3.pc, o2]; rfl
  refine ⟨a3, ?_, ?_⟩
  · have t1 : GuardedRuns regions image st a1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 82 (.base (.ADD .x19 .x6 .x31))
        (by decide) inv.pc rfl) rfl rfl
    have t2 : GuardedRuns regions image a1 a2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a1 83 (.base (.ADDI .x20 .x0 0))
        (by decide) o1 rfl) rfl rfl
    have t3 : GuardedRuns regions image a2 a3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image a2 84 (.base (.ADD .x21 .x11 .x0))
        (by decide) o2 rfl) rfl rfl
    exact RunsWithin.of (t1.thenDo (t2.thenDo t3)) (by omega) (by omega)
  · exact
      { pc := o3
        r7 := by rw [c3.ne (by decide), c2.ne (by decide), c1.ne (by decide), inv.r7]
        r12 := by rw [c3.ne (by decide), c2.ne (by decide), c1.ne (by decide), inv.r12]
        r19 := by
          rw [c3.ne (by decide), c2.ne (by decide), c1.eq (by decide), inv.r6, inv.r31,
            word_add_val, entryAddr_zero]
        r20 := by
          rw [c3.ne (by decide), c2.eq (by decide), show a1.getReg .x0 = 0 from rfl]
          simp
        r21 := by
          rw [c3.eq (by decide), c2.ne (by decide), c1.ne (by decide), inv.r11,
            show a2.getReg .x0 = 0 from rfl]
          simp [outAddr]
        hm := by omega
        hb := inv.hb
        hob := hob
        mem := by
          intro m c hm hc
          rw [c3.mem, c2.mem, c1.mem, inv.mem m c hm hc]
        out := by intro m' hm'; omega }

theorem out_sd_allowed {p k m S : Nat} {regions : MemoryRegions} (st : State)
    (rb rs : Reg) (hr : st.getReg rb = word (outAddr (riscvDimensionOutputBase p k) m))
    (hreg : regions = dimensionRegions p k image S gNum gDen)
    (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k) :
    instructionMemoryAllowed (some regions) image st (.base (.SD rb rs 0)) = true := by
  show regions.permits image (st.getReg rb + signExtend12 0).toNat 8 true = true
  rw [hr]
  simpa using out_permits (p := p) (k := k) (m := m) true hreg hp hk hm

theorem out_word_ne {p k m m' : Nat} (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k) (hm' : m' < k)
    (h : m' ≠ m) : (word (outAddr (riscvDimensionOutputBase p k) m') : BitVec 64)
      ≠ word (outAddr (riscvDimensionOutputBase p k) m) := by
  intro heq
  have hc := congrArg BitVec.toNat heq
  rw [toNat_word (out_lt hp hk hm'), toNat_word (out_lt hp hk hm)] at hc
  exact h (outAddr_inj hc)

theorem outAddr_step (ob m : Nat) : outAddr ob (m + 1) = outAddr ob m + 8 := by
  simp only [outAddr]; ring

/-- Indices 85–90: copy one row of the chosen column to the output buffer. -/
theorem copy_body {p k S ob bc m : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S gNum gDen)
    (inv : AtCopy p k ob bc M m st) :
    ∃ f : State, RunsWithin regions image st f 6 6 ∧
      ((m + 1 < k ∧ AtCopy p k ob bc M (m + 1) f) ∨
        (m + 1 = k ∧ AtDone k ob bc M f)) := by
  have hm := inv.hm
  have hob := inv.hob
  subst hob
  have hacc := entry_accessValid k m bc hk hm inv.hb
  have hoacc := out_accessValid (p := p) (k := k) (m := m) hp hk hm
  set u1 : State := execInstrBr st (.LD .x22 .x19 0) with hu1
  set u2 : State := execInstrBr u1 (.SD .x21 .x22 0) with hu2
  set u3 : State := execInstrBr u2 (.ADD .x19 .x19 .x7) with hu3
  set u4 : State := execInstrBr u3 (.ADDI .x21 .x21 8) with hu4
  set u5 : State := execInstrBr u4 (.ADDI .x20 .x20 1) with hu5
  have h1 : WroteReg st u1 .x22 (st.getMem (st.getReg .x19 + signExtend12 0)) := hu1
  have h2 : WroteMem u1 u2 (u1.getReg .x21 + signExtend12 0) (u1.getReg .x22) := hu2
  have h3 : WroteReg u2 u3 .x19 (u2.getReg .x19 + u2.getReg .x7) := hu3
  have h4 : WroteReg u3 u4 .x21 (u3.getReg .x21 + signExtend12 8) := hu4
  have h5 : WroteReg u4 u5 .x20 (u4.getReg .x20 + signExtend12 1) := hu5
  have p1 : u1.pc = word (4096 + 4 * 86) := by rw [h1.pc, inv.pc]; rfl
  have p2 : u2.pc = word (4096 + 4 * 87) := by rw [h2.pc, p1]; rfl
  have p3 : u3.pc = word (4096 + 4 * 88) := by rw [h3.pc, p2]; rfl
  have p4 : u4.pc = word (4096 + 4 * 89) := by rw [h4.pc, p3]; rfl
  have p5 : u5.pc = word (4096 + 4 * 90) := by rw [h5.pc, p4]; rfl
  -- the loaded word
  have w22 : u1.getReg .x22 = val (M m bc) := by
    rw [h1.eq (by decide), inv.r19, addr_plus_zero, inv.mem m bc hm inv.hb]
  have w21 : u1.getReg .x21
      = word (outAddr (riscvDimensionOutputBase p k) m) := by
    rw [h1.ne (by decide), inv.r21]
  have haddr : u1.getReg .x21 + signExtend12 0
      = word (outAddr (riscvDimensionOutputBase p k) m) := by
    rw [w21, addr_plus_zero]
  -- the new registers
  have v19 : u5.getReg .x19 = word (entryAddr k (m + 1) bc) := by
    rw [h5.ne (by decide), h4.ne (by decide), h3.eq (by decide), h2.reg, h2.reg,
      h1.ne (by decide), h1.ne (by decide), inv.r19, inv.r7, word_add_val,
      entryAddr_step]
  have v21 : u5.getReg .x21 = word (outAddr (riscvDimensionOutputBase p k) (m + 1)) := by
    rw [h5.ne (by decide), h4.eq (by decide), h3.ne (by decide), h2.reg, w21,
      word_plus_eight, outAddr_step]
  have v20 : u5.getReg .x20 = val (((m + 1 : Nat) : Int)) := by
    rw [h5.eq (by decide), h4.ne (by decide), h3.ne (by decide), h2.reg,
      h1.ne (by decide), inv.r20, val_plus_one]
  have v7 : u5.getReg .x7 = val (8 * (k : Int)) := by
    rw [h5.ne (by decide), h4.ne (by decide), h3.ne (by decide), h2.reg,
      h1.ne (by decide), inv.r7]
  have v12 : u5.getReg .x12 = val (k : Int) := by
    rw [h5.ne (by decide), h4.ne (by decide), h3.ne (by decide), h2.reg,
      h1.ne (by decide), inv.r12]
  -- memory after the store
  have vmem : ∀ m' c, m' < k → c < k →
      u5.getMem (word (entryAddr k m' c)) = val (M m' c) := by
    intro m' c hm' hc
    rw [h5.mem, h4.mem, h3.mem,
      h2.ne (by rw [haddr]; exact Ne.symm (out_ne_entry hp hk hm hm' hc)),
      h1.mem, inv.mem m' c hm' hc]
  have vout : ∀ m', m' < m + 1 →
      u5.getMem (word (outAddr (riscvDimensionOutputBase p k) m')) = val (M m' bc) := by
    intro m' hm'
    rcases Nat.lt_or_ge m' m with hlt | hge
    · rw [h5.mem, h4.mem, h3.mem,
        h2.ne (by rw [haddr]; exact out_word_ne hp hk hm (by omega) (by omega)),
        h1.mem, inv.out m' hlt]
    · have : m' = m := by omega
      subst this
      rw [h5.mem, h4.mem, h3.mem, ← haddr, h2.eq, w22]
  have grun : GuardedRuns regions image st u5 5 5 := by
    have t1 : GuardedRuns regions image st u1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 85 (.base (.LD .x22 .x19 0))
        (by decide) inv.pc rfl)
        (ld0_allowed (p := p) (S := S) (a := gNum) (b := gDen) st .x22 .x19 inv.r19
          hreg hp hk hm inv.hb)
        (ld0_ok st .x22 .x19 _ inv.r19 hacc)
    have t2 : GuardedRuns regions image u1 u2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image u1 86 (.base (.SD .x21 .x22 0))
        (by decide) p1 rfl)
        (out_sd_allowed (S := S) u1 .x21 .x22 w21 hreg hp hk hm)
        (sd0_ok u1 .x21 .x22 _ w21 hoacc)
    have t3 : GuardedRuns regions image u2 u3 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image u2 87 (.base (.ADD .x19 .x19 .x7))
        (by decide) p2 rfl) rfl rfl
    have t4 : GuardedRuns regions image u3 u4 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image u3 88 (.base (.ADDI .x21 .x21 8))
        (by decide) p3 rfl) rfl rfl
    have t5 : GuardedRuns regions image u4 u5 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image u4 89 (.base (.ADDI .x20 .x20 1))
        (by decide) p4 rfl) rfl rfl
    simpa using t1.thenDo (t2.thenDo (t3.thenDo (t4.thenDo t5)))
  obtain ⟨f, gf, prf, pmf, qf⟩ :=
    blt_val_step (regions := regions) (A := ((m + 1 : Nat) : Int)) (B := (k : Int))
      v20 v12 (by omega) (by omega) (by omega) (by omega)
      (fetch_of_code image u5 90 (.base (.BLT .x20 .x12 (-20))) (by decide) p5 rfl)
  have hrun : RunsWithin regions image st f 6 6 :=
    ((RunsWithin.of grun le_rfl le_rfl).trans
      (RunsWithin.of gf le_rfl le_rfl)).mono (by omega) (by omega)
  by_cases hmk : m + 1 < k
  · rw [if_pos (by push_cast; omega), p5] at qf
    refine ⟨f, hrun, Or.inl ⟨hmk, ?_⟩⟩
    exact
      { pc := by rw [qf]; rfl
        r7 := by rw [prf .x7, v7]
        r12 := by rw [prf .x12, v12]
        r19 := by rw [prf .x19, v19]
        r20 := by rw [prf .x20, v20]
        r21 := by rw [prf .x21, v21]
        hm := hmk
        hb := inv.hb
        hob := rfl
        mem := by intro m' c hm' hc; rw [pmf, vmem m' c hm' hc]
        out := by intro m' hm'; rw [pmf, vout m' hm'] }
  · have hmeq : m + 1 = k := by omega
    rw [if_neg (by push_cast; omega), p5] at qf
    refine ⟨f, hrun, Or.inr ⟨hmeq, ?_⟩⟩
    exact
      { pc := by rw [qf]; rfl
        out := by intro m' hm'; rw [pmf, vout m' (by omega)] }

/-- Indices 85–90 iterated: the whole column reaches the output buffer. -/
theorem copy_loop {p k S ob bc : Nat} {regions : MemoryRegions} {M : Nat → Nat → Int}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S gNum gDen) :
    ∀ (mu m : Nat) (st : State), k ≤ m + mu → AtCopy p k ob bc M m st →
      ∃ f : State, RunsWithin regions image st f (mu * 6) (mu * 6) ∧ AtDone k ob bc M f := by
  intro mu
  induction mu with
  | zero => intro m st hmu inv; exact absurd inv.hm (by omega)
  | succ mu ih =>
    intro m st hmu inv
    obtain ⟨f, gf, hcase⟩ := copy_body hp hk0 hk hreg inv
    rcases hcase with ⟨hlt, inv'⟩ | ⟨_, done⟩
    · obtain ⟨g, gg, doneg⟩ := ih (m + 1) f (by omega) inv'
      exact ⟨g, (gf.trans gg).mono (by ring_nf; omega) (by ring_nf; omega), doneg⟩
    · exact ⟨f, gf.mono (by omega) (by omega), done⟩

/-- Indices 91–93: set the exit status and halt. -/
theorem epilogue {k ob bc : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State} (done : AtDone k ob bc M st) :
    ∃ f : State, RunsWithin regions image st f 2 2 ∧
      fetch image f = some (.base .ECALL) ∧
      f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧
      (∀ m', m' < k → f.getMem (word (outAddr ob m')) = val (M m' bc)) := by
  set u1 : State := execInstrBr st (.ADDI .x5 .x0 1) with hu1
  set u2 : State := execInstrBr u1 (.ADDI .x10 .x0 0) with hu2
  have h1 : WroteReg st u1 .x5 (st.getReg .x0 + signExtend12 1) := hu1
  have h2 : WroteReg u1 u2 .x10 (u1.getReg .x0 + signExtend12 0) := hu2
  have p1 : u1.pc = word (4096 + 4 * 92) := by rw [h1.pc, done.pc]; rfl
  have p2 : u2.pc = word (4096 + 4 * 93) := by rw [h2.pc, p1]; rfl
  refine ⟨u2, ?_, ?_, ?_, ?_, ?_⟩
  · have t1 : GuardedRuns regions image st u1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 91 (.base (.ADDI .x5 .x0 1))
        (by decide) done.pc rfl) rfl rfl
    have t2 : GuardedRuns regions image u1 u2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image u1 92 (.base (.ADDI .x10 .x0 0))
        (by decide) p1 rfl) rfl rfl
    exact RunsWithin.of (t1.thenDo t2) (by omega) (by omega)
  · exact fetch_of_code image u2 93 (.base .ECALL) (by decide) p2 rfl
  · rw [h2.ne (by decide), h1.eq (by decide), show st.getReg .x0 = 0 from rfl]
    decide
  · rw [h2.eq (by decide), show u1.getReg .x0 = 0 from rfl]
    decide
  · intro m' hm'
    rw [h2.mem, h1.mem, done.out m' hm']

/-- Indices 66–93: the whole tail, from the end of the scan to the halt. -/
theorem tail_run {p k S ob : Nat} {regions : MemoryRegions} {M : Nat → Nat → Int}
    {st : State} (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S gNum gDen)
    (hob : ob = riscvDimensionOutputBase p k)
    (hbnd : ∀ c', c' < k → colNorm M c' k ≤ 51538821123)
    (inv : AtTail 66 k ob M st) :
    ∃ f : State, RunsWithin regions image st f 215 245 ∧
      fetch image f = some (.base .ECALL) ∧
      f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧
      (∀ m', m' < k →
        f.getMem (word (outAddr ob m')) = val (M m' (bestIdx M k k))) := by
  obtain ⟨f1, g1, min0⟩ := min_setup (regions := regions) hk0 inv
  obtain ⟨f2, g2, out2⟩ := min_loop hp hk0 hk hreg hbnd k 0 f1 (by omega) min0
  obtain ⟨f3, g3, cp3⟩ := copy_setup (regions := regions) hk0 hob out2
  obtain ⟨f4, g4, done4⟩ := copy_loop hp hk0 hk hreg k 0 f3 (by omega) cp3
  obtain ⟨f5, g5, hfetch, h5, h10, hout⟩ := epilogue (regions := regions) done4
  have hk62 : k * 62 ≤ 186 := by
    calc k * 62 ≤ 3 * 62 := Nat.mul_le_mul_right 62 hk
      _ = 186 := by norm_num
  have hk72 : k * 72 ≤ 216 := by
    calc k * 72 ≤ 3 * 72 := Nat.mul_le_mul_right 72 hk
      _ = 216 := by norm_num
  have hk6 : k * 6 ≤ 18 := by
    calc k * 6 ≤ 3 * 6 := Nat.mul_le_mul_right 6 hk
      _ = 18 := by norm_num
  exact ⟨f5, ((((g1.trans g2).trans g3).trans g4).trans g5).mono (by omega) (by omega),
    hfetch, h5, h10, hout⟩

end HermiteSVP.Greedy
