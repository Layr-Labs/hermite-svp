import Submission.Invariant

/-!
# One scan step end to end, and the scan loop

`scan_step` glues the decode, the filters and the three subroutine calls into a
single transition of the outer loop: either the counter advances with the basis
untouched, or a strictly shorter combination replaces column `r` and the counter
restarts. `scan_loop` then runs the whole scan, by induction on a measure that
combines the potential with the counter.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

/-- The shifted digits actually used as coefficients. -/
def iOf (z : Nat) : Int := (digI z : Int) - 1
def jOf (z : Nat) : Int := (digJ z : Int) - 1

/-- The step at `z` replaces column `r` by something strictly shorter. -/
def Improves (M : Nat → Nat → Int) (k z : Nat) : Prop :=
  Valid k z ∧
    normAcc M (iOf z) (jOf z) (digR z) (digS z) (digT z) k < colNorm M (digR z) k

theorem iOf_lo (z : Nat) : -1 ≤ iOf z := by
  have := Nat.zero_le (digI z); simp only [iOf]; omega
theorem iOf_hi (z : Nat) : iOf z ≤ 1 := by
  have := digI_lt z; simp only [iOf]; omega
theorem jOf_lo (z : Nat) : -1 ≤ jOf z := by
  have := Nat.zero_le (digJ z); simp only [jOf]; omega
theorem jOf_hi (z : Nat) : jOf z ≤ 1 := by
  have := digJ_lt z; simp only [jOf]; omega

/-- One transition of the outer loop. -/
theorem scan_step {p k S a b ob z : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S a b)
    (hbnd : ∀ c, c < k → colNorm M c k ≤ 51538821123)
    (inv : AtScan 27 k ob M z st) :
    ∃ f : State, RunsWithin regions image st f 252 252 ∧
      ((¬ Improves M k z ∧ AtScan 63 k ob M z f)
        ∨ (Improves M k z ∧
            AtScan 27 k ob (commitM M (iOf z) (jOf z) (digR z) (digS z) (digT z)) 0 f)) := by
  obtain ⟨d, gd, qd, kd, d13, d14, d15, d16, d17, md⟩ := decode_phase inv
  obtain ⟨e, ge, ke, me, qe, e12, e13, e14, e15, e16, e17⟩ :=
    filter_phase (k := k) (z := z) hk qd ((kd .x12 keep_x12).trans inv.r12) d13 d14 d15 d16 d17
  have keep_e : ∀ rg, Keep rg → e.getReg rg = st.getReg rg := by
    intro rg hrg; rw [ke rg hrg]; exact kd rg hrg
  have mem_e : ∀ m c, m < k → c < k → e.getMem (word (entryAddr k m c)) = val (M m c) := by
    intro m c hm hc; rw [me, md, inv.mem m c hm hc]
  by_cases hvalid : Valid k z
  · rw [if_pos hvalid] at qe
    have hr := hvalid.1
    have hs := hvalid.2.1
    have ht := hvalid.2.2.1
    obtain ⟨f1, g1, q1, k1, f13, f14, f15, f30, f31, f18, m1⟩ :=
      call_one (ob := ob) hp hk0 hk hreg hvalid qe
        ((keep_e .x6 keep_x6).trans inv.r6) ((keep_e .x7 keep_x7).trans inv.r7)
        ((keep_e .x9 keep_x9).trans inv.r9) ((keep_e .x11 keep_x11).trans inv.r11)
        e12 ((keep_e .x26 keep_x26).trans inv.r26)
        ((keep_e .x28 keep_x28).trans inv.r28) e13 e14 e15 e16 e17 mem_e
    have keep_1 : ∀ rg, Keep rg → f1.getReg rg = st.getReg rg := by
      intro rg hrg; rw [k1 rg hrg]; exact keep_e rg hrg
    obtain ⟨f2, g2, q2, k2, g13, g14, g15, g16, g17, g29, g18, m2⟩ :=
      call_two hp hk0 hk hreg hvalid q1
        ((keep_1 .x6 keep_x6).trans inv.r6) ((keep_1 .x7 keep_x7).trans inv.r7)
        ((keep_1 .x12 keep_x12).trans inv.r12) f13 f14 f15 f18 f30 f31 m1
    have keep_2 : ∀ rg, Keep rg → f2.getReg rg = st.getReg rg := by
      intro rg hrg; rw [k2 rg hrg]; exact keep_1 rg hrg
    -- the two quantities being compared are small nonnegative integers
    have hnn1 := colNorm_nonneg M (digR z) k
    have hle1 := hbnd (digR z) hr
    have hnn2 := normAcc_nonneg M ((digI z : Int) - 1) ((digJ z : Int) - 1)
      (digR z) (digS z) (digT z) k
    have hle2 : normAcc M ((digI z : Int) - 1) ((digJ z : Int) - 1)
          (digR z) (digS z) (digT z) k
        ≤ 3 * (colNorm M (digR z) k + colNorm M (digS z) k + colNorm M (digT z) k) :=
      normAcc_le M (iOf_lo z) (iOf_hi z) (jOf_lo z) (jOf_hi z) _ _ _ k
    have hles := hbnd (digS z) hs
    have hlet := hbnd (digT z) ht
    obtain ⟨f3, g3, hcase⟩ :=
      commit_phase hp hk0 hk hreg hvalid q2
        ((keep_2 .x6 keep_x6).trans inv.r6) ((keep_2 .x7 keep_x7).trans inv.r7)
        ((keep_2 .x12 keep_x12).trans inv.r12) g13 g14 g15 g16 g17 g29 g18
        (by omega) (by omega) (by omega) (by omega) m2
    have gall : RunsWithin regions image st f3 252 252 :=
      (((((RunsWithin.of gd le_rfl le_rfl).trans ge).trans g1).trans g2).trans
        g3).mono (by omega) (by omega)
    rcases hcase with ⟨hno, q3, k3, m3⟩ | ⟨hyes, q3, k3, r26', m3⟩
    · refine ⟨f3, gall, Or.inl ⟨?_, ?_⟩⟩
      · rintro ⟨-, h⟩; exact hno h
      · have keep_3 : ∀ rg, Keep rg → f3.getReg rg = st.getReg rg := by
          intro rg hrg; rw [k3 rg hrg]; exact keep_2 rg hrg
        exact
          { pc := q3
            r6 := (keep_3 .x6 keep_x6).trans inv.r6
            r7 := (keep_3 .x7 keep_x7).trans inv.r7
            r9 := (keep_3 .x9 keep_x9).trans inv.r9
            r11 := (keep_3 .x11 keep_x11).trans inv.r11
            r12 := (keep_3 .x12 keep_x12).trans inv.r12
            r26 := (keep_3 .x26 keep_x26).trans inv.r26
            r28 := (keep_3 .x28 keep_x28).trans inv.r28
            hz := inv.hz
            mem := m3 }
    · refine ⟨f3, gall, Or.inr ⟨⟨hvalid, hyes⟩, ?_⟩⟩
      have keep_3 : ∀ rg, Keep rg → rg ≠ .x26 → f3.getReg rg = st.getReg rg := by
        intro rg hrg hne; rw [k3 rg hrg hne]; exact keep_2 rg hrg
      exact
        { pc := q3
          r6 := (keep_3 .x6 keep_x6 (by decide)).trans inv.r6
          r7 := (keep_3 .x7 keep_x7 (by decide)).trans inv.r7
          r9 := (keep_3 .x9 keep_x9 (by decide)).trans inv.r9
          r11 := (keep_3 .x11 keep_x11 (by decide)).trans inv.r11
          r12 := (keep_3 .x12 keep_x12 (by decide)).trans inv.r12
          r26 := r26'
          r28 := (keep_3 .x28 keep_x28 (by decide)).trans inv.r28
          hz := by omega
          mem := m3 }
  · rw [if_neg hvalid] at qe
    refine ⟨e, ((RunsWithin.of gd le_rfl le_rfl).trans ge).mono (by omega) (by omega),
      Or.inl ⟨fun h => hvalid h.1, ?_⟩⟩
    exact
      { pc := qe
        r6 := (keep_e .x6 keep_x6).trans inv.r6
        r7 := (keep_e .x7 keep_x7).trans inv.r7
        r9 := (keep_e .x9 keep_x9).trans inv.r9
        r11 := (keep_e .x11 keep_x11).trans inv.r11
        r12 := (keep_e .x12 keep_x12).trans inv.r12
        r26 := (keep_e .x26 keep_x26).trans inv.r26
        r28 := (keep_e .x28 keep_x28).trans inv.r28
        hz := inv.hz
        mem := mem_e }

/-- A signed `BLT` between two small naturals. -/
theorem blt_step {regions : MemoryRegions} {st : State} {off : BitVec 13} {ra rb : Reg}
    {A B : Nat} (hA : st.getReg ra = word A) (hB : st.getReg rb = word B)
    (hA3 : A < 4611686018427387904) (hB3 : B < 4611686018427387904)
    (hfetch : fetch image st = some (.base (.BLT ra rb off))) :
    ∃ f : State, GuardedRuns regions image st f 1 1 ∧
      (∀ rg, f.getReg rg = st.getReg rg) ∧
      (∀ x : BitVec 64, f.getMem x = st.getMem x) ∧
      f.pc = (if A < B then st.pc + signExtend13 off else st.pc + 4) := by
  have hcmp : BitVec.slt (st.getReg ra) (st.getReg rb) = decide ((A : Int) < (B : Int)) := by
    rw [hA, word_eq_val, hB, word_eq_val]
    exact slt_bridge (by rw [pow62]; omega) (by rw [pow62]; omega)
      (by rw [pow62]; omega) (by rw [pow62]; omega)
  refine ⟨execInstrBr st (.BLT ra rb off), GuardedRuns.ordinary hfetch rfl rfl, ?_, ?_, ?_⟩
  all_goals {
    by_cases hlt : A < B
    · have ht : BitVec.slt (st.getReg ra) (st.getReg rb) = true := by
        rw [hcmp]; simpa using (by exact_mod_cast hlt : (A : Int) < (B : Int))
      rw [show execInstrBr st (.BLT ra rb off) = st.setPC (st.pc + signExtend13 off) by
        show (if BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_pos ht]]
      first
        | (rw [if_pos hlt]; rfl)
        | (intro x; simp)
    · have hf : ¬ (BitVec.slt (st.getReg ra) (st.getReg rb) = true) := by
        rw [hcmp]; simp only [decide_eq_true_eq, not_lt]
        exact_mod_cast (by omega : B ≤ A)
      rw [show execInstrBr st (.BLT ra rb off) = st.setPC (st.pc + 4) by
        show (if BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_neg hf]]
      first
        | (rw [if_neg hlt]; rfl)
        | (intro x; simp)
  }

/-- State once the scan is over, at the head of the minimum search. -/
structure AtTail (idx k ob : Nat) (M : Nat → Nat → Int) (st : State) : Prop where
  pc : st.pc = word (4096 + 4 * idx)
  r6 : st.getReg .x6 = word ebase
  r7 : st.getReg .x7 = val (8 * (k : Int))
  r9 : st.getReg .x9 = val (8 : Int)
  r11 : st.getReg .x11 = word ob
  r12 : st.getReg .x12 = val (k : Int)
  mem : ∀ m c, m < k → c < k → st.getMem (word (entryAddr k m c)) = val (M m c)

theorem word_succ (z : Nat) (hz : z < 243) :
    (word z + signExtend12 1 : BitVec 64) = word (z + 1) := by
  rw [word_eq_val, show (signExtend12 1 : BitVec 64) = val 1 by decide, ← BitVec.ofInt_add,
    word_eq_val]
  congr 1

/-- Indices 63–65: advance the counter, or leave the scan. -/
theorem next_phase {k ob z : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (inv : AtScan 63 k ob M z st) :
    ∃ f : State, RunsWithin regions image st f 3 3 ∧
      ((z + 1 < 243 ∧ AtScan 27 k ob M (z + 1) f)
        ∨ (z + 1 = 243 ∧ AtTail 66 k ob M f)) := by
  have hz := inv.hz
  set n1 : State := execInstrBr st (.ADDI .x26 .x26 1) with hn1
  set n2 : State := execInstrBr n1 (.ADDI .x30 .x0 243) with hn2
  have c1 : WroteReg st n1 .x26 (st.getReg .x26 + signExtend12 1) := hn1
  have c2 : WroteReg n1 n2 .x30 (n1.getReg .x0 + signExtend12 243) := hn2
  have o1 : n1.pc = word (4096 + 4 * 64) := by rw [c1.pc, inv.pc]; rfl
  have o2 : n2.pc = word (4096 + 4 * 65) := by rw [c2.pc, o1]; rfl
  have v26 : n2.getReg .x26 = word (z + 1) := by
    rw [c2.ne (by decide), c1.eq (by decide), inv.r26, word_succ z hz]
  have v30 : n2.getReg .x30 = word 243 := by
    rw [c2.eq (by decide), show n1.getReg .x0 = 0 from rfl]
    rfl
  have keep2 : ∀ rg, Keep rg → rg ≠ .x26 → n2.getReg rg = st.getReg rg := by
    intro rg hrg hne
    rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | rw [c2.ne (by decide), c1.ne (by decide)]
  have mem2 : ∀ x : BitVec 64, n2.getMem x = st.getMem x := by
    intro x; rw [c2.mem, c1.mem]
  obtain ⟨f, gf, prf, pmf, qf⟩ :=
    blt_step (regions := regions) (A := z + 1) (B := 243) v26 v30 (by omega) (by omega)
      (fetch_of_code image n2 65 (.base (.BLT .x26 .x30 (-152))) (by decide) o2 rfl)
  have gall : RunsWithin regions image st f 3 3 := by
    have t1 : GuardedRuns regions image st n1 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image st 63 (.base (.ADDI .x26 .x26 1))
        (by decide) inv.pc rfl) rfl rfl
    have t2 : GuardedRuns regions image n1 n2 1 1 :=
      GuardedRuns.ordinary (fetch_of_code image n1 64 (.base (.ADDI .x30 .x0 243))
        (by decide) o1 rfl) rfl rfl
    exact (((RunsWithin.of t1 le_rfl le_rfl).trans (RunsWithin.of t2 le_rfl le_rfl)).trans
      (RunsWithin.of gf le_rfl le_rfl)).mono (by omega) (by omega)
  by_cases hlt : z + 1 < 243
  · rw [if_pos hlt, o2] at qf
    refine ⟨f, gall, Or.inl ⟨hlt, ?_⟩⟩
    exact
      { pc := by rw [qf]; rfl
        r6 := by rw [prf, keep2 .x6 keep_x6 (by decide)]; exact inv.r6
        r7 := by rw [prf, keep2 .x7 keep_x7 (by decide)]; exact inv.r7
        r9 := by rw [prf, keep2 .x9 keep_x9 (by decide)]; exact inv.r9
        r11 := by rw [prf, keep2 .x11 keep_x11 (by decide)]; exact inv.r11
        r12 := by rw [prf, keep2 .x12 keep_x12 (by decide)]; exact inv.r12
        r26 := by rw [prf, v26]
        r28 := by rw [prf, keep2 .x28 keep_x28 (by decide)]; exact inv.r28
        hz := hlt
        mem := by intro m c hm hc; rw [pmf, mem2]; exact inv.mem m c hm hc }
  · rw [if_neg hlt, o2] at qf
    refine ⟨f, gall, Or.inr ⟨by omega, ?_⟩⟩
    exact
      { pc := by rw [qf]; rfl
        r6 := by rw [prf, keep2 .x6 keep_x6 (by decide)]; exact inv.r6
        r7 := by rw [prf, keep2 .x7 keep_x7 (by decide)]; exact inv.r7
        r9 := by rw [prf, keep2 .x9 keep_x9 (by decide)]; exact inv.r9
        r11 := by rw [prf, keep2 .x11 keep_x11 (by decide)]; exact inv.r11
        r12 := by rw [prf, keep2 .x12 keep_x12 (by decide)]; exact inv.r12
        mem := by intro m c hm hc; rw [pmf, mem2]; exact inv.mem m c hm hc }

/-- The whole scan: run steps until a full pass changes nothing. `P` is any
property of the working basis that survives a commit; the loop returns it along
with the fact that no admissible step shortens a column. -/
theorem scan_loop {p k S a b ob : Nat} {regions : MemoryRegions}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S a b)
    (P : (Nat → Nat → Int) → Prop)
    (hPbnd : ∀ M, P M → ∀ c, c < k → colNorm M c k ≤ 51538821123)
    (hPcom : ∀ M z, P M → Improves M k z →
      P (commitM M (iOf z) (jOf z) (digR z) (digS z) (digT z))) :
    ∀ (mu : Nat) (M : Nat → Nat → Int) (z : Nat) (st : State), P M →
      AtScan 27 k ob M z st →
      (∀ z', z' < z → ¬ Improves M k z') →
      (pot M k k).toNat * 243 + (243 - z) ≤ mu →
      ∃ (f : State) (Mf : Nat → Nat → Int),
        RunsWithin regions image st f (mu * 255) (mu * 255) ∧ P Mf ∧
          AtTail 66 k ob Mf f ∧ (∀ z', z' < 243 → ¬ Improves Mf k z') := by
  intro mu
  induction mu with
  | zero =>
    intro M z st _ inv _ hmu
    exact absurd inv.hz (by omega)
  | succ mu ih =>
    intro M z st hPM inv hpast hmu
    have hzlt := inv.hz
    obtain ⟨f1, g1, hcase⟩ := scan_step hp hk0 hk hreg (hPbnd M hPM) inv
    rcases hcase with ⟨hno, inv1⟩ | ⟨hyes, inv1⟩
    · obtain ⟨f2, g2, hcase2⟩ := next_phase inv1
      have hpast2 : ∀ z', z' < z + 1 → ¬ Improves M k z' := by
        intro z' hz'
        rcases Nat.lt_or_ge z' z with h | h
        · exact hpast z' h
        · have hzz : z' = z := by omega
          subst hzz; exact hno
      rcases hcase2 with ⟨hlt, inv2⟩ | ⟨heq, tail⟩
      · obtain ⟨f3, Mf, g3, hPf, tail, hdone⟩ :=
          ih M (z + 1) f2 hPM inv2 hpast2 (by omega)
        exact ⟨f3, Mf, ((g1.trans g2).trans g3).mono (by omega) (by omega),
          hPf, tail, hdone⟩
      · exact ⟨f2, M, (g1.trans g2).mono (by omega) (by omega), hPM, tail,
          fun z' hz' => hpast2 z' (by omega)⟩
    · have hdec := pot_commit_lt M (iOf z) (jOf z) (digR z) (digS z) (digT z) k
        hyes.1.1 hyes.2
      have hnn := pot_nonneg M k k
      have hnn' := pot_nonneg (commitM M (iOf z) (jOf z) (digR z) (digS z) (digT z)) k k
      obtain ⟨f3, Mf, g3, hPf, tail, hdone⟩ :=
        ih (commitM M (iOf z) (jOf z) (digR z) (digS z) (digT z)) 0 f1
          (hPcom M z hPM hyes) inv1 (by intro z' h; exact absurd h (by omega)) (by omega)
      exact ⟨f3, Mf, (g1.trans g3).mono (by omega) (by omega), hPf, tail, hdone⟩

end HermiteSVP.Greedy
