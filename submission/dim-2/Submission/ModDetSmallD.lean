import Submission.ModDetCore

/-!
# `ModDetSmallD` — Branch 2 (`1 ≤ |det B| ≤ 287`): `mod D → centered-Euclidean HNF → Gauss`

Proves that whenever `1 ≤ |det(a, b)| ≤ 287`, PC `61` (`small_D`) runs to the final `ecall`
(PC `59` or PC `141`) within `265` cycles (`14 + 265 + 1 = 280` total cycles from entry) and
outputs a nonzero lattice vector satisfying `GammaPell` (`γ = 151232273264067 / 140737488355328`).
-/

namespace HermiteSVP.ModDet2
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-- Register invariant inside Branch 2 (`small_D`), carrying the phase flag `ph` in `x30`
(`1#64` for Pass A, `0#64` for Pass B). -/
structure AtSmallD (s : State) (i : Nat) (x1 y1 x2 y2 D : Int) (ph : Word) : Prop where
  pc : s.pc = pcWord i
  r19 : s.getReg .x19 = word x1
  r18 : s.getReg .x18 = word y1
  r20 : s.getReg .x20 = word x2
  r21 : s.getReg .x21 = word y2
  r28 : s.getReg .x28 = word D
  r30 : s.getReg .x30 = ph
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

/-- Register invariant at the shared Euclidean exit (`PC 107`) or HNF entry (`PC 112`),
holding the resulting vector `(x, g)` in `(x19, x18)`, `D` in `x28`, and phase `ph` in `x30`. -/
structure AtEucDone (s : State) (i : Nat) (x g D : Int) (ph : Word) : Prop where
  pc : s.pc = pcWord i
  r19 : s.getReg .x19 = word x
  r18 : s.getReg .x18 = word g
  r28 : s.getReg .x28 = word D
  r30 : s.getReg .x30 = ph
  dst : s.getReg .x11 = 0x200028
  flag : s.getReg .x5 = 1

/-! ## Step 1: `D = |det|`, `B mod D`, and folding `c', d'` into `[0, D/2]` (PCs `61..78`, `≤ 29` cyc) -/

private theorem tmod_spec {a D : Int} (hD : 0 < D) :
    (∃ q : Int, a.tmod D = a - q * D) ∧ -D < a.tmod D ∧ a.tmod D < D := by
  have heq : a.tmod D = a % D - (if 0 ≤ a ∨ D ∣ a then (0 : Int) else D) := by
    rw [Int.tmod_eq_emod]
    have hDna : (D.natAbs : Int) = D := Int.natAbs_of_nonneg hD.le
    split <;> simp [hDna]
  have hmod : a % D = a - (a / D) * D := by
    have := Int.emod_add_mul_ediv a D; linarith
  have h0 : 0 ≤ a % D := Int.emod_nonneg a (by omega)
  have hlt : a % D < D := Int.emod_lt_of_pos a hD
  refine ⟨⟨a / D + if 0 ≤ a ∨ D ∣ a then 0 else 1, ?_⟩, ?_, ?_⟩
  · rw [heq, hmod]; split <;> ring
  · rw [heq]; split
    · omega
    · next hn =>
      have hne : a % D ≠ 0 := fun hz => hn (Or.inr (Int.dvd_of_emod_eq_zero hz))
      omega
  · rw [heq]; split <;> omega

private theorem dvd_tmod_iff {a D g : Int} (hD : 0 < D) (hgD : g ∣ D) : g ∣ a.tmod D ↔ g ∣ a := by
  obtain ⟨⟨q, h1⟩, _, _⟩ := tmod_spec hD
  rw [h1]
  have hm : g ∣ q * D := dvd_mul_of_dvd_right hgD q
  constructor
  · intro h; have := dvd_add h hm; simpa [sub_add_cancel] using this
  · intro h; exact dvd_sub h hm

private theorem fold_y_math {a b : V} {x y D : Int} (hD : 0 < D) (hDeq : D = |det a b|)
    (hmem : combo a b (x, y)) (hy_lo : -D < y) (hy_hi : y < D) :
    let y1 := if y < 0 then y + D else y
    let x' := if D / 2 < y1 then -x else x
    let y' := if D / 2 < y1 then D - y1 else y1
    combo a b (x', y') ∧ 0 ≤ y' ∧ 2 * y' ≤ D ∧ |x'| = |x| ∧
    (∀ g : Int, g ∣ D → (g ∣ y' ↔ g ∣ y)) := by
  intro y1 x' y'
  have hy1_mem : combo a b (x, y1) := by
    dsimp [y1]; split
    · rw [hDeq]; simpa [add_zero] using combo_add hmem (combo_det_e2 a b)
    · exact hmem
  have hy1_rng : 0 ≤ y1 ∧ y1 < D := by dsimp [y1]; split <;> omega
  have hy1_dvd : ∀ g : Int, g ∣ D → (g ∣ y1 ↔ g ∣ y) := by
    intro g hgD; dsimp [y1]; split
    · constructor
      · intro h; have := dvd_sub h hgD; simpa using this
      · intro h; exact dvd_add h hgD
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [x', y']; split
    · rw [hDeq]
      have := combo_add (combo_neg hy1_mem) (combo_det_e2 a b)
      convert this using 1; unfold neg; ext <;> dsimp <;> ring
    · exact hy1_mem
  · dsimp [y']; split <;> omega
  · dsimp [y']; split <;> omega
  · dsimp [x']; split
    · exact abs_neg x
    · rfl
  · intro g hgD
    rw [← hy1_dvd g hgD]
    dsimp [y']; split
    · constructor
      · intro h; have := dvd_sub hgD h; simpa using this
      · intro h; exact dvd_sub hgD h
    · rfl

set_option maxHeartbeats 1500000 in
private theorem smallD_prep {s : State} {a b : V}
    (h : AfterDet s 61 a b) (hdet : det a b ≠ 0)
    (hD_le : |det a b| ≤ 287)
    (ha1 : Fit a.1) (ha2 : Fit a.2) (hb1 : Fit b.1) (hb2 : Fit b.2) :
    ∃ (t : State) (x1 y1 x2 y2 : Int),
      BRun regions2 image s t 29 ∧
      AtSmallD t 78 x1 y1 x2 y2 |det a b| 1#64 ∧
      combo a b (x1, y1) ∧ combo a b (x2, y2) ∧
      0 ≤ y1 ∧ 2 * y1 ≤ |det a b| ∧
      0 ≤ y2 ∧ 2 * y2 ≤ |det a b| ∧
      |x1| < |det a b| ∧ |x2| < |det a b| ∧
      (∀ g : Int, g ∣ |det a b| → (g ∣ y1 ↔ g ∣ a.2)) ∧
      (∀ g : Int, g ∣ |det a b| → (g ∣ y2 ↔ g ∣ b.2)) := by
  have h30 : s.getReg .x30 = 1#64 := by rw [h.r30, if_pos hD_le]
  set D := |det a b|
  have hDpos : 0 < D := abs_pos.mpr hdet
  have hdet_fit : Fit (det a b) := by
    have := abs_le.mp hD_le; unfold Fit; omega
  -- 61..62: D = |det|
  have hD_step : ∃ sD, BRun regions2 image s sD 2 ∧ AtSmallD sD 63 a.1 a.2 b.1 b.2 D 1#64 := by
    let s1 := execInstrBr s (.BGE .x28 .x0 8)
    have r1 : BRun regions2 image s s1 1 := oneStep 61 (.BGE .x28 .x0 8) h.pc rfl rfl rfl
    have cmp : BitVec.slt (s.getReg .x28) 0 = decide (det a b < 0) := by
      rw [h.det_, ← show word 0 = 0 from rfl, wcmp hdet_fit (by unfold Fit; decide)]
    by_cases hneg : det a b < 0
    · have s1eq : s1 = s.setPC (s.pc + 4) := by
        simp only [s1, execInstrBr, zeroReg, cmp, hneg, decide_true, not_true_eq_false, ite_false]
      have pc1 : s1.pc = pcWord 62 := by simp [s1eq, h.pc, pcWord]
      let s2 := execInstrBr s1 (.SUB .x28 .x0 .x28)
      have r2 : BRun regions2 image s1 s2 1 := oneStep 62 (.SUB .x28 .x0 .x28) pc1 rfl rfl rfl
      have pc2 : s2.pc = pcWord 63 := by simp [s2, execInstrBr, pc1, pcWord]
      have hDeq : -det a b = D := (abs_of_neg hneg).symm
      refine ⟨s2, r1.thenDo r2, ⟨pc2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals simp [s2, s1eq, execInstrBr, h.ax, h.ay, h.bx, h.by_, h.det_, h30, h.dst, h.flag, hDeq]
    · have s1eq : s1 = s.setPC (s.pc + signExtend13 8) := by
        simp only [s1, execInstrBr, zeroReg, cmp, hneg, decide_false, not_false_eq_true, ite_true] <;> simp
      have pc1 : s1.pc = pcWord 63 := by simp [s1eq, h.pc, pcWord, signExtend13]
      have hDeq : det a b = D := (abs_of_nonneg (by omega)).symm
      refine ⟨s1, r1.mono (by decide), ⟨pc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals simp [s1eq, h.ax, h.ay, h.bx, h.by_, h.det_, h30, h.dst, h.flag, hDeq]
  obtain ⟨sD, rD, hSD⟩ := hD_step
  -- 63..66: 4 REM instructions (16 cycles) + 67: srli x29, x28, 1 (1 cycle)
  let s1 := execInstrBr sD (.REM .x18 .x18 .x28)
  have r1 : BRun regions2 image sD s1 4 := oneStep 63 (.REM .x18 .x18 .x28) hSD.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 64 := by simp [s1, execInstrBr, hSD.pc, pcWord]
  let s2 := execInstrBr s1 (.REM .x21 .x21 .x28)
  have r2 : BRun regions2 image s1 s2 4 := oneStep 64 (.REM .x21 .x21 .x28) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 65 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.REM .x19 .x19 .x28)
  have r3 : BRun regions2 image s2 s3 4 := oneStep 65 (.REM .x19 .x19 .x28) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 66 := by simp [s3, execInstrBr, pc2, pcWord]
  let s4 := execInstrBr s3 (.REM .x20 .x20 .x28)
  have r4 : BRun regions2 image s3 s4 4 := oneStep 66 (.REM .x20 .x20 .x28) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 67 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.SRLI .x29 .x28 1)
  have r5 : BRun regions2 image s4 s5 1 := oneStep 67 (.SRLI .x29 .x28 1) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 68 := by simp [s5, execInstrBr, pc4, pcWord]
  have hrem18 : rv64_rem (word a.2) (word D) = word (a.2.tmod D) := wrem ha2 hDpos (by omega)
  have hrem21 : rv64_rem (word b.2) (word D) = word (b.2.tmod D) := wrem hb2 hDpos (by omega)
  have hrem19 : rv64_rem (word a.1) (word D) = word (a.1.tmod D) := wrem ha1 hDpos (by omega)
  have hrem20 : rv64_rem (word b.1) (word D) = word (b.1.tmod D) := wrem hb1 hDpos (by omega)
  have hsh : word D >>> (1 : Nat) = word (D / 2) := wshiftHalf hDpos.le (by omega)
  set x10 := a.1.tmod D
  set y10 := a.2.tmod D
  set x20 := b.1.tmod D
  set y20 := b.2.tmod D
  have hs5_regs : AtSmallD s5 68 x10 y10 x20 y20 D 1#64 ∧ s5.getReg .x29 = word (D / 2) := by
    refine ⟨⟨pc5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp [s5, s4, s3, s2, s1, execInstrBr, hSD.r19, hSD.r18, hSD.r20, hSD.r21, hSD.r28,
      hSD.r30, hSD.dst, hSD.flag, hrem18, hrem21, hrem19, hrem20, hsh]
  obtain ⟨⟨qa1, hqa1⟩, hxa1, hxa2⟩ := tmod_spec (a := a.1) hDpos
  obtain ⟨⟨qc1, hqc1⟩, hyc1, hyc2⟩ := tmod_spec (a := a.2) hDpos
  obtain ⟨⟨qb1, hqb1⟩, hxb1, hxb2⟩ := tmod_spec (a := b.1) hDpos
  obtain ⟨⟨qd1, hqd1⟩, hyd1, hyd2⟩ := tmod_spec (a := b.2) hDpos
  have hmem10 : combo a b (x10, y10) := by
    change combo a b (a.1.tmod D, a.2.tmod D)
    rw [hqa1, hqc1]; exact combo_mod_det (combo_left a b) qa1 qc1
  have hmem20 : combo a b (x20, y20) := by
    change combo a b (b.1.tmod D, b.2.tmod D)
    rw [hqb1, hqd1]; exact combo_mod_det (combo_right a b) qb1 qd1
  -- Fold c' (PCs 68..73, ≤ 5 cycles)
  set y1a := if y10 < 0 then y10 + D else y10
  set x1f := if D / 2 < y1a then -x10 else x10
  set y1f := if D / 2 < y1a then D - y1a else y1a
  have hfold1 : ∃ s6, BRun regions2 image s5 s6 5 ∧ AtSmallD s6 73 x1f y1f x20 y20 D 1#64 ∧ s6.getReg .x29 = word (D / 2) := by
    have hs5a : ∃ sa, BRun regions2 image s5 sa 2 ∧ AtSmallD sa 70 x10 y1a x20 y20 D 1#64 ∧ sa.getReg .x29 = word (D / 2) := by
      let t1 := execInstrBr s5 (.BGE .x18 .x0 8)
      have rt1 : BRun regions2 image s5 t1 1 := oneStep 68 (.BGE .x18 .x0 8) hs5_regs.1.pc rfl rfl rfl
      have cmp : BitVec.slt (s5.getReg .x18) 0 = decide (y10 < 0) := by
        rw [hs5_regs.1.r18, ← show word 0 = 0 from rfl, wcmp (by unfold Fit; omega) (by unfold Fit; decide)]
      by_cases hneg : y10 < 0
      · have t1eq : t1 = s5.setPC (s5.pc + 4) := by
          simp only [t1, execInstrBr, zeroReg, cmp, hneg, decide_true, not_true_eq_false, ite_false]
        have pct1 : t1.pc = pcWord 69 := by simp [t1eq, hs5_regs.1.pc, pcWord]
        let t2 := execInstrBr t1 (.ADD .x18 .x18 .x28)
        have rt2 : BRun regions2 image t1 t2 1 := oneStep 69 (.ADD .x18 .x18 .x28) pct1 rfl rfl rfl
        have pct2 : t2.pc = pcWord 70 := by simp [t2, execInstrBr, pct1, pcWord]
        have hy : y1a = y10 + D := if_pos hneg
        refine ⟨t2, rt1.thenDo rt2, ⟨pct2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        all_goals simp [t2, t1eq, execInstrBr, hy, hs5_regs.1.r19, hs5_regs.1.r18, hs5_regs.1.r20,
          hs5_regs.1.r21, hs5_regs.1.r28, hs5_regs.1.r30, hs5_regs.1.dst, hs5_regs.1.flag, hs5_regs.2]
      · have t1eq : t1 = s5.setPC (s5.pc + signExtend13 8) := by
          simp only [t1, execInstrBr, zeroReg, cmp, hneg, decide_false, not_false_eq_true, ite_true] <;> simp
        have pct1 : t1.pc = pcWord 70 := by simp [t1eq, hs5_regs.1.pc, pcWord, signExtend13]
        have hy : y1a = y10 := if_neg hneg
        refine ⟨t1, rt1.mono (by decide), ⟨pct1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        all_goals simp [t1eq, hy, hs5_regs.1.r19, hs5_regs.1.r18, hs5_regs.1.r20,
          hs5_regs.1.r21, hs5_regs.1.r28, hs5_regs.1.r30, hs5_regs.1.dst, hs5_regs.1.flag, hs5_regs.2]
    obtain ⟨sa, rsa, hsa, hsa29⟩ := hs5a
    let t1 := execInstrBr sa (.BGE .x29 .x18 12)
    have rt1 : BRun regions2 image sa t1 1 := oneStep 70 (.BGE .x29 .x18 12) hsa.pc rfl rfl rfl
    have hy1a_rng : 0 ≤ y1a ∧ y1a < D := by dsimp [y1a]; split <;> omega
    have cmp : BitVec.slt (sa.getReg .x29) (sa.getReg .x18) = decide (D / 2 < y1a) := by
      rw [hsa29, hsa.r18, wcmp (by unfold Fit; omega) (by unfold Fit; omega)]
    by_cases hgt : D / 2 < y1a
    · have t1eq : t1 = sa.setPC (sa.pc + 4) := by
        simp only [t1, execInstrBr, cmp, hgt, decide_true, not_true_eq_false, ite_false]
      have pct1 : t1.pc = pcWord 71 := by simp [t1eq, hsa.pc, pcWord]
      let t2 := execInstrBr t1 (.SUB .x18 .x28 .x18)
      have rt2 : BRun regions2 image t1 t2 1 := oneStep 71 (.SUB .x18 .x28 .x18) pct1 rfl rfl rfl
      have pct2 : t2.pc = pcWord 72 := by simp [t2, execInstrBr, pct1, pcWord]
      let t3 := execInstrBr t2 (.SUB .x19 .x0 .x19)
      have rt3 : BRun regions2 image t2 t3 1 := oneStep 72 (.SUB .x19 .x0 .x19) pct2 rfl rfl rfl
      have pct3 : t3.pc = pcWord 73 := by simp [t3, execInstrBr, pct2, pcWord]
      have hx : x1f = -x10 := if_pos hgt
      have hy : y1f = D - y1a := if_pos hgt
      refine ⟨t3, rsa.thenDo (rt1 |>.thenDo rt2 |>.thenDo rt3), ⟨pct3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp [t3, t2, t1eq, execInstrBr, hx, hy, hsa.r19, hsa.r18, hsa.r20, hsa.r21, hsa.r28, hsa.r30, hsa.dst, hsa.flag, hsa29]
    · have t1eq : t1 = sa.setPC (sa.pc + signExtend13 12) := by
        simp only [t1, execInstrBr, cmp, hgt, decide_false, not_false_eq_true, ite_true] <;> simp
      have pct1 : t1.pc = pcWord 73 := by simp [t1eq, hsa.pc, pcWord, signExtend13]
      have hx : x1f = x10 := if_neg hgt
      have hy : y1f = y1a := if_neg hgt
      refine ⟨t1, (rsa.thenDo rt1).mono (by decide), ⟨pct1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      all_goals simp [t1eq, hx, hy, hsa.r19, hsa.r18, hsa.r20, hsa.r21, hsa.r28, hsa.r30, hsa.dst, hsa.flag, hsa29]
  obtain ⟨s6, r6, hs6, hs6_29⟩ := hfold1
  -- Fold d' (PCs 73..78, ≤ 5 cycles)
  set y2a := if y20 < 0 then y20 + D else y20
  set x2f := if D / 2 < y2a then -x20 else x20
  set y2f := if D / 2 < y2a then D - y2a else y2a
  have hfold2 : ∃ s7, BRun regions2 image s6 s7 5 ∧ AtSmallD s7 78 x1f y1f x2f y2f D 1#64 := by
    have hs6a : ∃ sa, BRun regions2 image s6 sa 2 ∧ AtSmallD sa 75 x1f y1f x20 y2a D 1#64 ∧ sa.getReg .x29 = word (D / 2) := by
      let t1 := execInstrBr s6 (.BGE .x21 .x0 8)
      have rt1 : BRun regions2 image s6 t1 1 := oneStep 73 (.BGE .x21 .x0 8) hs6.pc rfl rfl rfl
      have cmp : BitVec.slt (s6.getReg .x21) 0 = decide (y20 < 0) := by
        rw [hs6.r21, ← show word 0 = 0 from rfl, wcmp (by unfold Fit; omega) (by unfold Fit; decide)]
      by_cases hneg : y20 < 0
      · have t1eq : t1 = s6.setPC (s6.pc + 4) := by
          simp only [t1, execInstrBr, zeroReg, cmp, hneg, decide_true, not_true_eq_false, ite_false]
        have pct1 : t1.pc = pcWord 74 := by simp [t1eq, hs6.pc, pcWord]
        let t2 := execInstrBr t1 (.ADD .x21 .x21 .x28)
        have rt2 : BRun regions2 image t1 t2 1 := oneStep 74 (.ADD .x21 .x21 .x28) pct1 rfl rfl rfl
        have pct2 : t2.pc = pcWord 75 := by simp [t2, execInstrBr, pct1, pcWord]
        have hy : y2a = y20 + D := if_pos hneg
        refine ⟨t2, rt1.thenDo rt2, ⟨pct2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        all_goals simp [t2, t1eq, execInstrBr, hy, hs6.r19, hs6.r18, hs6.r20, hs6.r21, hs6.r28, hs6.r30, hs6.dst, hs6.flag, hs6_29]
      · have t1eq : t1 = s6.setPC (s6.pc + signExtend13 8) := by
          simp only [t1, execInstrBr, zeroReg, cmp, hneg, decide_false, not_false_eq_true, ite_true] <;> simp
        have pct1 : t1.pc = pcWord 75 := by simp [t1eq, hs6.pc, pcWord, signExtend13]
        have hy : y2a = y20 := if_neg hneg
        refine ⟨t1, rt1.mono (by decide), ⟨pct1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        all_goals simp [t1eq, hy, hs6.r19, hs6.r18, hs6.r20, hs6.r21, hs6.r28, hs6.r30, hs6.dst, hs6.flag, hs6_29]
    obtain ⟨sa, rsa, hsa, hsa29⟩ := hs6a
    let t1 := execInstrBr sa (.BGE .x29 .x21 12)
    have rt1 : BRun regions2 image sa t1 1 := oneStep 75 (.BGE .x29 .x21 12) hsa.pc rfl rfl rfl
    have hy2a_rng : 0 ≤ y2a ∧ y2a < D := by dsimp [y2a]; split <;> omega
    have cmp : BitVec.slt (sa.getReg .x29) (sa.getReg .x21) = decide (D / 2 < y2a) := by
      rw [hsa29, hsa.r21, wcmp (by unfold Fit; omega) (by unfold Fit; omega)]
    by_cases hgt : D / 2 < y2a
    · have t1eq : t1 = sa.setPC (sa.pc + 4) := by
        simp only [t1, execInstrBr, cmp, hgt, decide_true, not_true_eq_false, ite_false]
      have pct1 : t1.pc = pcWord 76 := by simp [t1eq, hsa.pc, pcWord]
      let t2 := execInstrBr t1 (.SUB .x21 .x28 .x21)
      have rt2 : BRun regions2 image t1 t2 1 := oneStep 76 (.SUB .x21 .x28 .x21) pct1 rfl rfl rfl
      have pct2 : t2.pc = pcWord 77 := by simp [t2, execInstrBr, pct1, pcWord]
      let t3 := execInstrBr t2 (.SUB .x20 .x0 .x20)
      have rt3 : BRun regions2 image t2 t3 1 := oneStep 77 (.SUB .x20 .x0 .x20) pct2 rfl rfl rfl
      have pct3 : t3.pc = pcWord 78 := by simp [t3, execInstrBr, pct2, pcWord]
      have hx : x2f = -x20 := if_pos hgt
      have hy : y2f = D - y2a := if_pos hgt
      refine ⟨t3, rsa.thenDo (rt1 |>.thenDo rt2 |>.thenDo rt3), ⟨pct3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals simp [t3, t2, t1eq, execInstrBr, hx, hy, hsa.r19, hsa.r18, hsa.r20, hsa.r21, hsa.r28, hsa.r30, hsa.dst, hsa.flag]
    · have t1eq : t1 = sa.setPC (sa.pc + signExtend13 12) := by
        simp only [t1, execInstrBr, cmp, hgt, decide_false, not_false_eq_true, ite_true] <;> simp
      have pct1 : t1.pc = pcWord 78 := by simp [t1eq, hsa.pc, pcWord, signExtend13]
      have hx : x2f = x20 := if_neg hgt
      have hy : y2f = y2a := if_neg hgt
      refine ⟨t1, (rsa.thenDo rt1).mono (by decide), ⟨pct1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      all_goals simp [t1eq, hx, hy, hsa.r19, hsa.r18, hsa.r20, hsa.r21, hsa.r28, hsa.r30, hsa.dst, hsa.flag]
  obtain ⟨s7, r7, hs7⟩ := hfold2
  obtain ⟨hm1, hy10', hy1D, hx1abs, hd1⟩ := fold_y_math hDpos rfl hmem10 hyc1 hyc2
  obtain ⟨hm2, hy20', hy2D, hx2abs, hd2⟩ := fold_y_math hDpos rfl hmem20 hyd1 hyd2
  refine ⟨s7, x1f, y1f, x2f, y2f, (rD |>.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4
    |>.thenDo r5 |>.thenDo r6 |>.thenDo r7).mono (by decide), hs7, hm1, hm2, hy10', hy1D, hy20', hy2D,
    ?_, ?_, ?_, ?_⟩
  · rw [hx1abs]; exact abs_lt.mpr ⟨hxa1, hxa2⟩
  · rw [hx2abs]; exact abs_lt.mpr ⟨hxb1, hxb2⟩
  · intro g hgD; rw [hd1 g hgD, dvd_tmod_iff hDpos hgD]
  · intro g hgD; rw [hd2 g hgD, dvd_tmod_iff hDpos hgD]

/-! ## Step 2: Shared centered-Euclidean half-steps (PCs `81..106`) -/

private theorem ceuc_word_div {y_hi y_lo : Int} (hlo : 0 < y_lo) (hle : y_lo ≤ y_hi) (hhi : y_hi ≤ 287) :
    rv64_divu (word (y_hi + y_lo / 2)) (word y_lo) = word (ceucQ y_hi y_lo) :=
  wdiv (by omega) hlo (by omega) (by omega)

/-- Overflow preservation for a single centered Euclidean step. -/
private theorem ceuc_overflow_step {x_hi y_hi x_lo y_lo B : Int}
    (hlo : 0 < y_lo) (hle : y_lo ≤ y_hi) (hB1 : |x_lo| * y_hi ≤ B) (hB2 : |x_hi| * y_lo ≤ B) :
    let q := ceucQ y_hi y_lo
    let r := |y_hi - q * y_lo|
    let x' := if y_hi - q * y_lo < 0 then -(x_hi - q * x_lo) else x_hi - q * x_lo
    |x'| * y_lo ≤ 3 * B ∧ |x_lo| * r ≤ 3 * B := by
  intro q r x'
  obtain ⟨hq1, hqmul, hr2, _, _⟩ := ceuc_step_spec hlo hle
  have hBnn : 0 ≤ B := le_trans (mul_nonneg (abs_nonneg _) (by omega)) hB1
  have hx'abs : |x'| = |x_hi - q * x_lo| := by
    dsimp [x']; split
    · exact abs_neg _
    · rfl
  have htri : |x_hi - q * x_lo| ≤ |x_hi| + q * |x_lo| := by
    have h1 := abs_sub x_hi (q * x_lo)
    rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ q)] at h1
    exact h1
  constructor
  · rw [hx'abs]
    have h1 : |x_hi - q * x_lo| * y_lo ≤ |x_hi| * y_lo + (q * y_lo) * |x_lo| := by
      nlinarith only [htri, hlo]
    have h2 : (q * y_lo) * |x_lo| ≤ (2 * y_hi) * |x_lo| := by
      have : q * y_lo ≤ 2 * y_hi := by dsimp [q]; omega
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    nlinarith only [h1, h2, hB1, hB2]
  · have h1 : |x_lo| * r ≤ |x_lo| * y_hi :=
      mul_le_mul_of_nonneg_left (by dsimp [r, q]; omega) (abs_nonneg _)
    nlinarith only [h1, hB1, hBnn]

set_option maxHeartbeats 1500000 in
/-- Half-step `euc1` (PCs `81..92`, reduces `(x2, y2)` by `(x1, y1)`). -/
private theorem step_euc1 {s : State} {a b : V} {x1 y1 x2 y2 D B : Int} {ph : Word}
    (h : AtSmallD s 81 x1 y1 x2 y2 D ph)
    (hy1 : 0 < y1) (hle : y1 ≤ y2) (hy2 : y2 ≤ 287)
    (hB1 : |x1| * y2 ≤ B) (hB2 : |x2| * y1 ≤ B) (hB : B ≤ 2 ^ 55)
    (hm1 : combo a b (x1, y1)) (hm2 : combo a b (x2, y2)) :
    let q := ceucQ y2 y1
    let r0 := y2 - q * y1
    let r := |r0|
    let x2' := if r0 < 0 then -(x2 - q * x1) else x2 - q * x1
    ∃ t, if r = 0
      then BRun regions2 image s t 16 ∧ AtEucDone t 107 x1 y1 D ph
      else BRun regions2 image s t 16 ∧ AtSmallD t 94 x1 y1 x2' r D ph ∧
        combo a b (x2', r) ∧ |x2'| * y1 ≤ 3 * B ∧ |x1| * r ≤ 3 * B := by
  intro q r0 r x2'
  have hsh : word y1 >>> (1 : Nat) = word (y1 / 2) := wshiftHalf hy1.le (by omega)
  have hdiv : rv64_divu (word (y2 + y1 / 2)) (word y1) = word q := ceuc_word_div hy1 hle hy2
  obtain ⟨hq1, hqmul, hr2, _, _⟩ := ceuc_step_spec hy1 hle
  have hr_le : r ≤ y1 := by dsimp [r, r0, q]; omega
  have hr0_abs := abs_le.mp (show |r0| ≤ y1 from hr_le)
  have hr0_fit : Fit r0 := by unfold Fit; omega
  have hr_fit : Fit r := by have := abs_nonneg r0; unfold Fit; dsimp [r] at *; omega
  let s1 := execInstrBr s (.SRLI .x26 .x18 1)
  have r1 : BRun regions2 image s s1 1 := oneStep 81 (.SRLI .x26 .x18 1) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 82 := by simp [s1, execInstrBr, h.pc, pcWord]
  let s2 := execInstrBr s1 (.ADD .x26 .x21 .x26)
  have r2 : BRun regions2 image s1 s2 1 := oneStep 82 (.ADD .x26 .x21 .x26) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 83 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.DIVU .x26 .x26 .x18)
  have r3 : BRun regions2 image s2 s3 4 := oneStep 83 (.DIVU .x26 .x26 .x18) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 84 := by simp [s3, execInstrBr, pc2, pcWord]
  let s4 := execInstrBr s3 (.MUL .x27 .x26 .x18)
  have r4 : BRun regions2 image s3 s4 2 := oneStep 84 (.MUL .x27 .x26 .x18) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 85 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.SUB .x21 .x21 .x27)
  have r5 : BRun regions2 image s4 s5 1 := oneStep 85 (.SUB .x21 .x21 .x27) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 86 := by simp [s5, execInstrBr, pc4, pcWord]
  let s6 := execInstrBr s5 (.MUL .x27 .x26 .x19)
  have r6 : BRun regions2 image s5 s6 2 := oneStep 86 (.MUL .x27 .x26 .x19) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 87 := by simp [s6, execInstrBr, pc5, pcWord]
  let s7 := execInstrBr s6 (.SUB .x20 .x20 .x27)
  have r7 : BRun regions2 image s6 s7 1 := oneStep 87 (.SUB .x20 .x20 .x27) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 88 := by simp [s7, execInstrBr, pc6, pcWord]
  have run7 := r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
  have hqreg : s3.getReg .x26 = word q := by simp [s3, s2, s1, execInstrBr, h.r18, h.r21, hsh, hdiv]
  have hs7_21 : s7.getReg .x21 = word r0 := by
    simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r21, h.r18, hsh, hdiv, r0]
  have hs7_20 : s7.getReg .x20 = word (x2 - q * x1) := by
    simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r20, h.r19, h.r21, h.r18, hsh, hdiv]
  -- 88..90: abs
  have habs_blk : ∃ sA, (if r0 < 0 then BRun regions2 image s7 sA 3 else BRun regions2 image s7 sA 1) ∧
      AtSmallD sA 91 x1 y1 x2' r D ph := by
    let t1 := execInstrBr s7 (.BGE .x21 .x0 12)
    have rt1 : BRun regions2 image s7 t1 1 := oneStep 88 (.BGE .x21 .x0 12) pc7 rfl rfl rfl
    have cmp : BitVec.slt (s7.getReg .x21) 0#64 = decide (r0 < 0) := by
      rw [hs7_21, ← show word 0 = 0#64 from rfl, wcmp hr0_fit (by unfold Fit; decide)]
    by_cases hneg : r0 < 0
    · have t1eq : t1 = s7.setPC (s7.pc + 4) := by
        simp [t1, execInstrBr, cmp, hneg]
      have pct1 : t1.pc = pcWord 89 := by simp [t1eq, pc7, pcWord]
      let t2 := execInstrBr t1 (.SUB .x21 .x0 .x21)
      have rt2 : BRun regions2 image t1 t2 1 := oneStep 89 (.SUB .x21 .x0 .x21) pct1 rfl rfl rfl
      have pct2 : t2.pc = pcWord 90 := by simp [t2, execInstrBr, pct1, pcWord]
      let t3 := execInstrBr t2 (.SUB .x20 .x0 .x20)
      have rt3 : BRun regions2 image t2 t3 1 := oneStep 90 (.SUB .x20 .x0 .x20) pct2 rfl rfl rfl
      have pct3 : t3.pc = pcWord 91 := by simp [t3, execInstrBr, pct2, pcWord]
      have hr_eq : -r0 = r := (abs_of_neg hneg).symm
      have hx_eq : -(x2 - q * x1) = x2' := (if_pos hneg).symm
      refine ⟨t3, by rw [if_pos hneg]; exact rt1 |>.thenDo rt2 |>.thenDo rt3, ⟨pct3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r19]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r18]
      · simp [t3, t2, t1eq, execInstrBr, hs7_20, hx_eq]
      · simp [t3, t2, t1eq, execInstrBr, hs7_21, hr_eq]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r28]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r30]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dst]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.flag]
    · have t1eq : t1 = s7.setPC (s7.pc + signExtend13 12) := by
        simp [t1, execInstrBr, cmp, hneg]
      have pct1 : t1.pc = pcWord 91 := by simp [t1eq, pc7, pcWord, signExtend13]
      have hr_eq : r0 = r := (abs_of_nonneg (by omega)).symm
      have hx_eq : x2 - q * x1 = x2' := (if_neg hneg).symm
      refine ⟨t1, by rw [if_neg hneg]; exact rt1, ⟨pct1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r19]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r18]
      · simp [t1eq, execInstrBr, hs7_20, hx_eq]
      · simp [t1eq, execInstrBr, hs7_21, hr_eq]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r28]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r30]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dst]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.flag]
  obtain ⟨sA, rA, hSA⟩ := habs_blk
  let sB := execInstrBr sA (.BNE .x21 .x0 12)
  have rB : BRun regions2 image sA sB 1 := oneStep 91 (.BNE .x21 .x0 12) hSA.pc rfl rfl rfl
  have hzero : sA.getReg .x21 = 0#64 ↔ r = 0 := by rw [hSA.r21, weq_zero_iff hr_fit]
  by_cases hz : r = 0
  · have hnn : ¬ (r0 < 0) := by dsimp [r] at hz; have := abs_eq_zero.mp hz; omega
    rw [if_neg hnn] at rA
    have sBeq : sB = sA.setPC (sA.pc + 4) := by
      simp [sB, execInstrBr, hzero, hz]
    have pcB : sB.pc = pcWord 92 := by simp [sBeq, hSA.pc, pcWord]
    let sC := execInstrBr sB (.JAL .x0 60)
    have rC : BRun regions2 image sB sC 1 := oneStep 92 (.JAL .x0 60) pcB rfl rfl rfl
    have pcC : sC.pc = pcWord 107 := by simp [sC, execInstrBr, pcB, pcWord, signExtend21]
    refine ⟨sC, ?_⟩
    rw [if_pos hz]
    refine ⟨(run7 |>.thenDo rA |>.thenDo rB |>.thenDo rC).mono (by decide), ⟨pcC, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp [sC, sBeq, execInstrBr, hSA.r19, hSA.r18, hSA.r28, hSA.r30, hSA.dst, hSA.flag]
  · have rA3 : BRun regions2 image s7 sA 3 := by
      by_cases hneg : r0 < 0
      · rw [if_pos hneg] at rA; exact rA
      · rw [if_neg hneg] at rA; exact rA.mono (by decide)
    have sBeq : sB = sA.setPC (sA.pc + signExtend13 12) := by
      simp [sB, execInstrBr, hzero, hz]
    have pcB : sB.pc = pcWord 94 := by simp [sBeq, hSA.pc, pcWord, signExtend13]
    have hmem' : combo a b (x2', r) := by
      have hsub := combo_subMul hm1 hm2 q
      dsimp [x2', r, r0]
      by_cases hneg : y2 - q * y1 < 0
      · rw [if_pos hneg, abs_of_neg hneg]
        convert combo_neg hsub using 1
        unfold neg red; ext <;> dsimp <;> ring
      · rw [if_neg hneg, abs_of_nonneg (by omega)]
        exact hsub
    have hov := ceuc_overflow_step hy1 hle hB1 hB2
    refine ⟨sB, ?_⟩
    rw [if_neg hz]
    refine ⟨run7 |>.thenDo rA3 |>.thenDo rB, ⟨pcB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmem', hov.1, hov.2⟩
    all_goals simp [sBeq, hSA.r19, hSA.r18, hSA.r20, hSA.r21, hSA.r28, hSA.r30, hSA.dst, hSA.flag]

set_option maxHeartbeats 1500000 in
/-- Half-step `euc2` (PCs `94..104`, plus exit `105..106`, reduces `(x1, y1)` by `(x2, y2)`). -/
private theorem step_euc2 {s : State} {a b : V} {x1 y1 x2 y2 D B : Int} {ph : Word}
    (h : AtSmallD s 94 x1 y1 x2 y2 D ph)
    (hy2 : 0 < y2) (hle : y2 ≤ y1) (hy1 : y1 ≤ 287)
    (hB1 : |x2| * y1 ≤ B) (hB2 : |x1| * y2 ≤ B) (hB : B ≤ 2 ^ 55)
    (hm1 : combo a b (x1, y1)) (hm2 : combo a b (x2, y2)) :
    let q := ceucQ y1 y2
    let r0 := y1 - q * y2
    let r := |r0|
    let x1' := if r0 < 0 then -(x1 - q * x2) else x1 - q * x2
    ∃ t, if r = 0
      then BRun regions2 image s t 16 ∧ AtEucDone t 107 x2 y2 D ph
      else BRun regions2 image s t 16 ∧ AtSmallD t 81 x1' r x2 y2 D ph ∧
        combo a b (x1', r) ∧ |x1'| * y2 ≤ 3 * B ∧ |x2| * r ≤ 3 * B := by
  intro q r0 r x1'
  have hsh : word y2 >>> (1 : Nat) = word (y2 / 2) := wshiftHalf hy2.le (by omega)
  have hdiv : rv64_divu (word (y1 + y2 / 2)) (word y2) = word q := ceuc_word_div hy2 hle hy1
  obtain ⟨hq1, hqmul, hr2, _, _⟩ := ceuc_step_spec hy2 hle
  have hr_le : r ≤ y2 := by dsimp [r, r0, q]; omega
  have hr0_abs := abs_le.mp (show |r0| ≤ y2 from hr_le)
  have hr0_fit : Fit r0 := by unfold Fit; omega
  have hr_fit : Fit r := by have := abs_nonneg r0; unfold Fit; dsimp [r] at *; omega
  let s1 := execInstrBr s (.SRLI .x26 .x21 1)
  have r1 : BRun regions2 image s s1 1 := oneStep 94 (.SRLI .x26 .x21 1) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 95 := by simp [s1, execInstrBr, h.pc, pcWord]
  let s2 := execInstrBr s1 (.ADD .x26 .x18 .x26)
  have r2 : BRun regions2 image s1 s2 1 := oneStep 95 (.ADD .x26 .x18 .x26) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 96 := by simp [s2, execInstrBr, pc1, pcWord]
  let s3 := execInstrBr s2 (.DIVU .x26 .x26 .x21)
  have r3 : BRun regions2 image s2 s3 4 := oneStep 96 (.DIVU .x26 .x26 .x21) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 97 := by simp [s3, execInstrBr, pc2, pcWord]
  let s4 := execInstrBr s3 (.MUL .x27 .x26 .x21)
  have r4 : BRun regions2 image s3 s4 2 := oneStep 97 (.MUL .x27 .x26 .x21) pc3 rfl rfl rfl
  have pc4 : s4.pc = pcWord 98 := by simp [s4, execInstrBr, pc3, pcWord]
  let s5 := execInstrBr s4 (.SUB .x18 .x18 .x27)
  have r5 : BRun regions2 image s4 s5 1 := oneStep 98 (.SUB .x18 .x18 .x27) pc4 rfl rfl rfl
  have pc5 : s5.pc = pcWord 99 := by simp [s5, execInstrBr, pc4, pcWord]
  let s6 := execInstrBr s5 (.MUL .x27 .x26 .x20)
  have r6 : BRun regions2 image s5 s6 2 := oneStep 99 (.MUL .x27 .x26 .x20) pc5 rfl rfl rfl
  have pc6 : s6.pc = pcWord 100 := by simp [s6, execInstrBr, pc5, pcWord]
  let s7 := execInstrBr s6 (.SUB .x19 .x19 .x27)
  have r7 : BRun regions2 image s6 s7 1 := oneStep 100 (.SUB .x19 .x19 .x27) pc6 rfl rfl rfl
  have pc7 : s7.pc = pcWord 101 := by simp [s7, execInstrBr, pc6, pcWord]
  have run7 := r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
  have hqreg : s3.getReg .x26 = word q := by simp [s3, s2, s1, execInstrBr, h.r18, h.r21, hsh, hdiv]
  have hs7_18 : s7.getReg .x18 = word r0 := by
    simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r21, h.r18, hsh, hdiv, r0]
  have hs7_19 : s7.getReg .x19 = word (x1 - q * x2) := by
    simp [s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r20, h.r19, h.r21, h.r18, hsh, hdiv]
  have habs_blk : ∃ sA, (if r0 < 0 then BRun regions2 image s7 sA 3 else BRun regions2 image s7 sA 1) ∧
      AtSmallD sA 104 x1' r x2 y2 D ph := by
    let t1 := execInstrBr s7 (.BGE .x18 .x0 12)
    have rt1 : BRun regions2 image s7 t1 1 := oneStep 101 (.BGE .x18 .x0 12) pc7 rfl rfl rfl
    have cmp : BitVec.slt (s7.getReg .x18) 0#64 = decide (r0 < 0) := by
      rw [hs7_18, ← show word 0 = 0#64 from rfl, wcmp hr0_fit (by unfold Fit; decide)]
    by_cases hneg : r0 < 0
    · have t1eq : t1 = s7.setPC (s7.pc + 4) := by
        simp [t1, execInstrBr, cmp, hneg]
      have pct1 : t1.pc = pcWord 102 := by simp [t1eq, pc7, pcWord]
      let t2 := execInstrBr t1 (.SUB .x18 .x0 .x18)
      have rt2 : BRun regions2 image t1 t2 1 := oneStep 102 (.SUB .x18 .x0 .x18) pct1 rfl rfl rfl
      have pct2 : t2.pc = pcWord 103 := by simp [t2, execInstrBr, pct1, pcWord]
      let t3 := execInstrBr t2 (.SUB .x19 .x0 .x19)
      have rt3 : BRun regions2 image t2 t3 1 := oneStep 103 (.SUB .x19 .x0 .x19) pct2 rfl rfl rfl
      have pct3 : t3.pc = pcWord 104 := by simp [t3, execInstrBr, pct2, pcWord]
      have hr_eq : -r0 = r := (abs_of_neg hneg).symm
      have hx_eq : -(x1 - q * x2) = x1' := (if_pos hneg).symm
      refine ⟨t3, by rw [if_pos hneg]; exact rt1 |>.thenDo rt2 |>.thenDo rt3, ⟨pct3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [t3, t2, t1eq, execInstrBr, hs7_19, hx_eq]
      · simp [t3, t2, t1eq, execInstrBr, hs7_18, hr_eq]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r20]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r21]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r28]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r30]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dst]
      · simp [t3, t2, t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.flag]
    · have t1eq : t1 = s7.setPC (s7.pc + signExtend13 12) := by
        simp [t1, execInstrBr, cmp, hneg]
      have pct1 : t1.pc = pcWord 104 := by simp [t1eq, pc7, pcWord, signExtend13]
      have hr_eq : r0 = r := (abs_of_nonneg (by omega)).symm
      have hx_eq : x1 - q * x2 = x1' := (if_neg hneg).symm
      refine ⟨t1, by rw [if_neg hneg]; exact rt1, ⟨pct1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp [t1eq, execInstrBr, hs7_19, hx_eq]
      · simp [t1eq, execInstrBr, hs7_18, hr_eq]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r20]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r21]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r28]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.r30]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.dst]
      · simp [t1eq, s7, s6, s5, s4, s3, s2, s1, execInstrBr, h.flag]
  obtain ⟨sA, rA, hSA⟩ := habs_blk
  let sB := execInstrBr sA (.BNE .x18 .x0 (-92))
  have rB : BRun regions2 image sA sB 1 := oneStep 104 (.BNE .x18 .x0 (-92)) hSA.pc rfl rfl rfl
  have hzero : sA.getReg .x18 = 0#64 ↔ r = 0 := by rw [hSA.r18, weq_zero_iff hr_fit]
  by_cases hz : r = 0
  · have hnn : ¬ (r0 < 0) := by dsimp [r] at hz; have := abs_eq_zero.mp hz; omega
    rw [if_neg hnn] at rA
    have sBeq : sB = sA.setPC (sA.pc + 4) := by
      simp [sB, execInstrBr, hzero, hz]
    have pcB : sB.pc = pcWord 105 := by simp [sBeq, hSA.pc, pcWord]
    let sC := execInstrBr sB (.ADDI .x19 .x20 0)
    have rC : BRun regions2 image sB sC 1 := oneStep 105 (.ADDI .x19 .x20 0) pcB rfl rfl rfl
    have pcC : sC.pc = pcWord 106 := by simp [sC, execInstrBr, pcB, pcWord]
    let sD := execInstrBr sC (.ADDI .x18 .x21 0)
    have rD : BRun regions2 image sC sD 1 := oneStep 106 (.ADDI .x18 .x21 0) pcC rfl rfl rfl
    have pcD : sD.pc = pcWord 107 := by simp [sD, execInstrBr, pcC, pcWord]
    refine ⟨sD, ?_⟩
    rw [if_pos hz]
    refine ⟨(run7 |>.thenDo rA |>.thenDo rB |>.thenDo rC |>.thenDo rD).mono (by decide), ⟨pcD, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    all_goals simp [sD, sC, sBeq, execInstrBr, hSA.r20, hSA.r21, hSA.r28, hSA.r30, hSA.dst, hSA.flag, signExtend12]
  · have rA3 : BRun regions2 image s7 sA 3 := by
      by_cases hneg : r0 < 0
      · rw [if_pos hneg] at rA; exact rA
      · rw [if_neg hneg] at rA; exact rA.mono (by decide)
    have sBeq : sB = sA.setPC (sA.pc + signExtend13 (-92)) := by
      simp [sB, execInstrBr, hzero, hz]
    have pcB : sB.pc = pcWord 81 := by simp [sBeq, hSA.pc, pcWord, signExtend13]
    have hmem' : combo a b (x1', r) := by
      have hsub := combo_subMul hm2 hm1 q
      dsimp [x1', r, r0]
      by_cases hneg : y1 - q * y2 < 0
      · rw [if_pos hneg, abs_of_neg hneg]
        convert combo_neg hsub using 1
        unfold neg red; ext <;> dsimp <;> ring
      · rw [if_neg hneg, abs_of_nonneg (by omega)]
        exact hsub
    have hov := ceuc_overflow_step hy2 hle hB1 hB2
    refine ⟨sB, ?_⟩
    rw [if_neg hz]
    refine ⟨run7 |>.thenDo rA3 |>.thenDo rB, ⟨pcB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmem', hov.1, hov.2⟩
    all_goals simp [sBeq, hSA.r19, hSA.r18, hSA.r20, hSA.r21, hSA.r28, hSA.r30, hSA.dst, hSA.flag]

/-! ## Step 3: Shared Euclidean loop induction with exact Pell step counts + overflow bound -/

private abbrev AtLoopEuc (s : State) (x_lo y_lo x_hi y_hi D : Int) (ph : Word) : Prop :=
  AtSmallD s 81 x_lo y_lo x_hi y_hi D ph ∨ AtSmallD s 94 x_hi y_hi x_lo y_lo D ph

private theorem run_euc_tail (k : Nat) {a b : V} {D : Int} {ph : Word} :
    ∀ {s : State} {x_lo y_lo x_hi y_hi B : Int},
    AtLoopEuc s x_lo y_lo x_hi y_hi D ph →
    0 < y_lo → 2 * y_lo ≤ y_hi → y_hi ≤ 287 → y_lo < (2 : Int) ^ k →
    |x_lo| * y_hi ≤ B → |x_hi| * y_lo ≤ B → 3 ^ k * B ≤ 2 ^ 55 →
    combo a b (x_lo, y_lo) → combo a b (x_hi, y_hi) →
    ∃ (t : State) (s1 : Nat) (x_out g_out : Int),
      1 ≤ s1 ∧ s1 ≤ k ∧
      BRun regions2 image s t (16 * s1) ∧ AtEucDone t 107 x_out g_out D ph ∧
      0 < g_out ∧ g_out * pell s1 ≤ y_lo ∧ g_out * pell (s1 + 1) ≤ y_hi ∧
      combo a b (x_out, g_out) ∧
      |x_out| ≤ 3 ^ k * B ∧
      (∀ d : Int, d ∣ g_out ↔ d ∣ y_hi ∧ d ∣ y_lo) := by
  induction k with
  | zero =>
    intro s x_lo y_lo x_hi y_hi B _ hlo _ _ hlt; norm_num at hlt; omega
  | succ k ih =>
    intro s x_lo y_lo x_hi y_hi B hAt hlo h2 hhi hlt hB1 hB2 hB hm_lo hm_hi
    have hBcur : B ≤ 2 ^ 55 := by
      have h1 : (1 : Int) ≤ 3 ^ (k + 1) := one_le_pow₀ (by decide)
      have hBnn : 0 ≤ B := le_trans (mul_nonneg (abs_nonneg _) (by omega)) hB1
      nlinarith only [h1, hBnn, hB]
    have hstep : ∃ t, let q := ceucQ y_hi y_lo; let r0 := y_hi - q * y_lo; let r := |r0|
        let x' := if r0 < 0 then -(x_hi - q * x_lo) else x_hi - q * x_lo
        if r = 0 then BRun regions2 image s t 16 ∧ AtEucDone t 107 x_lo y_lo D ph
        else BRun regions2 image s t 16 ∧ AtLoopEuc t x' r x_lo y_lo D ph ∧
          combo a b (x', r) ∧ |x'| * y_lo ≤ 3 * B ∧ |x_lo| * r ≤ 3 * B := by
      rcases hAt with hA1 | hA2
      · obtain ⟨t, ht⟩ := step_euc1 hA1 hlo (by omega) hhi hB1 hB2 hBcur hm_lo hm_hi
        refine ⟨t, ?_⟩
        dsimp only at ht ⊢
        by_cases hz : |y_hi - ceucQ y_hi y_lo * y_lo| = 0
        · rw [if_pos hz] at ht ⊢; exact ht
        · rw [if_neg hz] at ht ⊢; exact ⟨ht.1, Or.inr ht.2.1, ht.2.2⟩
      · obtain ⟨t, ht⟩ := step_euc2 hA2 hlo (by omega) hhi hB1 hB2 hBcur hm_hi hm_lo
        refine ⟨t, ?_⟩
        dsimp only at ht ⊢
        by_cases hz : |y_hi - ceucQ y_hi y_lo * y_lo| = 0
        · rw [if_pos hz] at ht ⊢; exact ht
        · rw [if_neg hz] at ht ⊢; exact ⟨ht.1, Or.inl ht.2.1, ht.2.2⟩
    obtain ⟨t1, ht1⟩ := hstep
    dsimp only at ht1
    set q := ceucQ y_hi y_lo
    set r0 := y_hi - q * y_lo
    set r := |r0|
    set x' := if r0 < 0 then -(x_hi - q * x_lo) else x_hi - q * x_lo
    obtain ⟨_, _, hr2, _, hgt2⟩ := ceuc_step_spec (y_hi := y_hi) hlo (by omega)
    by_cases hz : r = 0
    · rw [if_pos hz] at ht1
      have hBnn : 0 ≤ B := le_trans (mul_nonneg (abs_nonneg _) (by omega)) hB1
      have hxlo_le : |x_lo| ≤ 3 ^ (k + 1) * B := by
        have : |x_lo| ≤ B := by nlinarith only [hB1, hlo, h2, abs_nonneg x_lo]
        have h1 : (1 : Int) ≤ 3 ^ (k + 1) := one_le_pow₀ (by decide)
        nlinarith only [this, h1, hBnn]
      refine ⟨t1, 1, x_lo, y_lo, le_rfl, by omega, ht1.1, ht1.2, hlo,
        by simp [pell], by simp [pell]; omega, hm_lo, hxlo_le, ?_⟩
      intro d
      have hdvd := ceuc_dvd_iff (y_hi := y_hi) (y_lo := y_lo) (q := q) (g := d)
      change (d ∣ y_lo ∧ d ∣ r) ↔ _ at hdvd
      rw [hz] at hdvd
      simpa using hdvd
    · rw [if_neg hz] at ht1
      have hrpos : 0 < r := by dsimp [r]; positivity
      have hlt' : r < (2 : Int) ^ k := by rw [pow_succ] at hlt; dsimp [r, r0, q] at *; omega
      have hB' : 3 ^ k * (3 * B) ≤ 2 ^ 55 := by rw [pow_succ] at hB; linarith
      obtain ⟨t2, s', x_out, g_out, hs1, hsk, run2, hdone, hgpos, hp1, hp2, hm_out, hx_out, hd_out⟩ :=
        ih ht1.2.1 hrpos hr2 (by omega) hlt' ht1.2.2.2.1 ht1.2.2.2.2 hB' ht1.2.2.1 hm_lo
      have hrec : 2 * y_lo + r ≤ y_hi := hgt2 h2 hrpos
      have hp_next : g_out * pell (s' + 2) ≤ y_hi := by
        have hpeq : pell (s' + 2) = 2 * pell (s' + 1) + pell s' := rfl
        rw [hpeq]; linarith
      have hx_out' : |x_out| ≤ 3 ^ (k + 1) * B := by rw [pow_succ]; linarith
      refine ⟨t2, s' + 1, x_out, g_out, by omega, by omega,
        (ht1.1.thenDo run2).mono (by omega), hdone, hgpos, hp2, hp_next, hm_out, hx_out', ?_⟩
      intro d
      rw [hd_out d, ceuc_dvd_iff]

private theorem run_euc_init {a b : V} {s : State} {x_lo y_lo x_hi y_hi D B : Int} {ph : Word}
    (hAt : AtLoopEuc s x_lo y_lo x_hi y_hi D ph)
    (hlo : 0 < y_lo) (hle : y_lo ≤ y_hi) (hhi : y_hi ≤ 287) (hlo_lt : y_lo < 256)
    (hB1 : |x_lo| * y_hi ≤ B) (hB2 : |x_hi| * y_lo ≤ B) (hB : 3 ^ 8 * B ≤ 2 ^ 55)
    (hm_lo : combo a b (x_lo, y_lo)) (hm_hi : combo a b (x_hi, y_hi)) :
    ∃ (t : State) (s1 : Nat) (x_out g_out : Int),
      1 ≤ s1 ∧ s1 ≤ 8 ∧
      BRun regions2 image s t (16 * s1) ∧ AtEucDone t 107 x_out g_out D ph ∧
      0 < g_out ∧ g_out * Hseq s1 ≤ y_hi ∧
      combo a b (x_out, g_out) ∧
      |x_out| ≤ 3 ^ 8 * B ∧
      (∀ d : Int, d ∣ g_out ↔ d ∣ y_hi ∧ d ∣ y_lo) := by
  have hBcur : B ≤ 2 ^ 55 := by
    have hBnn : 0 ≤ B := le_trans (mul_nonneg (abs_nonneg _) (by omega)) hB1
    nlinarith only [hBnn, hB]
  have hstep : ∃ t, let q := ceucQ y_hi y_lo; let r0 := y_hi - q * y_lo; let r := |r0|
      let x' := if r0 < 0 then -(x_hi - q * x_lo) else x_hi - q * x_lo
      if r = 0 then BRun regions2 image s t 16 ∧ AtEucDone t 107 x_lo y_lo D ph
      else BRun regions2 image s t 16 ∧ AtLoopEuc t x' r x_lo y_lo D ph ∧
        combo a b (x', r) ∧ |x'| * y_lo ≤ 3 * B ∧ |x_lo| * r ≤ 3 * B := by
    rcases hAt with hA1 | hA2
    · obtain ⟨t, ht⟩ := step_euc1 hA1 hlo hle hhi hB1 hB2 hBcur hm_lo hm_hi
      refine ⟨t, ?_⟩
      dsimp only at ht ⊢
      by_cases hz : |y_hi - ceucQ y_hi y_lo * y_lo| = 0
      · rw [if_pos hz] at ht ⊢; exact ht
      · rw [if_neg hz] at ht ⊢; exact ⟨ht.1, Or.inr ht.2.1, ht.2.2⟩
    · obtain ⟨t, ht⟩ := step_euc2 hA2 hlo hle hhi hB1 hB2 hBcur hm_hi hm_lo
      refine ⟨t, ?_⟩
      dsimp only at ht ⊢
      by_cases hz : |y_hi - ceucQ y_hi y_lo * y_lo| = 0
      · rw [if_pos hz] at ht ⊢; exact ht
      · rw [if_neg hz] at ht ⊢; exact ⟨ht.1, Or.inl ht.2.1, ht.2.2⟩
  obtain ⟨t1, ht1⟩ := hstep
  dsimp only at ht1
  set q := ceucQ y_hi y_lo
  set r0 := y_hi - q * y_lo
  set r := |r0|
  set x' := if r0 < 0 then -(x_hi - q * x_lo) else x_hi - q * x_lo
  obtain ⟨_, _, hr2, hgt1, _⟩ := ceuc_step_spec hlo hle
  by_cases hz : r = 0
  · rw [if_pos hz] at ht1
    have hBnn : 0 ≤ B := le_trans (mul_nonneg (abs_nonneg _) (by omega)) hB1
    have hxlo_le : |x_lo| ≤ 3 ^ 8 * B := by
      have : |x_lo| ≤ B := by nlinarith only [hB1, hlo, hle, abs_nonneg x_lo]
      nlinarith only [this, hBnn]
    refine ⟨t1, 1, x_lo, y_lo, le_rfl, by omega, ht1.1, ht1.2, hlo, by simp [Hseq]; omega, hm_lo, hxlo_le, ?_⟩
    intro d
    have hdvd := ceuc_dvd_iff (y_hi := y_hi) (y_lo := y_lo) (q := q) (g := d)
    change (d ∣ y_lo ∧ d ∣ r) ↔ _ at hdvd
    rw [hz] at hdvd; simpa using hdvd
  · rw [if_neg hz] at ht1
    have hrpos : 0 < r := by dsimp [r]; positivity
    have hlt' : r < (2 : Int) ^ 7 := by dsimp [r, r0, q] at *; norm_num; omega
    have hB' : 3 ^ 7 * (3 * B) ≤ 2 ^ 55 := by linarith
    obtain ⟨t2, s', x_out, g_out, hs1, hsk, run2, hdone, hgpos, hp1, hp2, hm_out, hx_out, hd_out⟩ :=
      run_euc_tail 7 ht1.2.1 hrpos hr2 (by omega) hlt' ht1.2.2.2.1 ht1.2.2.2.2 hB' ht1.2.2.1 hm_lo
    have hrec : y_lo + r ≤ y_hi := hgt1 hrpos
    have hH : g_out * Hseq (s' + 1) ≤ y_hi := by
      obtain ⟨m, rfl⟩ : ∃ m, s' = m + 1 := ⟨s' - 1, by omega⟩
      change g_out * pell (m + 2) ≤ y_lo at hp2
      change g_out * Hseq (m + 2) ≤ y_hi
      have hHeq : Hseq (m + 2) = pell (m + 2) + pell (m + 1) := rfl
      rw [hHeq]; linarith
    refine ⟨t2, s' + 1, x_out, g_out, by omega, by omega,
      (ht1.1.thenDo run2).mono (by omega), hdone, hgpos, hH, hm_out, by linarith, ?_⟩
    intro d
    rw [hd_out d, ceuc_dvd_iff]

/-! ## Step 4: HNF construction + Gauss setup (PCs `112..131`, `≤ 28` cycles) -/

set_option maxHeartbeats 1500000 in
private theorem hnf_to_gauss {s : State} {a b : V} {x2 g D : Int} {ph : Word}
    (h : AtEucDone s 112 x2 g D ph) (hdet : det a b ≠ 0) (hDeq : D = |det a b|)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 287) (hg : 0 < g) (hgd : g ∣ D)
    (ha_dvd : g ∣ a.2) (hb_dvd : g ∣ b.2)
    (hx2_mem : combo a b (x2, g)) (hx2_fit : Fit x2) :
    ∃ (t : State) (r : Int) (u v : V),
      BRun regions2 image s t 28 ∧
      2 * |r| ≤ D / g ∧
      ((u = (r, g) ∧ v = (D / g, 0)) ∨ (u = (D / g, 0) ∧ v = (r, g))) ∧
      norm u ≤ norm v ∧ SameLat a b u v ∧ AtLoop t u v := by
  set h1x := D / g
  have hh1x_pos : 0 < h1x := by
    obtain ⟨q, hq⟩ := hgd
    have : h1x = q := by dsimp [h1x]; rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
    nlinarith only [hD1, hg, hq, this]
  have hh1x_le : h1x ≤ D := Int.ediv_le_self g (by omega)
  have hg_le : g ≤ D := Int.le_of_dvd (by omega) hgd
  -- 112: divu x20, x28, x18  (4 cyc)
  let s1 := execInstrBr s (.DIVU .x20 .x28 .x18)
  have r1 : BRun regions2 image s s1 4 := oneStep 112 (.DIVU .x20 .x28 .x18) h.pc rfl rfl rfl
  have pc1 : s1.pc = pcWord 113 := by simp [s1, execInstrBr, h.pc, pcWord]
  have hdiv : rv64_divu (word D) (word g) = word h1x := wdiv (by omega) hg (by omega) (by omega)
  -- 113: rem x19, x19, x20 (4 cyc)
  let s2 := execInstrBr s1 (.REM .x19 .x19 .x20)
  have r2 : BRun regions2 image s1 s2 4 := oneStep 113 (.REM .x19 .x19 .x20) pc1 rfl rfl rfl
  have pc2 : s2.pc = pcWord 114 := by simp [s2, execInstrBr, pc1, pcWord]
  have hrem : rv64_rem (word x2) (word h1x) = word (x2.tmod h1x) := wrem hx2_fit hh1x_pos (by omega)
  -- 114: srli x29, x20, 1 (1 cyc)
  let s3 := execInstrBr s2 (.SRLI .x29 .x20 1)
  have r3 : BRun regions2 image s2 s3 1 := oneStep 114 (.SRLI .x29 .x20 1) pc2 rfl rfl rfl
  have pc3 : s3.pc = pcWord 115 := by simp [s3, execInstrBr, pc2, pcWord]
  have hsh : word h1x >>> (1 : Nat) = word (h1x / 2) := wshiftHalf hh1x_pos.le (by omega)
  set r0 := x2.tmod h1x
  obtain ⟨⟨qr0, hqr0⟩, hr0_lo, hr0_hi⟩ := tmod_spec (a := x2) hh1x_pos
  have hs3_19 : s3.getReg .x19 = word r0 := by simp [s3, s2, s1, execInstrBr, h.r19, h.r28, h.r18, hdiv, hrem]
  have hs3_18 : s3.getReg .x18 = word g := by simp [s3, s2, s1, execInstrBr, h.r18]
  have hs3_20 : s3.getReg .x20 = word h1x := by simp [s3, s2, s1, execInstrBr, h.r28, h.r18, hdiv]
  have hs3_29 : s3.getReg .x29 = word (h1x / 2) := by simp [s3, s2, s1, execInstrBr, h.r28, h.r18, hdiv, hsh]
  have hs3_dst : s3.getReg .x11 = 0x200028 := by simp [s3, s2, s1, execInstrBr, h.dst]
  have hs3_flg : s3.getReg .x5 = 1 := by simp [s3, s2, s1, execInstrBr, h.flag]
  -- 115..121: fold r0 into [-h1x/2, h1x/2] (≤ 5 cycles!)
  have hfold_r : ∃ (s4 : State) (r : Int), BRun regions2 image s3 s4 5 ∧
      s4.pc = pcWord 122 ∧ s4.getReg .x19 = word r ∧ s4.getReg .x18 = word g ∧
      s4.getReg .x20 = word h1x ∧ s4.getReg .x11 = 0x200028 ∧ s4.getReg .x5 = 1 ∧
      2 * |r| ≤ h1x ∧ (∃ k : Int, r = x2 - k * h1x) := by
    let t1 := execInstrBr s3 (.BGE .x19 .x0 20)
    have rt1 : BRun regions2 image s3 t1 1 := oneStep 115 (.BGE .x19 .x0 20) pc3 rfl rfl rfl
    have cmp1 : BitVec.slt (s3.getReg .x19) 0 = decide (r0 < 0) := by
      rw [hs3_19, ← show word 0 = 0 from rfl, wcmp (by unfold Fit; omega) (by unfold Fit; decide)]
    by_cases hneg : r0 < 0
    · have t1eq : t1 = s3.setPC (s3.pc + 4) := by
        simp only [t1, execInstrBr, zeroReg, cmp1, hneg, decide_true, not_true_eq_false, ite_false]
      have pct1 : t1.pc = pcWord 116 := by simp [t1eq, pc3, pcWord]
      let t2 := execInstrBr t1 (.SUB .x26 .x0 .x19)
      have rt2 : BRun regions2 image t1 t2 1 := oneStep 116 (.SUB .x26 .x0 .x19) pct1 rfl rfl rfl
      have pct2 : t2.pc = pcWord 117 := by simp [t2, execInstrBr, pct1, pcWord]
      let t3 := execInstrBr t2 (.BGE .x29 .x26 20)
      have rt3 : BRun regions2 image t2 t3 1 := oneStep 117 (.BGE .x29 .x26 20) pct2 rfl rfl rfl
      have ht2_26 : t2.getReg .x26 = word (-r0) := by simp [t2, t1eq, execInstrBr, hs3_19]
      have ht2_29 : t2.getReg .x29 = word (h1x / 2) := by simp [t2, t1eq, execInstrBr, hs3_29]
      have cmp2 : BitVec.slt (t2.getReg .x29) (t2.getReg .x26) = decide (h1x / 2 < -r0) := by
        rw [ht2_29, ht2_26, wcmp (by unfold Fit; omega) (by unfold Fit; omega)]
      by_cases hgt : h1x / 2 < -r0
      · have t3eq : t3 = t2.setPC (t2.pc + 4) := by
          simp only [t3, execInstrBr, cmp2, hgt, decide_true, not_true_eq_false, ite_false]
        have pct3 : t3.pc = pcWord 118 := by simp [t3eq, pct2, pcWord]
        let t4 := execInstrBr t3 (.ADD .x19 .x19 .x20)
        have rt4 : BRun regions2 image t3 t4 1 := oneStep 118 (.ADD .x19 .x19 .x20) pct3 rfl rfl rfl
        have pct4 : t4.pc = pcWord 119 := by simp [t4, execInstrBr, pct3, pcWord]
        let t5 := execInstrBr t4 (.JAL .x0 12)
        have rt5 : BRun regions2 image t4 t5 1 := oneStep 119 (.JAL .x0 12) pct4 rfl rfl rfl
        have pct5 : t5.pc = pcWord 122 := by simp [t5, execInstrBr, pct4, pcWord, signExtend21]
        refine ⟨t5, r0 + h1x, rt1 |>.thenDo rt2 |>.thenDo rt3 |>.thenDo rt4 |>.thenDo rt5,
          pct5, ?_, ?_, ?_, ?_, ?_, ?_, ⟨qr0 - 1, by linarith⟩⟩
        · simp [t5, t4, t3eq, t2, t1eq, execInstrBr, hs3_19, hs3_20]
        · simp [t5, t4, t3eq, t2, t1eq, execInstrBr, hs3_18]
        · simp [t5, t4, t3eq, t2, t1eq, execInstrBr, hs3_20]
        · simp [t5, t4, t3eq, t2, t1eq, execInstrBr, hs3_dst]
        · simp [t5, t4, t3eq, t2, t1eq, execInstrBr, hs3_flg]
        · rw [abs_of_nonneg (by omega)]; omega
      · have t3eq : t3 = t2.setPC (t2.pc + signExtend13 20) := by
          simp only [t3, execInstrBr, cmp2, hgt, decide_false, not_false_eq_true, ite_true]; simp
        have pct3 : t3.pc = pcWord 122 := by simp [t3eq, pct2, pcWord, signExtend13]
        refine ⟨t3, r0, (rt1 |>.thenDo rt2 |>.thenDo rt3).mono (by decide),
          pct3, ?_, ?_, ?_, ?_, ?_, ?_, ⟨qr0, hqr0⟩⟩
        · simp [t3eq, t2, t1eq, execInstrBr, hs3_19]
        · simp [t3eq, t2, t1eq, execInstrBr, hs3_18]
        · simp [t3eq, t2, t1eq, execInstrBr, hs3_20]
        · simp [t3eq, t2, t1eq, execInstrBr, hs3_dst]
        · simp [t3eq, t2, t1eq, execInstrBr, hs3_flg]
        · rw [abs_of_neg hneg]; omega
    · have t1eq : t1 = s3.setPC (s3.pc + signExtend13 20) := by
        simp only [t1, execInstrBr, zeroReg, cmp1, hneg, decide_false, not_false_eq_true, ite_true]; simp
      have pct1 : t1.pc = pcWord 120 := by simp [t1eq, pc3, pcWord, signExtend13]
      let t2 := execInstrBr t1 (.BGE .x29 .x19 8)
      have rt2 : BRun regions2 image t1 t2 1 := oneStep 120 (.BGE .x29 .x19 8) pct1 rfl rfl rfl
      have cmp2 : BitVec.slt (t1.getReg .x29) (t1.getReg .x19) = decide (h1x / 2 < r0) := by
        simp only [t1eq, MachineState.getReg_setPC, hs3_29, hs3_19]
        exact wcmp (by unfold Fit; omega) (by unfold Fit; omega)
      by_cases hgt : h1x / 2 < r0
      · have t2eq : t2 = t1.setPC (t1.pc + 4) := by
          simp only [t2, execInstrBr, cmp2, hgt, decide_true, not_true_eq_false, ite_false]
        have pct2 : t2.pc = pcWord 121 := by simp [t2eq, pct1, pcWord]
        let t3 := execInstrBr t2 (.SUB .x19 .x19 .x20)
        have rt3 : BRun regions2 image t2 t3 1 := oneStep 121 (.SUB .x19 .x19 .x20) pct2 rfl rfl rfl
        have pct3 : t3.pc = pcWord 122 := by simp [t3, execInstrBr, pct2, pcWord]
        refine ⟨t3, r0 - h1x, (rt1 |>.thenDo rt2 |>.thenDo rt3).mono (by decide),
          pct3, ?_, ?_, ?_, ?_, ?_, ?_, ⟨qr0 + 1, by linarith⟩⟩
        · simp [t3, t2eq, t1eq, execInstrBr, hs3_19, hs3_20]
        · simp [t3, t2eq, t1eq, execInstrBr, hs3_18]
        · simp [t3, t2eq, t1eq, execInstrBr, hs3_20]
        · simp [t3, t2eq, t1eq, execInstrBr, hs3_dst]
        · simp [t3, t2eq, t1eq, execInstrBr, hs3_flg]
        · rw [abs_of_neg (by omega)]; omega
      · have t2eq : t2 = t1.setPC (t1.pc + signExtend13 8) := by
          simp only [t2, execInstrBr, cmp2, hgt, decide_false, not_false_eq_true, ite_true]; simp
        have pct2 : t2.pc = pcWord 122 := by simp [t2eq, pct1, pcWord, signExtend13]
        refine ⟨t2, r0, (rt1.thenDo rt2).mono (by decide),
          pct2, ?_, ?_, ?_, ?_, ?_, ?_, ⟨qr0, hqr0⟩⟩
        · simp [t2eq, t1eq, hs3_19]
        · simp [t2eq, t1eq, hs3_18]
        · simp [t2eq, t1eq, hs3_20]
        · simp [t2eq, t1eq, hs3_dst]
        · simp [t2eq, t1eq, hs3_flg]
        · rw [abs_of_nonneg (by omega)]; omega
  obtain ⟨s4, r, rfold, pc4, h4_19, h4_18, h4_20, h4_dst, h4_flg, hr_bnd, hr_mod⟩ := hfold_r
  -- 122..131: setup Gauss & dispatch to bodyA or bodyB (≤ 14 cycles)
  let t1 := execInstrBr s4 (.MUL .x22 .x19 .x19)
  have rt1 : BRun regions2 image s4 t1 2 := oneStep 122 (.MUL .x22 .x19 .x19) pc4 rfl rfl rfl
  have pct1 : t1.pc = pcWord 123 := by simp [t1, execInstrBr, pc4, pcWord]
  let t2 := execInstrBr t1 (.MUL .x23 .x18 .x18)
  have rt2 : BRun regions2 image t1 t2 2 := oneStep 123 (.MUL .x23 .x18 .x18) pct1 rfl rfl rfl
  have pct2 : t2.pc = pcWord 124 := by simp [t2, execInstrBr, pct1, pcWord]
  let t3 := execInstrBr t2 (.ADD .x22 .x22 .x23)
  have rt3 : BRun regions2 image t2 t3 1 := oneStep 124 (.ADD .x22 .x22 .x23) pct2 rfl rfl rfl
  have pct3 : t3.pc = pcWord 125 := by simp [t3, execInstrBr, pct2, pcWord]
  let t4 := execInstrBr t3 (.MUL .x23 .x20 .x20)
  have rt4 : BRun regions2 image t3 t4 2 := oneStep 125 (.MUL .x23 .x20 .x20) pct3 rfl rfl rfl
  have pct4 : t4.pc = pcWord 126 := by simp [t4, execInstrBr, pct3, pcWord]
  let t5 := execInstrBr t4 (.MUL .x24 .x19 .x20)
  have rt5 : BRun regions2 image t4 t5 2 := oneStep 126 (.MUL .x24 .x19 .x20) pct4 rfl rfl rfl
  have pct5 : t5.pc = pcWord 127 := by simp [t5, execInstrBr, pct4, pcWord]
  let t6 := execInstrBr t5 (.SLLI .x18 .x18 32)
  have rt6 : BRun regions2 image t5 t6 1 := oneStep 127 (.SLLI .x18 .x18 32) pct5 rfl rfl rfl
  have pct6 : t6.pc = pcWord 128 := by simp [t6, execInstrBr, pct5, pcWord]
  let t7 := execInstrBr t6 (.ADD .x18 .x18 .x19)
  have rt7 : BRun regions2 image t6 t7 1 := oneStep 128 (.ADD .x18 .x18 .x19) pct6 rfl rfl rfl
  have pct7 : t7.pc = pcWord 129 := by simp [t7, execInstrBr, pct6, pcWord]
  have rsetup := rt1 |>.thenDo rt2 |>.thenDo rt3 |>.thenDo rt4 |>.thenDo rt5 |>.thenDo rt6 |>.thenDo rt7
  have hlat : SameLat a b (r, g) (h1x, 0) := by
    have hr_mod' : ∃ k, r = x2 - k * (|det a b| / g) := by
      simpa only [h1x, hDeq] using hr_mod
    have := hnf_sameLat hdet hg ha_dvd hb_dvd hx2_mem hr_mod'
    simpa only [h1x, hDeq] using this
  have hnu_fit : Fit (norm (r, g)) := by
    have : |r| ≤ 287 := by omega
    have hr2 : r ^ 2 ≤ 287 ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg r) this
      nlinarith only [this, sq_abs r]
    unfold Fit norm; dsimp; norm_num
    constructor <;> nlinarith only [hr2, hg, hg_le, hD2, sq_nonneg r, sq_nonneg g]
  have hnv_fit : Fit (norm (h1x, 0)) := by
    unfold Fit norm; dsimp; norm_num
    constructor <;> nlinarith only [hh1x_pos, hh1x_le, hD2, sq_nonneg h1x]
  have ht7_22 : t7.getReg .x22 = word (norm (r, g)) := by
    simp [t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_19, h4_18, norm, pow_two]
  have ht7_23 : t7.getReg .x23 = word (norm (h1x, 0)) := by
    simp [t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_20, norm, pow_two]
  have ht7_24 : t7.getReg .x24 = word (dot (r, g) (h1x, 0)) := by
    simp [t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_19, h4_20, dot]
  have ht7_18 : t7.getReg .x18 = word (pack (r, g)) := by
    simp [t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_18, h4_19, wordShiftLeft32, pack]
    exact congrArg word (add_comm (4294967296 * g) r)
  have ht7_20 : t7.getReg .x20 = word (pack (h1x, 0)) := by
    simp [t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_20, pack]
  let t8 := execInstrBr t7 (.BGE .x23 .x22 (-416))
  have rt8 : BRun regions2 image t7 t8 1 := oneStep 129 (.BGE .x23 .x22 (-416)) pct7 rfl rfl rfl
  have cmp : BitVec.slt (t7.getReg .x23) (t7.getReg .x22) = decide (norm (h1x, 0) < norm (r, g)) := by
    rw [ht7_23, ht7_22, wcmp hnv_fit hnu_fit]
  by_cases hlt : norm (h1x, 0) < norm (r, g)
  · have t8eq : t8 = t7.setPC (t7.pc + 4) := by
      simp only [t8, execInstrBr, cmp, hlt, decide_true, not_true_eq_false, ite_false]
    have pct8 : t8.pc = pcWord 130 := by simp [t8eq, pct7, pcWord]
    let t9 := execInstrBr t8 (.ADDI .x25 .x24 0)
    have rt9 : BRun regions2 image t8 t9 1 := oneStep 130 (.ADDI .x25 .x24 0) pct8 rfl rfl rfl
    have pct9 : t9.pc = pcWord 131 := by simp [t9, execInstrBr, pct8, pcWord]
    let t10 := execInstrBr t9 (.JAL .x0 (-368))
    have rt10 : BRun regions2 image t9 t10 1 := oneStep 131 (.JAL .x0 (-368)) pct9 rfl rfl rfl
    have pct10 : t10.pc = pcWord 39 := by simp [t10, execInstrBr, pct9, pcWord, signExtend21]
    refine ⟨t10, r, (h1x, 0), (r, g),
      (r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo rfold |>.thenDo rsetup
        |>.thenDo rt8 |>.thenDo rt9 |>.thenDo rt10).mono (by decide),
      hr_bnd, Or.inr ⟨rfl, rfl⟩, hlt.le, hlat.swapped, Or.inr ⟨pct10, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [t10, t9, t8eq, execInstrBr, ht7_20]
    · simp [t10, t9, t8eq, execInstrBr, ht7_18]
    · simp [t10, t9, t8eq, execInstrBr, ht7_23]
    · simp [t10, t9, t8eq, execInstrBr, ht7_22]
    · simp [t10, t9, t8eq, execInstrBr, ht7_24, swap_dot, signExtend12]
    · simp [t10, t9, t8eq, t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_dst]
    · simp [t10, t9, t8eq, t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_flg]
  · have t8eq : t8 = t7.setPC (t7.pc + signExtend13 (-416)) := by
      simp only [t8, execInstrBr, cmp, hlt, decide_false, not_false_eq_true, ite_true]; simp
    have pct8 : t8.pc = pcWord 25 := by simp [t8eq, pct7, pcWord, signExtend13]
    refine ⟨t8, r, (r, g), (h1x, 0),
      (r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo rfold |>.thenDo rsetup |>.thenDo rt8).mono (by decide),
      hr_bnd, Or.inl ⟨rfl, rfl⟩, by omega, hlat, Or.inl ⟨pct8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [t8eq, ht7_18]
    · simp [t8eq, ht7_20]
    · simp [t8eq, ht7_22]
    · simp [t8eq, ht7_23]
    · simp [t8eq, ht7_24]
    · simp [t8eq, t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_dst]
    · simp [t8eq, t7, t6, t5, t4, t3, t2, t1, execInstrBr, h4_flg]

/-! ## Step 5: Complete Branch 2 theorem (`1 ≤ |det| ≤ 287` → `≤ 265` cycles from PC `61`) -/

/-- Outcome of `run_B2`: either a full Gauss-reduced basis `Finished a b u v`,
or the direct unit vector `(1, 0) ∈ L` when `|det| ∣ a.2, b.2`. -/
structure Solved2 (a b : V) (out : V) : Prop where
  mem : combo a b out
  nz : out.1 ≠ 0 ∨ out.2 ≠ 0
  pell : (140737488355328 : Int) ^ 2 * norm out ≤ (151232273264067 : Int) ^ 2 * |det a b|

theorem solved2_of_finished {a b u v : V} (hdet : det a b ≠ 0)
    (ha1 : a.1 ^ 2 ≤ 17179607041) (ha2 : a.2 ^ 2 ≤ 17179607041)
    (hb1 : b.1 ^ 2 ≤ 17179607041) (hb2 : b.2 ^ 2 ≤ 17179607041)
    (hf : Finished a b u v) : Solved2 a b u := by
  have hpos := norm_pos (hf.lat.nonzero hdet)
  have hnz : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    by_contra h0
    have h1 : u.1 = 0 := by by_contra h; exact h0 (Or.inl h)
    have h2 : u.2 = 0 := by by_contra h; exact h0 (Or.inr h)
    unfold norm at hpos; rw [h1, h2] at hpos; norm_num at hpos
  exact ⟨hf.lat.left, hnz, gamma_pell_of_sameLat hdet ha1 ha2 hb1 hb2 hf.lat hf.order hf.sizeReduced⟩

set_option maxHeartbeats 1500000 in
theorem run_B2 {s : State} {a b : V}
    (h : AfterDet s 61 a b) (hdet : det a b ≠ 0) (hD_le : |det a b| ≤ 287)
    (ha1 : a.1 ^ 2 ≤ 17179607041) (ha2 : a.2 ^ 2 ≤ 17179607041)
    (hb1 : b.1 ^ 2 ≤ 17179607041) (hb2 : b.2 ^ 2 ≤ 17179607041) :
    ∃ (t : State) (out : V),
      BRun regions2 image s t 265 ∧ (t.pc = pcWord 59 ∨ t.pc = pcWord 141) ∧
      t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧ t.getMem 0x200028 = word out.1 ∧ t.getMem 0x200030 = word out.2 ∧
      Solved2 a b out := by
  set D := |det a b|
  have hDpos : 0 < D := abs_pos.mpr hdet
  have fit_sq : ∀ {z : Int}, z ^ 2 ≤ 17179607041 → Fit z := by
    intro z hz
    unfold Fit
    constructor
    · by_contra hbad
      have := mul_nonneg (show 0 ≤ -z - 10 ^ 6 by omega) (show 0 ≤ -z + 10 ^ 6 by omega)
      nlinarith only [hz, this]
    · by_contra hbad
      have := mul_nonneg (show 0 ≤ z - 10 ^ 6 by omega) (show 0 ≤ z + 10 ^ 6 by omega)
      nlinarith only [hz, this]
  have hfa1 : Fit a.1 := fit_sq ha1
  have hfa2 : Fit a.2 := fit_sq ha2
  have hfb1 : Fit b.1 := fit_sq hb1
  have hfb2 : Fit b.2 := fit_sq hb2
  obtain ⟨s0, x1, y1, x2, y2, rprep, hs0, hm1, hm2, hy10, hy1D, hy20, hy2D, hx1, hx2, hd1, hd2⟩ :=
    smallD_prep h hdet hD_le hfa1 hfa2 hfb1 hfb2
  -- Helper: from `AtEucDone tA 107 x_g1 g1 D 1#64` -> switch to Pass B -> shared loop -> HNF -> Gauss -> output!
  have hAfterA : ∀ (tA : State) (s1 : Nat) (x_g1 g1 d_hi : Int),
      AtEucDone tA 107 x_g1 g1 D 1#64 →
      0 < g1 → 2 * d_hi ≤ D → g1 * Hseq s1 ≤ d_hi →
      combo a b (x_g1, g1) → |x_g1| ≤ 3 ^ 8 * (287 * 144) →
      (∀ d : Int, d ∣ g1 ↔ d ∣ y1 ∧ d ∣ y2) →
      ∃ (tEnd : State) (out : V),
        BRun regions2 image tA tEnd (232 - 16 * max s1 1) ∧
        (tEnd.pc = pcWord 59 ∨ tEnd.pc = pcWord 141) ∧
        tEnd.getReg .x5 = 1 ∧ tEnd.getReg .x10 = 0 ∧
        tEnd.getMem 0x200028 = word out.1 ∧ tEnd.getMem 0x200030 = word out.2 ∧
        Solved2 a b out := by
    intro tA s1 x_g1 g1 d_hi hA hg1pos hdhi hs1_bnd hmg1 hxg1 hdg1
    -- 107..111: phase = 1 ≠ 0, switch to phase = 0, load (0, D), jump back to euc1 (PC 81) (5 cycles)
    let u0 := execInstrBr tA (.BEQ .x30 .x0 20)
    have ru0 : BRun regions2 image tA u0 1 := oneStep 107 (.BEQ .x30 .x0 20) hA.pc rfl rfl rfl
    have u0eq : u0 = tA.setPC (tA.pc + 4) := by
      simp [u0, execInstrBr, hA.r30]
    have pcu0 : u0.pc = pcWord 108 := by simp [u0eq, hA.pc, pcWord]
    let u1 := execInstrBr u0 (.ADDI .x30 .x0 0)
    have ru1 : BRun regions2 image u0 u1 1 := oneStep 108 (.ADDI .x30 .x0 0) pcu0 rfl rfl rfl
    have pcu1 : u1.pc = pcWord 109 := by simp [u1, execInstrBr, pcu0, pcWord]
    let u2 := execInstrBr u1 (.ADDI .x20 .x0 0)
    have ru2 : BRun regions2 image u1 u2 1 := oneStep 109 (.ADDI .x20 .x0 0) pcu1 rfl rfl rfl
    have pcu2 : u2.pc = pcWord 110 := by simp [u2, execInstrBr, pcu1, pcWord]
    let u3 := execInstrBr u2 (.ADDI .x21 .x28 0)
    have ru3 : BRun regions2 image u2 u3 1 := oneStep 110 (.ADDI .x21 .x28 0) pcu2 rfl rfl rfl
    have pcu3 : u3.pc = pcWord 111 := by simp [u3, execInstrBr, pcu2, pcWord]
    let u4 := execInstrBr u3 (.JAL .x0 (-120))
    have ru4 : BRun regions2 image u3 u4 1 := oneStep 111 (.JAL .x0 (-120)) pcu3 rfl rfl rfl
    have pcu4 : u4.pc = pcWord 81 := by simp [u4, execInstrBr, pcu3, pcWord, signExtend21]
    have hu4 : AtSmallD u4 81 x_g1 g1 0 D D 0#64 := by
      refine ⟨pcu4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [u4, u3, u2, u1, u0eq, execInstrBr, hA.r19, hA.r18, hA.r28, hA.dst, hA.flag, signExtend12]
    have h2g1 : 2 * g1 ≤ D := by
      have hH1 : 1 ≤ Hseq s1 := by
        cases s1 with
        | zero => simp [Hseq]
        | succ m =>
          cases m with
          | zero => simp [Hseq]
          | succ r =>
            have hHeq : Hseq (r + 1 + 1) = pell (r + 2) + pell (r + 1) := rfl
            have h1 := pell_pos (n := r + 2) (by omega)
            have h2 := pell_nonneg (r + 1)
            omega
      nlinarith only [hs1_bnd, hH1, hg1pos, hdhi]
    have hB_bnd1 : |x_g1| * D ≤ (3 ^ 8 * (287 * 144)) * 287 :=
      mul_le_mul hxg1 hD_le hDpos.le (by positivity)
    have hB_bnd2 : |(0 : Int)| * g1 ≤ (3 ^ 8 * (287 * 144)) * 287 := by simp
    obtain ⟨tB, s2, x2_out, g_out, hs2_1, _, rB, hBdone, hgpos, hp1, hp2, hmg_out, hx2_out, hdg_out⟩ :=
      run_euc_tail 8 (Or.inl hu4) hg1pos h2g1 hD_le (by norm_num; omega)
        hB_bnd1 hB_bnd2 (by norm_num) hmg1 (combo_det_e2 a b)
    -- 107: phase = 0 == 0 -> branch to hnf_start (PC 112) (1 cycle)
    let tB1 := execInstrBr tB (.BEQ .x30 .x0 20)
    have rB_exit : BRun regions2 image tB tB1 1 := oneStep 107 (.BEQ .x30 .x0 20) hBdone.pc rfl rfl rfl
    have tB1eq : tB1 = tB.setPC (tB.pc + signExtend13 20) := by
      simp [tB1, execInstrBr, hBdone.r30]
    have pctB1 : tB1.pc = pcWord 112 := by simp [tB1eq, hBdone.pc, pcWord, signExtend13]
    have hBhnf : AtEucDone tB1 112 x2_out g_out D 0#64 := by
      refine ⟨pctB1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [tB1eq, hBdone.r19, hBdone.r18, hBdone.r28, hBdone.r30, hBdone.dst, hBdone.flag]
    -- Prove s2 ≤ 6 (via pell 8 = 408 > 287) and s1 + s2 ≤ 7 (via `no_8_ceuc_steps`)!
    have hp_mono : ∀ {m n : Nat}, m ≤ n → pell m ≤ pell n := by
      intro m n hmn
      induction hmn with
      | refl => exact le_rfl
      | @step k _ ih =>
        cases k with
        | zero =>
          have h0 : pell 0 = 0 := rfl
          have h1 : pell (Nat.succ 0) = 1 := rfl
          omega
        | succ j =>
          have hpeq : pell (j + 1).succ = 2 * pell (j + 1) + pell j := rfl
          have h1 := pell_nonneg j
          have h2 := pell_pos (n := j + 1) (by omega)
          omega
    have hs2_6 : s2 ≤ 6 := by
      by_contra hgt
      have h8 := hp_mono (show 8 ≤ s2 + 1 by omega)
      have : pell 8 = 408 := by decide
      nlinarith only [hp2, h8, this, hgpos, hD_le]
    have hsum7 : s1 + s2 ≤ 7 := by
      by_contra hgt
      have hH_mono : ∀ {m n : Nat}, m ≤ n → Hseq m ≤ Hseq n := by
        intro m n hmn
        induction hmn with
        | refl => exact le_rfl
        | @step k _ ih =>
          cases k with
          | zero =>
            have h0 : Hseq 0 = 1 := rfl
            have h1 : Hseq (Nat.succ 0) = 1 := rfl
            omega
          | succ j =>
            cases j with
            | zero =>
              have h1 : Hseq (0 + 1) = 1 := rfl
              have h2 : Hseq (0 + 1).succ = 3 := rfl
              omega
            | succ r =>
              have hHeq1 : Hseq (r + 1 + 1) = pell (r + 2) + pell (r + 1) := rfl
              have hHeq2 : Hseq (r + 1 + 1).succ = pell (r + 3) + pell (r + 2) := rfl
              have h1 := hp_mono (show r + 1 ≤ r + 2 by omega)
              have h2 := hp_mono (show r + 2 ≤ r + 3 by omega)
              omega
      set s1' := 8 - s2
      have hs1'_le : s1' ≤ s1 := by omega
      have hH' : g1 * Hseq s1' ≤ d_hi :=
        le_trans (mul_le_mul_of_nonneg_left (hH_mono hs1'_le) hg1pos.le) hs1_bnd
      exact no_8_ceuc_steps hD_le hgpos hdhi hH' hp1 hp2 (by omega) hs2_1
    have hgD : g_out ∣ D := ((hdg_out g_out).mp dvd_rfl).1
    have hgg1 : g_out ∣ g1 := ((hdg_out g_out).mp dvd_rfl).2
    have hgy1 : g_out ∣ y1 := ((hdg1 g_out).mp hgg1).1
    have hgy2 : g_out ∣ y2 := ((hdg1 g_out).mp hgg1).2
    have hga : g_out ∣ a.2 := (hd1 g_out hgD).mp hgy1
    have hgb : g_out ∣ b.2 := (hd2 g_out hgD).mp hgy2
    have hx2_fit : Fit x2_out := by
      have := abs_le.mp hx2_out; unfold Fit; omega
    obtain ⟨tG, r_hnf, u_hnf, v_hnf, rHNF, hr_bnd, huv, hord, hlat, hAtLoop⟩ :=
      hnf_to_gauss hBhnf hdet rfl hDpos hD_le hgpos hgD hga hgb hmg_out hx2_fit
    obtain ⟨tO, x_fin, y_fin, rGauss, hAtOut, hFin⟩ :=
      firstLoop_hnf hdet hDpos hD_le hgpos hgD hr_bnd huv hord hlat hAtLoop
    obtain ⟨tEnd, rOut, hpcEnd, hflgEnd, hstEnd, hmEnd1, hmEnd2⟩ :=
      output2 hAtOut hFin.normBound
    refine ⟨tEnd, x_fin,
      (ru0 |>.thenDo ru1 |>.thenDo ru2 |>.thenDo ru3 |>.thenDo ru4
        |>.thenDo rB |>.thenDo rB_exit |>.thenDo rHNF |>.thenDo rGauss |>.thenDo rOut).mono (by omega),
      hpcEnd, hflgEnd, hstEnd, hmEnd1, hmEnd2,
      solved2_of_finished hdet ha1 ha2 hb1 hb2 hFin⟩
  -- Dispatch at PC 78..80, 93 (`blt x21, x18, 60`, `beq x21, x0, 212`, `beq x18, x0, 100`)
  let d1 := execInstrBr s0 (.BLT .x21 .x18 60)
  have rd1 : BRun regions2 image s0 d1 1 := oneStep 78 (.BLT .x21 .x18 60) hs0.pc rfl rfl rfl
  have cmp_lt : BitVec.slt (s0.getReg .x21) (s0.getReg .x18) = decide (y2 < y1) := by
    rw [hs0.r21, hs0.r18, wcmp (by unfold Fit; omega) (by unfold Fit; omega)]
  have hB0_1 : |x1| * y2 ≤ 287 * 144 := by nlinarith only [hx1, hy20, hy2D, hD_le]
  have hB0_2 : |x2| * y1 ≤ 287 * 144 := by nlinarith only [hx2, hy10, hy1D, hD_le]
  by_cases hlt : y2 < y1
  · -- Branch `enter_A2` at PC 93 (`y2 < y1`, so `y1 > 0`!)
    have d1eq : d1 = s0.setPC (s0.pc + signExtend13 60) := by
      simp only [d1, execInstrBr, cmp_lt, hlt, decide_true, ite_true]
    have pcd1 : d1.pc = pcWord 93 := by simp [d1eq, hs0.pc, pcWord, signExtend13]
    let d2 := execInstrBr d1 (.BEQ .x21 .x0 56)
    have rd2 : BRun regions2 image d1 d2 1 := oneStep 93 (.BEQ .x21 .x0 56) pcd1 rfl rfl rfl
    have hzy2 : d1.getReg .x21 = 0#64 ↔ y2 = 0 := by
      simp only [d1eq, MachineState.getReg_setPC, hs0.r21, weq_zero_iff (a := y2) (by unfold Fit; omega)]
    by_cases hz2 : y2 = 0
    · -- `y2 = 0` → jump directly to `done_euc` (PC 107) with `g1 = y1`, `s1 = 0`!
      have d2eq : d2 = d1.setPC (d1.pc + signExtend13 56) := by
        simp [d2, execInstrBr, hzy2, hz2]
      have pcd2 : d2.pc = pcWord 107 := by simp [d2eq, pcd1, pcWord, signExtend13]
      have hA : AtEucDone d2 107 x1 y1 D 1#64 := by
        refine ⟨pcd2, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp [d2eq, d1eq, hs0.r19, hs0.r18, hs0.r28, hs0.r30, hs0.dst, hs0.flag, D]
      obtain ⟨tEnd, out, rEnd, rest⟩ := hAfterA d2 0 x1 y1 y1 hA (by omega) hy1D (by simp [Hseq])
        hm1 (by nlinarith only [hx1, hD_le]) (fun d => by rw [hz2]; simp)
      exact ⟨tEnd, out, (rprep |>.thenDo rd1 |>.thenDo rd2 |>.thenDo rEnd).mono (by omega), rest⟩
    · -- `0 < y2 < y1` → enter `euc2` (PC 94)!
      have d2eq : d2 = d1.setPC (d1.pc + 4) := by
        simp [d2, execInstrBr, hzy2, hz2]
      have pcd2 : d2.pc = pcWord 94 := by simp [d2eq, pcd1, pcWord]
      have hA2 : AtSmallD d2 94 x1 y1 x2 y2 D 1#64 := by
        refine ⟨pcd2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals simp [d2eq, d1eq, hs0.r19, hs0.r18, hs0.r20, hs0.r21, hs0.r28, hs0.r30, hs0.dst, hs0.flag, D]
      obtain ⟨tA, s1, x_g1, g1, hs1_1, hs1_8, rA, hAdone, hg1pos, hH1, hmg1, hxg1, hdg1⟩ :=
        run_euc_init (Or.inr hA2) (by omega) hlt.le (by omega) (by omega)
          hB0_2 hB0_1 (by norm_num) hm2 hm1
      obtain ⟨tEnd, out, rEnd, rest⟩ := hAfterA tA s1 x_g1 g1 y1 hAdone hg1pos hy1D hH1
        hmg1 hxg1 (fun d => by rw [hdg1 d])
      exact ⟨tEnd, out, (rprep |>.thenDo rd1 |>.thenDo rd2 |>.thenDo rA |>.thenDo rEnd).mono (by omega), rest⟩
  · -- `y1 ≤ y2` → PC 79 (`beq x21, x0, 212`)
    have d1eq : d1 = s0.setPC (s0.pc + 4) := by
      simp [d1, execInstrBr, cmp_lt, hlt]
    have pcd1 : d1.pc = pcWord 79 := by simp [d1eq, hs0.pc, pcWord]
    let d2 := execInstrBr d1 (.BEQ .x21 .x0 212)
    have rd2 : BRun regions2 image d1 d2 1 := oneStep 79 (.BEQ .x21 .x0 212) pcd1 rfl rfl rfl
    have hzy2 : d1.getReg .x21 = 0#64 ↔ y2 = 0 := by
      simp only [d1eq, MachineState.getReg_setPC, hs0.r21, weq_zero_iff (a := y2) (by unfold Fit; omega)]
    by_cases hz2 : y2 = 0
    · -- `y2 = 0` and `y1 ≤ y2` ⇒ `y1 = y2 = 0` ⇒ `D ∣ a.2, b.2` ⇒ output `(1, 0)` at `out_1_0` (PC 132)!
      have hz1 : y1 = 0 := by omega
      have d2eq : d2 = d1.setPC (d1.pc + signExtend13 212) := by
        simp [d2, execInstrBr, hzy2, hz2]
      have pcd2 : d2.pc = pcWord 132 := by simp [d2eq, pcd1, pcWord, signExtend13]
      let u1 := execInstrBr d2 (.ADDI .x19 .x0 1)
      have ru1 : BRun regions2 image d2 u1 1 := oneStep 132 (.ADDI .x19 .x0 1) pcd2 rfl rfl rfl
      have pcu1 : u1.pc = pcWord 133 := by simp [u1, execInstrBr, pcd2, pcWord]
      let u2 := execInstrBr u1 (.ADDI .x20 .x0 0)
      have ru2 : BRun regions2 image u1 u2 1 := oneStep 133 (.ADDI .x20 .x0 0) pcu1 rfl rfl rfl
      have pcu2 : u2.pc = pcWord 134 := by simp [u2, execInstrBr, pcu1, pcWord]
      let u3 := execInstrBr u2 (.JAL .x0 (-312))
      have ru3 : BRun regions2 image u2 u3 1 := oneStep 134 (.JAL .x0 (-312)) pcu2 rfl rfl rfl
      have pcu3 : u3.pc = pcWord 56 := by simp [u3, execInstrBr, pcu2, pcWord, signExtend21]
      obtain ⟨tEnd, rOut, hpcEnd, hflgEnd, hstEnd, hmEnd1, hmEnd2⟩ :=
        outputStore2 (ux := 1) (uy := 0) pcu3
          (by simp [u3, u2, u1, execInstrBr, signExtend12])
          (by simp [u3, u2, u1, execInstrBr, signExtend12])
          (by simp [u3, u2, u1, d2eq, d1eq, execInstrBr, hs0.dst])
          (by simp [u3, u2, u1, d2eq, d1eq, execInstrBr, hs0.flag])
      have hDa : D ∣ a.2 := (hd1 D dvd_rfl).mp (by rw [hz1]; exact dvd_zero D)
      have hDb : D ∣ b.2 := (hd2 D dvd_rfl).mp (by rw [hz2]; exact dvd_zero D)
      have hmem10 : combo a b (1, 0) := combo_unit_e1 hdet hDa hDb
      have hpell10 : (140737488355328 : Int) ^ 2 * norm (1, 0) ≤ (151232273264067 : Int) ^ 2 * D := by
        unfold norm; dsimp; nlinarith only [hDpos]
      exact ⟨tEnd, (1, 0),
        (rprep |>.thenDo rd1 |>.thenDo rd2 |>.thenDo ru1 |>.thenDo ru2 |>.thenDo ru3 |>.thenDo rOut).mono (by decide),
        Or.inl hpcEnd, hflgEnd, hstEnd, hmEnd1, hmEnd2, ⟨hmem10, Or.inl (by decide), hpell10⟩⟩
    · -- `0 < y2`, check `y1 == 0` at PC 80 (`beq x18, x0, 100`)
      have d2eq : d2 = d1.setPC (d1.pc + 4) := by
        simp [d2, execInstrBr, hzy2, hz2]
      have pcd2 : d2.pc = pcWord 80 := by simp [d2eq, pcd1, pcWord]
      let d3 := execInstrBr d2 (.BEQ .x18 .x0 100)
      have rd3 : BRun regions2 image d2 d3 1 := oneStep 80 (.BEQ .x18 .x0 100) pcd2 rfl rfl rfl
      have hzy1 : d2.getReg .x18 = 0#64 ↔ y1 = 0 := by
        simp only [d2eq, d1eq, MachineState.getReg_setPC, hs0.r18, weq_zero_iff (a := y1) (by unfold Fit; omega)]
      by_cases hz1 : y1 = 0
      · -- `y1 = 0` → jump to `done_euc_in_bd` (PC 105..106) → `PC 107` with `g1 = y2`, `s1 = 0`!
        have d3eq : d3 = d2.setPC (d2.pc + signExtend13 100) := by
          simp [d3, execInstrBr, hzy1, hz1]
        have pcd3 : d3.pc = pcWord 105 := by simp [d3eq, pcd2, pcWord, signExtend13]
        let u1 := execInstrBr d3 (.ADDI .x19 .x20 0)
        have ru1 : BRun regions2 image d3 u1 1 := oneStep 105 (.ADDI .x19 .x20 0) pcd3 rfl rfl rfl
        have pcu1 : u1.pc = pcWord 106 := by simp [u1, execInstrBr, pcd3, pcWord]
        let u2 := execInstrBr u1 (.ADDI .x18 .x21 0)
        have ru2 : BRun regions2 image u1 u2 1 := oneStep 106 (.ADDI .x18 .x21 0) pcu1 rfl rfl rfl
        have pcu2 : u2.pc = pcWord 107 := by simp [u2, execInstrBr, pcu1, pcWord]
        have hA : AtEucDone u2 107 x2 y2 D 1#64 := by
          refine ⟨pcu2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals simp [u2, u1, d3eq, d2eq, d1eq, execInstrBr, hs0.r20, hs0.r21, hs0.r28, hs0.r30, hs0.dst, hs0.flag, signExtend12, D]
        obtain ⟨tEnd, out, rEnd, rest⟩ := hAfterA u2 0 x2 y2 y2 hA (by omega) hy2D (by simp [Hseq])
          hm2 (by nlinarith only [hx2, hD_le]) (fun d => by rw [hz1]; simp)
        exact ⟨tEnd, out, (rprep |>.thenDo rd1 |>.thenDo rd2 |>.thenDo rd3 |>.thenDo ru1 |>.thenDo ru2 |>.thenDo rEnd).mono (by omega), rest⟩
      · -- `0 < y1 ≤ y2` → enter `euc1` (PC 81)!
        have d3eq : d3 = d2.setPC (d2.pc + 4) := by
          simp [d3, execInstrBr, hzy1, hz1]
        have pcd3 : d3.pc = pcWord 81 := by simp [d3eq, pcd2, pcWord]
        have hA1 : AtSmallD d3 81 x1 y1 x2 y2 D 1#64 := by
          refine ⟨pcd3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          all_goals simp [d3eq, d2eq, d1eq, hs0.r19, hs0.r18, hs0.r20, hs0.r21, hs0.r28, hs0.r30, hs0.dst, hs0.flag, D]
        obtain ⟨tA, s1, x_g1, g1, hs1_1, hs1_8, rA, hAdone, hg1pos, hH1, hmg1, hxg1, hdg1⟩ :=
          run_euc_init (Or.inl hA1) (by omega) (by omega) (by omega) (by omega)
            hB0_1 hB0_2 (by norm_num) hm1 hm2
        obtain ⟨tEnd, out, rEnd, rest⟩ := hAfterA tA s1 x_g1 g1 y2 hAdone hg1pos hy2D hH1
          hmg1 hxg1 (fun d => by rw [hdg1 d]; exact and_comm)
        exact ⟨tEnd, out, (rprep |>.thenDo rd1 |>.thenDo rd2 |>.thenDo rd3 |>.thenDo rA |>.thenDo rEnd).mono (by omega), rest⟩

end HermiteSVP.ModDet2
