import Submission.Scan

/-!
# The working part of a scan step (indices 44–62)

Three calls of the norm subroutine: `‖b_r‖²`, then `‖b_r + i·b_s + j·b_t‖²`, and
— only when the second is strictly smaller — a third call that writes the
combination back into column `r`, after which the counter restarts at zero.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

attribute [local simp] MachineState.getReg_setReg_ne MachineState.getReg_setReg_eq

/-- Shape of a jump: one register written, the program counter set outright. -/
def WroteJump (s next : State) (d : Reg) (v target : BitVec 64) : Prop :=
  next = (s.setReg d v).setPC target

theorem WroteJump.pc {s next : State} {d : Reg} {v target : BitVec 64}
    (h : WroteJump s next d v target) : next.pc = target := by rw [h]; rfl

theorem WroteJump.eq {s next : State} {d : Reg} {v target : BitVec 64}
    (h : WroteJump s next d v target) (hd : d ≠ .x0) : next.getReg d = v := by
  rw [h]; simpa using MachineState.getReg_setReg_eq hd

theorem WroteJump.ne {s next : State} {d : Reg} {v target : BitVec 64}
    (h : WroteJump s next d v target) {rg : Reg} (hr : d ≠ rg) :
    next.getReg rg = s.getReg rg := by
  rw [h]; simpa using MachineState.getReg_setReg_ne s d rg v hr

theorem WroteJump.mem {s next : State} {d : Reg} {v target : BitVec 64}
    (h : WroteJump s next d v target) (a : BitVec 64) : next.getMem a = s.getMem a := by
  rw [h]; simp

/-- `Σ_{m < n} (M m c)²`, the squared length of column `c`. -/
def colNorm (M : Nat → Nat → Int) (c : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => colNorm M c m + M m c * M m c

theorem comb_zero (M : Nat → Nat → Int) (r s t m : Nat) :
    comb M 0 0 r s t m = M m r := by simp [comb]

theorem normAcc_zero (M : Nat → Nat → Int) (r s t : Nat) :
    ∀ n, normAcc M 0 0 r s t n = colNorm M r n
  | 0 => rfl
  | n + 1 => by
    simp only [normAcc, colNorm, normAcc_zero M r s t n, comb_zero]

theorem normMem_flag_zero {M : Nat → Nat → Int} {i j : Int} {r s t n m c : Nat} :
    normMem M 0 i j r s t n m c = M m c :=
  normMem_off (fun h => absurd rfl h)

/-- Column `r` after the write-back. -/
def commitM (M : Nat → Nat → Int) (i j : Int) (r s t : Nat) : Nat → Nat → Int :=
  fun m c => if c = r then comb M i j r s t m else M m c

theorem normMem_commit {M : Nat → Nat → Int} {i j : Int} {r s t n m c : Nat}
    (hm : m < n) : normMem M 1 i j r s t n m c = commitM M i j r s t m c := by
  simp only [normMem, commitM]
  by_cases hc : c = r
  · rw [if_pos ⟨by decide, hc, hm⟩, if_pos hc]
  · rw [if_neg (by tauto), if_neg hc]

/-- The three columns a step touches are all inside the basis. -/
theorem keep_x28 : Keep .x28 := by unfold Keep; tauto
theorem keep_x26 : Keep .x26 := by unfold Keep; tauto
theorem keep_x12 : Keep .x12 := by unfold Keep; tauto
theorem keep_x11 : Keep .x11 := by unfold Keep; tauto
theorem keep_x9 : Keep .x9 := by unfold Keep; tauto
theorem keep_x7 : Keep .x7 := by unfold Keep; tauto
theorem keep_x6 : Keep .x6 := by unfold Keep; tauto

theorem mul_eight (d : Nat) : (word d * val (8 : Int) : BitVec 64) = val (8 * (d : Int)) := by
  rw [word_eq_val, ← BitVec.ofInt_mul]
  congr 1
  ring

theorem keep_normSafe {rg : Reg} (h : Keep rg) : NormSafe rg := by
  unfold NormSafe
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Indices 44–52 and the first call: `x18 = ‖b_r‖²`, with `i` and `j` parked in
`x30` and `x31`. -/
theorem call_one {p k S a b ob z : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S a b)
    (hval : Valid k z)
    (hpc : st.pc = word (4096 + 4 * 44))
    (h6 : st.getReg .x6 = word ebase)
    (h7 : st.getReg .x7 = val (8 * (k : Int)))
    (h9 : st.getReg .x9 = val (8 : Int))
    (_h11 : st.getReg .x11 = word ob)
    (h12 : st.getReg .x12 = val (k : Int))
    (_h26 : st.getReg .x26 = word z)
    (_h28 : st.getReg .x28 = word 3)
    (h13 : st.getReg .x13 = word (digR z))
    (h14 : st.getReg .x14 = word (digS z))
    (h15 : st.getReg .x15 = word (digT z))
    (h16 : st.getReg .x16 = val ((digI z : Int) - 1))
    (h17 : st.getReg .x17 = val ((digJ z : Int) - 1))
    (hmem : ∀ m c, m < k → c < k → st.getMem (word (entryAddr k m c)) = val (M m c)) :
    ∃ f : State, RunsWithin regions image st f 61 73 ∧
      f.pc = word (4096 + 4 * 53) ∧
      (∀ rg, Keep rg → f.getReg rg = st.getReg rg) ∧
      f.getReg .x13 = val (8 * (digR z : Int)) ∧
      f.getReg .x14 = val (8 * (digS z : Int)) ∧
      f.getReg .x15 = val (8 * (digT z : Int)) ∧
      f.getReg .x30 = val ((digI z : Int) - 1) ∧
      f.getReg .x31 = val ((digJ z : Int) - 1) ∧
      f.getReg .x18 = val (colNorm M (digR z) k) ∧
      (∀ m c, m < k → c < k → f.getMem (word (entryAddr k m c)) = val (M m c)) := by
  obtain ⟨hr, hs, ht, hsr, htr⟩ := hval
  set a1 : State := execInstrBr st (.MUL .x13 .x13 .x9) with ha1
  set a2 : State := execInstrBr a1 (.MUL .x14 .x14 .x9) with ha2
  set a3 : State := execInstrBr a2 (.MUL .x15 .x15 .x9) with ha3
  set a4 : State := execInstrBr a3 (.ADD .x30 .x16 .x0) with ha4
  set a5 : State := execInstrBr a4 (.ADD .x31 .x17 .x0) with ha5
  set a6 : State := execInstrBr a5 (.ADDI .x16 .x0 0) with ha6
  set a7 : State := execInstrBr a6 (.ADDI .x17 .x0 0) with ha7
  set a8 : State := execInstrBr a7 (.ADDI .x24 .x0 0) with ha8
  set a9 : State := execInstrBr a8 (.JAL .x1 (-184)) with ha9
  have c1 : WroteReg st a1 .x13 (st.getReg .x13 * st.getReg .x9) := ha1
  have c2 : WroteReg a1 a2 .x14 (a1.getReg .x14 * a1.getReg .x9) := ha2
  have c3 : WroteReg a2 a3 .x15 (a2.getReg .x15 * a2.getReg .x9) := ha3
  have c4 : WroteReg a3 a4 .x30 (a3.getReg .x16 + a3.getReg .x0) := ha4
  have c5 : WroteReg a4 a5 .x31 (a4.getReg .x17 + a4.getReg .x0) := ha5
  have c6 : WroteReg a5 a6 .x16 (a5.getReg .x0 + signExtend12 0) := ha6
  have c7 : WroteReg a6 a7 .x17 (a6.getReg .x0 + signExtend12 0) := ha7
  have c8 : WroteReg a7 a8 .x24 (a7.getReg .x0 + signExtend12 0) := ha8
  have c9 : WroteJump a8 a9 .x1 (a8.pc + 4) (a8.pc + signExtend21 (-184)) := ha9
  have o1 : a1.pc = word (4096 + 4 * 45) := by rw [c1.pc, hpc]; rfl
  have o2 : a2.pc = word (4096 + 4 * 46) := by rw [c2.pc, o1]; rfl
  have o3 : a3.pc = word (4096 + 4 * 47) := by rw [c3.pc, o2]; rfl
  have o4 : a4.pc = word (4096 + 4 * 48) := by rw [c4.pc, o3]; rfl
  have o5 : a5.pc = word (4096 + 4 * 49) := by rw [c5.pc, o4]; rfl
  have o6 : a6.pc = word (4096 + 4 * 50) := by rw [c6.pc, o5]; rfl
  have o7 : a7.pc = word (4096 + 4 * 51) := by rw [c7.pc, o6]; rfl
  have o8 : a8.pc = word (4096 + 4 * 52) := by rw [c8.pc, o7]; rfl
  have o9 : a9.pc = word (4096 + 4 * 6) := by
    rw [c9.pc, o8]; rfl
  have oret : a8.pc + 4 = word (4096 + 4 * 53) := by rw [o8]; rfl
  -- registers kept through the prefix
  have kp : ∀ rg, Keep rg → a9.getReg rg = st.getReg rg := by
    intro rg hrg
    rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [c9.ne (by decide), c8.ne (by decide), c7.ne (by decide), c6.ne (by decide),
        c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide),
        c1.ne (by decide)]
  have mp : ∀ x : BitVec 64, a9.getMem x = st.getMem x := by
    intro x
    rw [c9.mem, c8.mem, c7.mem, c6.mem, c5.mem, c4.mem, c3.mem, c2.mem, c1.mem]
  -- values handed to the subroutine
  have e9 : a1.getReg .x9 = val (8 : Int) := by rw [c1.ne (by decide), h9]
  have e13 : a1.getReg .x13 = val (8 * (digR z : Int)) := by
    rw [c1.eq (by decide), h13, h9, mul_eight]
  have e9' : a2.getReg .x9 = val (8 : Int) := by rw [c2.ne (by decide), e9]
  have e14 : a2.getReg .x14 = val (8 * (digS z : Int)) := by
    rw [c2.eq (by decide), c1.ne (by decide), h14, e9, mul_eight]
  have e15 : a3.getReg .x15 = val (8 * (digT z : Int)) := by
    rw [c3.eq (by decide), c2.ne (by decide), c1.ne (by decide), h15, e9', mul_eight]
  have e16 : a3.getReg .x16 = val ((digI z : Int) - 1) := by
    rw [c3.ne (by decide), c2.ne (by decide), c1.ne (by decide), h16]
  have e17 : a4.getReg .x17 = val ((digJ z : Int) - 1) := by
    rw [c4.ne (by decide), c3.ne (by decide), c2.ne (by decide), c1.ne (by decide), h17]
  have f30 : a9.getReg .x30 = val ((digI z : Int) - 1) := by
    rw [c9.ne (by decide), c8.ne (by decide), c7.ne (by decide), c6.ne (by decide),
      c5.ne (by decide), c4.eq (by decide), e16, show a3.getReg .x0 = 0 from rfl]
    simp
  have f31 : a9.getReg .x31 = val ((digJ z : Int) - 1) := by
    rw [c9.ne (by decide), c8.ne (by decide), c7.ne (by decide), c6.ne (by decide),
      c5.eq (by decide), e17, show a4.getReg .x0 = 0 from rfl]
    simp
  have f13 : a9.getReg .x13 = val (8 * (digR z : Int)) := by
    rw [c9.ne (by decide), c8.ne (by decide), c7.ne (by decide), c6.ne (by decide),
      c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide), e13]
  have f14 : a9.getReg .x14 = val (8 * (digS z : Int)) := by
    rw [c9.ne (by decide), c8.ne (by decide), c7.ne (by decide), c6.ne (by decide),
      c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), e14]
  have f15 : a9.getReg .x15 = val (8 * (digT z : Int)) := by
    rw [c9.ne (by decide), c8.ne (by decide), c7.ne (by decide), c6.ne (by decide),
      c5.ne (by decide), c4.ne (by decide), e15]
  have f16 : a9.getReg .x16 = val (0 : Int) := by
    rw [c9.ne (by decide), c8.ne (by decide), c7.ne (by decide), c6.eq (by decide),
      show a5.getReg .x0 = 0 from rfl]
    rfl
  have f17 : a9.getReg .x17 = val (0 : Int) := by
    rw [c9.ne (by decide), c8.ne (by decide), c7.eq (by decide),
      show a6.getReg .x0 = 0 from rfl]
    rfl
  have f24 : a9.getReg .x24 = val (0 : Int) := by
    rw [c9.ne (by decide), c8.eq (by decide), show a7.getReg .x0 = 0 from rfl]
    rfl
  have f1 : a9.getReg .x1 = word (4096 + 4 * 53) := by
    rw [c9.eq (by decide), oret]
  have cfg : NormCfg p k S a b regions a9.getReg 0 0 0
      (digR z) (digS z) (digT z) :=
    { hp := hp, hk0 := hk0, hk := hk, hreg := hreg, hr := hr, hs := hs, ht := ht
      hfl := Or.inl rfl
      hsr := fun h => absurd rfl h
      htr := fun h => absurd rfl h
      v6 := (kp .x6 keep_x6).trans h6
      v7 := (kp .x7 keep_x7).trans h7
      v12 := (kp .x12 keep_x12).trans h12
      v13 := f13, v14 := f14, v15 := f15, v16 := f16, v17 := f17, v24 := f24 }
  obtain ⟨f, gf, qf, prf, x18f, memf⟩ :=
    norm_call cfg 53 a9 o9 (fun rg _ => rfl)
      (by
        intro m c hm hc
        rw [mp, hmem m c hm hc])
      f1 (by decide)
  have hnb0 : nb (0 : Int) = 0 := by simp [nb]
  have hs1 : k * (16 + nb (0 : Int)) ≤ 48 := by
    rw [hnb0]; simpa using Nat.mul_le_mul_right 16 hk
  have hs2 : k * (19 + nb (0 : Int)) ≤ 57 := by
    rw [hnb0]; simpa using Nat.mul_le_mul_right 19 hk
  refine ⟨f, ?_, qf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have gpre : GuardedRuns regions image st a9 9 12 := by
      have t1 : GuardedRuns regions image st a1 1 2 :=
        GuardedRuns.ordinary (fetch_of_code image st 44 (.base (.MUL .x13 .x13 .x9))
          (by decide) hpc rfl) rfl rfl
      have t2 : GuardedRuns regions image a1 a2 1 2 :=
        GuardedRuns.ordinary (fetch_of_code image a1 45 (.base (.MUL .x14 .x14 .x9))
          (by decide) o1 rfl) rfl rfl
      have t3 : GuardedRuns regions image a2 a3 1 2 :=
        GuardedRuns.ordinary (fetch_of_code image a2 46 (.base (.MUL .x15 .x15 .x9))
          (by decide) o2 rfl) rfl rfl
      have t4 : GuardedRuns regions image a3 a4 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image a3 47 (.base (.ADD .x30 .x16 .x0))
          (by decide) o3 rfl) rfl rfl
      have t5 : GuardedRuns regions image a4 a5 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image a4 48 (.base (.ADD .x31 .x17 .x0))
          (by decide) o4 rfl) rfl rfl
      have t6 : GuardedRuns regions image a5 a6 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image a5 49 (.base (.ADDI .x16 .x0 0))
          (by decide) o5 rfl) rfl rfl
      have t7 : GuardedRuns regions image a6 a7 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image a6 50 (.base (.ADDI .x17 .x0 0))
          (by decide) o6 rfl) rfl rfl
      have t8 : GuardedRuns regions image a7 a8 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image a7 51 (.base (.ADDI .x24 .x0 0))
          (by decide) o7 rfl) rfl rfl
      have t9 : GuardedRuns regions image a8 a9 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image a8 52 (.base (.JAL .x1 (-184)))
          (by decide) o8 rfl) rfl rfl
      simpa using t1.thenDo (t2.thenDo (t3.thenDo (t4.thenDo (t5.thenDo
        (t6.thenDo (t7.thenDo (t8.thenDo t9)))))))
    exact ((RunsWithin.of gpre le_rfl le_rfl).trans
      (RunsWithin.of gf le_rfl le_rfl)).mono (by omega) (by omega)
  · intro rg hrg; rw [prf rg (keep_normSafe hrg)]; exact kp rg hrg
  · rw [prf .x13 (by unfold NormSafe; exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), f13]
  · rw [prf .x14 (by unfold NormSafe; exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), f14]
  · rw [prf .x15 (by unfold NormSafe; exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), f15]
  · rw [prf .x30 (by unfold NormSafe; exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), f30]
  · rw [prf .x31 (by unfold NormSafe; exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), f31]
  · rw [x18f, normAcc_zero]
  · intro m c hm hc
    rw [memf m c hm hc, normMem_flag_zero]

theorem normSafe_of_decide (rg : Reg) (h : rg ≠ .x18 ∧ rg ≠ .x19 ∧ rg ≠ .x20 ∧ rg ≠ .x21 ∧
    rg ≠ .x22 ∧ rg ≠ .x23 ∧ rg ≠ .x25) : NormSafe rg := h

/-- Indices 53–57 and the second call: `x29 = ‖b_r‖²` and `x18` the candidate. -/
theorem call_two {p k S a b z : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S a b)
    (hval : Valid k z)
    (hpc : st.pc = word (4096 + 4 * 53))
    (h6 : st.getReg .x6 = word ebase)
    (h7 : st.getReg .x7 = val (8 * (k : Int)))
    (h12 : st.getReg .x12 = val (k : Int))
    (h13 : st.getReg .x13 = val (8 * (digR z : Int)))
    (h14 : st.getReg .x14 = val (8 * (digS z : Int)))
    (h15 : st.getReg .x15 = val (8 * (digT z : Int)))
    (h18 : st.getReg .x18 = val (colNorm M (digR z) k))
    (h30 : st.getReg .x30 = val ((digI z : Int) - 1))
    (h31 : st.getReg .x31 = val ((digJ z : Int) - 1))
    (hmem : ∀ m c, m < k → c < k → st.getMem (word (entryAddr k m c)) = val (M m c)) :
    ∃ f : State, RunsWithin regions image st f 57 66 ∧
      f.pc = word (4096 + 4 * 58) ∧
      (∀ rg, Keep rg → f.getReg rg = st.getReg rg) ∧
      f.getReg .x13 = val (8 * (digR z : Int)) ∧
      f.getReg .x14 = val (8 * (digS z : Int)) ∧
      f.getReg .x15 = val (8 * (digT z : Int)) ∧
      f.getReg .x16 = val ((digI z : Int) - 1) ∧
      f.getReg .x17 = val ((digJ z : Int) - 1) ∧
      f.getReg .x29 = val (colNorm M (digR z) k) ∧
      f.getReg .x18 = val (normAcc M ((digI z : Int) - 1) ((digJ z : Int) - 1)
        (digR z) (digS z) (digT z) k) ∧
      (∀ m c, m < k → c < k → f.getMem (word (entryAddr k m c)) = val (M m c)) := by
  obtain ⟨hr, hs, ht, hsr, htr⟩ := hval
  set b1 : State := execInstrBr st (.ADD .x29 .x18 .x0) with hb1
  set b2 : State := execInstrBr b1 (.ADD .x16 .x30 .x0) with hb2
  set b3 : State := execInstrBr b2 (.ADD .x17 .x31 .x0) with hb3
  set b4 : State := execInstrBr b3 (.ADDI .x24 .x0 0) with hb4
  set b5 : State := execInstrBr b4 (.JAL .x1 (-204)) with hb5
  have c1 : WroteReg st b1 .x29 (st.getReg .x18 + st.getReg .x0) := hb1
  have c2 : WroteReg b1 b2 .x16 (b1.getReg .x30 + b1.getReg .x0) := hb2
  have c3 : WroteReg b2 b3 .x17 (b2.getReg .x31 + b2.getReg .x0) := hb3
  have c4 : WroteReg b3 b4 .x24 (b3.getReg .x0 + signExtend12 0) := hb4
  have c5 : WroteJump b4 b5 .x1 (b4.pc + 4) (b4.pc + signExtend21 (-204)) := hb5
  have o1 : b1.pc = word (4096 + 4 * 54) := by rw [c1.pc, hpc]; rfl
  have o2 : b2.pc = word (4096 + 4 * 55) := by rw [c2.pc, o1]; rfl
  have o3 : b3.pc = word (4096 + 4 * 56) := by rw [c3.pc, o2]; rfl
  have o4 : b4.pc = word (4096 + 4 * 57) := by rw [c4.pc, o3]; rfl
  have o5 : b5.pc = word (4096 + 4 * 6) := by rw [c5.pc, o4]; rfl
  have oret : b4.pc + 4 = word (4096 + 4 * 58) := by rw [o4]; rfl
  have kp : ∀ rg, Keep rg → b5.getReg rg = st.getReg rg := by
    intro rg hrg
    rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide),
        c1.ne (by decide)]
  have mp : ∀ x : BitVec 64, b5.getMem x = st.getMem x := by
    intro x
    rw [c5.mem, c4.mem, c3.mem, c2.mem, c1.mem]
  have g29 : b5.getReg .x29 = val (colNorm M (digR z) k) := by
    rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide),
      c1.eq (by decide), h18, show st.getReg .x0 = 0 from rfl]
    simp
  have g16 : b5.getReg .x16 = val ((digI z : Int) - 1) := by
    rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.eq (by decide),
      c1.ne (by decide), h30, show b1.getReg .x0 = 0 from rfl]
    simp
  have g17 : b5.getReg .x17 = val ((digJ z : Int) - 1) := by
    rw [c5.ne (by decide), c4.ne (by decide), c3.eq (by decide), c2.ne (by decide),
      c1.ne (by decide), h31, show b2.getReg .x0 = 0 from rfl]
    simp
  have g13 : b5.getReg .x13 = val (8 * (digR z : Int)) := by
    rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide),
      c1.ne (by decide), h13]
  have g14 : b5.getReg .x14 = val (8 * (digS z : Int)) := by
    rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide),
      c1.ne (by decide), h14]
  have g15 : b5.getReg .x15 = val (8 * (digT z : Int)) := by
    rw [c5.ne (by decide), c4.ne (by decide), c3.ne (by decide), c2.ne (by decide),
      c1.ne (by decide), h15]
  have g24 : b5.getReg .x24 = val (0 : Int) := by
    rw [c5.ne (by decide), c4.eq (by decide), show b3.getReg .x0 = 0 from rfl]
    rfl
  have g1 : b5.getReg .x1 = word (4096 + 4 * 58) := by rw [c5.eq (by decide), oret]
  have cfg : NormCfg p k S a b regions b5.getReg 0 ((digI z : Int) - 1)
      ((digJ z : Int) - 1) (digR z) (digS z) (digT z) :=
    { hp := hp, hk0 := hk0, hk := hk, hreg := hreg, hr := hr, hs := hs, ht := ht
      hfl := Or.inl rfl
      hsr := fun h => absurd rfl h
      htr := fun h => absurd rfl h
      v6 := (kp .x6 keep_x6).trans h6
      v7 := (kp .x7 keep_x7).trans h7
      v12 := (kp .x12 keep_x12).trans h12
      v13 := g13, v14 := g14, v15 := g15, v16 := g16, v17 := g17, v24 := g24 }
  obtain ⟨f, gf, qf, prf, x18f, memf⟩ :=
    norm_call cfg 58 b5 o5 (fun rg _ => rfl)
      (by intro m c hm hc; rw [mp, hmem m c hm hc]) g1 (by decide)
  have hnb0 : nb (0 : Int) = 0 := by simp [nb]
  have hs1 : k * (16 + nb (0 : Int)) ≤ 48 := by
    rw [hnb0]; simpa using Nat.mul_le_mul_right 16 hk
  have hs2 : k * (19 + nb (0 : Int)) ≤ 57 := by
    rw [hnb0]; simpa using Nat.mul_le_mul_right 19 hk
  refine ⟨f, ?_, qf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, x18f, ?_⟩
  · have gpre : GuardedRuns regions image st b5 5 5 := by
      have t1 : GuardedRuns regions image st b1 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image st 53 (.base (.ADD .x29 .x18 .x0))
          (by decide) hpc rfl) rfl rfl
      have t2 : GuardedRuns regions image b1 b2 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image b1 54 (.base (.ADD .x16 .x30 .x0))
          (by decide) o1 rfl) rfl rfl
      have t3 : GuardedRuns regions image b2 b3 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image b2 55 (.base (.ADD .x17 .x31 .x0))
          (by decide) o2 rfl) rfl rfl
      have t4 : GuardedRuns regions image b3 b4 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image b3 56 (.base (.ADDI .x24 .x0 0))
          (by decide) o3 rfl) rfl rfl
      have t5 : GuardedRuns regions image b4 b5 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image b4 57 (.base (.JAL .x1 (-204)))
          (by decide) o4 rfl) rfl rfl
      simpa using t1.thenDo (t2.thenDo (t3.thenDo (t4.thenDo t5)))
    exact ((RunsWithin.of gpre le_rfl le_rfl).trans
      (RunsWithin.of gf le_rfl le_rfl)).mono (by omega) (by omega)
  · intro rg hrg; rw [prf rg (keep_normSafe hrg)]; exact kp rg hrg
  · rw [prf .x13 (normSafe_of_decide _ ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), g13]
  · rw [prf .x14 (normSafe_of_decide _ ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), g14]
  · rw [prf .x15 (normSafe_of_decide _ ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), g15]
  · rw [prf .x16 (normSafe_of_decide _ ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), g16]
  · rw [prf .x17 (normSafe_of_decide _ ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), g17]
  · rw [prf .x29 (normSafe_of_decide _ ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩), g29]
  · intro m c hm hc
    rw [memf m c hm hc, normMem_flag_zero]

/-- A signed `BGE` between two integer-valued registers. -/
theorem bge_val_step {regions : MemoryRegions} {st : State} {off : BitVec 13} {ra rb : Reg}
    {A B : Int} (hA : st.getReg ra = val A) (hB : st.getReg rb = val B)
    (hA1 : -4611686018427387904 ≤ A) (hA2 : A < 4611686018427387904)
    (hB1 : -4611686018427387904 ≤ B) (hB2 : B < 4611686018427387904)
    (hfetch : fetch image st = some (.base (.BGE ra rb off))) :
    ∃ f : State, GuardedRuns regions image st f 1 1 ∧
      (∀ rg, f.getReg rg = st.getReg rg) ∧
      (∀ x : BitVec 64, f.getMem x = st.getMem x) ∧
      f.pc = (if A < B then st.pc + 4 else st.pc + signExtend13 off) := by
  have hcmp : BitVec.slt (st.getReg ra) (st.getReg rb) = decide (A < B) := by
    rw [hA, hB]
    exact slt_bridge (by rw [pow62]; omega) (by rw [pow62]; omega)
      (by rw [pow62]; omega) (by rw [pow62]; omega)
  refine ⟨execInstrBr st (.BGE ra rb off), GuardedRuns.ordinary hfetch rfl rfl, ?_, ?_, ?_⟩
  all_goals {
    by_cases hlt : A < B
    · have ht : BitVec.slt (st.getReg ra) (st.getReg rb) = true := by
        rw [hcmp]; simpa using hlt
      rw [show execInstrBr st (.BGE ra rb off) = st.setPC (st.pc + 4) by
        show (if ¬ BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_neg (by simp [ht])]]
      first
        | (rw [if_pos hlt]; rfl)
        | (intro x; simp)
    · have hf : ¬ (BitVec.slt (st.getReg ra) (st.getReg rb) = true) := by
        rw [hcmp]; simp only [decide_eq_true_eq]; exact hlt
      rw [show execInstrBr st (.BGE ra rb off) = st.setPC (st.pc + signExtend13 off) by
        show (if ¬ BitVec.slt (st.getReg ra) (st.getReg rb) = true then _ else _) = _
        rw [if_pos hf]]
      first
        | (rw [if_neg hlt]; rfl)
        | (intro x; simp)
  }

/-- Indices 58–62: the improvement test, the write-back and the restart. -/
theorem commit_phase {p k S a b z : Nat} {regions : MemoryRegions}
    {M : Nat → Nat → Int} {st : State}
    (hp : p ≤ 4) (hk0 : 0 < k) (hk : k ≤ 3)
    (hreg : regions = dimensionRegions p k image S a b)
    (hval : Valid k z)
    (hpc : st.pc = word (4096 + 4 * 58))
    (h6 : st.getReg .x6 = word ebase)
    (h7 : st.getReg .x7 = val (8 * (k : Int)))
    (h12 : st.getReg .x12 = val (k : Int))
    (h13 : st.getReg .x13 = val (8 * (digR z : Int)))
    (h14 : st.getReg .x14 = val (8 * (digS z : Int)))
    (h15 : st.getReg .x15 = val (8 * (digT z : Int)))
    (h16 : st.getReg .x16 = val ((digI z : Int) - 1))
    (h17 : st.getReg .x17 = val ((digJ z : Int) - 1))
    (h29 : st.getReg .x29 = val (colNorm M (digR z) k))
    (h18 : st.getReg .x18 = val (normAcc M ((digI z : Int) - 1) ((digJ z : Int) - 1)
      (digR z) (digS z) (digT z) k))
    (hbnd1 : -4611686018427387904 ≤ normAcc M ((digI z : Int) - 1) ((digJ z : Int) - 1)
      (digR z) (digS z) (digT z) k)
    (hbnd2 : normAcc M ((digI z : Int) - 1) ((digJ z : Int) - 1)
      (digR z) (digS z) (digT z) k < 4611686018427387904)
    (hbnd3 : -4611686018427387904 ≤ colNorm M (digR z) k)
    (hbnd4 : colNorm M (digR z) k < 4611686018427387904)
    (hmem : ∀ m c, m < k → c < k → st.getMem (word (entryAddr k m c)) = val (M m c)) :
    ∃ f : State, RunsWithin regions image st f 60 69 ∧
      ((¬ (normAcc M ((digI z : Int) - 1) ((digJ z : Int) - 1)
            (digR z) (digS z) (digT z) k < colNorm M (digR z) k) ∧
          f.pc = word (4096 + 4 * 63) ∧
          (∀ rg, Keep rg → f.getReg rg = st.getReg rg) ∧
          (∀ m c, m < k → c < k → f.getMem (word (entryAddr k m c)) = val (M m c)))
        ∨ (normAcc M ((digI z : Int) - 1) ((digJ z : Int) - 1)
            (digR z) (digS z) (digT z) k < colNorm M (digR z) k ∧
          f.pc = word (4096 + 4 * 27) ∧
          (∀ rg, Keep rg → rg ≠ .x26 → f.getReg rg = st.getReg rg) ∧
          f.getReg .x26 = word 0 ∧
          (∀ m c, m < k → c < k → f.getMem (word (entryAddr k m c))
            = val (commitM M ((digI z : Int) - 1) ((digJ z : Int) - 1)
                (digR z) (digS z) (digT z) m c)))) := by
  obtain ⟨hr, hs, ht, hsr, htr⟩ := hval
  obtain ⟨d1, gd1, prd1, pmd1, qd1⟩ :=
    bge_val_step (regions := regions) h18 h29 hbnd1 hbnd2 hbnd3 hbnd4
      (fetch_of_code image st 58 (.base (.BGE .x18 .x29 20)) (by decide) hpc rfl)
  by_cases himp : normAcc M ((digI z : Int) - 1) ((digJ z : Int) - 1)
      (digR z) (digS z) (digT z) k < colNorm M (digR z) k
  · -- the candidate is shorter: commit
    rw [if_pos himp, hpc] at qd1
    have q59 : d1.pc = word (4096 + 4 * 59) := by rw [qd1]; rfl
    set e1 : State := execInstrBr d1 (.ADDI .x24 .x0 1) with he1
    set e2 : State := execInstrBr e1 (.JAL .x1 (-216)) with he2
    have c1 : WroteReg d1 e1 .x24 (d1.getReg .x0 + signExtend12 1) := he1
    have c2 : WroteJump e1 e2 .x1 (e1.pc + 4) (e1.pc + signExtend21 (-216)) := he2
    have o1 : e1.pc = word (4096 + 4 * 60) := by rw [c1.pc, q59]; rfl
    have o2 : e2.pc = word (4096 + 4 * 6) := by rw [c2.pc, o1]; rfl
    have oret : e1.pc + 4 = word (4096 + 4 * 61) := by rw [o1]; rfl
    have kp : ∀ rg, Keep rg → e2.getReg rg = st.getReg rg := by
      intro rg hrg
      rw [show e2.getReg rg = e1.getReg rg from
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact c2.ne (by decide)),
        show e1.getReg rg = d1.getReg rg from
          (by rcases hrg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact c1.ne (by decide)),
        prd1 rg]
    have mp : ∀ x : BitVec 64, e2.getMem x = st.getMem x := by
      intro x; rw [c2.mem, c1.mem, pmd1 x]
    have g24 : e2.getReg .x24 = val (1 : Int) := by
      rw [c2.ne (by decide), c1.eq (by decide), show d1.getReg .x0 = 0 from rfl]
      rfl
    have g13 : e2.getReg .x13 = val (8 * (digR z : Int)) := by
      rw [c2.ne (by decide), c1.ne (by decide), prd1 .x13, h13]
    have g14 : e2.getReg .x14 = val (8 * (digS z : Int)) := by
      rw [c2.ne (by decide), c1.ne (by decide), prd1 .x14, h14]
    have g15 : e2.getReg .x15 = val (8 * (digT z : Int)) := by
      rw [c2.ne (by decide), c1.ne (by decide), prd1 .x15, h15]
    have g16 : e2.getReg .x16 = val ((digI z : Int) - 1) := by
      rw [c2.ne (by decide), c1.ne (by decide), prd1 .x16, h16]
    have g17 : e2.getReg .x17 = val ((digJ z : Int) - 1) := by
      rw [c2.ne (by decide), c1.ne (by decide), prd1 .x17, h17]
    have g1 : e2.getReg .x1 = word (4096 + 4 * 61) := by rw [c2.eq (by decide), oret]
    have cfg : NormCfg p k S a b regions e2.getReg 1 ((digI z : Int) - 1)
        ((digJ z : Int) - 1) (digR z) (digS z) (digT z) :=
      { hp := hp, hk0 := hk0, hk := hk, hreg := hreg, hr := hr, hs := hs, ht := ht
        hfl := Or.inr rfl
        hsr := fun _ => hsr
        htr := fun _ => htr
        v6 := (kp .x6 keep_x6).trans h6
        v7 := (kp .x7 keep_x7).trans h7
        v12 := (kp .x12 keep_x12).trans h12
        v13 := g13, v14 := g14, v15 := g15, v16 := g16, v17 := g17, v24 := g24 }
    obtain ⟨f0, gf0, qf0, prf0, _x18f, memf0⟩ :=
      norm_call cfg 61 e2 o2 (fun rg _ => rfl)
        (by intro m c hm hc; rw [mp, hmem m c hm hc]) g1 (by decide)
    set e3 : State := execInstrBr f0 (.ADDI .x26 .x0 0) with he3
    have c3 : WroteReg f0 e3 .x26 (f0.getReg .x0 + signExtend12 0) := he3
    have o3 : e3.pc = word (4096 + 4 * 62) := by rw [c3.pc, qf0]; rfl
    have hjal : execInstrBr e3 (.JAL .x0 (-140))
        = e3.setPC (e3.pc + signExtend21 (-140)) := rfl
    have o4 : (execInstrBr e3 (.JAL .x0 (-140))).pc = word (4096 + 4 * 27) := by
      rw [hjal]; show e3.pc + signExtend21 (-140) = _; rw [o3]; rfl
    have hnb1 : nb (1 : Int) = 1 := by simp [nb]
    have hs1 : k * (16 + nb (1 : Int)) ≤ 51 := by
      rw [hnb1]; simpa using Nat.mul_le_mul_right 17 hk
    have hs2 : k * (19 + nb (1 : Int)) ≤ 60 := by
      rw [hnb1]; simpa using Nat.mul_le_mul_right 20 hk
    refine ⟨execInstrBr e3 (.JAL .x0 (-140)), ?_, Or.inr ⟨himp, o4, ?_, ?_, ?_⟩⟩
    · have t1 : GuardedRuns regions image d1 e1 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image d1 59 (.base (.ADDI .x24 .x0 1))
          (by decide) q59 rfl) rfl rfl
      have t2 : GuardedRuns regions image e1 e2 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image e1 60 (.base (.JAL .x1 (-216)))
          (by decide) o1 rfl) rfl rfl
      have t3 : GuardedRuns regions image f0 e3 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image f0 61 (.base (.ADDI .x26 .x0 0))
          (by decide) qf0 rfl) rfl rfl
      have t4 : GuardedRuns regions image e3 (execInstrBr e3 (.JAL .x0 (-140))) 1 1 :=
        GuardedRuns.ordinary (fetch_of_code image e3 62 (.base (.JAL .x0 (-140)))
          (by decide) o3 rfl) rfl rfl
      exact (((((RunsWithin.of gd1 le_rfl le_rfl).trans
        (RunsWithin.of t1 le_rfl le_rfl)).trans (RunsWithin.of t2 le_rfl le_rfl)).trans
        (RunsWithin.of gf0 le_rfl le_rfl)).trans
        ((RunsWithin.of t3 le_rfl le_rfl).trans
          (RunsWithin.of t4 le_rfl le_rfl))).mono (by omega) (by omega)
    · intro rg hrg hne
      rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c3.ne (Ne.symm hne), prf0 rg (keep_normSafe hrg)]
      exact kp rg hrg
    · rw [hjal]
      simp only [MachineState.getReg_setPC]
      rw [c3.eq (by decide), show f0.getReg .x0 = 0 from rfl]
      rfl
    · intro m c hm hc
      rw [hjal]
      simp only [MachineState.getMem_setPC]
      rw [c3.mem, memf0 m c hm hc, normMem_commit hm]
  · -- the candidate is not shorter: on to the next counter value
    rw [if_neg himp, hpc] at qd1
    refine ⟨d1, RunsWithin.of gd1 (by omega) (by omega), Or.inl ⟨himp, ?_, ?_, ?_⟩⟩
    · rw [qd1]; rfl
    · intro rg _; exact prd1 rg
    · intro m c hm hc; rw [pmd1, hmem m c hm hc]

end HermiteSVP.Greedy
