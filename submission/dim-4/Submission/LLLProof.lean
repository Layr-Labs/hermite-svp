import Submission.LLLStages

/-!
# Dedicated 4D LLL Size-Reduction, Lovász Swap, and Outer Loop Proof

Opaque-state RV64IM verification of:
- Stage 3: Size reduction (`139..215`, `≤ 37400` cycles)
- Stage 4: Lovász test & column swap (`215..290`, `≤ 500` cycles)
- Full `lll_loop` (`21..291`, `≤ 94,600,000` cycles) establishing `IsLLLPrefix k B`
-/

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64

/-! ## Arithmetic and BitVec Helpers -/

theorem bv64_ofInt_eq_zero_iff {q : Int} (hlo : -(2 ^ 63) ≤ q) (hhi : q < 2 ^ 63) :
    BitVec.ofInt 64 q = 0#64 ↔ q = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [bitvec64_ofInt_toInt_eq hlo hhi] at this
    simpa using this
  · intro h; subst h; rfl

theorem read256Nat_eq_of_read256Int_nonneg {s : State} {addr : Nat} {x : Int}
    (hx : read256Int s addr = x) (h0 : 0 ≤ x) :
    (read256Nat s addr : Int) = x := by
  unfold read256Int at hx
  rw [BitVec.toInt_eq_toNat_cond, read256Bv_toNat] at hx
  have hlt := read256Nat_lt s addr
  by_cases h : 2 * read256Nat s addr < 2 ^ 256
  · simp only [h, ↓reduceIte] at hx; exact hx
  · simp only [h, ↓reduceIte] at hx; omega

theorem colSub_zero (B : Mat4) (m j : Fin 4) : colSub B m j 0 = B := by
  ext c r; unfold colSub; split_ifs with h
  · subst h; ring
  · rfl

theorem ratio_bound_step {x y d q R : Int} (hd : 0 < d) (hR : 1 ≤ R)
    (hx : |x| ≤ R * d) (hy : |2 * y| ≤ d) (hq : |q| ≤ R + 1) :
    |x - q * y| ≤ (2 * R) * d := by
  have h1 : 2 * |x - q * y| ≤ 2 * |x| + |q| * |2 * y| := by
    have htri : |2 * (x - q * y)| ≤ |2 * x| + |q * (2 * y)| := by
      have heq : 2 * (x - q * y) = 2 * x - q * (2 * y) := by ring
      rw [heq]; exact abs_sub _ _
    rw [abs_mul (2 : Int) (x - q * y), abs_mul (2 : Int) x, abs_mul q (2 * y),
        abs_of_pos (by decide : (0 : Int) < 2)] at htri
    linarith
  have h2 : |q| * |2 * y| ≤ (R + 1) * d :=
    mul_le_mul hq hy (abs_nonneg _) (by omega)
  have h3 : 2 * |x| + |q| * |2 * y| ≤ (3 * R + 1) * d := by linarith
  have h4 : (3 * R + 1) * d ≤ 4 * R * d := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hd)
  linarith

theorem lllPotential_colSub {k : Nat} (B : Mat4) (m j : Fin 4) (hjm : j.val < m.val) (q : Int) :
    lllPotential k (colSub B m j q) = lllPotential k B := by
  by_cases h2 : k = 2
  · subst h2; exact barD_colSub B m j hjm q 1
  · by_cases h3 : k = 3
    · subst h3; change barD _ 1 * barD _ 2 = barD _ 1 * barD _ 2
      rw [barD_colSub B m j hjm q 1, barD_colSub B m j hjm q 2]
    · by_cases h4 : k = 4
      · subst h4; change barD _ 1 * barD _ 2 * barD _ 3 = barD _ 1 * barD _ 2 * barD _ 3
        rw [barD_colSub B m j hjm q 1, barD_colSub B m j hjm q 2, barD_colSub B m j hjm q 3]
      · unfold lllPotential; split <;> first | rfl | omega

theorem gsoBounded_colSub {k : Nat} {M0 : Int} (B : Mat4) (hgso : GsoBounded k M0 B)
    (m j : Fin 4) (hjm : j.val < m.val) (q : Int) :
    GsoBounded k M0 (colSub B m j q) := by
  intro i hi
  rw [barD_colSub B m j hjm q ⟨i.val + 1, by omega⟩, barD_colSub B m j hjm q ⟨i.val, by omega⟩]
  exact hgso i hi

theorem isLLLPrefix_colSub (B : Mat4) (m j : Fin 4) (hjm : j.val < m.val) (q : Int)
    (hlll : IsLLLPrefix m.val B) :
    IsLLLPrefix m.val (colSub B m j q) := by
  constructor
  · intro i l hli him
    rw [barNu_colSub_prefix B m j i l him hli q, barD_colSub B m j hjm q ⟨l.val + 1, by omega⟩]
    exact hlll.1 i l hli him
  · intro i hi1 him
    rw [barD_colSub B m j hjm q ⟨i.val, by omega⟩, barD_colSub B m j hjm q ⟨i.val - 1, by omega⟩,
        barD_colSub B m j hjm q ⟨i.val + 1, by omega⟩,
        barNu_colSub_prefix B m j i ⟨i.val - 1, by omega⟩ him (by dsimp; omega) q]
    exact hlll.2 i hi1 him

theorem isLLLPrefix_colSwap_down (B : Mat4) (m : Fin 4) (hm1 : 1 ≤ m.val)
    (hlll : IsLLLPrefix m.val B) :
    IsLLLPrefix (if m.val = 1 then 1 else m.val - 1) (colSwap B ⟨m.val - 1, by omega⟩ m) := by
  split_ifs with hm_eq
  · constructor
    · intro i l hli him; omega
    · intro i hi1 him; omega
  · constructor
    · intro i l hli him
      rw [barNu_colSwap_prefix B m hm1 i l (by omega) hli,
          barD_colSwap_ne B m hm1 ⟨l.val + 1, by omega⟩ (by dsimp; omega)]
      exact hlll.1 i l hli (by omega)
    · intro i hi1 him
      rw [barD_colSwap_ne B m hm1 ⟨i.val, by omega⟩ (by dsimp; omega),
          barD_colSwap_ne B m hm1 ⟨i.val - 1, by omega⟩ (by dsimp; omega),
          barD_colSwap_ne B m hm1 ⟨i.val + 1, by omega⟩ (by dsimp; omega),
          barNu_colSwap_prefix B m hm1 i ⟨i.val - 1, by omega⟩ (by omega) (by dsimp; omega)]
      exact hlll.2 i hi1 (by omega)

/-! ## Stage 3: Size-Reduction Sub-Steps (`139..215`) -/

/-- Column subtraction `B[m][r] -= q * B[j][r]` (`155..178`, 24 cycles). -/
private theorem step_sr_col_update {regions : MemoryRegions} {s : State}
    {s0 m j : Nat} {B : Mat4} {q : Int}
    (hlay : ValidScratch regions s0) (hm : m < 4) (hj : j < 4) (hjm : j < m)
    (hpc : s.pc = pcOf 155)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 j)
    (hs7 : s.getReg .x23 = BitVec.ofInt 64 q)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 28 ∧
      s'.pc = pcOf 179 ∧
      PreservesSRegs s s' ∧
      BasisInMem s' s0 (colSub B ⟨m, hm⟩ ⟨j, hj⟩ q) ∧
      MemEqOutside s s' (s0 + 32 * m) (s0 + 32 * m + 32) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot_m := bSlot hlay hm
  have hslot_j := bSlot hlay hj
  have hne_mj : ∀ a b : Nat, a ≤ 24 → b ≤ 24 →
      BitVec.ofNat 64 (s0 + 32 * j + a) ≠ BitVec.ofNat 64 (s0 + 32 * m + b) := by
    intro a b ha hb h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  have hne_mm : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b →
      BitVec.ofNat 64 (s0 + 32 * m + a) ≠ BitVec.ofNat 64 (s0 + 32 * m + b) := by
    intro a b ha hb hab h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  -- 155..158: t0 = s0 + 32*m, t1 = s0 + 32*j
  rcases step_slli (regions := regions) (Prog.f_155 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = BitVec.ofNat 64 (32 * m) := by
    rw [hrd1 (by decide), hs3]; simpa [Nat.mul_comm] using bv64_shl_nat m 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_156 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht0_2 : s2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hrd2 (by decide), ht0_1, hfr1 .x8 (by decide), hs0, bv64_add_nat]; congr 1; omega
  rcases step_slli (regions := regions) (Prog.f_157 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht1_3 : s3.getReg .x6 = BitVec.ofNat 64 (32 * j) := by
    rw [hrd3 (by decide), hfr2 .x20 (by decide), hfr1 .x20 (by decide), hs4]
    simpa [Nat.mul_comm] using bv64_shl_nat j 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_158 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ht1_4 : s4.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hrd4 (by decide), ht1_3, hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0, bv64_add_nat]
    congr 1; omega
  have ht0_4 : s4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfr4 .x5 (by decide), hfr3 .x5 (by decide), ht0_2]
  have hs7_4 : s4.getReg .x23 = BitVec.ofInt 64 q := by
    rw [hfr4 .x23 (by decide), hfr3 .x23 (by decide), hfr2 .x23 (by decide), hfr1 .x23 (by decide), hs7]
  have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hsregs4 : PreservesSRegs s s4 :=
    (((PreservesSRegs.refl s).step hfr1 (by decide)).step hfr2 (by decide)
      |>.step hfr3 (by decide) |>.step hfr4 (by decide))
  have hBm_4 : ∀ row : Fin 4, s4.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row; simp only [MachineState.getMem, hm40]; exact hB ⟨m, hm⟩ row
  have hBj_4 : ∀ row : Fin 4, s4.getMem (BitVec.ofNat 64 (s0 + 32 * j + 8 * row.val)) = BitVec.ofInt 64 (B ⟨j, hj⟩ row) := by
    intro row; simp only [MachineState.getMem, hm40]; exact hB ⟨j, hj⟩ row
  -- row 0 (insns 159..163, off = 0)
  rcases step_ld (Prog.f_159 s4 hpc4) hpc4
    (by rw [ht0_4, bv64_add_zero]; exact (hslot_m.acc0).1)
    (by rw [ht0_4, bv64_add_zero]; exact (hslot_m.acc0).2 false)
    with ⟨sr0_1, hrr0_1, hpcr0_1, hmr0_1, hrdr0_1, hfrr0_1⟩
  have ht2_r0 : sr0_1.getReg .x7 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨0, by decide⟩) := by
    rw [hrdr0_1 (by decide), ht0_4, bv64_add_zero]; exact hBm_4 ⟨0, by decide⟩
  rcases step_ld (Prog.f_160 sr0_1 hpcr0_1) hpcr0_1
    (by rw [hfrr0_1 .x6 (by decide), ht1_4, bv64_add_zero]; exact (hslot_j.acc0).1)
    (by rw [hfrr0_1 .x6 (by decide), ht1_4, bv64_add_zero]; exact (hslot_j.acc0).2 false)
    with ⟨sr0_2, hrr0_2, hpcr0_2, hmr0_2, hrdr0_2, hfrr0_2⟩
  have ht3_r0a : sr0_2.getReg .x28 = BitVec.ofInt 64 (B ⟨j, hj⟩ ⟨0, by decide⟩) := by
    rw [hrdr0_2 (by decide), hfrr0_1 .x6 (by decide), ht1_4, bv64_add_zero]
    simp only [MachineState.getMem, hmr0_1]; exact hBj_4 ⟨0, by decide⟩
  rcases step_mul (regions := regions) (Prog.f_161 sr0_2 hpcr0_2) hpcr0_2
    with ⟨sr0_3, hrr0_3, hpcr0_3, hmr0_3, hrdr0_3, hfrr0_3⟩
  have ht3_r0b : sr0_3.getReg .x28 = BitVec.ofInt 64 q * BitVec.ofInt 64 (B ⟨j, hj⟩ ⟨0, by decide⟩) := by
    rw [hrdr0_3 (by decide), hfrr0_2 .x23 (by decide), hfrr0_1 .x23 (by decide), hs7_4, ht3_r0a]
  rcases step_sub (regions := regions) (Prog.f_162 sr0_3 hpcr0_3) hpcr0_3
    with ⟨sr0_4, hrr0_4, hpcr0_4, hmr0_4, hrdr0_4, hfrr0_4⟩
  have ht2_r0b : sr0_4.getReg .x7 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨0, by decide⟩ - q * B ⟨j, hj⟩ ⟨0, by decide⟩) := by
    rw [hrdr0_4 (by decide), hfrr0_3 .x7 (by decide), hfrr0_2 .x7 (by decide), ht2_r0, ht3_r0b, bitvec64_ofInt_sub_mul]
  have ht0_r0a : sr0_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfrr0_4 .x5 (by decide), hfrr0_3 .x5 (by decide), hfrr0_2 .x5 (by decide), hfrr0_1 .x5 (by decide), ht0_4]
  rcases step_sd (Prog.f_163 sr0_4 hpcr0_4) hpcr0_4
    (by rw [ht0_r0a, bv64_add_zero]; exact (hslot_m.acc0).1)
    (by rw [ht0_r0a, bv64_add_zero]; exact (hslot_m.acc0).2 true)
    with ⟨sr0_5, hrr0_5, hpcr0_5, hmr0_eq, hmr0_ne, hregr0_5⟩
  rw [ht0_r0a, bv64_add_zero, ht2_r0b] at hmr0_eq
  rw [ht0_r0a, bv64_add_zero] at hmr0_ne
  have hmr0_40 : sr0_4.mem = s4.mem := hmr0_4.trans (hmr0_3.trans (hmr0_2.trans hmr0_1))
  have ht0_r0 : sr0_5.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hregr0_5, ht0_r0a]
  have ht1_r0 : sr0_5.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hregr0_5, hfrr0_4 .x6 (by decide), hfrr0_3 .x6 (by decide), hfrr0_2 .x6 (by decide), hfrr0_1 .x6 (by decide), ht1_4]
  have hs7_r0 : sr0_5.getReg .x23 = BitVec.ofInt 64 q := by
    rw [hregr0_5, hfrr0_4 .x23 (by decide), hfrr0_3 .x23 (by decide), hfrr0_2 .x23 (by decide), hfrr0_1 .x23 (by decide), hs7_4]
  have hsregs_r0 : PreservesSRegs s4 sr0_5 :=
    ((((PreservesSRegs.refl s4).step hfrr0_1 (by decide)).step hfrr0_2 (by decide)
      |>.step hfrr0_3 (by decide) |>.step hfrr0_4 (by decide)).of_all hregr0_5)
  have hBj_r0 : ∀ row : Fin 4, sr0_5.getMem (BitVec.ofNat 64 (s0 + 32 * j + 8 * row.val)) = BitVec.ofInt 64 (B ⟨j, hj⟩ row) := by
    intro row; rw [hmr0_ne _ (hne_mj (8 * row.val) 0 (by omega) (by decide))]; simp only [MachineState.getMem, hmr0_40]; exact hBj_4 row
  have hBm_r0 : ∀ row : Fin 4, 0 < row.val → sr0_5.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row hgt; rw [hmr0_ne _ (hne_mm (8 * row.val) 0 (by omega) (by decide) (by omega))]; simp only [MachineState.getMem, hmr0_40]
    exact hBm_4 row
  -- row 1 (insns 164..168, off = 8)
  rcases step_ld (Prog.f_164 sr0_5 hpcr0_5) hpcr0_5
    (by rw [ht0_r0, bv64_add_off _ 8 _ rfl]; exact (hslot_m.acc8).1)
    (by rw [ht0_r0, bv64_add_off _ 8 _ rfl]; exact (hslot_m.acc8).2 false)
    with ⟨sr1_1, hrr1_1, hpcr1_1, hmr1_1, hrdr1_1, hfrr1_1⟩
  have ht2_r1 : sr1_1.getReg .x7 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨1, by decide⟩) := by
    rw [hrdr1_1 (by decide), ht0_r0, bv64_add_off _ 8 _ rfl]; exact hBm_r0 ⟨1, by decide⟩ (by decide)
  rcases step_ld (Prog.f_165 sr1_1 hpcr1_1) hpcr1_1
    (by rw [hfrr1_1 .x6 (by decide), ht1_r0, bv64_add_off _ 8 _ rfl]; exact (hslot_j.acc8).1)
    (by rw [hfrr1_1 .x6 (by decide), ht1_r0, bv64_add_off _ 8 _ rfl]; exact (hslot_j.acc8).2 false)
    with ⟨sr1_2, hrr1_2, hpcr1_2, hmr1_2, hrdr1_2, hfrr1_2⟩
  have ht3_r1a : sr1_2.getReg .x28 = BitVec.ofInt 64 (B ⟨j, hj⟩ ⟨1, by decide⟩) := by
    rw [hrdr1_2 (by decide), hfrr1_1 .x6 (by decide), ht1_r0, bv64_add_off _ 8 _ rfl]
    simp only [MachineState.getMem, hmr1_1]; exact hBj_r0 ⟨1, by decide⟩
  rcases step_mul (regions := regions) (Prog.f_166 sr1_2 hpcr1_2) hpcr1_2
    with ⟨sr1_3, hrr1_3, hpcr1_3, hmr1_3, hrdr1_3, hfrr1_3⟩
  have ht3_r1b : sr1_3.getReg .x28 = BitVec.ofInt 64 q * BitVec.ofInt 64 (B ⟨j, hj⟩ ⟨1, by decide⟩) := by
    rw [hrdr1_3 (by decide), hfrr1_2 .x23 (by decide), hfrr1_1 .x23 (by decide), hs7_r0, ht3_r1a]
  rcases step_sub (regions := regions) (Prog.f_167 sr1_3 hpcr1_3) hpcr1_3
    with ⟨sr1_4, hrr1_4, hpcr1_4, hmr1_4, hrdr1_4, hfrr1_4⟩
  have ht2_r1b : sr1_4.getReg .x7 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨1, by decide⟩ - q * B ⟨j, hj⟩ ⟨1, by decide⟩) := by
    rw [hrdr1_4 (by decide), hfrr1_3 .x7 (by decide), hfrr1_2 .x7 (by decide), ht2_r1, ht3_r1b, bitvec64_ofInt_sub_mul]
  have ht0_r1a : sr1_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfrr1_4 .x5 (by decide), hfrr1_3 .x5 (by decide), hfrr1_2 .x5 (by decide), hfrr1_1 .x5 (by decide), ht0_r0]
  rcases step_sd (Prog.f_168 sr1_4 hpcr1_4) hpcr1_4
    (by rw [ht0_r1a, bv64_add_off _ 8 _ rfl]; exact (hslot_m.acc8).1)
    (by rw [ht0_r1a, bv64_add_off _ 8 _ rfl]; exact (hslot_m.acc8).2 true)
    with ⟨sr1_5, hrr1_5, hpcr1_5, hmr1_eq, hmr1_ne, hregr1_5⟩
  rw [ht0_r1a, bv64_add_off _ 8 _ rfl, ht2_r1b] at hmr1_eq
  rw [ht0_r1a, bv64_add_off _ 8 _ rfl] at hmr1_ne
  have hmr1_40 : sr1_4.mem = sr0_5.mem := hmr1_4.trans (hmr1_3.trans (hmr1_2.trans hmr1_1))
  have ht0_r1 : sr1_5.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hregr1_5, ht0_r1a]
  have ht1_r1 : sr1_5.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hregr1_5, hfrr1_4 .x6 (by decide), hfrr1_3 .x6 (by decide), hfrr1_2 .x6 (by decide), hfrr1_1 .x6 (by decide), ht1_r0]
  have hs7_r1 : sr1_5.getReg .x23 = BitVec.ofInt 64 q := by
    rw [hregr1_5, hfrr1_4 .x23 (by decide), hfrr1_3 .x23 (by decide), hfrr1_2 .x23 (by decide), hfrr1_1 .x23 (by decide), hs7_r0]
  have hsregs_r1 : PreservesSRegs sr0_5 sr1_5 :=
    ((((PreservesSRegs.refl sr0_5).step hfrr1_1 (by decide)).step hfrr1_2 (by decide)
      |>.step hfrr1_3 (by decide) |>.step hfrr1_4 (by decide)).of_all hregr1_5)
  have hBj_r1 : ∀ row : Fin 4, sr1_5.getMem (BitVec.ofNat 64 (s0 + 32 * j + 8 * row.val)) = BitVec.ofInt 64 (B ⟨j, hj⟩ row) := by
    intro row; rw [hmr1_ne _ (hne_mj (8 * row.val) 8 (by omega) (by decide))]; simp only [MachineState.getMem, hmr1_40]; exact hBj_r0 row
  have hBm_r1 : ∀ row : Fin 4, 1 < row.val → sr1_5.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row hgt; rw [hmr1_ne _ (hne_mm (8 * row.val) 8 (by omega) (by decide) (by omega))]; simp only [MachineState.getMem, hmr1_40]
    exact hBm_r0 row (by omega)
  -- row 2 (insns 169..173, off = 16)
  rcases step_ld (Prog.f_169 sr1_5 hpcr1_5) hpcr1_5
    (by rw [ht0_r1, bv64_add_off _ 16 _ rfl]; exact (hslot_m.acc16).1)
    (by rw [ht0_r1, bv64_add_off _ 16 _ rfl]; exact (hslot_m.acc16).2 false)
    with ⟨sr2_1, hrr2_1, hpcr2_1, hmr2_1, hrdr2_1, hfrr2_1⟩
  have ht2_r2 : sr2_1.getReg .x7 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨2, by decide⟩) := by
    rw [hrdr2_1 (by decide), ht0_r1, bv64_add_off _ 16 _ rfl]; exact hBm_r1 ⟨2, by decide⟩ (by decide)
  rcases step_ld (Prog.f_170 sr2_1 hpcr2_1) hpcr2_1
    (by rw [hfrr2_1 .x6 (by decide), ht1_r1, bv64_add_off _ 16 _ rfl]; exact (hslot_j.acc16).1)
    (by rw [hfrr2_1 .x6 (by decide), ht1_r1, bv64_add_off _ 16 _ rfl]; exact (hslot_j.acc16).2 false)
    with ⟨sr2_2, hrr2_2, hpcr2_2, hmr2_2, hrdr2_2, hfrr2_2⟩
  have ht3_r2a : sr2_2.getReg .x28 = BitVec.ofInt 64 (B ⟨j, hj⟩ ⟨2, by decide⟩) := by
    rw [hrdr2_2 (by decide), hfrr2_1 .x6 (by decide), ht1_r1, bv64_add_off _ 16 _ rfl]
    simp only [MachineState.getMem, hmr2_1]; exact hBj_r1 ⟨2, by decide⟩
  rcases step_mul (regions := regions) (Prog.f_171 sr2_2 hpcr2_2) hpcr2_2
    with ⟨sr2_3, hrr2_3, hpcr2_3, hmr2_3, hrdr2_3, hfrr2_3⟩
  have ht3_r2b : sr2_3.getReg .x28 = BitVec.ofInt 64 q * BitVec.ofInt 64 (B ⟨j, hj⟩ ⟨2, by decide⟩) := by
    rw [hrdr2_3 (by decide), hfrr2_2 .x23 (by decide), hfrr2_1 .x23 (by decide), hs7_r1, ht3_r2a]
  rcases step_sub (regions := regions) (Prog.f_172 sr2_3 hpcr2_3) hpcr2_3
    with ⟨sr2_4, hrr2_4, hpcr2_4, hmr2_4, hrdr2_4, hfrr2_4⟩
  have ht2_r2b : sr2_4.getReg .x7 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨2, by decide⟩ - q * B ⟨j, hj⟩ ⟨2, by decide⟩) := by
    rw [hrdr2_4 (by decide), hfrr2_3 .x7 (by decide), hfrr2_2 .x7 (by decide), ht2_r2, ht3_r2b, bitvec64_ofInt_sub_mul]
  have ht0_r2a : sr2_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfrr2_4 .x5 (by decide), hfrr2_3 .x5 (by decide), hfrr2_2 .x5 (by decide), hfrr2_1 .x5 (by decide), ht0_r1]
  rcases step_sd (Prog.f_173 sr2_4 hpcr2_4) hpcr2_4
    (by rw [ht0_r2a, bv64_add_off _ 16 _ rfl]; exact (hslot_m.acc16).1)
    (by rw [ht0_r2a, bv64_add_off _ 16 _ rfl]; exact (hslot_m.acc16).2 true)
    with ⟨sr2_5, hrr2_5, hpcr2_5, hmr2_eq, hmr2_ne, hregr2_5⟩
  rw [ht0_r2a, bv64_add_off _ 16 _ rfl, ht2_r2b] at hmr2_eq
  rw [ht0_r2a, bv64_add_off _ 16 _ rfl] at hmr2_ne
  have hmr2_40 : sr2_4.mem = sr1_5.mem := hmr2_4.trans (hmr2_3.trans (hmr2_2.trans hmr2_1))
  have ht0_r2 : sr2_5.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hregr2_5, ht0_r2a]
  have ht1_r2 : sr2_5.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hregr2_5, hfrr2_4 .x6 (by decide), hfrr2_3 .x6 (by decide), hfrr2_2 .x6 (by decide), hfrr2_1 .x6 (by decide), ht1_r1]
  have hs7_r2 : sr2_5.getReg .x23 = BitVec.ofInt 64 q := by
    rw [hregr2_5, hfrr2_4 .x23 (by decide), hfrr2_3 .x23 (by decide), hfrr2_2 .x23 (by decide), hfrr2_1 .x23 (by decide), hs7_r1]
  have hsregs_r2 : PreservesSRegs sr1_5 sr2_5 :=
    ((((PreservesSRegs.refl sr1_5).step hfrr2_1 (by decide)).step hfrr2_2 (by decide)
      |>.step hfrr2_3 (by decide) |>.step hfrr2_4 (by decide)).of_all hregr2_5)
  have hBj_r2 : ∀ row : Fin 4, sr2_5.getMem (BitVec.ofNat 64 (s0 + 32 * j + 8 * row.val)) = BitVec.ofInt 64 (B ⟨j, hj⟩ row) := by
    intro row; rw [hmr2_ne _ (hne_mj (8 * row.val) 16 (by omega) (by decide))]; simp only [MachineState.getMem, hmr2_40]; exact hBj_r1 row
  have hBm_r2 : ∀ row : Fin 4, 2 < row.val → sr2_5.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row hgt; rw [hmr2_ne _ (hne_mm (8 * row.val) 16 (by omega) (by decide) (by omega))]; simp only [MachineState.getMem, hmr2_40]
    exact hBm_r1 row (by omega)
  -- row 3 (insns 174..178, off = 24)
  rcases step_ld (Prog.f_174 sr2_5 hpcr2_5) hpcr2_5
    (by rw [ht0_r2, bv64_add_off _ 24 _ rfl]; exact (hslot_m.acc24).1)
    (by rw [ht0_r2, bv64_add_off _ 24 _ rfl]; exact (hslot_m.acc24).2 false)
    with ⟨sr3_1, hrr3_1, hpcr3_1, hmr3_1, hrdr3_1, hfrr3_1⟩
  have ht2_r3 : sr3_1.getReg .x7 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨3, by decide⟩) := by
    rw [hrdr3_1 (by decide), ht0_r2, bv64_add_off _ 24 _ rfl]; exact hBm_r2 ⟨3, by decide⟩ (by decide)
  rcases step_ld (Prog.f_175 sr3_1 hpcr3_1) hpcr3_1
    (by rw [hfrr3_1 .x6 (by decide), ht1_r2, bv64_add_off _ 24 _ rfl]; exact (hslot_j.acc24).1)
    (by rw [hfrr3_1 .x6 (by decide), ht1_r2, bv64_add_off _ 24 _ rfl]; exact (hslot_j.acc24).2 false)
    with ⟨sr3_2, hrr3_2, hpcr3_2, hmr3_2, hrdr3_2, hfrr3_2⟩
  have ht3_r3a : sr3_2.getReg .x28 = BitVec.ofInt 64 (B ⟨j, hj⟩ ⟨3, by decide⟩) := by
    rw [hrdr3_2 (by decide), hfrr3_1 .x6 (by decide), ht1_r2, bv64_add_off _ 24 _ rfl]
    simp only [MachineState.getMem, hmr3_1]; exact hBj_r2 ⟨3, by decide⟩
  rcases step_mul (regions := regions) (Prog.f_176 sr3_2 hpcr3_2) hpcr3_2
    with ⟨sr3_3, hrr3_3, hpcr3_3, hmr3_3, hrdr3_3, hfrr3_3⟩
  have ht3_r3b : sr3_3.getReg .x28 = BitVec.ofInt 64 q * BitVec.ofInt 64 (B ⟨j, hj⟩ ⟨3, by decide⟩) := by
    rw [hrdr3_3 (by decide), hfrr3_2 .x23 (by decide), hfrr3_1 .x23 (by decide), hs7_r2, ht3_r3a]
  rcases step_sub (regions := regions) (Prog.f_177 sr3_3 hpcr3_3) hpcr3_3
    with ⟨sr3_4, hrr3_4, hpcr3_4, hmr3_4, hrdr3_4, hfrr3_4⟩
  have ht2_r3b : sr3_4.getReg .x7 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨3, by decide⟩ - q * B ⟨j, hj⟩ ⟨3, by decide⟩) := by
    rw [hrdr3_4 (by decide), hfrr3_3 .x7 (by decide), hfrr3_2 .x7 (by decide), ht2_r3, ht3_r3b, bitvec64_ofInt_sub_mul]
  have ht0_r3a : sr3_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfrr3_4 .x5 (by decide), hfrr3_3 .x5 (by decide), hfrr3_2 .x5 (by decide), hfrr3_1 .x5 (by decide), ht0_r2]
  rcases step_sd (Prog.f_178 sr3_4 hpcr3_4) hpcr3_4
    (by rw [ht0_r3a, bv64_add_off _ 24 _ rfl]; exact (hslot_m.acc24).1)
    (by rw [ht0_r3a, bv64_add_off _ 24 _ rfl]; exact (hslot_m.acc24).2 true)
    with ⟨sr3_5, hrr3_5, hpcr3_5, hmr3_eq, hmr3_ne, hregr3_5⟩
  rw [ht0_r3a, bv64_add_off _ 24 _ rfl, ht2_r3b] at hmr3_eq
  rw [ht0_r3a, bv64_add_off _ 24 _ rfl] at hmr3_ne
  have hmr3_40 : sr3_4.mem = sr2_5.mem := hmr3_4.trans (hmr3_3.trans (hmr3_2.trans hmr3_1))
  have ht0_r3 : sr3_5.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hregr3_5, ht0_r3a]
  have ht1_r3 : sr3_5.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hregr3_5, hfrr3_4 .x6 (by decide), hfrr3_3 .x6 (by decide), hfrr3_2 .x6 (by decide), hfrr3_1 .x6 (by decide), ht1_r2]
  have hs7_r3 : sr3_5.getReg .x23 = BitVec.ofInt 64 q := by
    rw [hregr3_5, hfrr3_4 .x23 (by decide), hfrr3_3 .x23 (by decide), hfrr3_2 .x23 (by decide), hfrr3_1 .x23 (by decide), hs7_r2]
  have hsregs_r3 : PreservesSRegs sr2_5 sr3_5 :=
    ((((PreservesSRegs.refl sr2_5).step hfrr3_1 (by decide)).step hfrr3_2 (by decide)
      |>.step hfrr3_3 (by decide) |>.step hfrr3_4 (by decide)).of_all hregr3_5)
  have hBj_r3 : ∀ row : Fin 4, sr3_5.getMem (BitVec.ofNat 64 (s0 + 32 * j + 8 * row.val)) = BitVec.ofInt 64 (B ⟨j, hj⟩ row) := by
    intro row; rw [hmr3_ne _ (hne_mj (8 * row.val) 24 (by omega) (by decide))]; simp only [MachineState.getMem, hmr3_40]; exact hBj_r2 row
  have hBm_r3 : ∀ row : Fin 4, 3 < row.val → sr3_5.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row hgt; rw [hmr3_ne _ (hne_mm (8 * row.val) 24 (by omega) (by decide) (by omega))]; simp only [MachineState.getMem, hmr3_40]
    exact hBm_r2 row (by omega)
  have hrun : RunsWithin regions Prog.image s sr3_5 28 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4
      |>.thenDo hrr0_1 |>.thenDo hrr0_2 |>.thenDo hrr0_3 |>.thenDo hrr0_4 |>.thenDo hrr0_5
      |>.thenDo hrr1_1 |>.thenDo hrr1_2 |>.thenDo hrr1_3 |>.thenDo hrr1_4 |>.thenDo hrr1_5
      |>.thenDo hrr2_1 |>.thenDo hrr2_2 |>.thenDo hrr2_3 |>.thenDo hrr2_4 |>.thenDo hrr2_5
      |>.thenDo hrr3_1 |>.thenDo hrr3_2 |>.thenDo hrr3_3 |>.thenDo hrr3_4 |>.thenDo hrr3_5).mono (by decide)
  have hmo : MemEqOutside s sr3_5 (s0 + 32 * m) (s0 + 32 * m + 32) := by
    intro a ha
    have hna : ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (s0 + 32 * m + d) := by
      intro d hd h; subst h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
    have hna0 : a ≠ BitVec.ofNat 64 (s0 + 32 * m) := by
      intro h; subst h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
    rw [hmr3_ne a (hna 24 (by omega))]; simp only [MachineState.getMem, hmr3_40]; change sr2_5.getMem a = _
    rw [hmr2_ne a (hna 16 (by omega))]; simp only [MachineState.getMem, hmr2_40]; change sr1_5.getMem a = _
    rw [hmr1_ne a (hna 8 (by omega))]; simp only [MachineState.getMem, hmr1_40]; change sr0_5.getMem a = _
    rw [hmr0_ne a hna0]; simp only [MachineState.getMem, hmr0_40, hm40]
  refine ⟨sr3_5, hrun, hpcr3_5, (((hsregs4.trans hsregs_r0).trans hsregs_r1).trans hsregs_r2).trans hsregs_r3, ?_, hmo⟩
  intro c row
  unfold colSub
  by_cases hcm : c = ⟨m, hm⟩
  · subst hcm; simp only [↓reduceIte]
    fin_cases row <;> dsimp
    · rw [hmr3_ne _ (by simpa using hne_mm 0 24 (by omega) (by omega) (by omega))]; simp only [MachineState.getMem, hmr3_40]; change sr2_5.getMem _ = _
      rw [hmr2_ne _ (by simpa using hne_mm 0 16 (by omega) (by omega) (by omega))]; simp only [MachineState.getMem, hmr2_40]; change sr1_5.getMem _ = _
      rw [hmr1_ne _ (by simpa using hne_mm 0 8 (by omega) (by omega) (by omega))]; simp only [MachineState.getMem, hmr1_40]; change sr0_5.getMem _ = _
      simpa using hmr0_eq
    · rw [hmr3_ne _ (hne_mm 8 24 (by omega) (by omega) (by omega))]; simp only [MachineState.getMem, hmr3_40]; change sr2_5.getMem _ = _
      rw [hmr2_ne _ (hne_mm 8 16 (by omega) (by omega) (by omega))]; simp only [MachineState.getMem, hmr2_40]; change sr1_5.getMem _ = _
      exact hmr1_eq
    · rw [hmr3_ne _ (hne_mm 16 24 (by omega) (by omega) (by omega))]; simp only [MachineState.getMem, hmr3_40]; change sr2_5.getMem _ = _
      exact hmr2_eq
    · exact hmr3_eq
  · simp only [hcm, ↓reduceIte]
    have hcne : c.val ≠ m := fun h => hcm (Fin.ext h)
    have ha : (BitVec.ofNat 64 (s0 + 32 * c.val + 8 * row.val)).toNat < s0 + 32 * m ∨
        s0 + 32 * m + 32 ≤ (BitVec.ofNat 64 (s0 + 32 * c.val + 8 * row.val)).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]
      by_cases hlt : c.val < m <;> omega
    rw [hmo _ ha]; exact hB c row

/-- Sign-extend 64-bit `s7 = BitVec.ofInt 64 q` into `TMP2` (`179..184`, 6 cycles). -/
private theorem step_sr_signext_q {regions : MemoryRegions} {s : State} {s0 : Nat} {q : Int}
    (hlay : ValidScratch regions s0) (hq_lo : -(2 ^ 63) ≤ q) (hq_hi : q < 2 ^ 63)
    (hpc : s.pc = pcOf 179)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs7 : s.getReg .x23 = BitVec.ofInt 64 q) :
    ∃ s', RunsWithin regions Prog.image s s' 6 ∧
      s'.pc = pcOf 185 ∧
      PreservesSRegs s s' ∧
      read256Int s' (s0 + 1376) = q ∧
      MemEqOutside s s' (s0 + 1376) (s0 + 1408) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot := tmpSlot hlay (off := 1376) (by decide) (by decide)
  rcases step_addi (regions := regions) (Prog.f_179 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = BitVec.ofNat 64 (s0 + 1376) := by
    rw [hrd1 (by decide), hs0, bv64_add_off s0 1376 _ rfl]
  rcases step_srai (regions := regions) (Prog.f_180 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht1_2 : s2.getReg .x6 = BitVec.sshiftRight (BitVec.ofInt 64 q) 63 := by
    rw [hrd2 (by decide), hfr1 .x23 (by decide), hs7]; rfl
  have ht0_2 : s2.getReg .x5 = BitVec.ofNat 64 (s0 + 1376) := by rw [hfr2 .x5 (by decide), ht0_1]
  have hs7_2 : s2.getReg .x23 = BitVec.ofInt 64 q := by rw [hfr2 .x23 (by decide), hfr1 .x23 (by decide), hs7]
  rcases step_sd (Prog.f_181 s2 hpc2) hpc2 (by rw [ht0_2, bv64_add_zero]; exact (hslot.acc0).1)
    (by rw [ht0_2, bv64_add_zero]; exact (hslot.acc0).2 true)
    with ⟨s3, hr3, hpc3, hm3_eq, hm3_ne, hreg3⟩
  rw [ht0_2, bv64_add_zero, hs7_2] at hm3_eq; rw [ht0_2, bv64_add_zero] at hm3_ne
  rcases step_sd (Prog.f_182 s3 hpc3) hpc3 (by rw [hreg3, ht0_2, bv64_add_off _ 8 _ rfl]; exact (hslot.acc8).1)
    (by rw [hreg3, ht0_2, bv64_add_off _ 8 _ rfl]; exact (hslot.acc8).2 true)
    with ⟨s4, hr4, hpc4, hm4_eq, hm4_ne, hreg4⟩
  rw [hreg3, ht0_2, bv64_add_off _ 8 _ rfl, hreg3, ht1_2] at hm4_eq
  rw [hreg3, ht0_2, bv64_add_off _ 8 _ rfl] at hm4_ne
  rcases step_sd (Prog.f_183 s4 hpc4) hpc4 (by rw [hreg4, hreg3, ht0_2, bv64_add_off _ 16 _ rfl]; exact (hslot.acc16).1)
    (by rw [hreg4, hreg3, ht0_2, bv64_add_off _ 16 _ rfl]; exact (hslot.acc16).2 true)
    with ⟨s5, hr5, hpc5, hm5_eq, hm5_ne, hreg5⟩
  rw [hreg4, hreg3, ht0_2, bv64_add_off _ 16 _ rfl, hreg4, hreg3, ht1_2] at hm5_eq
  rw [hreg4, hreg3, ht0_2, bv64_add_off _ 16 _ rfl] at hm5_ne
  rcases step_sd (Prog.f_184 s5 hpc5) hpc5 (by rw [hreg5, hreg4, hreg3, ht0_2, bv64_add_off _ 24 _ rfl]; exact (hslot.acc24).1)
    (by rw [hreg5, hreg4, hreg3, ht0_2, bv64_add_off _ 24 _ rfl]; exact (hslot.acc24).2 true)
    with ⟨s6, hr6, hpc6, hm6_eq, hm6_ne, hreg6⟩
  rw [hreg5, hreg4, hreg3, ht0_2, bv64_add_off _ 24 _ rfl, hreg5, hreg4, hreg3, ht1_2] at hm6_eq
  rw [hreg5, hreg4, hreg3, ht0_2, bv64_add_off _ 24 _ rfl] at hm6_ne
  have hne : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b →
      BitVec.ofNat 64 (s0 + 1376 + a) ≠ BitVec.ofNat 64 (s0 + 1376 + b) := by
    intro a b ha hb hab h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  have hbv : read256Bv s6 (s0 + 1376) = BitVec.ofInt 256 (BitVec.ofInt 64 q).toInt := by
    apply read256Bv_signExtend64
    · rw [hm6_ne _ (by simpa using hne 0 24 (by omega) (by omega) (by omega)),
          hm5_ne _ (by simpa using hne 0 16 (by omega) (by omega) (by omega)),
          hm4_ne _ (by simpa using hne 0 8 (by omega) (by omega) (by omega)), hm3_eq]
    · rw [hm6_ne _ (hne 8 24 (by omega) (by omega) (by omega)),
          hm5_ne _ (hne 8 16 (by omega) (by omega) (by omega)), hm4_eq]
    · rw [hm6_ne _ (hne 16 24 (by omega) (by omega) (by omega)), hm5_eq]
    · exact hm6_eq
  rw [bitvec64_ofInt_toInt_eq hq_lo hq_hi] at hbv
  refine ⟨s6, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6).mono (by decide),
    hpc6,
    ((((((PreservesSRegs.refl s).step hfr1 (by decide)).step hfr2 (by decide)).of_all hreg3).of_all hreg4).of_all hreg5).of_all hreg6,
    read256Int_eq_of_ofInt hbv (by omega) (by omega), ?_⟩
  intro a ha
  have hna : ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (s0 + 1376 + d) := by
    intro d hd h; subst h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
  have hna0 : a ≠ BitVec.ofNat 64 (s0 + 1376) := by
    intro h; subst h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
  rw [hm6_ne a (hna 24 (by omega)), hm5_ne a (hna 16 (by omega)), hm4_ne a (hna 8 (by omega)), hm3_ne a hna0]
  simp only [MachineState.getMem, hm2, hm1]

/-- Inner `sr_l` loop (`194..212`): updates `nu[m][l] -= q * nu[j][l]` for `l..j-1` and exits to `213`. -/
private theorem step_sr_l_loop {regions : MemoryRegions} {s0 m j : Nat} {B : Mat4} {q : Int}
    (hlay : ValidScratch regions s0) (hm : m < 4) (hj : j < m)
    (hq_bd : ∀ l : Fin 4, l.val < j →
      -(2 ^ 254) < q * barNu B ⟨j, by omega⟩ l ∧ q * barNu B ⟨j, by omega⟩ l < 2 ^ 254 ∧
      -(2 ^ 254) < barNu B ⟨m, hm⟩ l ∧ barNu B ⟨m, hm⟩ l < 2 ^ 254)
    (rem : Nat) :
    ∀ {s : State} (l : Nat),
      l + rem = j →
      s.pc = pcOf 194 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 j →
      s.getReg .x21 = BitVec.ofNat 64 l →
      read256Int s (s0 + 1376) = q →
      (∀ l' : Fin 4, l ≤ l'.val → l'.val < j → read256Int s (nuAddr s0 m l'.val) = barNu B ⟨m, hm⟩ l') →
      (∀ l' : Fin 4, l ≤ l'.val → l'.val < j → read256Int s (nuAddr s0 j l'.val) = barNu B ⟨j, by omega⟩ l') →
      ∃ s', RunsWithin regions Prog.image s s' (135 * rem + 1) ∧
        s'.pc = pcOf 213 ∧
        (∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20] → s'.getReg r = s.getReg r) ∧
        (∀ l' : Fin 4, l ≤ l'.val → l'.val < j →
          read256Int s' (nuAddr s0 m l'.val) = barNu (colSub B ⟨m, hm⟩ ⟨j, by omega⟩ q) ⟨m, hm⟩ l') ∧
        (∀ a : Word, (a.toNat < nuAddr s0 m l ∨ nuAddr s0 m j ≤ a.toNat) →
          (a.toNat < s0 + 1312 ∨ s0 + 1344 ≤ a.toNat) → s'.getMem a = s.getMem a) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  induction rem with
  | zero =>
    intro s l hlj hpc hs0 hs3 hs4 hs5 _ _ _
    have hge : BitVec.slt (s.getReg .x21) (s.getReg .x20) = false := by
      rw [hs5, hs4, bv64_slt_ofNat_iff l j (by omega) (by omega)]; simp [show ¬(l < j) by omega]
    rcases step_bge_true (regions := regions) (target := 213) (Prog.f_194 s hpc) hpc hge (by decide)
      with ⟨s1, hr1, hpc1, hm1, hreg1⟩
    refine ⟨s1, hr1.mono (by omega), hpc1, fun r _ => hreg1 r, fun l' h1 h2 => by omega,
      fun a _ _ => by simp only [MachineState.getMem, hm1]⟩
  | succ rr ih =>
    intro s l hlj hpc hs0 hs3 hs4 hs5 hq_mem hnu_m hnu_j
    have hlj_lt : l < j := by omega
    have hlt_bv : BitVec.slt (s.getReg .x21) (s.getReg .x20) = true := by
      rw [hs5, hs4, bv64_slt_ofNat_iff l j (by omega) (by omega)]; simp [hlj_lt]
    -- 194: bge false
    rcases step_bge_false (regions := regions) (Prog.f_194 s hpc) hpc hlt_bv with ⟨s1, hr1, hpc1, hm1, hreg1⟩
    -- 195..199: s10 = nuAddr s0 m l
    rcases step_slli (regions := regions) (Prog.f_195 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have ht0_2 : s2.getReg .x5 = BitVec.ofNat 64 (128 * m) := by
      rw [hrd2 (by decide), hreg1, hs3]; simpa [Nat.mul_comm] using bv64_shl_nat m 7 (by omega)
    rcases step_slli (regions := regions) (Prog.f_196 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht1_3 : s3.getReg .x6 = BitVec.ofNat 64 (32 * l) := by
      rw [hrd3 (by decide), hfr2 .x21 (by decide), hreg1, hs5]; simpa [Nat.mul_comm] using bv64_shl_nat l 5 (by omega)
    rcases step_add (regions := regions) (Prog.f_197 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hs10_4 : s4.getReg .x26 = BitVec.ofNat 64 (128 * m + 32 * l) := by
      rw [hrd4 (by decide), hfr3 .x5 (by decide), ht0_2, ht1_3, bv64_add_nat]
    rcases step_add (regions := regions) (Prog.f_198 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have hs0_4 : s4.getReg .x8 = BitVec.ofNat 64 s0 := by
      rw [hfr4 .x8 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hreg1, hs0]
    have hs10_5 : s5.getReg .x26 = BitVec.ofNat 64 (s0 + 128 * m + 32 * l) := by
      rw [hrd5 (by decide), hs10_4, hs0_4, bv64_add_nat]; congr 1; omega
    rcases step_addi (regions := regions) (Prog.f_199 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    have hs10_6 : s6.getReg .x26 = BitVec.ofNat 64 (nuAddr s0 m l) := by
      rw [hrd6 (by decide), hs10_5, bv64_add_off _ 800 _ rfl]; unfold nuAddr; congr 1; omega
    -- 200..203: a2 = nuAddr s0 j l
    rcases step_slli (regions := regions) (Prog.f_200 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    have hs4_6 : s6.getReg .x20 = BitVec.ofNat 64 j := by
      rw [hfr6 .x20 (by decide), hfr5 .x20 (by decide), hfr4 .x20 (by decide), hfr3 .x20 (by decide),
          hfr2 .x20 (by decide), hreg1, hs4]
    have ht0_7 : s7.getReg .x5 = BitVec.ofNat 64 (128 * j) := by
      rw [hrd7 (by decide), hs4_6]; simpa [Nat.mul_comm] using bv64_shl_nat j 7 (by omega)
    rcases step_add (regions := regions) (Prog.f_201 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    have ht1_7 : s7.getReg .x6 = BitVec.ofNat 64 (32 * l) := by
      rw [hfr7 .x6 (by decide), hfr6 .x6 (by decide), hfr5 .x6 (by decide), hfr4 .x6 (by decide), ht1_3]
    have ha2_8 : s8.getReg .x12 = BitVec.ofNat 64 (128 * j + 32 * l) := by
      rw [hrd8 (by decide), ht0_7, ht1_7, bv64_add_nat]
    rcases step_add (regions := regions) (Prog.f_202 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
    have hs0_8 : s8.getReg .x8 = BitVec.ofNat 64 s0 := by
      rw [hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hfr5 .x8 (by decide), hs0_4]
    have ha2_9 : s9.getReg .x12 = BitVec.ofNat 64 (s0 + 128 * j + 32 * l) := by
      rw [hrd9 (by decide), ha2_8, hs0_8, bv64_add_nat]; congr 1; omega
    rcases step_addi (regions := regions) (Prog.f_203 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
    have ha2_10 : s10.getReg .x12 = BitVec.ofNat 64 (nuAddr s0 j l) := by
      rw [hrd10 (by decide), ha2_9, bv64_add_off _ 800 _ rfl]; unfold nuAddr; congr 1; omega
    -- 204..206: a0 = TMP0, a1 = TMP2, jal i256_mul (ret 207)
    rcases step_addi (regions := regions) (Prog.f_204 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
    have ha0_11 : s11.getReg .x10 = BitVec.ofNat 64 (s0 + 1312) := by
      rw [hrd11 (by decide), hfr10 .x8 (by decide), hfr9 .x8 (by decide), hs0_8, bv64_add_off s0 1312 _ rfl]
    rcases step_addi (regions := regions) (Prog.f_205 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
    have ha1_12 : s12.getReg .x11 = BitVec.ofNat 64 (s0 + 1376) := by
      rw [hrd12 (by decide), hfr11 .x8 (by decide), hfr10 .x8 (by decide), hfr9 .x8 (by decide), hs0_8, bv64_add_off s0 1376 _ rfl]
    rcases step_jal (regions := regions) (Prog.f_206 s12 hpc12) hpc12
      (by decide : pcOf 206 + signExtend21 _ = pcOf Prog.L_i256_mul)
      with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
    have hm13_0 : s13.mem = s.mem :=
      hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans
        (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))
    have hkeep13 : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20, .x21] → s13.getReg r = s.getReg r := by
      intro r hr
      have h13 : r ∉ [.x1] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h12 : r ∉ [.x11] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h11 : r ∉ [.x10] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h10 : r ∉ [.x12] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h7 : r ∉ [.x5] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h6 : r ∉ [.x26] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h3 : r ∉ [.x6] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hfr13 r h13, hfr12 r h12, hfr11 r h11, hfr10 r h10, hfr9 r h10, hfr8 r h10, hfr7 r h7,
          hfr6 r h6, hfr5 r h6, hfr4 r h6, hfr3 r h3, hfr2 r h7, hreg1]
    have hs10_13 : s13.getReg .x26 = BitVec.ofNat 64 (nuAddr s0 m l) := by
      rw [hfr13 .x26 (by decide), hfr12 .x26 (by decide), hfr11 .x26 (by decide), hfr10 .x26 (by decide),
          hfr9 .x26 (by decide), hfr8 .x26 (by decide), hfr7 .x26 (by decide), hs10_6]
    have hslot_t0 := tmpSlot hlay (off := 1312) (by decide) (by decide)
    have hslot_t2 := tmpSlot hlay (off := 1376) (by decide) (by decide)
    have hslot_jl := nuSlot hlay (i := j) (j := l) (by omega) (by omega)
    have hslot_ml := nuSlot hlay (i := m) (j := l) hm (by omega)
    rcases spec_i256_mul hpc13 (hrd13 (by decide)) (by decide)
      (by rw [hfr13 .x10 (by decide), hfr12 .x10 (by decide), ha0_11])
      (by rw [hfr13 .x11 (by decide), ha1_12])
      (by rw [hfr13 .x12 (by decide), hfr12 .x12 (by decide), hfr11 .x12 (by decide), ha2_10])
      hslot_t0 hslot_t2 hslot_jl
      with ⟨s14, hr14, hpc14, hmul14, hmo14, hcs14⟩
    have hbd := hq_bd ⟨l, by omega⟩ (by dsimp; exact hlj_lt)
    have htmp0_14 : read256Int s14 (s0 + 1312) = q * barNu B ⟨j, by omega⟩ ⟨l, by omega⟩ :=
      read256Int_mul (by rw [read256Int_of_mem_eq hm13_0, hq_mem])
        (by rw [read256Int_of_mem_eq hm13_0]; exact hnu_j ⟨l, by omega⟩ le_rfl (by dsimp; omega))
        hmul14 (by omega) (by omega)
    -- 207..210: nu[m][l] -= TMP0
    rcases step_addi (regions := regions) (Prog.f_207 s14 hpc14) hpc14 with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
    have ha0_15 : s15.getReg .x10 = BitVec.ofNat 64 (nuAddr s0 m l) := by
      rw [hrd15 (by decide), hcs14.sregs .x26 (by decide), hs10_13, bv64_add_zero]
    rcases step_addi (regions := regions) (Prog.f_208 s15 hpc15) hpc15 with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
    have ha1_16 : s16.getReg .x11 = BitVec.ofNat 64 (nuAddr s0 m l) := by
      rw [hrd16 (by decide), hfr15 .x26 (by decide), hcs14.sregs .x26 (by decide), hs10_13, bv64_add_zero]
    rcases step_addi (regions := regions) (Prog.f_209 s16 hpc16) hpc16 with ⟨s17, hr17, hpc17, hm17, hrd17, hfr17⟩
    have ha2_17 : s17.getReg .x12 = BitVec.ofNat 64 (s0 + 1312) := by
      rw [hrd17 (by decide), hfr16 .x8 (by decide), hfr15 .x8 (by decide), hcs14.sregs .x8 (by decide),
          hkeep13 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
    rcases step_jal (regions := regions) (Prog.f_210 s17 hpc17) hpc17
      (by decide : pcOf 210 + signExtend21 _ = pcOf Prog.L_i256_sub)
      with ⟨s18, hr18, hpc18, hm18, hrd18, hfr18⟩
    have hm18_14 : s18.mem = s14.mem := hm18.trans (hm17.trans (hm16.trans hm15))
    rcases spec_i256_sub hpc18 (hrd18 (by decide)) (by decide)
      (by rw [hfr18 .x10 (by decide), hfr17 .x10 (by decide), hfr16 .x10 (by decide), ha0_15])
      (by rw [hfr18 .x11 (by decide), hfr17 .x11 (by decide), ha1_16])
      (by rw [hfr18 .x12 (by decide), ha2_17])
      hslot_ml hslot_ml hslot_t0
      with ⟨s19, hr19, hpc19, hsub19, hmo19, hcs19⟩
    have hnu_ml_19 : read256Int s19 (nuAddr s0 m l) = barNu (colSub B ⟨m, hm⟩ ⟨j, by omega⟩ q) ⟨m, hm⟩ ⟨l, by omega⟩ := by
      rw [barNu_colSub_lt B ⟨m, hm⟩ ⟨j, by omega⟩ ⟨l, by omega⟩ (by dsimp; omega) (by dsimp; omega) q]
      exact read256Int_sub
        (by rw [read256Int_of_mem_eq hm18_14, read256Int_of_memEqOutside hmo14 hslot_ml.hlt (Or.inl (by unfold nuAddr; omega)),
                read256Int_of_mem_eq hm13_0]; exact hnu_m ⟨l, by omega⟩ le_rfl (by dsimp; omega))
        (by rw [read256Int_of_mem_eq hm18_14, htmp0_14])
        hsub19 (by omega) (by omega)
    -- 211: addi s5, s5, 1; 212: jal zero, 194
    rcases step_addi (regions := regions) (Prog.f_211 s19 hpc19) hpc19 with ⟨s20, hr20, hpc20, hm20, hrd20, hfr20⟩
    rcases step_jal (regions := regions) (Prog.f_212 s20 hpc20) hpc20
      (by decide : pcOf 212 + signExtend21 _ = pcOf 194)
      with ⟨s21, hr21, hpc21, hm21, _, hfr21⟩
    have hkeep19 : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20, .x21] → s19.getReg r = s.getReg r := by
      intro r hr
      have h18 : r ∉ [.x1] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h17 : r ∉ [.x12] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h16 : r ∉ [.x11] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h15 : r ∉ [.x10] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hsreg : r ∈ SRegs := by simp [SRegs] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hcs19.sregs r hsreg, hfr18 r h18, hfr17 r h17, hfr16 r h16, hfr15 r h15,
          hcs14.sregs r hsreg, hkeep13 r hr]
    have hkeep21 : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20] → s21.getReg r = s.getReg r := by
      intro r hr
      have h21 : r ∉ [.x0] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
      have h20 : r ∉ [.x21] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
      have hr6 : r ∈ [.x8, .x9, .x18, .x19, .x20, .x21] := by
        simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hfr21 r h21, hfr20 r h20, hkeep19 r hr6]
    have hs5_21 : s21.getReg .x21 = BitVec.ofNat 64 (l + 1) := by
      rw [hfr21 .x21 (by decide), hrd20 (by decide), hkeep19 .x21 (by decide), hs5, bv64_add_one]
    have hmem21 : ∀ a : Word, (a.toNat < nuAddr s0 m l ∨ nuAddr s0 m l + 32 ≤ a.toNat) →
        (a.toNat < s0 + 1312 ∨ s0 + 1344 ≤ a.toNat) → s21.getMem a = s.getMem a := by
      intro a h1 h2
      simp only [MachineState.getMem, hm21, hm20]; change s19.getMem a = _
      rw [hmo19 a h1]; simp only [MachineState.getMem, hm18_14]; change s14.getMem a = _
      rw [hmo14 a h2]; simp only [MachineState.getMem, hm13_0]
    have hread21 : ∀ addr, addr + 32 < 2 ^ 64 →
        (addr + 24 < nuAddr s0 m l ∨ nuAddr s0 m l + 32 ≤ addr) →
        (addr + 24 < s0 + 1312 ∨ s0 + 1344 ≤ addr) → read256Int s21 addr = read256Int s addr := by
      intro addr hlt h1 h2; unfold read256Int read256Bv read256Nat
      have hpt : ∀ d, d ≤ 24 → s21.getMem (BitVec.ofNat 64 (addr + d)) = s.getMem (BitVec.ofNat 64 (addr + d)) := by
        intro d hd; apply hmem21
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [show BitVec.ofNat 64 addr = BitVec.ofNat 64 (addr + 0) by rfl,
          hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
    have hrun_step : RunsWithin regions Prog.image s s21 135 :=
      (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6
        |>.thenDo hr7 |>.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10 |>.thenDo hr11
        |>.thenDo hr12 |>.thenDo hr13 |>.thenDo hr14 |>.thenDo hr15 |>.thenDo hr16
        |>.thenDo hr17 |>.thenDo hr18 |>.thenDo hr19 |>.thenDo hr20 |>.thenDo hr21).mono (by decide)
    rcases ih (l + 1) (by omega) hpc21
      (by rw [hkeep21 .x8 (by decide), hs0]) (by rw [hkeep21 .x19 (by decide), hs3])
      (by rw [hkeep21 .x20 (by decide), hs4]) hs5_21
      (by rw [hread21 _ hslot_t2.hlt (Or.inr (by unfold nuAddr; omega)) (Or.inr (by omega)), hq_mem])
      (fun l' h1 h2 => by
        rw [hread21 _ (nuSlot hlay hm l'.isLt).hlt (Or.inr (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega))]
        exact hnu_m l' (by omega) h2)
      (fun l' h1 h2 => by
        rw [hread21 _ (nuSlot hlay (i := j) (j := l'.val) (by omega) l'.isLt).hlt
            (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega))]
        exact hnu_j l' (by omega) h2)
      with ⟨sf, hrf, hpcf, hkeepf, hnuf, hmemf⟩
    refine ⟨sf, (hrun_step.thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
      fun r hr => by rw [hkeepf r hr, hkeep21 r hr], ?_, ?_⟩
    · intro l' h1 h2
      by_cases hleq : l'.val = l
      · have hl'eq : l' = ⟨l, by omega⟩ := Fin.ext hleq; rw [hl'eq]
        have hread_f : read256Int sf (nuAddr s0 m l) = read256Int s21 (nuAddr s0 m l) := by
          unfold read256Int read256Bv read256Nat
          have hpt : ∀ d, d ≤ 24 → sf.getMem (BitVec.ofNat 64 (nuAddr s0 m l + d)) = s21.getMem (BitVec.ofNat 64 (nuAddr s0 m l + d)) := by
            intro d hd; apply hmemf
            · left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot_ml.hlt; omega)]; unfold nuAddr; omega
            · left; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hslot_ml.hlt; omega)]; unfold nuAddr; omega
          rw [show BitVec.ofNat 64 (nuAddr s0 m l) = BitVec.ofNat 64 (nuAddr s0 m l + 0) by rfl,
              hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
        rw [hread_f, read256Int_of_mem_eq (hm21.trans hm20), hnu_ml_19]
      · exact hnuf l' (by omega) h2
    · intro a h1 h2
      rw [hmemf a (by unfold nuAddr at h1 ⊢; omega) h2, hmem21 a (by unfold nuAddr at h1 ⊢; omega) h2]

/-- Single size-reduction iteration `j` (`140 -> 140`, ≤ 12450 cycles). -/
private theorem step_sr_j_iter {regions : MemoryRegions} {s : State}
    {s0 k outBase m j : Nat} {B : Mat4} {R : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k) (hjm : j < m)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B) (hlll : IsLLLPrefix m B)
    (hR1 : 1 ≤ R) (hR_hi : R ≤ 2 ^ 57)
    (hratio : ∀ l : Fin 4, l.val ≤ j → |barNu B ⟨m, by omega⟩ l| ≤ R * barD B ⟨l.val + 1, by omega⟩)
    (hsr_hi : ∀ l : Fin 4, j < l.val → l.val < m → |2 * barNu B ⟨m, by omega⟩ l| ≤ barD B ⟨l.val + 1, by omega⟩)
    (hpc : s.pc = pcOf 140)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 j)
    (hB : BasisInMem s s0 B)
    (hd : ∀ p : Fin 5, p.val ≤ k → read256Int s (dAddr s0 p.val) = barD B p)
    (hnu : ∀ i l : Fin 4, l.val < i.val → i.val ≤ m → read256Int s (nuAddr s0 i.val l.val) = barNu B i l) :
    let q := roundDivSym (barNu B ⟨m, by omega⟩ ⟨j, by omega⟩) (barD B ⟨j + 1, by omega⟩)
    let B' := colSub B ⟨m, by omega⟩ ⟨j, by omega⟩ q
    ∃ s', RunsWithin regions Prog.image s s' 12455 ∧
      s'.pc = pcOf 140 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = (if j = 0 then (-1#64) else BitVec.ofNat 64 (j - 1)) ∧
      BasisInMem s' s0 B' ∧
      (∀ p : Fin 5, p.val ≤ k → read256Int s' (dAddr s0 p.val) = barD B' p) ∧
      (∀ i l : Fin 4, l.val < i.val → i.val ≤ m → read256Int s' (nuAddr s0 i.val l.val) = barNu B' i l) ∧
      (∀ l : Fin 4, l.val < j → |barNu B' ⟨m, by omega⟩ l| ≤ (2 * R) * barD B' ⟨l.val + 1, by omega⟩) ∧
      (∀ l : Fin 4, j ≤ l.val → l.val < m → |2 * barNu B' ⟨m, by omega⟩ l| ≤ barD B' ⟨l.val + 1, by omega⟩) ∧
      MemEqOutside s s' s0 (s0 + 1536) := by
  intro q B'
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hm_lt4 : m < 4 := by omega
  have hj4 : j < 4 := by omega
  have hd_pos : ∀ p : Fin 5, p.val ≤ k → 0 < barD B p :=
    fun p hp => barD_pos (by omega) hk4 B hpad hdet p hp
  have hd_le : ∀ p : Fin 5, p.val ≤ k → barD B p ≤ (2 ^ 36) ^ p.val :=
    fun p hp => barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet hgso p hp
  have hd_le108 : ∀ l : Fin 4, l.val < m → barD B ⟨l.val + 1, by omega⟩ ≤ 2 ^ 108 := by
    intro l hl
    have h1 := hd_le ⟨l.val + 1, by omega⟩ (by dsimp; omega)
    have h2 : ((2 ^ 36 : Int)) ^ (l.val + 1) ≤ (2 ^ 36) ^ 3 := pow_le_pow_right₀ (by decide) (by omega)
    have h3 : ((2 ^ 36 : Int)) ^ 3 = 2 ^ 108 := by decide
    linarith
  have hdj1_pos : 0 < barD B ⟨j + 1, by omega⟩ := hd_pos ⟨j + 1, by omega⟩ (by dsimp; omega)
  have hdj1_108 : barD B ⟨j + 1, by omega⟩ ≤ 2 ^ 108 := hd_le108 ⟨j, hj4⟩ (by dsimp; omega)
  have hnumj_abs : |barNu B ⟨m, hm_lt4⟩ ⟨j, hj4⟩| ≤ R * barD B ⟨j + 1, by omega⟩ :=
    hratio ⟨j, hj4⟩ le_rfl
  have hnumj_165 : |barNu B ⟨m, hm_lt4⟩ ⟨j, hj4⟩| ≤ 2 ^ 165 := by
    have h1 : R * barD B ⟨j + 1, by omega⟩ ≤ 2 ^ 57 * 2 ^ 108 :=
      mul_le_mul hR_hi hdj1_108 (le_of_lt hdj1_pos) (by decide)
    have h2 : (2 ^ 57 : Int) * 2 ^ 108 = 2 ^ 165 := by decide
    linarith
  have hq_abs : |q| ≤ R + 1 := by
    have h1 := roundDivSym_abs_le (a := barNu B ⟨m, hm_lt4⟩ ⟨j, hj4⟩) (b := barD B ⟨j + 1, by omega⟩) hdj1_pos
    have hdiv : |barNu B ⟨m, hm_lt4⟩ ⟨j, hj4⟩| / barD B ⟨j + 1, by omega⟩ ≤ R := by
      rw [Int.ediv_le_iff_le_mul hdj1_pos]; linarith [hnumj_abs, hdj1_pos]
    linarith
  have hq_lo : -(2 ^ 63) ≤ q := by rw [abs_le] at hq_abs; omega
  have hq_hi : q < 2 ^ 63 := by rw [abs_le] at hq_abs; omega
  -- Mathematical postconditions of B' = colSub B m j q (hold for both q = 0 and q ≠ 0!)
  have hratio' : ∀ l : Fin 4, l.val < j → |barNu B' ⟨m, hm_lt4⟩ l| ≤ (2 * R) * barD B' ⟨l.val + 1, by omega⟩ := by
    intro l hl
    rw [barNu_colSub_lt B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ l hl hjm q,
        barD_colSub B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ hjm q ⟨l.val + 1, by omega⟩]
    exact ratio_bound_step (hd_pos ⟨l.val + 1, by omega⟩ (by dsimp; omega)) hR1
      (hratio l (by omega)) (hlll.1 ⟨j, hj4⟩ l hl hjm) hq_abs
  have hsr_hi' : ∀ l : Fin 4, j ≤ l.val → l.val < m → |2 * barNu B' ⟨m, hm_lt4⟩ l| ≤ barD B' ⟨l.val + 1, by omega⟩ := by
    intro l hjl hlm
    rw [barD_colSub B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ hjm q ⟨l.val + 1, by omega⟩]
    by_cases heq : l.val = j
    · have hleq : l = ⟨j, hj4⟩ := Fin.ext heq; rw [hleq, barNu_colSub_eq B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ hjm q]
      exact roundDivSym_spec hdj1_pos
    · rw [barNu_colSub_gt B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ l (by dsimp; omega) hlm q]
      exact hsr_hi l (by omega) hlm
  -- 140: blt s4, zero, 215 (false since 0 ≤ j < 4)
  have hnotneg : BitVec.slt (s.getReg .x20) (s.getReg .x0) = false := by
    rw [hs4, getReg_x0, show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
        bv64_slt_ofNat_iff j 0 (by omega) (by decide)]; simp
  rcases step_blt_false (regions := regions) (Prog.f_140 s hpc) hpc hnotneg with ⟨s1, hr1, hpc1, hm1, hreg1⟩
  -- 141..145: s8 = nuAddr s0 m j
  rcases step_slli (regions := regions) (Prog.f_141 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht0_2 : s2.getReg .x5 = BitVec.ofNat 64 (128 * m) := by
    rw [hrd2 (by decide), hreg1, hs3]; simpa [Nat.mul_comm] using bv64_shl_nat m 7 (by omega)
  rcases step_slli (regions := regions) (Prog.f_142 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht1_3 : s3.getReg .x6 = BitVec.ofNat 64 (32 * j) := by
    rw [hrd3 (by decide), hfr2 .x20 (by decide), hreg1, hs4]; simpa [Nat.mul_comm] using bv64_shl_nat j 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_143 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hs8_4 : s4.getReg .x24 = BitVec.ofNat 64 (128 * m + 32 * j) := by
    rw [hrd4 (by decide), hfr3 .x5 (by decide), ht0_2, ht1_3, bv64_add_nat]
  rcases step_add (regions := regions) (Prog.f_144 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have hs0_4 : s4.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr4 .x8 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hreg1, hs0]
  have hs8_5 : s5.getReg .x24 = BitVec.ofNat 64 (s0 + 128 * m + 32 * j) := by
    rw [hrd5 (by decide), hs8_4, hs0_4, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_145 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have hs8_6 : s6.getReg .x24 = BitVec.ofNat 64 (nuAddr s0 m j) := by
    rw [hrd6 (by decide), hs8_5, bv64_add_off _ 800 _ rfl]; unfold nuAddr; congr 1; omega
  -- 146..149: s9 = dAddr s0 (j + 1)
  rcases step_addi (regions := regions) (Prog.f_146 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  have hs4_6 : s6.getReg .x20 = BitVec.ofNat 64 j := by
    rw [hfr6 .x20 (by decide), hfr5 .x20 (by decide), hfr4 .x20 (by decide), hfr3 .x20 (by decide),
        hfr2 .x20 (by decide), hreg1, hs4]
  have ht2_7 : s7.getReg .x7 = BitVec.ofNat 64 (j + 1) := by rw [hrd7 (by decide), hs4_6, bv64_add_one]
  rcases step_slli (regions := regions) (Prog.f_147 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  have ht2_8 : s8.getReg .x7 = BitVec.ofNat 64 (32 * (j + 1)) := by
    rw [hrd8 (by decide), ht2_7]; simpa [Nat.mul_comm] using bv64_shl_nat (j + 1) 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_148 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
  have hs0_8 : s8.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hfr5 .x8 (by decide), hs0_4]
  have hs9_9 : s9.getReg .x25 = BitVec.ofNat 64 (s0 + 32 * (j + 1)) := by
    rw [hrd9 (by decide), ht2_8, hs0_8, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_149 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
  have hs9_10 : s10.getReg .x25 = BitVec.ofNat 64 (dAddr s0 (j + 1)) := by
    rw [hrd10 (by decide), hs9_9, bv64_add_off _ 640 _ rfl]; unfold dAddr; congr 1; omega
  -- 150..152: a1 = s8, a2 = s9, jal i256_round_div (ret 153)
  rcases step_addi (regions := regions) (Prog.f_150 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
  have hs8_10 : s10.getReg .x24 = BitVec.ofNat 64 (nuAddr s0 m j) := by
    rw [hfr10 .x24 (by decide), hfr9 .x24 (by decide), hfr8 .x24 (by decide), hfr7 .x24 (by decide), hs8_6]
  have ha1_11 : s11.getReg .x11 = BitVec.ofNat 64 (nuAddr s0 m j) := by
    rw [hrd11 (by decide), hs8_10, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_151 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
  have ha2_12 : s12.getReg .x12 = BitVec.ofNat 64 (dAddr s0 (j + 1)) := by
    rw [hrd12 (by decide), hfr11 .x25 (by decide), hs9_10, bv64_add_zero]
  rcases step_jal (regions := regions) (Prog.f_152 s12 hpc12) hpc12
    (by decide : pcOf 152 + signExtend21 _ = pcOf Prog.L_i256_round_div)
    with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
  have hm13_0 : s13.mem = s.mem :=
    hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans
      (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))
  have hkeep13 : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20] → s13.getReg r = s.getReg r := by
    intro r hr
    have h13 : r ∉ [.x1] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h12 : r ∉ [.x12] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h11 : r ∉ [.x11] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h10 : r ∉ [.x25] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h8 : r ∉ [.x7] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h6 : r ∉ [.x24] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h3 : r ∉ [.x6] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    have h2 : r ∉ [.x5] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hfr13 r h13, hfr12 r h12, hfr11 r h11, hfr10 r h10, hfr9 r h10, hfr8 r h8, hfr7 r h8,
        hfr6 r h6, hfr5 r h6, hfr4 r h6, hfr3 r h3, hfr2 r h2, hreg1]
  have hs8_13 : s13.getReg .x24 = BitVec.ofNat 64 (nuAddr s0 m j) := by
    rw [hfr13 .x24 (by decide), hfr12 .x24 (by decide), hfr11 .x24 (by decide), hs8_10]
  have hs9_13 : s13.getReg .x25 = BitVec.ofNat 64 (dAddr s0 (j + 1)) := by
    rw [hfr13 .x25 (by decide), hfr12 .x25 (by decide), hfr11 .x25 (by decide), hs9_10]
  have hslot_mj := nuSlot hlay hm_lt4 hj4
  have hslot_dj1 := dSlot hlay (p := j + 1) (by omega)
  rcases spec_i256_round_div (x := barNu B ⟨m, hm_lt4⟩ ⟨j, hj4⟩) (d := barD B ⟨j + 1, by omega⟩)
    hlay hpc13 (hrd13 (by decide)) (by decide)
    (by rw [hkeep13 .x8 (by decide), hs0])
    (by rw [hfr13 .x11 (by decide), hfr12 .x11 (by decide), ha1_11])
    (by rw [hfr13 .x12 (by decide), ha2_12])
    hslot_mj hslot_dj1 (by unfold nuAddr Prog.OFF_TMP4; omega) (by unfold dAddr Prog.OFF_TMP4; omega)
    (by rw [read256Int_of_mem_eq hm13_0]; exact hnu ⟨m, hm_lt4⟩ ⟨j, hj4⟩ hjm le_rfl)
    (by rw [read256Int_of_mem_eq hm13_0]; exact hd ⟨j + 1, by omega⟩ (by dsimp; omega))
    (by rw [abs_le] at hnumj_165; omega) (by rw [abs_le] at hnumj_165; omega)
    hdj1_pos (by omega) (by omega) (by change |q| < 2 ^ 63; omega)
    with ⟨s14, hr14, hpc14, ha0_14, hmo14, hcs14⟩
  change s14.getReg .x10 = BitVec.ofInt 64 q at ha0_14
  have hrun14 : RunsWithin regions Prog.image s s14 12013 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6
      |>.thenDo hr7 |>.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10 |>.thenDo hr11
      |>.thenDo hr12 |>.thenDo hr13 |>.thenDo hr14).mono (by decide)
  have hmo14_0 : MemEqOutside s s14 (s0 + 1440) (s0 + 1536) :=
    (MemEqOutside.of_eq hm13_0 _ _).trans (by simpa [Prog.OFF_TMP4, Prog.OFF_TMP6] using hmo14)
  have hkeep14 : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20] → s14.getReg r = s.getReg r := fun r hr => by
    have hsreg : r ∈ SRegs := by simp [SRegs] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hcs14.sregs r hsreg, hkeep13 r hr]
  -- Now branch at 153 on q = 0 vs q ≠ 0 to reach pcOf 213!
  have hto213 : ∃ s213, RunsWithin regions Prog.image s14 s213 435 ∧
      s213.pc = pcOf 213 ∧
      (∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20] → s213.getReg r = s.getReg r) ∧
      BasisInMem s213 s0 B' ∧
      (∀ p : Fin 5, p.val ≤ k → read256Int s213 (dAddr s0 p.val) = barD B' p) ∧
      (∀ i l : Fin 4, l.val < i.val → i.val ≤ m → read256Int s213 (nuAddr s0 i.val l.val) = barNu B' i l) ∧
      MemEqOutside s s213 s0 (s0 + 1536) := by
    by_cases hq0 : q = 0
    · have hB'eq : B' = B := by change colSub B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ q = B; rw [hq0]; exact colSub_zero _ _ _
      rcases step_beq_true (regions := regions) (target := 213) (Prog.f_153 s14 hpc14) hpc14
        (by rw [ha0_14, hq0, getReg_x0]; rfl) (by decide)
        with ⟨s15, hr15, hpc15, hm15, hreg15⟩
      have hmo15 : MemEqOutside s s15 (s0 + 1440) (s0 + 1536) := hmo14_0.trans (MemEqOutside.of_eq hm15 _ _)
      refine ⟨s15, hr15.mono (by decide), hpc15, fun r hr => by rw [hreg15, hkeep14 r hr],
        by rw [hB'eq]; exact basisInMem_of_memEqOutside hlay hB hmo15 (by omega),
        fun p hp => by
          rw [hB'eq, read256Int_of_memEqOutside hmo15 (dSlot hlay p.isLt).hlt (Or.inl (by unfold dAddr; omega))]
          exact hd p hp,
        fun i l hli him => by
          rw [hB'eq, read256Int_of_memEqOutside hmo15 (nuSlot hlay i.isLt l.isLt).hlt (Or.inl (by unfold nuAddr; omega))]
          exact hnu i l hli him,
        hmo15.widen (by omega) le_rfl⟩
    · have hne0 : s14.getReg .x10 ≠ s14.getReg .x0 := by
        rw [ha0_14, getReg_x0]; intro h; exact hq0 ((bv64_ofInt_eq_zero_iff hq_lo hq_hi).mp h)
      rcases step_beq_false (regions := regions) (Prog.f_153 s14 hpc14) hpc14 hne0
        with ⟨s15, hr15, hpc15, hm15, hreg15⟩
      -- 154: addi s7, a0, 0
      rcases step_addi (regions := regions) (Prog.f_154 s15 hpc15) hpc15
        with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
      have hs7_16 : s16.getReg .x23 = BitVec.ofInt 64 q := by
        rw [hrd16 (by decide), hreg15, ha0_14, show signExtend12 (0#12) = 0#64 by decide, BitVec.add_zero]
      have hmo16_0 : MemEqOutside s s16 (s0 + 1440) (s0 + 1536) :=
        hmo14_0.trans (MemEqOutside.of_eq (hm16.trans hm15) _ _)
      have hB16 : BasisInMem s16 s0 B := basisInMem_of_memEqOutside hlay hB hmo16_0 (by omega)
      -- 155..178: step_sr_col_update
      rcases step_sr_col_update hlay hm_lt4 hj4 hjm hpc16
        (by rw [hfr16 .x8 (by decide), hreg15, hkeep14 .x8 (by decide), hs0])
        (by rw [hfr16 .x19 (by decide), hreg15, hkeep14 .x19 (by decide), hs3])
        (by rw [hfr16 .x20 (by decide), hreg15, hkeep14 .x20 (by decide), hs4])
        hs7_16 hB16
        with ⟨s17, hr17, hpc17, hsregs17, hB17, hmo17⟩
      -- 179..184: step_sr_signext_q
      rcases step_sr_signext_q hlay hq_lo hq_hi hpc17
        (by rw [hsregs17 .x8 (by decide), hfr16 .x8 (by decide), hreg15, hkeep14 .x8 (by decide), hs0])
        (by rw [hsregs17 .x23 (by decide), hs7_16])
        with ⟨s18, hr18, hpc18, hsregs18, htmp2_18, hmo18⟩
      -- 185..188: TMP0 = TMP2 * d[j+1]
      have hkeep18_s14 : ∀ r, r ∈ SRegs → r ≠ .x23 → s18.getReg r = s14.getReg r := fun r hr hne => by
        rw [hsregs18 r hr, hsregs17 r hr, hfr16 r (by simp [hne]), hreg15]
      rcases step_addi (regions := regions) (Prog.f_185 s18 hpc18) hpc18 with ⟨s19a, hr19a, hpc19a, hm19a, hrd19a, hfr19a⟩
      have ha0_19a : s19a.getReg .x10 = BitVec.ofNat 64 (s0 + 1312) := by
        rw [hrd19a (by decide), hkeep18_s14 .x8 (by decide) (by decide), hkeep14 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
      rcases step_addi (regions := regions) (Prog.f_186 s19a hpc19a) hpc19a with ⟨s19b, hr19b, hpc19b, hm19b, hrd19b, hfr19b⟩
      have ha1_19b : s19b.getReg .x11 = BitVec.ofNat 64 (s0 + 1376) := by
        rw [hrd19b (by decide), hfr19a .x8 (by decide), hkeep18_s14 .x8 (by decide) (by decide), hkeep14 .x8 (by decide), hs0, bv64_add_off s0 1376 _ rfl]
      rcases step_addi (regions := regions) (Prog.f_187 s19b hpc19b) hpc19b with ⟨s19c, hr19c, hpc19c, hm19c, hrd19c, hfr19c⟩
      have ha2_19c : s19c.getReg .x12 = BitVec.ofNat 64 (dAddr s0 (j + 1)) := by
        rw [hrd19c (by decide), hfr19b .x25 (by decide), hfr19a .x25 (by decide),
            hkeep18_s14 .x25 (by decide) (by decide), hcs14.sregs .x25 (by decide), hs9_13, bv64_add_zero]
      rcases step_jal (regions := regions) (Prog.f_188 s19c hpc19c) hpc19c
        (by decide : pcOf 188 + signExtend21 _ = pcOf Prog.L_i256_mul)
        with ⟨s19d, hr19d, hpc19d, hm19d, hrd19d, hfr19d⟩
      have hm19d_18 : s19d.mem = s18.mem := hm19d.trans (hm19c.trans (hm19b.trans hm19a))
      have hslot_t0 := tmpSlot hlay (off := 1312) (by decide) (by decide)
      have hslot_t2 := tmpSlot hlay (off := 1376) (by decide) (by decide)
      rcases spec_i256_mul hpc19d (hrd19d (by decide)) (by decide)
        (by rw [hfr19d .x10 (by decide), hfr19c .x10 (by decide), hfr19b .x10 (by decide), ha0_19a])
        (by rw [hfr19d .x11 (by decide), hfr19c .x11 (by decide), ha1_19b])
        (by rw [hfr19d .x12 (by decide), ha2_19c])
        hslot_t0 hslot_t2 hslot_dj1
        with ⟨s19, hr19e, hpc19, hmul19, hmo19, hcs19⟩
      have hread_s18_s : ∀ addr, addr + 32 < 2 ^ 64 →
          (addr + 24 < s0 + 32 * m ∨ s0 + 32 * m + 32 ≤ addr) →
          addr + 24 < s0 + 1376 → read256Int s18 addr = read256Int s addr := by
        intro addr hlt h1 h2
        rw [read256Int_of_memEqOutside hmo18 hlt (Or.inl h2),
            read256Int_of_memEqOutside hmo17 hlt h1,
            read256Int_of_memEqOutside hmo16_0 hlt (Or.inl (by omega))]
      have hqdj_bd : |q * barD B ⟨j + 1, by omega⟩| ≤ 2 ^ 167 := by
        have h1 : |q * barD B ⟨j + 1, by omega⟩| ≤ (R + 1) * 2 ^ 108 := by
          rw [abs_mul, abs_of_pos hdj1_pos]
          exact mul_le_mul hq_abs hdj1_108 (le_of_lt hdj1_pos) (by omega)
        have h2 : (R + 1) * 2 ^ 108 ≤ 2 ^ 59 * 2 ^ 108 := by omega
        have h3 : (2 ^ 59 : Int) * 2 ^ 108 = 2 ^ 167 := by decide
        linarith
      have htmp0_19 : read256Int s19 (s0 + 1312) = q * barD B ⟨j + 1, by omega⟩ :=
        read256Int_mul (by rw [read256Int_of_mem_eq hm19d_18, htmp2_18])
          (by rw [read256Int_of_mem_eq hm19d_18,
                  hread_s18_s _ hslot_dj1.hlt (Or.inr (by unfold dAddr; omega)) (by unfold dAddr; omega)]
              exact hd ⟨j + 1, by omega⟩ (by dsimp; omega))
          hmul19 (by rw [abs_le] at hqdj_bd; omega) (by rw [abs_le] at hqdj_bd; omega)
      -- 189..192: nu[m][j] -= TMP0
      have hsregs19_18 : PreservesSRegs s18 s19 :=
        (((((PreservesSRegs.refl s18).step hfr19a (by decide)).step hfr19b (by decide)
          |>.step hfr19c (by decide) |>.step hfr19d (by decide))).trans hcs19.sregs)
      rcases step_addi (regions := regions) (Prog.f_189 s19 hpc19) hpc19 with ⟨s20a, hr20a, hpc20a, hm20a, hrd20a, hfr20a⟩
      have ha0_20a : s20a.getReg .x10 = BitVec.ofNat 64 (nuAddr s0 m j) := by
        rw [hrd20a (by decide), hsregs19_18 .x24 (by decide), hkeep18_s14 .x24 (by decide) (by decide),
            hcs14.sregs .x24 (by decide), hs8_13, bv64_add_zero]
      rcases step_addi (regions := regions) (Prog.f_190 s20a hpc20a) hpc20a with ⟨s20b, hr20b, hpc20b, hm20b, hrd20b, hfr20b⟩
      have ha1_20b : s20b.getReg .x11 = BitVec.ofNat 64 (nuAddr s0 m j) := by
        rw [hrd20b (by decide), hfr20a .x24 (by decide), hsregs19_18 .x24 (by decide),
            hkeep18_s14 .x24 (by decide) (by decide), hcs14.sregs .x24 (by decide), hs8_13, bv64_add_zero]
      rcases step_addi (regions := regions) (Prog.f_191 s20b hpc20b) hpc20b with ⟨s20c, hr20c, hpc20c, hm20c, hrd20c, hfr20c⟩
      have ha2_20c : s20c.getReg .x12 = BitVec.ofNat 64 (s0 + 1312) := by
        rw [hrd20c (by decide), hfr20b .x8 (by decide), hfr20a .x8 (by decide), hsregs19_18 .x8 (by decide),
            hkeep18_s14 .x8 (by decide) (by decide), hkeep14 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
      rcases step_jal (regions := regions) (Prog.f_192 s20c hpc20c) hpc20c
        (by decide : pcOf 192 + signExtend21 _ = pcOf Prog.L_i256_sub)
        with ⟨s20d, hr20d, hpc20d, hm20d, hrd20d, hfr20d⟩
      have hm20d_19 : s20d.mem = s19.mem := hm20d.trans (hm20c.trans (hm20b.trans hm20a))
      rcases spec_i256_sub hpc20d (hrd20d (by decide)) (by decide)
        (by rw [hfr20d .x10 (by decide), hfr20c .x10 (by decide), hfr20b .x10 (by decide), ha0_20a])
        (by rw [hfr20d .x11 (by decide), hfr20c .x11 (by decide), ha1_20b])
        (by rw [hfr20d .x12 (by decide), ha2_20c])
        hslot_mj hslot_mj hslot_t0
        with ⟨s20, hr20e, hpc20, hsub20, hmo20, hcs20⟩
      have hnu_mj_20 : read256Int s20 (nuAddr s0 m j) = barNu B' ⟨m, hm_lt4⟩ ⟨j, hj4⟩ := by
        rw [show barNu B' ⟨m, hm_lt4⟩ ⟨j, hj4⟩ = barNu B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ - q * barD B ⟨j + 1, by omega⟩ from
              barNu_colSub_eq B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ hjm q]
        exact read256Int_sub
          (by rw [read256Int_of_mem_eq hm20d_19,
                  read256Int_of_memEqOutside hmo19 hslot_mj.hlt (Or.inl (by unfold nuAddr; omega)),
                  read256Int_of_mem_eq hm19d_18,
                  hread_s18_s _ hslot_mj.hlt (Or.inr (by unfold nuAddr; omega)) (by unfold nuAddr; omega)]
              exact hnu ⟨m, hm_lt4⟩ ⟨j, hj4⟩ hjm le_rfl)
          (by rw [read256Int_of_mem_eq hm20d_19, htmp0_19])
          hsub20 (by rw [abs_le] at hnumj_165 hqdj_bd; omega) (by rw [abs_le] at hnumj_165 hqdj_bd; omega)
      -- 193: addi s5, zero, 0
      rcases step_addi (regions := regions) (Prog.f_193 s20 hpc20) hpc20
        with ⟨s21, hr21, hpc21, hm21, hrd21, hfr21⟩
      have hs5_21 : s21.getReg .x21 = BitVec.ofNat 64 0 := by rw [hrd21 (by decide), getReg_x0]; rfl
      have hkeep21_s : ∀ r, r ∈ [.x8, .x9, .x18, .x19, .x20] → s21.getReg r = s.getReg r := fun r hr => by
        have h21 : r ∉ [.x21] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        have h20d : r ∉ [.x1] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        have h20c : r ∉ [.x12] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        have h20b : r ∉ [.x11] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        have h20a : r ∉ [.x10] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        have hsreg : r ∈ SRegs := by simp [SRegs] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        have hne23 : r ≠ .x23 := by simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
        rw [hfr21 r h21, hcs20.sregs r hsreg, hfr20d r h20d, hfr20c r h20c, hfr20b r h20b, hfr20a r h20a,
            hsregs19_18 r hsreg, hkeep18_s14 r hsreg hne23, hkeep14 r hr]
      -- Bounds for sr_l_loop
      have hq_l_bd : ∀ l : Fin 4, l.val < j →
          -(2 ^ 254) < q * barNu B ⟨j, hj4⟩ l ∧ q * barNu B ⟨j, hj4⟩ l < 2 ^ 254 ∧
          -(2 ^ 254) < barNu B ⟨m, hm_lt4⟩ l ∧ barNu B ⟨m, hm_lt4⟩ l < 2 ^ 254 := by
        intro l hl
        have hdl1_pos := hd_pos ⟨l.val + 1, by omega⟩ (by dsimp; omega)
        have hdl1_108 := hd_le108 l (by omega)
        have hjl_sr := hlll.1 ⟨j, hj4⟩ l hl hjm
        have hjl_abs : |barNu B ⟨j, hj4⟩ l| ≤ 2 ^ 108 := by
          rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at hjl_sr; omega
        have hqjl : |q * barNu B ⟨j, hj4⟩ l| ≤ (R + 1) * 2 ^ 108 := by
          rw [abs_mul]; exact mul_le_mul hq_abs hjl_abs (abs_nonneg _) (by omega)
        have hml_abs : |barNu B ⟨m, hm_lt4⟩ l| ≤ R * 2 ^ 108 := by
          have h1 := hratio l (by omega)
          have h2 : R * barD B ⟨l.val + 1, by omega⟩ ≤ R * 2 ^ 108 :=
            mul_le_mul_of_nonneg_left hdl1_108 (by omega)
          linarith
        have h59 : (R + 1) * 2 ^ 108 ≤ 2 ^ 59 * 2 ^ 108 := by omega
        have h58 : R * 2 ^ 108 ≤ 2 ^ 57 * 2 ^ 108 := by omega
        have h167 : (2 ^ 59 : Int) * 2 ^ 108 < 2 ^ 254 := by decide
        have h165 : (2 ^ 57 : Int) * 2 ^ 108 < 2 ^ 254 := by decide
        rw [abs_le] at hqjl hml_abs; refine ⟨by omega, by omega, by omega, by omega⟩
      have hread21_s18 : ∀ addr, addr + 32 < 2 ^ 64 →
          (addr + 24 < nuAddr s0 m j ∨ nuAddr s0 m j + 32 ≤ addr) →
          (addr + 24 < s0 + 1312 ∨ s0 + 1344 ≤ addr) → read256Int s21 addr = read256Int s18 addr := by
        intro addr hlt h1 h2
        rw [read256Int_of_mem_eq hm21, read256Int_of_memEqOutside hmo20 hlt h1,
            read256Int_of_mem_eq hm20d_19, read256Int_of_memEqOutside hmo19 hlt h2,
            read256Int_of_mem_eq hm19d_18]
      -- Run sr_l_loop (194 -> 213)
      rcases step_sr_l_loop hlay hm_lt4 hjm hq_l_bd j 0 (by omega) hpc21
        (by rw [hkeep21_s .x8 (by decide), hs0]) (by rw [hkeep21_s .x19 (by decide), hs3])
        (by rw [hkeep21_s .x20 (by decide), hs4]) hs5_21
        (by rw [hread21_s18 _ hslot_t2.hlt (Or.inr (by unfold nuAddr; omega)) (Or.inr (by omega)), htmp2_18])
        (fun l' _ hl'j => by
          rw [hread21_s18 _ (nuSlot hlay hm_lt4 l'.isLt).hlt (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
              hread_s18_s _ (nuSlot hlay hm_lt4 l'.isLt).hlt (Or.inr (by unfold nuAddr; omega)) (by unfold nuAddr; omega)]
          exact hnu ⟨m, hm_lt4⟩ l' (by dsimp; omega) le_rfl)
        (fun l' _ hl'j => by
          rw [hread21_s18 _ (nuSlot hlay hj4 l'.isLt).hlt (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
              hread_s18_s _ (nuSlot hlay hj4 l'.isLt).hlt (Or.inr (by unfold nuAddr; omega)) (by unfold nuAddr; omega)]
          exact hnu ⟨j, hj4⟩ l' (by dsimp; exact hl'j) (by dsimp; omega))
        with ⟨s22, hr22, hpc22, hkeep22, hnu_ml_22, hmem22⟩
      have hrun_nz : RunsWithin regions Prog.image s14 s22 435 :=
        (hr15.thenDo hr16 |>.thenDo hr17 |>.thenDo hr18
          |>.thenDo hr19a |>.thenDo hr19b |>.thenDo hr19c |>.thenDo hr19d |>.thenDo hr19e
          |>.thenDo hr20a |>.thenDo hr20b |>.thenDo hr20c |>.thenDo hr20d |>.thenDo hr20e
          |>.thenDo hr21 |>.thenDo hr22).mono (by omega)
      have hmem22_s21 : ∀ addr, addr + 32 < 2 ^ 64 →
          (addr + 24 < nuAddr s0 m 0 ∨ nuAddr s0 m j ≤ addr) →
          (addr + 24 < s0 + 1312 ∨ s0 + 1344 ≤ addr) → read256Int s22 addr = read256Int s21 addr := by
        intro addr hlt h1 h2; unfold read256Int read256Bv read256Nat
        have hpt : ∀ d, d ≤ 24 → s22.getMem (BitVec.ofNat 64 (addr + d)) = s21.getMem (BitVec.ofNat 64 (addr + d)) := by
          intro d hd; apply hmem22
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [show BitVec.ofNat 64 addr = BitVec.ofNat 64 (addr + 0) by rfl,
            hpt 0 (by omega), hpt 8 (by omega), hpt 16 (by omega), hpt 24 (by omega)]
      refine ⟨s22, hrun_nz, hpc22, fun r hr => by rw [hkeep22 r hr, hkeep21_s r hr], ?_, ?_, ?_, ?_⟩
      · -- BasisInMem s22 s0 B'
        intro c row
        have hlt_a : s0 + 32 * c.val + 8 * row.val < 2 ^ 64 := by unfold Prog.SCRATCH_BYTES at hs0_lt; omega
        have ha_to : (BitVec.ofNat 64 (s0 + 32 * c.val + 8 * row.val)).toNat = s0 + 32 * c.val + 8 * row.val := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]
        rw [hmem22 _ (by rw [ha_to]; left; unfold nuAddr; omega) (by rw [ha_to]; left; omega)]
        simp only [MachineState.getMem, hm21]; change s20.getMem _ = _
        rw [hmo20 _ (by rw [ha_to]; left; unfold nuAddr; omega)]
        simp only [MachineState.getMem, hm20d_19]; change s19.getMem _ = _
        rw [hmo19 _ (by rw [ha_to]; left; omega)]
        simp only [MachineState.getMem, hm19d_18]; change s18.getMem _ = _
        rw [hmo18 _ (by rw [ha_to]; left; omega)]; exact hB17 c row
      · -- d[0..k]
        intro p hp
        rw [barD_colSub B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ hjm q p,
            hmem22_s21 _ (dSlot hlay p.isLt).hlt (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr; omega)),
            hread21_s18 _ (dSlot hlay p.isLt).hlt (Or.inl (by unfold dAddr nuAddr; omega)) (Or.inl (by unfold dAddr; omega)),
            hread_s18_s _ (dSlot hlay p.isLt).hlt (Or.inr (by unfold dAddr; omega)) (by unfold dAddr; omega)]
        exact hd p hp
      · -- nu[i][l] for l < i ≤ m
        intro i l hli him
        by_cases him_eq : i.val = m
        · have hieq : i = ⟨m, hm_lt4⟩ := Fin.ext him_eq; rw [hieq]
          by_cases hlj : l.val < j
          · exact hnu_ml_22 l (Nat.zero_le _) hlj
          · by_cases hjeq : l.val = j
            · have hleq : l = ⟨j, hj4⟩ := Fin.ext hjeq; rw [hleq]
              rw [hmem22_s21 _ hslot_mj.hlt (Or.inr le_rfl) (Or.inl (by unfold nuAddr; omega)),
                  read256Int_of_mem_eq hm21, hnu_mj_20]
            · rw [barNu_colSub_gt B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ l (by dsimp; omega) (by dsimp; omega) q,
                  hmem22_s21 _ (nuSlot hlay hm_lt4 l.isLt).hlt (Or.inr (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
                  hread21_s18 _ (nuSlot hlay hm_lt4 l.isLt).hlt (Or.inr (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
                  hread_s18_s _ (nuSlot hlay hm_lt4 l.isLt).hlt (Or.inr (by unfold nuAddr; omega)) (by unfold nuAddr; omega)]
              exact hnu ⟨m, hm_lt4⟩ l (by omega) le_rfl
        · rw [barNu_colSub_prefix B ⟨m, hm_lt4⟩ ⟨j, hj4⟩ i l (by dsimp; omega) hli q,
              hmem22_s21 _ (nuSlot hlay i.isLt l.isLt).hlt (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
              hread21_s18 _ (nuSlot hlay i.isLt l.isLt).hlt (Or.inl (by unfold nuAddr; omega)) (Or.inl (by unfold nuAddr; omega)),
              hread_s18_s _ (nuSlot hlay i.isLt l.isLt).hlt (Or.inr (by unfold nuAddr; omega)) (by unfold nuAddr; omega)]
          exact hnu i l hli him
      · -- MemEqOutside s s22 s0 (s0 + 1536)
        intro a ha
        rw [hmem22 a (by unfold nuAddr; omega) (by omega)]
        simp only [MachineState.getMem, hm21]; change s20.getMem a = _
        rw [hmo20 a (by unfold nuAddr; omega)]
        simp only [MachineState.getMem, hm20d_19]; change s19.getMem a = _
        rw [hmo19 a (by omega)]
        simp only [MachineState.getMem, hm19d_18]; change s18.getMem a = _
        rw [hmo18 a (by omega), hmo17 a (by omega), hmo16_0 a (by omega)]; rfl
  -- Finish 213..214: addi s4, s4, -1; jal zero, 140
  rcases hto213 with ⟨s213, hr213, hpc213, hkeep213, hB213, hd213, hnu213, hmo213⟩
  rcases step_addi (regions := regions) (Prog.f_213 s213 hpc213) hpc213 with ⟨s214, hr214, hpc214, hm214, hrd214, hfr214⟩
  rcases step_jal (regions := regions) (Prog.f_214 s214 hpc214) hpc214
    (by decide : pcOf 214 + signExtend21 _ = pcOf 140)
    with ⟨sf, hrf, hpcf, hmf, _, hfrf⟩
  have hs4_f : sf.getReg .x20 = (if j = 0 then (-1#64) else BitVec.ofNat 64 (j - 1)) := by
    rw [hfrf .x20 (by decide), hrd214 (by decide), hkeep213 .x20 (by decide), hs4]
    split_ifs with hj0
    · subst hj0; decide
    · have hsub : j - 1 + 1 = j := by omega
      rw [← hsub, show signExtend12 (4095#12) = (-1#64) by decide]; exact bv64_add_neg1 (j - 1)
  have hm_f213 : sf.mem = s213.mem := hmf.trans hm214
  refine ⟨sf, (((hrun14.thenDo hr213).thenDo hr214).thenDo hrf).mono (by decide), hpcf,
    by rw [hfrf .x8 (by decide), hfr214 .x8 (by decide), hkeep213 .x8 (by decide), hs0],
    by rw [hfrf .x9 (by decide), hfr214 .x9 (by decide), hkeep213 .x9 (by decide), hs1],
    by rw [hfrf .x18 (by decide), hfr214 .x18 (by decide), hkeep213 .x18 (by decide), hs2],
    by rw [hfrf .x19 (by decide), hfr214 .x19 (by decide), hkeep213 .x19 (by decide), hs3],
    hs4_f,
    fun c row => by simp only [MachineState.getMem, hm_f213]; exact hB213 c row,
    fun p hp => by rw [read256Int_of_mem_eq hm_f213]; exact hd213 p hp,
    fun i l hli him => by rw [read256Int_of_mem_eq hm_f213]; exact hnu213 i l hli him,
    hratio', hsr_hi', hmo213.trans (MemEqOutside.of_eq hm_f213 _ _)⟩

/-- Stage 3: Full size reduction of column `m` (`139..215`, ≤ 37400 cycles). -/
theorem spec_size_reduce {regions : MemoryRegions} {s : State}
    {s0 k outBase m : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hlat : ColumnsInLattice hk4 basis B)
    (hpad : RowPadded k B) (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2) (hbdet : basis.det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B) (hlll : IsLLLPrefix m B)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 139)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B)
    (hd : ∀ p : Fin 5, p.val ≤ k → read256Int s (dAddr s0 p.val) = barD B p)
    (hnu : ∀ i l : Fin 4, l.val < i.val → i.val ≤ m → read256Int s (nuAddr s0 i.val l.val) = barNu B i l) :
    ∃ s' B', RunsWithin regions Prog.image s s' 37450 ∧
      s'.pc = pcOf 215 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      BasisInMem s' s0 B' ∧
      (∀ p : Fin 5, p.val ≤ k → read256Int s' (dAddr s0 p.val) = barD B' p) ∧
      (∀ i l : Fin 4, l.val < i.val → i.val ≤ m → read256Int s' (nuAddr s0 i.val l.val) = barNu B' i l) ∧
      (∀ l : Fin 4, l.val < m → |2 * barNu B' ⟨m, by omega⟩ l| ≤ barD B' ⟨l.val + 1, by omega⟩) ∧
      ColumnsInLattice hk4 basis B' ∧
      RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
      (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
      GsoBounded k (2 ^ 36) B' ∧
      IsLLLPrefix m B' ∧
      lllPotential k B' = lllPotential k B ∧
      (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37) ∧
      MemEqOutside s s' s0 (s0 + 1536) := by
  have hm4 : m < 4 := by omega
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by intro h; rw [h] at hdet; exact hbdet (by nlinarith)
  -- Helper: run loop from s4 = j down to 0 and exit at 215!
  have hloop : ∀ (rem : Nat), ∀ {st : State} {Bc : Mat4} (R : Int),
      rem ≤ m → 1 ≤ R → R * 2 ^ rem ≤ 2 ^ 58 →
      st.pc = pcOf 140 →
      st.getReg .x8 = BitVec.ofNat 64 s0 → st.getReg .x9 = BitVec.ofNat 64 k →
      st.getReg .x18 = BitVec.ofNat 64 outBase → st.getReg .x19 = BitVec.ofNat 64 m →
      st.getReg .x20 = (if rem = 0 then (-1#64) else BitVec.ofNat 64 (rem - 1)) →
      BasisInMem st s0 Bc →
      (∀ p : Fin 5, p.val ≤ k → read256Int st (dAddr s0 p.val) = barD Bc p) →
      (∀ i l : Fin 4, l.val < i.val → i.val ≤ m → read256Int st (nuAddr s0 i.val l.val) = barNu Bc i l) →
      ColumnsInLattice hk4 basis Bc → RowPadded k Bc → (∀ c : Fin 4, k ≤ c.val → ∀ r, Bc c r = 0) →
      (extractBasis hk4 Bc).det ^ 2 = basis.det ^ 2 →
      GsoBounded k (2 ^ 36) Bc → IsLLLPrefix m Bc → lllPotential k Bc = lllPotential k B →
      (∀ c : Fin 4, c.val < k → c.val ≠ m → normSq4 (Bc c) ≤ 2 ^ 37) →
      (∀ l : Fin 4, l.val < rem → |barNu Bc ⟨m, hm4⟩ l| ≤ R * barD Bc ⟨l.val + 1, by omega⟩) →
      (∀ l : Fin 4, rem ≤ l.val → l.val < m → |2 * barNu Bc ⟨m, hm4⟩ l| ≤ barD Bc ⟨l.val + 1, by omega⟩) →
      ∃ sf Bf, RunsWithin regions Prog.image st sf (12455 * rem + 1) ∧
        sf.pc = pcOf 215 ∧
        sf.getReg .x8 = BitVec.ofNat 64 s0 ∧ sf.getReg .x9 = BitVec.ofNat 64 k ∧
        sf.getReg .x18 = BitVec.ofNat 64 outBase ∧ sf.getReg .x19 = BitVec.ofNat 64 m ∧
        BasisInMem sf s0 Bf ∧
        (∀ p : Fin 5, p.val ≤ k → read256Int sf (dAddr s0 p.val) = barD Bf p) ∧
        (∀ i l : Fin 4, l.val < i.val → i.val ≤ m → read256Int sf (nuAddr s0 i.val l.val) = barNu Bf i l) ∧
        (∀ l : Fin 4, l.val < m → |2 * barNu Bf ⟨m, hm4⟩ l| ≤ barD Bf ⟨l.val + 1, by omega⟩) ∧
        ColumnsInLattice hk4 basis Bf ∧ RowPadded k Bf ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, Bf c r = 0) ∧
        (extractBasis hk4 Bf).det ^ 2 = basis.det ^ 2 ∧
        GsoBounded k (2 ^ 36) Bf ∧ IsLLLPrefix m Bf ∧ lllPotential k Bf = lllPotential k B ∧
        (∀ c : Fin 4, c.val < k → c.val ≠ m → normSq4 (Bf c) ≤ 2 ^ 37) ∧
        MemEqOutside st sf s0 (s0 + 1536) := by
    intro rem; induction rem with
    | zero =>
      intro st Bc _ _ _ _ hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hdt hnut hlat_t hpad_t hzero_t hdet_t hgso_t hlll_t hpot_t hnorm_t _ hsr_t
      simp only [↓reduceIte] at hs4_t
      have hneg : BitVec.slt (st.getReg .x20) (st.getReg .x0) = true := by rw [hs4_t, getReg_x0]; decide
      rcases step_blt_true (regions := regions) (target := 215) (Prog.f_140 st hpc_t) hpc_t hneg (by decide)
        with ⟨sf, hrf, hpcf, hmf, hregf⟩
      exact ⟨sf, Bc, hrf.mono (by decide), hpcf,
        by rw [hregf, hs0_t], by rw [hregf, hs1_t], by rw [hregf, hs2_t], by rw [hregf, hs3_t],
        fun c row => by simp only [MachineState.getMem, hmf]; exact hBt c row,
        fun p hp => by rw [read256Int_of_mem_eq hmf]; exact hdt p hp,
        fun i l hli him => by rw [read256Int_of_mem_eq hmf]; exact hnut i l hli him,
        fun l hl => hsr_t l (Nat.zero_le _) hl,
        hlat_t, hpad_t, hzero_t, hdet_t, hgso_t, hlll_t, hpot_t, hnorm_t,
        MemEqOutside.of_eq hmf _ _⟩
    | succ r ih =>
      intro st Bc R hrm hR1 hRpow hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hdt hnut hlat_t hpad_t hzero_t hdet_t hgso_t hlll_t hpot_t hnorm_t hrat_t hsr_t
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hs4_t
      have hdet_tc : (extractBasis hk4 Bc).det ≠ 0 := by intro h; rw [h] at hdet_t; exact hbdet (by nlinarith)
      have hR_hi : R ≤ 2 ^ 57 := by
        have hpow_ge : (2 : Int) ≤ 2 ^ (r + 1) := by
          have : (2 : Int) ^ 1 ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by decide) (by omega)
          simpa using this
        nlinarith
      rcases step_sr_j_iter (j := r) hlay hk4 hm1 hmk (by omega) hpad_t hdet_tc hgso_t hlll_t hR1 hR_hi
        (fun l hl => hrat_t l (by omega)) (fun l h1 h2 => hsr_t l (by omega) h2)
        hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hdt hnut
        with ⟨st1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hB1, hd1, hnu1, hrat1, hsr1, hmo1⟩
      set q := roundDivSym (barNu Bc ⟨m, hm4⟩ ⟨r, by omega⟩) (barD Bc ⟨r + 1, by omega⟩)
      set Bc' := colSub Bc ⟨m, hm4⟩ ⟨r, by omega⟩ q
      have hRpow' : (2 * R) * 2 ^ r ≤ 2 ^ 58 := by
        have : (2 * R) * 2 ^ r = R * 2 ^ (r + 1) := by rw [pow_succ]; ring
        linarith
      rcases ih (Bc := Bc') (2 * R) (by omega) (by omega) hRpow' hpc1 hs0_1 hs1_1 hs2_1 hs3_1 hs4_1
        hB1 hd1 hnu1
        (columnsInLattice_colSub hk4 basis Bc hlat_t ⟨m, hm4⟩ ⟨r, by omega⟩ (by dsimp; omega) (by dsimp; omega) q)
        (rowPadded_colSub Bc hpad_t ⟨m, hm4⟩ ⟨r, by omega⟩ (by dsimp; omega) q)
        (fun c hc row => by
          unfold Bc' colSub
          have hne : c ≠ ⟨m, hm4⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [hne, ↓reduceIte]; exact hzero_t c hc row)
        (by rw [det_colSub hk4 Bc ⟨m, hm4⟩ ⟨r, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              (by intro h; have := congrArg Fin.val h; dsimp at this; omega) q]; exact hdet_t)
        (gsoBounded_colSub Bc hgso_t ⟨m, hm4⟩ ⟨r, by omega⟩ (by dsimp; omega) q)
        (isLLLPrefix_colSub Bc ⟨m, hm4⟩ ⟨r, by omega⟩ (by dsimp; omega) q hlll_t)
        (by rw [lllPotential_colSub Bc ⟨m, hm4⟩ ⟨r, by omega⟩ (by dsimp; omega) q]; exact hpot_t)
        (fun c hck hcm => by
          have hne : c ≠ ⟨m, hm4⟩ := fun h => hcm (congrArg Fin.val h)
          change normSq4 (colSub Bc ⟨m, hm4⟩ ⟨r, by omega⟩ q c) ≤ 2 ^ 37
          have heq : colSub Bc ⟨m, hm4⟩ ⟨r, by omega⟩ q c = Bc c := by ext row; unfold colSub; simp [hne]
          rw [heq]; exact hnorm_t c hck hcm)
        hrat1 hsr1
        with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hBf, hdf, hnuf, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hpotf, hnormf, hmof⟩
      exact ⟨sf, Bf, (hr1.thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf, hs0f, hs1f, hs2f, hs3f,
        hBf, hdf, hnuf, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hpotf, hnormf, hmo1.trans hmof⟩
  -- 139: addi s4, s3, -1
  rcases step_addi (regions := regions) (Prog.f_139 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hs4_1 : s1.getReg .x20 = (if m = 0 then (-1#64) else BitVec.ofNat 64 (m - 1)) := by
    simp only [show m ≠ 0 by omega, ↓reduceIte]
    rw [hrd1 (by decide), hs3, show signExtend12 (4095#12) = (-1#64) by decide]
    have hsub : m - 1 + 1 = m := by omega
    rw [← hsub]; exact bv64_add_neg1 (m - 1)
  have hRpow0 : (2 ^ 55 : Int) * 2 ^ m ≤ 2 ^ 58 := by
    have h1 : (2 : Int) ^ m ≤ 2 ^ 3 := pow_le_pow_right₀ (by decide) (by omega)
    have h2 : (2 ^ 55 : Int) * 2 ^ 3 = 2 ^ 58 := by decide
    nlinarith
  rcases hloop m (Bc := B) (2 ^ 55) le_rfl (by decide) hRpow0 hpc1
    (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
    (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x19 (by decide), hs3]) hs4_1
    (fun c row => by simp only [MachineState.getMem, hm1]; exact hB c row)
    (fun p hp => by rw [read256Int_of_mem_eq hm1]; exact hd p hp)
    (fun i l hli him => by rw [read256Int_of_mem_eq hm1]; exact hnu i l hli him)
    hlat hpad hzero hdet hgso hlll rfl (fun c hck _ => hBnorm c hck)
    (fun l hl => barNu_init_ratio_bound (by omega) hk4 B hpad hdet_ne hgso ⟨m, hm4⟩ l hl hmk (hBnorm ⟨m, hm4⟩ hmk))
    (fun l h1 h2 => by omega)
    with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hBf, hdf, hnuf, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hpotf, hnormf, hmof⟩
  have hdetf_ne : (extractBasis hk4 Bf).det ≠ 0 := by intro h; rw [h] at hdetf; exact hbdet (by nlinarith)
  have hnorm_all : ∀ c : Fin 4, c.val < k → normSq4 (Bf c) ≤ 2 ^ 37 := by
    intro c hck
    by_cases hcm : c.val = m
    · have hceq : c = ⟨m, hm4⟩ := Fin.ext hcm; rw [hceq]
      have h4 := normSq4_le_of_sizeReduced (by omega) hk4 (2 ^ 36) Bf hpadf hdetf_ne hgsof ⟨m, hm4⟩ hmk hsrf
      dsimp at h4; omega
    · exact hnormf c hck hcm
  exact ⟨sf, Bf, (hr1.thenDo hrf).mono (by omega), hpcf, hs0f, hs1f, hs2f, hs3f,
    hBf, hdf, hnuf, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hpotf, hnorm_all,
    (MemEqOutside.of_eq hm1 _ _).trans hmof⟩

/-! ## Stage 4: Lovász Comparison & Column Swap (`215..290`) -/

/-- Lovász 256-bit arithmetic comparison (`215..263`, ≤ 465 cycles). -/
private theorem step_lovasz_cmp {regions : MemoryRegions} {s : State}
    {s0 k m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B)
    (hsr : |2 * barNu B ⟨m, by omega⟩ ⟨m - 1, by omega⟩| ≤ barD B ⟨m, by omega⟩)
    (hpc : s.pc = pcOf 215)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hd : ∀ p : Fin 5, p.val ≤ k → read256Int s (dAddr s0 p.val) = barD B p)
    (hnu : read256Int s (nuAddr s0 m (m - 1)) = barNu B ⟨m, by omega⟩ ⟨m - 1, by omega⟩) :
    let lhs : Int := 4 * (barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ + barNu B ⟨m, by omega⟩ ⟨m - 1, by omega⟩ ^ 2)
    let rhs : Int := 3 * barD B ⟨m, by omega⟩ ^ 2
    ∃ s', RunsWithin regions Prog.image s s' 470 ∧
      s'.pc = pcOf 263 ∧
      PreservesSRegs s s' ∧
      s'.getReg .x10 = (if lhs < rhs then 1#64 else 0#64) ∧
      MemEqOutside s s' (s0 + 1312) (s0 + 1408) := by
  intro lhs rhs
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hm4 : m < 4 := by omega
  have hd_pos : ∀ p : Fin 5, p.val ≤ k → 0 < barD B p :=
    fun p hp => barD_pos (by omega) hk4 B hpad hdet p hp
  have hd_le : ∀ p : Fin 5, p.val ≤ k → barD B p ≤ (2 ^ 36) ^ p.val :=
    fun p hp => barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet hgso p hp
  have hdm1_pos := hd_pos ⟨m - 1, by omega⟩ (by dsimp; omega)
  have hdm_pos := hd_pos ⟨m, by omega⟩ (by dsimp; omega)
  have hdmp1_pos := hd_pos ⟨m + 1, by omega⟩ (by dsimp; omega)
  have hdm_108 : barD B ⟨m, by omega⟩ ≤ 2 ^ 108 := by
    have h1 := hd_le ⟨m, by omega⟩ (by dsimp; omega)
    have h2 : ((2 ^ 36 : Int)) ^ m ≤ (2 ^ 36) ^ 3 := pow_le_pow_right₀ (by decide) (by omega)
    have h3 : ((2 ^ 36 : Int)) ^ 3 = 2 ^ 108 := by decide
    linarith
  have hprod_216 : barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ ≤ 2 ^ 216 := by
    have h1 := hd_le ⟨m - 1, by omega⟩ (by dsimp; omega)
    have h2 := hd_le ⟨m + 1, by omega⟩ (by dsimp; omega)
    have h3 : barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ ≤ ((2 ^ 36 : Int)) ^ (m - 1) * (2 ^ 36) ^ (m + 1) :=
      mul_le_mul h1 h2 (le_of_lt hdmp1_pos) (by positivity)
    rw [← pow_add, show m - 1 + (m + 1) = 2 * m by omega] at h3
    have h4 : ((2 ^ 36 : Int)) ^ (2 * m) ≤ (2 ^ 36) ^ 6 := pow_le_pow_right₀ (by decide) (by omega)
    have h5 : ((2 ^ 36 : Int)) ^ 6 = 2 ^ 216 := by decide
    linarith
  have hdm_sq_216 : barD B ⟨m, by omega⟩ ^ 2 ≤ 2 ^ 216 := by
    have h1 : barD B ⟨m, by omega⟩ ^ 2 ≤ (2 ^ 108) ^ 2 := pow_le_pow_left₀ (le_of_lt hdm_pos) hdm_108 2
    have h2 : ((2 ^ 108 : Int)) ^ 2 = 2 ^ 216 := by decide
    linarith
  have hnu_sq_216 : barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2 ≤ 2 ^ 216 := by
    have h1 : (2 * barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩) ^ 2 ≤ barD B ⟨m, by omega⟩ ^ 2 := by
      rw [← sq_abs (2 * _), ← sq_abs (barD B _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [abs_of_pos hdm_pos]) 2
    nlinarith
  have hprod_nn : 0 ≤ barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ := mul_nonneg (le_of_lt hdm1_pos) (le_of_lt hdmp1_pos)
  have hnu_sq_nn : 0 ≤ barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2 := sq_nonneg _
  have hdm_sq_nn : 0 ≤ barD B ⟨m, by omega⟩ ^ 2 := sq_nonneg _
  have hslot_t0 := tmpSlot hlay (off := 1312) (by decide) (by decide)
  have hslot_t1 := tmpSlot hlay (off := 1344) (by decide) (by decide)
  have hslot_t2 := tmpSlot hlay (off := 1376) (by decide) (by decide)
  have hslot_dm1 := dSlot hlay (p := m - 1) (by omega)
  have hslot_dm := dSlot hlay (p := m) (by omega)
  have hslot_dmp1 := dSlot hlay (p := m + 1) (by omega)
  have hslot_nu := nuSlot hlay hm4 (j := m - 1) (by omega)
  -- 215..224: TMP0 = d[m-1] * d[m+1]
  rcases step_addi (regions := regions) (Prog.f_215 s hpc) hpc with ⟨s1a, hr1a, hpc1a, hm1a, hrd1a, hfr1a⟩
  have ha0_1a : s1a.getReg .x10 = BitVec.ofNat 64 (s0 + 1312) := by rw [hrd1a (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_216 s1a hpc1a) hpc1a with ⟨s1b, hr1b, hpc1b, hm1b, hrd1b, hfr1b⟩
  have ht0_1b : s1b.getReg .x5 = BitVec.ofNat 64 (m - 1) := by
    rw [hrd1b (by decide), hfr1a .x19 (by decide), hs3, show signExtend12 (4095#12) = (-1#64) by decide]
    have hsub : m - 1 + 1 = m := by omega
    rw [← hsub]; exact bv64_add_neg1 (m - 1)
  rcases step_slli (regions := regions) (Prog.f_217 s1b hpc1b) hpc1b with ⟨s1c, hr1c, hpc1c, hm1c, hrd1c, hfr1c⟩
  have ht0_1c : s1c.getReg .x5 = BitVec.ofNat 64 (32 * (m - 1)) := by
    rw [hrd1c (by decide), ht0_1b]; simpa [Nat.mul_comm] using bv64_shl_nat (m - 1) 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_218 s1c hpc1c) hpc1c with ⟨s1d, hr1d, hpc1d, hm1d, hrd1d, hfr1d⟩
  have ha1_1d : s1d.getReg .x11 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by
    rw [hrd1d (by decide), ht0_1c, hfr1c .x8 (by decide), hfr1b .x8 (by decide), hfr1a .x8 (by decide), hs0, bv64_add_nat]
    congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_219 s1d hpc1d) hpc1d with ⟨s1e, hr1e, hpc1e, hm1e, hrd1e, hfr1e⟩
  have ha1_1e : s1e.getReg .x11 = BitVec.ofNat 64 (dAddr s0 (m - 1)) := by
    rw [hrd1e (by decide), ha1_1d, bv64_add_off _ 640 _ rfl]; unfold dAddr; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_220 s1e hpc1e) hpc1e with ⟨s1f, hr1f, hpc1f, hm1f, hrd1f, hfr1f⟩
  have ht1_1f : s1f.getReg .x6 = BitVec.ofNat 64 (m + 1) := by
    rw [hrd1f (by decide), hfr1e .x19 (by decide), hfr1d .x19 (by decide), hfr1c .x19 (by decide),
        hfr1b .x19 (by decide), hfr1a .x19 (by decide), hs3, bv64_add_one]
  rcases step_slli (regions := regions) (Prog.f_221 s1f hpc1f) hpc1f with ⟨s1g, hr1g, hpc1g, hm1g, hrd1g, hfr1g⟩
  have ht1_1g : s1g.getReg .x6 = BitVec.ofNat 64 (32 * (m + 1)) := by
    rw [hrd1g (by decide), ht1_1f]; simpa [Nat.mul_comm] using bv64_shl_nat (m + 1) 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_222 s1g hpc1g) hpc1g with ⟨s1h, hr1h, hpc1h, hm1h, hrd1h, hfr1h⟩
  have hs0_1g : s1g.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr1g .x8 (by decide), hfr1f .x8 (by decide), hfr1e .x8 (by decide), hfr1d .x8 (by decide),
        hfr1c .x8 (by decide), hfr1b .x8 (by decide), hfr1a .x8 (by decide), hs0]
  have ha2_1h : s1h.getReg .x12 = BitVec.ofNat 64 (s0 + 32 * (m + 1)) := by
    rw [hrd1h (by decide), ht1_1g, hs0_1g, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_223 s1h hpc1h) hpc1h with ⟨s1i, hr1i, hpc1i, hm1i, hrd1i, hfr1i⟩
  have ha2_1i : s1i.getReg .x12 = BitVec.ofNat 64 (dAddr s0 (m + 1)) := by
    rw [hrd1i (by decide), ha2_1h, bv64_add_off _ 640 _ rfl]; unfold dAddr; congr 1; omega
  rcases step_jal (regions := regions) (Prog.f_224 s1i hpc1i) hpc1i
    (by decide : pcOf 224 + signExtend21 _ = pcOf Prog.L_i256_mul)
    with ⟨s1j, hr1j, hpc1j, hm1j, hrd1j, hfr1j⟩
  have hm1j_0 : s1j.mem = s.mem :=
    hm1j.trans (hm1i.trans (hm1h.trans (hm1g.trans (hm1f.trans (hm1e.trans (hm1d.trans (hm1c.trans (hm1b.trans hm1a))))))))
  rcases spec_i256_mul hpc1j (hrd1j (by decide)) (by decide)
    (by rw [hfr1j .x10 (by decide), hfr1i .x10 (by decide), hfr1h .x10 (by decide), hfr1g .x10 (by decide),
            hfr1f .x10 (by decide), hfr1e .x10 (by decide), hfr1d .x10 (by decide), hfr1c .x10 (by decide),
            hfr1b .x10 (by decide), ha0_1a])
    (by rw [hfr1j .x11 (by decide), hfr1i .x11 (by decide), hfr1h .x11 (by decide), hfr1g .x11 (by decide),
            hfr1f .x11 (by decide), ha1_1e])
    (by rw [hfr1j .x12 (by decide), ha2_1i])
    hslot_t0 hslot_dm1 hslot_dmp1
    with ⟨s1, hr1k, hpc1, hmul1, hmo1, hcs1⟩
  have ht0_s1 : read256Int s1 (s0 + 1312) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ :=
    read256Int_mul (by rw [read256Int_of_mem_eq hm1j_0]; exact hd ⟨m - 1, by omega⟩ (by dsimp; omega))
      (by rw [read256Int_of_mem_eq hm1j_0]; exact hd ⟨m + 1, by omega⟩ (by dsimp; omega))
      hmul1 (by omega) (by omega)
  have hsregs1 : PreservesSRegs s s1 :=
    ((PreservesSRegs.refl s).step hfr1a (by decide) |>.step hfr1b (by decide)
      |>.step hfr1c (by decide) |>.step hfr1d (by decide) |>.step hfr1e (by decide)
      |>.step hfr1f (by decide) |>.step hfr1g (by decide) |>.step hfr1h (by decide)
      |>.step hfr1i (by decide) |>.step hfr1j (by decide)).trans hcs1.sregs
  have hmo1_0 : MemEqOutside s s1 (s0 + 1312) (s0 + 1344) := (MemEqOutside.of_eq hm1j_0 _ _).trans hmo1
  -- 225..233: TMP1 = nu[m][m-1]^2
  rcases step_slli (regions := regions) (Prog.f_225 s1 hpc1) hpc1 with ⟨s2a, hr2a, hpc2a, hm2a, hrd2a, hfr2a⟩
  have ht0_2a : s2a.getReg .x5 = BitVec.ofNat 64 (128 * m) := by
    rw [hrd2a (by decide), hsregs1 .x19 (by decide), hs3]; simpa [Nat.mul_comm] using bv64_shl_nat m 7 (by omega)
  rcases step_addi (regions := regions) (Prog.f_226 s2a hpc2a) hpc2a with ⟨s2b, hr2b, hpc2b, hm2b, hrd2b, hfr2b⟩
  have ht1_2b : s2b.getReg .x6 = BitVec.ofNat 64 (m - 1) := by
    rw [hrd2b (by decide), hfr2a .x19 (by decide), hsregs1 .x19 (by decide), hs3, show signExtend12 (4095#12) = (-1#64) by decide]
    have hsub : m - 1 + 1 = m := by omega
    rw [← hsub]; exact bv64_add_neg1 (m - 1)
  rcases step_slli (regions := regions) (Prog.f_227 s2b hpc2b) hpc2b with ⟨s2c, hr2c, hpc2c, hm2c, hrd2c, hfr2c⟩
  have ht1_2c : s2c.getReg .x6 = BitVec.ofNat 64 (32 * (m - 1)) := by
    rw [hrd2c (by decide), ht1_2b]; simpa [Nat.mul_comm] using bv64_shl_nat (m - 1) 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_228 s2c hpc2c) hpc2c with ⟨s2d, hr2d, hpc2d, hm2d, hrd2d, hfr2d⟩
  have ha1_2d : s2d.getReg .x11 = BitVec.ofNat 64 (128 * m + 32 * (m - 1)) := by
    rw [hrd2d (by decide), hfr2c .x5 (by decide), hfr2b .x5 (by decide), ht0_2a, ht1_2c, bv64_add_nat]
  rcases step_add (regions := regions) (Prog.f_229 s2d hpc2d) hpc2d with ⟨s2e, hr2e, hpc2e, hm2e, hrd2e, hfr2e⟩
  have hs0_2d : s2d.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr2d .x8 (by decide), hfr2c .x8 (by decide), hfr2b .x8 (by decide), hfr2a .x8 (by decide), hsregs1 .x8 (by decide), hs0]
  have ha1_2e : s2e.getReg .x11 = BitVec.ofNat 64 (s0 + 128 * m + 32 * (m - 1)) := by
    rw [hrd2e (by decide), ha1_2d, hs0_2d, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_230 s2e hpc2e) hpc2e with ⟨s2f, hr2f, hpc2f, hm2f, hrd2f, hfr2f⟩
  have ha1_2f : s2f.getReg .x11 = BitVec.ofNat 64 (nuAddr s0 m (m - 1)) := by
    rw [hrd2f (by decide), ha1_2e, bv64_add_off _ 800 _ rfl]; unfold nuAddr; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_231 s2f hpc2f) hpc2f with ⟨s2g, hr2g, hpc2g, hm2g, hrd2g, hfr2g⟩
  have ha2_2g : s2g.getReg .x12 = BitVec.ofNat 64 (nuAddr s0 m (m - 1)) := by rw [hrd2g (by decide), ha1_2f, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_232 s2g hpc2g) hpc2g with ⟨s2h, hr2h, hpc2h, hm2h, hrd2h, hfr2h⟩
  have ha0_2h : s2h.getReg .x10 = BitVec.ofNat 64 (s0 + 1344) := by
    rw [hrd2h (by decide), hfr2g .x8 (by decide), hfr2f .x8 (by decide), hfr2e .x8 (by decide), hs0_2d, bv64_add_off s0 1344 _ rfl]
  rcases step_jal (regions := regions) (Prog.f_233 s2h hpc2h) hpc2h
    (by decide : pcOf 233 + signExtend21 _ = pcOf Prog.L_i256_mul)
    with ⟨s2i, hr2i, hpc2i, hm2i, hrd2i, hfr2i⟩
  have hm2i_1 : s2i.mem = s1.mem :=
    hm2i.trans (hm2h.trans (hm2g.trans (hm2f.trans (hm2e.trans (hm2d.trans (hm2c.trans (hm2b.trans hm2a)))))))
  rcases spec_i256_mul hpc2i (hrd2i (by decide)) (by decide)
    (by rw [hfr2i .x10 (by decide), ha0_2h])
    (by rw [hfr2i .x11 (by decide), hfr2h .x11 (by decide), hfr2g .x11 (by decide), ha1_2f])
    (by rw [hfr2i .x12 (by decide), hfr2h .x12 (by decide), ha2_2g])
    hslot_t1 hslot_nu hslot_nu
    with ⟨s2, hr2j, hpc2, hmul2, hmo2, hcs2⟩
  have hnu_s2i : read256Int s2i (nuAddr s0 m (m - 1)) = barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ := by
    rw [read256Int_of_mem_eq hm2i_1, read256Int_of_memEqOutside hmo1_0 hslot_nu.hlt (Or.inl (by unfold nuAddr; omega)), hnu]
  have ht1_s2 : read256Int s2 (s0 + 1344) = barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2 := by
    rw [sq]; exact read256Int_mul hnu_s2i hnu_s2i hmul2 (by rw [← sq]; omega) (by rw [← sq]; omega)
  have hsregs2 : PreservesSRegs s s2 :=
    hsregs1.trans (((PreservesSRegs.refl s1).step hfr2a (by decide) |>.step hfr2b (by decide)
      |>.step hfr2c (by decide) |>.step hfr2d (by decide) |>.step hfr2e (by decide)
      |>.step hfr2f (by decide) |>.step hfr2g (by decide) |>.step hfr2h (by decide)
      |>.step hfr2i (by decide)).trans hcs2.sregs)
  have hmo2_1 : MemEqOutside s1 s2 (s0 + 1344) (s0 + 1376) := (MemEqOutside.of_eq hm2i_1 _ _).trans hmo2
  have ht0_s2 : read256Int s2 (s0 + 1312) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ := by
    rw [read256Int_of_memEqOutside hmo2_1 hslot_t0.hlt (Or.inl (by omega)), ht0_s1]
  -- 234..237: TMP0 = TMP0 + TMP1
  rcases step_addi (regions := regions) (Prog.f_234 s2 hpc2) hpc2 with ⟨s3a, hr3a, hpc3a, hm3a, hrd3a, hfr3a⟩
  have ha0_3a : s3a.getReg .x10 = BitVec.ofNat 64 (s0 + 1312) := by
    rw [hrd3a (by decide), hsregs2 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_235 s3a hpc3a) hpc3a with ⟨s3b, hr3b, hpc3b, hm3b, hrd3b, hfr3b⟩
  have ha1_3b : s3b.getReg .x11 = BitVec.ofNat 64 (s0 + 1312) := by
    rw [hrd3b (by decide), hfr3a .x8 (by decide), hsregs2 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_236 s3b hpc3b) hpc3b with ⟨s3c, hr3c, hpc3c, hm3c, hrd3c, hfr3c⟩
  have ha2_3c : s3c.getReg .x12 = BitVec.ofNat 64 (s0 + 1344) := by
    rw [hrd3c (by decide), hfr3b .x8 (by decide), hfr3a .x8 (by decide), hsregs2 .x8 (by decide), hs0, bv64_add_off s0 1344 _ rfl]
  rcases step_jal (regions := regions) (Prog.f_237 s3c hpc3c) hpc3c
    (by decide : pcOf 237 + signExtend21 _ = pcOf Prog.L_i256_add)
    with ⟨s3d, hr3d, hpc3d, hm3d, hrd3d, hfr3d⟩
  have hm3d_2 : s3d.mem = s2.mem := hm3d.trans (hm3c.trans (hm3b.trans hm3a))
  rcases spec_i256_add hpc3d (hrd3d (by decide)) (by decide)
    (by rw [hfr3d .x10 (by decide), hfr3c .x10 (by decide), hfr3b .x10 (by decide), ha0_3a])
    (by rw [hfr3d .x11 (by decide), hfr3c .x11 (by decide), ha1_3b])
    (by rw [hfr3d .x12 (by decide), ha2_3c])
    hslot_t0 hslot_t0 hslot_t1
    with ⟨s3, hr3e, hpc3, hadd3, hmo3, hcs3⟩
  have ht0_s3 : read256Int s3 (s0 + 1312) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ + barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2 :=
    read256Int_add (by rw [read256Int_of_mem_eq hm3d_2, ht0_s2]) (by rw [read256Int_of_mem_eq hm3d_2, ht1_s2])
      hadd3 (by omega) (by omega)
  have hsregs3 : PreservesSRegs s s3 :=
    hsregs2.trans (((PreservesSRegs.refl s2).step hfr3a (by decide) |>.step hfr3b (by decide)
      |>.step hfr3c (by decide) |>.step hfr3d (by decide)).trans hcs3.sregs)
  have hmo3_2 : MemEqOutside s2 s3 (s0 + 1312) (s0 + 1344) := (MemEqOutside.of_eq hm3d_2 _ _).trans hmo3
  -- 238..241: TMP0 = TMP0 + TMP0
  rcases step_addi (regions := regions) (Prog.f_238 s3 hpc3) hpc3 with ⟨s4a, hr4a, hpc4a, hm4a, hrd4a, hfr4a⟩
  have ha0_4a : s4a.getReg .x10 = BitVec.ofNat 64 (s0 + 1312) := by
    rw [hrd4a (by decide), hsregs3 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_239 s4a hpc4a) hpc4a with ⟨s4b, hr4b, hpc4b, hm4b, hrd4b, hfr4b⟩
  have ha1_4b : s4b.getReg .x11 = BitVec.ofNat 64 (s0 + 1312) := by rw [hrd4b (by decide), ha0_4a, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_240 s4b hpc4b) hpc4b with ⟨s4c, hr4c, hpc4c, hm4c, hrd4c, hfr4c⟩
  have ha2_4c : s4c.getReg .x12 = BitVec.ofNat 64 (s0 + 1312) := by rw [hrd4c (by decide), hfr4b .x10 (by decide), ha0_4a, bv64_add_zero]
  rcases step_jal (regions := regions) (Prog.f_241 s4c hpc4c) hpc4c
    (by decide : pcOf 241 + signExtend21 _ = pcOf Prog.L_i256_add)
    with ⟨s4d, hr4d, hpc4d, hm4d, hrd4d, hfr4d⟩
  have hm4d_3 : s4d.mem = s3.mem := hm4d.trans (hm4c.trans (hm4b.trans hm4a))
  rcases spec_i256_add hpc4d (hrd4d (by decide)) (by decide)
    (by rw [hfr4d .x10 (by decide), hfr4c .x10 (by decide), hfr4b .x10 (by decide), ha0_4a])
    (by rw [hfr4d .x11 (by decide), hfr4c .x11 (by decide), ha1_4b])
    (by rw [hfr4d .x12 (by decide), ha2_4c])
    hslot_t0 hslot_t0 hslot_t0
    with ⟨s4, hr4e, hpc4, hadd4, hmo4, hcs4⟩
  have ht0_s4 : read256Int s4 (s0 + 1312) = 2 * (barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ + barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2) := by
    have h := read256Int_add (by rw [read256Int_of_mem_eq hm4d_3, ht0_s3]) (by rw [read256Int_of_mem_eq hm4d_3, ht0_s3])
      hadd4 (by omega) (by omega)
    linarith
  have hsregs4 : PreservesSRegs s s4 :=
    hsregs3.trans (((PreservesSRegs.refl s3).step hfr4a (by decide) |>.step hfr4b (by decide)
      |>.step hfr4c (by decide) |>.step hfr4d (by decide)).trans hcs4.sregs)
  have hmo4_3 : MemEqOutside s3 s4 (s0 + 1312) (s0 + 1344) := (MemEqOutside.of_eq hm4d_3 _ _).trans hmo4
  -- 242..245: TMP0 = TMP0 + TMP0 = lhs
  rcases step_addi (regions := regions) (Prog.f_242 s4 hpc4) hpc4 with ⟨s5a, hr5a, hpc5a, hm5a, hrd5a, hfr5a⟩
  have ha0_5a : s5a.getReg .x10 = BitVec.ofNat 64 (s0 + 1312) := by
    rw [hrd5a (by decide), hsregs4 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_243 s5a hpc5a) hpc5a with ⟨s5b, hr5b, hpc5b, hm5b, hrd5b, hfr5b⟩
  have ha1_5b : s5b.getReg .x11 = BitVec.ofNat 64 (s0 + 1312) := by rw [hrd5b (by decide), ha0_5a, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_244 s5b hpc5b) hpc5b with ⟨s5c, hr5c, hpc5c, hm5c, hrd5c, hfr5c⟩
  have ha2_5c : s5c.getReg .x12 = BitVec.ofNat 64 (s0 + 1312) := by rw [hrd5c (by decide), hfr5b .x10 (by decide), ha0_5a, bv64_add_zero]
  rcases step_jal (regions := regions) (Prog.f_245 s5c hpc5c) hpc5c
    (by decide : pcOf 245 + signExtend21 _ = pcOf Prog.L_i256_add)
    with ⟨s5d, hr5d, hpc5d, hm5d, hrd5d, hfr5d⟩
  have hm5d_4 : s5d.mem = s4.mem := hm5d.trans (hm5c.trans (hm5b.trans hm5a))
  rcases spec_i256_add hpc5d (hrd5d (by decide)) (by decide)
    (by rw [hfr5d .x10 (by decide), hfr5c .x10 (by decide), hfr5b .x10 (by decide), ha0_5a])
    (by rw [hfr5d .x11 (by decide), hfr5c .x11 (by decide), ha1_5b])
    (by rw [hfr5d .x12 (by decide), ha2_5c])
    hslot_t0 hslot_t0 hslot_t0
    with ⟨s5, hr5e, hpc5, hadd5, hmo5, hcs5⟩
  have ht0_s5 : read256Int s5 (s0 + 1312) = lhs := by
    have h := read256Int_add (by rw [read256Int_of_mem_eq hm5d_4, ht0_s4]) (by rw [read256Int_of_mem_eq hm5d_4, ht0_s4])
      hadd5 (by omega) (by omega)
    dsimp [lhs]; linarith
  have hsregs5 : PreservesSRegs s s5 :=
    hsregs4.trans (((PreservesSRegs.refl s4).step hfr5a (by decide) |>.step hfr5b (by decide)
      |>.step hfr5c (by decide) |>.step hfr5d (by decide)).trans hcs5.sregs)
  have hmo5_0 : MemEqOutside s s5 (s0 + 1312) (s0 + 1376) :=
    (hmo1_0.widen le_rfl (by omega)).trans ((hmo2_1.widen (by omega) le_rfl).trans
      ((hmo3_2.widen le_rfl (by omega)).trans ((hmo4_3.widen le_rfl (by omega)).trans
        (((MemEqOutside.of_eq hm5d_4 _ _).trans hmo5).widen le_rfl (by omega)))))
  -- 246..251: TMP1 = d[m]^2
  rcases step_slli (regions := regions) (Prog.f_246 s5 hpc5) hpc5 with ⟨s6a, hr6a, hpc6a, hm6a, hrd6a, hfr6a⟩
  have ht0_6a : s6a.getReg .x5 = BitVec.ofNat 64 (32 * m) := by
    rw [hrd6a (by decide), hsregs5 .x19 (by decide), hs3]; simpa [Nat.mul_comm] using bv64_shl_nat m 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_247 s6a hpc6a) hpc6a with ⟨s6b, hr6b, hpc6b, hm6b, hrd6b, hfr6b⟩
  have ha1_6b : s6b.getReg .x11 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hrd6b (by decide), ht0_6a, hfr6a .x8 (by decide), hsregs5 .x8 (by decide), hs0, bv64_add_nat]; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_248 s6b hpc6b) hpc6b with ⟨s6c, hr6c, hpc6c, hm6c, hrd6c, hfr6c⟩
  have ha1_6c : s6c.getReg .x11 = BitVec.ofNat 64 (dAddr s0 m) := by
    rw [hrd6c (by decide), ha1_6b, bv64_add_off _ 640 _ rfl]; unfold dAddr; congr 1; omega
  rcases step_addi (regions := regions) (Prog.f_249 s6c hpc6c) hpc6c with ⟨s6d, hr6d, hpc6d, hm6d, hrd6d, hfr6d⟩
  have ha2_6d : s6d.getReg .x12 = BitVec.ofNat 64 (dAddr s0 m) := by rw [hrd6d (by decide), ha1_6c, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_250 s6d hpc6d) hpc6d with ⟨s6e, hr6e, hpc6e, hm6e, hrd6e, hfr6e⟩
  have ha0_6e : s6e.getReg .x10 = BitVec.ofNat 64 (s0 + 1344) := by
    rw [hrd6e (by decide), hfr6d .x8 (by decide), hfr6c .x8 (by decide), hfr6b .x8 (by decide),
        hfr6a .x8 (by decide), hsregs5 .x8 (by decide), hs0, bv64_add_off s0 1344 _ rfl]
  rcases step_jal (regions := regions) (Prog.f_251 s6e hpc6e) hpc6e
    (by decide : pcOf 251 + signExtend21 _ = pcOf Prog.L_i256_mul)
    with ⟨s6f, hr6f, hpc6f, hm6f, hrd6f, hfr6f⟩
  have hm6f_5 : s6f.mem = s5.mem := hm6f.trans (hm6e.trans (hm6d.trans (hm6c.trans (hm6b.trans hm6a))))
  rcases spec_i256_mul hpc6f (hrd6f (by decide)) (by decide)
    (by rw [hfr6f .x10 (by decide), ha0_6e])
    (by rw [hfr6f .x11 (by decide), hfr6e .x11 (by decide), hfr6d .x11 (by decide), ha1_6c])
    (by rw [hfr6f .x12 (by decide), hfr6e .x12 (by decide), ha2_6d])
    hslot_t1 hslot_dm hslot_dm
    with ⟨s6, hr6g, hpc6, hmul6, hmo6, hcs6⟩
  have hdm_6f : read256Int s6f (dAddr s0 m) = barD B ⟨m, by omega⟩ := by
    rw [read256Int_of_mem_eq hm6f_5, read256Int_of_memEqOutside hmo5_0 hslot_dm.hlt (Or.inl (by unfold dAddr; omega))]
    exact hd ⟨m, by omega⟩ (by dsimp; omega)
  have ht1_s6 : read256Int s6 (s0 + 1344) = barD B ⟨m, by omega⟩ ^ 2 := by
    rw [sq]; exact read256Int_mul hdm_6f hdm_6f hmul6 (by rw [← sq]; omega) (by rw [← sq]; omega)
  have hsregs6 : PreservesSRegs s s6 :=
    hsregs5.trans (((PreservesSRegs.refl s5).step hfr6a (by decide) |>.step hfr6b (by decide)
      |>.step hfr6c (by decide) |>.step hfr6d (by decide) |>.step hfr6e (by decide)
      |>.step hfr6f (by decide)).trans hcs6.sregs)
  have hmo6_5 : MemEqOutside s5 s6 (s0 + 1344) (s0 + 1376) := (MemEqOutside.of_eq hm6f_5 _ _).trans hmo6
  -- 252..255: TMP2 = TMP1 + TMP1
  rcases step_addi (regions := regions) (Prog.f_252 s6 hpc6) hpc6 with ⟨s7a, hr7a, hpc7a, hm7a, hrd7a, hfr7a⟩
  have ha0_7a : s7a.getReg .x10 = BitVec.ofNat 64 (s0 + 1376) := by
    rw [hrd7a (by decide), hsregs6 .x8 (by decide), hs0, bv64_add_off s0 1376 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_253 s7a hpc7a) hpc7a with ⟨s7b, hr7b, hpc7b, hm7b, hrd7b, hfr7b⟩
  have ha1_7b : s7b.getReg .x11 = BitVec.ofNat 64 (s0 + 1344) := by
    rw [hrd7b (by decide), hfr7a .x8 (by decide), hsregs6 .x8 (by decide), hs0, bv64_add_off s0 1344 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_254 s7b hpc7b) hpc7b with ⟨s7c, hr7c, hpc7c, hm7c, hrd7c, hfr7c⟩
  have ha2_7c : s7c.getReg .x12 = BitVec.ofNat 64 (s0 + 1344) := by rw [hrd7c (by decide), ha1_7b, bv64_add_zero]
  rcases step_jal (regions := regions) (Prog.f_255 s7c hpc7c) hpc7c
    (by decide : pcOf 255 + signExtend21 _ = pcOf Prog.L_i256_add)
    with ⟨s7d, hr7d, hpc7d, hm7d, hrd7d, hfr7d⟩
  have hm7d_6 : s7d.mem = s6.mem := hm7d.trans (hm7c.trans (hm7b.trans hm7a))
  rcases spec_i256_add hpc7d (hrd7d (by decide)) (by decide)
    (by rw [hfr7d .x10 (by decide), hfr7c .x10 (by decide), hfr7b .x10 (by decide), ha0_7a])
    (by rw [hfr7d .x11 (by decide), hfr7c .x11 (by decide), ha1_7b])
    (by rw [hfr7d .x12 (by decide), ha2_7c])
    hslot_t2 hslot_t1 hslot_t1
    with ⟨s7, hr7e, hpc7, hadd7, hmo7, hcs7⟩
  have ht2_s7 : read256Int s7 (s0 + 1376) = 2 * barD B ⟨m, by omega⟩ ^ 2 := by
    have h := read256Int_add (by rw [read256Int_of_mem_eq hm7d_6, ht1_s6]) (by rw [read256Int_of_mem_eq hm7d_6, ht1_s6])
      hadd7 (by omega) (by omega)
    linarith
  have hsregs7 : PreservesSRegs s s7 :=
    hsregs6.trans (((PreservesSRegs.refl s6).step hfr7a (by decide) |>.step hfr7b (by decide)
      |>.step hfr7c (by decide) |>.step hfr7d (by decide)).trans hcs7.sregs)
  have hmo7_6 : MemEqOutside s6 s7 (s0 + 1376) (s0 + 1408) := (MemEqOutside.of_eq hm7d_6 _ _).trans hmo7
  -- 256..259: TMP2 = TMP2 + TMP1 = rhs
  rcases step_addi (regions := regions) (Prog.f_256 s7 hpc7) hpc7 with ⟨s8a, hr8a, hpc8a, hm8a, hrd8a, hfr8a⟩
  have ha0_8a : s8a.getReg .x10 = BitVec.ofNat 64 (s0 + 1376) := by
    rw [hrd8a (by decide), hsregs7 .x8 (by decide), hs0, bv64_add_off s0 1376 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_257 s8a hpc8a) hpc8a with ⟨s8b, hr8b, hpc8b, hm8b, hrd8b, hfr8b⟩
  have ha1_8b : s8b.getReg .x11 = BitVec.ofNat 64 (s0 + 1376) := by rw [hrd8b (by decide), ha0_8a, bv64_add_zero]
  rcases step_addi (regions := regions) (Prog.f_258 s8b hpc8b) hpc8b with ⟨s8c, hr8c, hpc8c, hm8c, hrd8c, hfr8c⟩
  have ha2_8c : s8c.getReg .x12 = BitVec.ofNat 64 (s0 + 1344) := by
    rw [hrd8c (by decide), hfr8b .x8 (by decide), hfr8a .x8 (by decide), hsregs7 .x8 (by decide), hs0, bv64_add_off s0 1344 _ rfl]
  rcases step_jal (regions := regions) (Prog.f_259 s8c hpc8c) hpc8c
    (by decide : pcOf 259 + signExtend21 _ = pcOf Prog.L_i256_add)
    with ⟨s8d, hr8d, hpc8d, hm8d, hrd8d, hfr8d⟩
  have hm8d_7 : s8d.mem = s7.mem := hm8d.trans (hm8c.trans (hm8b.trans hm8a))
  rcases spec_i256_add hpc8d (hrd8d (by decide)) (by decide)
    (by rw [hfr8d .x10 (by decide), hfr8c .x10 (by decide), hfr8b .x10 (by decide), ha0_8a])
    (by rw [hfr8d .x11 (by decide), hfr8c .x11 (by decide), ha1_8b])
    (by rw [hfr8d .x12 (by decide), ha2_8c])
    hslot_t2 hslot_t2 hslot_t1
    with ⟨s8, hr8e, hpc8, hadd8, hmo8, hcs8⟩
  have ht2_s8 : read256Int s8 (s0 + 1376) = rhs := by
    have h := read256Int_add (by rw [read256Int_of_mem_eq hm8d_7, ht2_s7])
      (by rw [read256Int_of_mem_eq hm8d_7, read256Int_of_memEqOutside hmo7_6 hslot_t1.hlt (Or.inl (by omega)), ht1_s6])
      hadd8 (by omega) (by omega)
    dsimp [rhs]; linarith
  have hsregs8 : PreservesSRegs s s8 :=
    hsregs7.trans (((PreservesSRegs.refl s7).step hfr8a (by decide) |>.step hfr8b (by decide)
      |>.step hfr8c (by decide) |>.step hfr8d (by decide)).trans hcs8.sregs)
  have hmo8_5 : MemEqOutside s5 s8 (s0 + 1344) (s0 + 1408) :=
    (hmo6_5.widen le_rfl (by omega)).trans ((hmo7_6.widen (by omega) le_rfl).trans
      (((MemEqOutside.of_eq hm8d_7 _ _).trans hmo8).widen (by omega) le_rfl))
  have ht0_s8 : read256Int s8 (s0 + 1312) = lhs := by
    rw [read256Int_of_memEqOutside hmo8_5 hslot_t0.hlt (Or.inl (by omega)), ht0_s5]
  -- 260..262: a0 = i256_lt_u TMP0 TMP2
  rcases step_addi (regions := regions) (Prog.f_260 s8 hpc8) hpc8 with ⟨s9a, hr9a, hpc9a, hm9a, hrd9a, hfr9a⟩
  have ha1_9a : s9a.getReg .x11 = BitVec.ofNat 64 (s0 + 1312) := by
    rw [hrd9a (by decide), hsregs8 .x8 (by decide), hs0, bv64_add_off s0 1312 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_261 s9a hpc9a) hpc9a with ⟨s9b, hr9b, hpc9b, hm9b, hrd9b, hfr9b⟩
  have ha2_9b : s9b.getReg .x12 = BitVec.ofNat 64 (s0 + 1376) := by
    rw [hrd9b (by decide), hfr9a .x8 (by decide), hsregs8 .x8 (by decide), hs0, bv64_add_off s0 1376 _ rfl]
  rcases step_jal (regions := regions) (Prog.f_262 s9b hpc9b) hpc9b
    (by decide : pcOf 262 + signExtend21 _ = pcOf Prog.L_i256_lt_u)
    with ⟨s9c, hr9c, hpc9c, hm9c, hrd9c, hfr9c⟩
  have hm9c_8 : s9c.mem = s8.mem := hm9c.trans (hm9b.trans hm9a)
  rcases spec_i256_lt_u hpc9c (hrd9c (by decide)) (by decide)
    (by rw [hfr9c .x11 (by decide), hfr9b .x11 (by decide), ha1_9a])
    (by rw [hfr9c .x12 (by decide), ha2_9b])
    hslot_t0 hslot_t2
    with ⟨s9, hr9d, hpc9, hm9d, ha0_9, hcs9⟩
  have hlt_iff : (read256Nat s9c (s0 + 1312) < read256Nat s9c (s0 + 1376)) ↔ lhs < rhs := by
    have h1 : (read256Nat s9c (s0 + 1312) : Int) = lhs :=
      read256Nat_eq_of_read256Int_nonneg (by rw [read256Int_of_mem_eq hm9c_8, ht0_s8]) (by dsimp [lhs]; linarith)
    have h2 : (read256Nat s9c (s0 + 1376) : Int) = rhs :=
      read256Nat_eq_of_read256Int_nonneg (by rw [read256Int_of_mem_eq hm9c_8, ht2_s8]) (by dsimp [rhs]; linarith)
    omega
  have ha0_final : s9.getReg .x10 = (if lhs < rhs then 1#64 else 0#64) := by
    rw [ha0_9]; simp only [hlt_iff]
  have hrun : RunsWithin regions Prog.image s s9 470 :=
    (hr1a.thenDo hr1b |>.thenDo hr1c |>.thenDo hr1d |>.thenDo hr1e |>.thenDo hr1f |>.thenDo hr1g |>.thenDo hr1h |>.thenDo hr1i |>.thenDo hr1j |>.thenDo hr1k
      |>.thenDo hr2a |>.thenDo hr2b |>.thenDo hr2c |>.thenDo hr2d |>.thenDo hr2e |>.thenDo hr2f |>.thenDo hr2g |>.thenDo hr2h |>.thenDo hr2i |>.thenDo hr2j
      |>.thenDo hr3a |>.thenDo hr3b |>.thenDo hr3c |>.thenDo hr3d |>.thenDo hr3e
      |>.thenDo hr4a |>.thenDo hr4b |>.thenDo hr4c |>.thenDo hr4d |>.thenDo hr4e
      |>.thenDo hr5a |>.thenDo hr5b |>.thenDo hr5c |>.thenDo hr5d |>.thenDo hr5e
      |>.thenDo hr6a |>.thenDo hr6b |>.thenDo hr6c |>.thenDo hr6d |>.thenDo hr6e |>.thenDo hr6f |>.thenDo hr6g
      |>.thenDo hr7a |>.thenDo hr7b |>.thenDo hr7c |>.thenDo hr7d |>.thenDo hr7e
      |>.thenDo hr8a |>.thenDo hr8b |>.thenDo hr8c |>.thenDo hr8d |>.thenDo hr8e
      |>.thenDo hr9a |>.thenDo hr9b |>.thenDo hr9c |>.thenDo hr9d).mono (by decide)
  exact ⟨s9, hrun, hpc9,
    hsregs8.trans (((PreservesSRegs.refl s8).step hfr9a (by decide) |>.step hfr9b (by decide)
      |>.step hfr9c (by decide)).trans hcs9.sregs),
    ha0_final,
    (hmo5_0.widen le_rfl (by omega)).trans ((hmo8_5.widen (by omega) le_rfl).trans
      (MemEqOutside.of_eq (hm9d.trans hm9c_8) _ _))⟩

/-- Swap columns `m - 1` and `m` in `B` (`264..284`, 21 cycles). -/
private theorem step_col_swap {regions : MemoryRegions} {s : State} {s0 m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hm1 : 1 ≤ m) (hm : m < 4)
    (hpc : s.pc = pcOf 264)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 21 ∧
      s'.pc = pcOf 285 ∧
      PreservesSRegs s s' ∧
      BasisInMem s' s0 (colSwap B ⟨m - 1, by omega⟩ ⟨m, hm⟩) ∧
      MemEqOutside s s' s0 (s0 + 128) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot_m1 := bSlot hlay (j := m - 1) (by omega)
  have hslot_m := bSlot hlay hm
  have hne_m1m : ∀ a b : Nat, a ≤ 24 → b ≤ 24 →
      BitVec.ofNat 64 (s0 + 32 * (m - 1) + a) ≠ BitVec.ofNat 64 (s0 + 32 * m + b) := by
    intro a b ha hb h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  have hne_same : ∀ c, c < 4 → ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b →
      BitVec.ofNat 64 (s0 + 32 * c + a) ≠ BitVec.ofNat 64 (s0 + 32 * c + b) := by
    intro c hc a b ha hb hab h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  -- 264..268: t0 = s0 + 32*(m-1), t1 = s0 + 32*m
  rcases step_addi (regions := regions) (Prog.f_264 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = BitVec.ofNat 64 (m - 1) := by
    rw [hrd1 (by decide), hs3, show signExtend12 (4095#12) = (-1#64) by decide]
    have hsub : m - 1 + 1 = m := by omega
    rw [← hsub]; exact bv64_add_neg1 (m - 1)
  rcases step_slli (regions := regions) (Prog.f_265 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht0_2 : s2.getReg .x5 = BitVec.ofNat 64 (32 * (m - 1)) := by
    rw [hrd2 (by decide), ht0_1]; simpa [Nat.mul_comm] using bv64_shl_nat (m - 1) 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_266 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht0_3 : s3.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by
    rw [hrd3 (by decide), ht0_2, hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0, bv64_add_nat]; congr 1; omega
  rcases step_slli (regions := regions) (Prog.f_267 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ht1_4 : s4.getReg .x6 = BitVec.ofNat 64 (32 * m) := by
    rw [hrd4 (by decide), hfr3 .x19 (by decide), hfr2 .x19 (by decide), hfr1 .x19 (by decide), hs3]
    simpa [Nat.mul_comm] using bv64_shl_nat m 5 (by omega)
  rcases step_add (regions := regions) (Prog.f_268 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hrd5 (by decide), ht1_4, hfr4 .x8 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0, bv64_add_nat]
    congr 1; omega
  have ht0_5 : s5.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by
    rw [hfr5 .x5 (by decide), hfr4 .x5 (by decide), ht0_3]
  have hm50 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1s)))
  have hsregs5 : PreservesSRegs s s5 :=
    ((((PreservesSRegs.refl s).step hfr1 (by decide)).step hfr2 (by decide)
      |>.step hfr3 (by decide) |>.step hfr4 (by decide) |>.step hfr5 (by decide)))
  have hBm1_5 : ∀ row : Fin 4, s5.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ row) := by
    intro row; simp only [MachineState.getMem, hm50]; exact hB ⟨m - 1, by omega⟩ row
  have hBm_5 : ∀ row : Fin 4, s5.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row; simp only [MachineState.getMem, hm50]; exact hB ⟨m, hm⟩ row
  -- swap row 0 (insns 269..272, off = 0)
  rcases step_ld (Prog.f_269 s5 hpc5) hpc5
    (by rw [ht0_5, bv64_add_zero]; exact (hslot_m1.acc0).1)
    (by rw [ht0_5, bv64_add_zero]; exact (hslot_m1.acc0).2 false)
    with ⟨sw0_1, hrw0_1, hpcw0_1, hmw0_1, hrdw0_1, hfrw0_1⟩
  have ht2_w0 : sw0_1.getReg .x7 = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ ⟨0, by decide⟩) := by
    rw [hrdw0_1 (by decide), ht0_5, bv64_add_zero]; exact hBm1_5 ⟨0, by decide⟩
  rcases step_ld (Prog.f_270 sw0_1 hpcw0_1) hpcw0_1
    (by rw [hfrw0_1 .x6 (by decide), ht1_5, bv64_add_zero]; exact (hslot_m.acc0).1)
    (by rw [hfrw0_1 .x6 (by decide), ht1_5, bv64_add_zero]; exact (hslot_m.acc0).2 false)
    with ⟨sw0_2, hrw0_2, hpcw0_2, hmw0_2, hrdw0_2, hfrw0_2⟩
  have ht3_w0 : sw0_2.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨0, by decide⟩) := by
    rw [hrdw0_2 (by decide), hfrw0_1 .x6 (by decide), ht1_5, bv64_add_zero]
    simp only [MachineState.getMem, hmw0_1]; exact hBm_5 ⟨0, by decide⟩
  have ht0_w0a : sw0_2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by
    rw [hfrw0_2 .x5 (by decide), hfrw0_1 .x5 (by decide), ht0_5]
  have ht1_w0a : sw0_2.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfrw0_2 .x6 (by decide), hfrw0_1 .x6 (by decide), ht1_5]
  rcases step_sd (Prog.f_271 sw0_2 hpcw0_2) hpcw0_2
    (by rw [ht0_w0a, bv64_add_zero]; exact (hslot_m1.acc0).1)
    (by rw [ht0_w0a, bv64_add_zero]; exact (hslot_m1.acc0).2 true)
    with ⟨sw0_3, hrw0_3, hpcw0_3, hmw0_eq1, hmw0_ne1, hregw0_3⟩
  rw [ht0_w0a, bv64_add_zero, ht3_w0] at hmw0_eq1
  rw [ht0_w0a, bv64_add_zero] at hmw0_ne1
  rcases step_sd (Prog.f_272 sw0_3 hpcw0_3) hpcw0_3
    (by rw [hregw0_3, ht1_w0a, bv64_add_zero]; exact (hslot_m.acc0).1)
    (by rw [hregw0_3, ht1_w0a, bv64_add_zero]; exact (hslot_m.acc0).2 true)
    with ⟨sw0_4, hrw0_4, hpcw0_4, hmw0_eq2, hmw0_ne2, hregw0_4⟩
  rw [hregw0_3, ht1_w0a, bv64_add_zero, hregw0_3, hfrw0_2 .x7 (by decide), ht2_w0] at hmw0_eq2
  rw [hregw0_3, ht1_w0a, bv64_add_zero] at hmw0_ne2
  have hmw0_20 : sw0_2.mem = s5.mem := hmw0_2.trans hmw0_1
  have ht0_w0 : sw0_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by rw [hregw0_4, hregw0_3, ht0_w0a]
  have ht1_w0 : sw0_4.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hregw0_4, hregw0_3, ht1_w0a]
  have hsregs_w0 : PreservesSRegs s5 sw0_4 :=
    ((((PreservesSRegs.refl s5).step hfrw0_1 (by decide)).step hfrw0_2 (by decide)).of_all hregw0_3).of_all hregw0_4
  have hBm1_w0 : ∀ row : Fin 4, 0 < row.val → sw0_4.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ row) := by
    intro row hgt
    rw [hmw0_ne2 _ (hne_m1m (8 * row.val) 0 (by omega) (by decide)),
        hmw0_ne1 _ (hne_same (m - 1) (by omega) (8 * row.val) 0 (by omega) (by decide) (by omega))]
    simp only [MachineState.getMem, hmw0_20]; exact hBm1_5 row
  have hBm_w0 : ∀ row : Fin 4, 0 < row.val → sw0_4.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row hgt
    rw [hmw0_ne2 _ (hne_same m hm (8 * row.val) 0 (by omega) (by decide) (by omega)),
        hmw0_ne1 _ (Ne.symm (hne_m1m 0 (8 * row.val) (by decide) (by omega)))]
    simp only [MachineState.getMem, hmw0_20]; exact hBm_5 row
  -- swap row 1 (insns 273..276, off = 8)
  rcases step_ld (Prog.f_273 sw0_4 hpcw0_4) hpcw0_4
    (by rw [ht0_w0, bv64_add_off _ 8 _ rfl]; exact (hslot_m1.acc8).1)
    (by rw [ht0_w0, bv64_add_off _ 8 _ rfl]; exact (hslot_m1.acc8).2 false)
    with ⟨sw1_1, hrw1_1, hpcw1_1, hmw1_1, hrdw1_1, hfrw1_1⟩
  have ht2_w1 : sw1_1.getReg .x7 = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ ⟨1, by decide⟩) := by
    rw [hrdw1_1 (by decide), ht0_w0, bv64_add_off _ 8 _ rfl]; exact hBm1_w0 ⟨1, by decide⟩ (by decide)
  rcases step_ld (Prog.f_274 sw1_1 hpcw1_1) hpcw1_1
    (by rw [hfrw1_1 .x6 (by decide), ht1_w0, bv64_add_off _ 8 _ rfl]; exact (hslot_m.acc8).1)
    (by rw [hfrw1_1 .x6 (by decide), ht1_w0, bv64_add_off _ 8 _ rfl]; exact (hslot_m.acc8).2 false)
    with ⟨sw1_2, hrw1_2, hpcw1_2, hmw1_2, hrdw1_2, hfrw1_2⟩
  have ht3_w1 : sw1_2.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨1, by decide⟩) := by
    rw [hrdw1_2 (by decide), hfrw1_1 .x6 (by decide), ht1_w0, bv64_add_off _ 8 _ rfl]
    simp only [MachineState.getMem, hmw1_1]; exact hBm_w0 ⟨1, by decide⟩ (by decide)
  have ht0_w1a : sw1_2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by
    rw [hfrw1_2 .x5 (by decide), hfrw1_1 .x5 (by decide), ht0_w0]
  have ht1_w1a : sw1_2.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfrw1_2 .x6 (by decide), hfrw1_1 .x6 (by decide), ht1_w0]
  rcases step_sd (Prog.f_275 sw1_2 hpcw1_2) hpcw1_2
    (by rw [ht0_w1a, bv64_add_off _ 8 _ rfl]; exact (hslot_m1.acc8).1)
    (by rw [ht0_w1a, bv64_add_off _ 8 _ rfl]; exact (hslot_m1.acc8).2 true)
    with ⟨sw1_3, hrw1_3, hpcw1_3, hmw1_eq1, hmw1_ne1, hregw1_3⟩
  rw [ht0_w1a, bv64_add_off _ 8 _ rfl, ht3_w1] at hmw1_eq1
  rw [ht0_w1a, bv64_add_off _ 8 _ rfl] at hmw1_ne1
  rcases step_sd (Prog.f_276 sw1_3 hpcw1_3) hpcw1_3
    (by rw [hregw1_3, ht1_w1a, bv64_add_off _ 8 _ rfl]; exact (hslot_m.acc8).1)
    (by rw [hregw1_3, ht1_w1a, bv64_add_off _ 8 _ rfl]; exact (hslot_m.acc8).2 true)
    with ⟨sw1_4, hrw1_4, hpcw1_4, hmw1_eq2, hmw1_ne2, hregw1_4⟩
  rw [hregw1_3, ht1_w1a, bv64_add_off _ 8 _ rfl, hregw1_3, hfrw1_2 .x7 (by decide), ht2_w1] at hmw1_eq2
  rw [hregw1_3, ht1_w1a, bv64_add_off _ 8 _ rfl] at hmw1_ne2
  have hmw1_20 : sw1_2.mem = sw0_4.mem := hmw1_2.trans hmw1_1
  have ht0_w1 : sw1_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by rw [hregw1_4, hregw1_3, ht0_w1a]
  have ht1_w1 : sw1_4.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hregw1_4, hregw1_3, ht1_w1a]
  have hsregs_w1 : PreservesSRegs sw0_4 sw1_4 :=
    ((((PreservesSRegs.refl sw0_4).step hfrw1_1 (by decide)).step hfrw1_2 (by decide)).of_all hregw1_3).of_all hregw1_4
  have hBm1_w1 : ∀ row : Fin 4, 1 < row.val → sw1_4.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ row) := by
    intro row hgt
    rw [hmw1_ne2 _ (hne_m1m (8 * row.val) 8 (by omega) (by decide)),
        hmw1_ne1 _ (hne_same (m - 1) (by omega) (8 * row.val) 8 (by omega) (by decide) (by omega))]
    simp only [MachineState.getMem, hmw1_20]; exact hBm1_w0 row (by omega)
  have hBm_w1 : ∀ row : Fin 4, 1 < row.val → sw1_4.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row hgt
    rw [hmw1_ne2 _ (hne_same m hm (8 * row.val) 8 (by omega) (by decide) (by omega)),
        hmw1_ne1 _ (Ne.symm (hne_m1m 8 (8 * row.val) (by decide) (by omega)))]
    simp only [MachineState.getMem, hmw1_20]; exact hBm_w0 row (by omega)
  -- swap row 2 (insns 277..280, off = 16)
  rcases step_ld (Prog.f_277 sw1_4 hpcw1_4) hpcw1_4
    (by rw [ht0_w1, bv64_add_off _ 16 _ rfl]; exact (hslot_m1.acc16).1)
    (by rw [ht0_w1, bv64_add_off _ 16 _ rfl]; exact (hslot_m1.acc16).2 false)
    with ⟨sw2_1, hrw2_1, hpcw2_1, hmw2_1, hrdw2_1, hfrw2_1⟩
  have ht2_w2 : sw2_1.getReg .x7 = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ ⟨2, by decide⟩) := by
    rw [hrdw2_1 (by decide), ht0_w1, bv64_add_off _ 16 _ rfl]; exact hBm1_w1 ⟨2, by decide⟩ (by decide)
  rcases step_ld (Prog.f_278 sw2_1 hpcw2_1) hpcw2_1
    (by rw [hfrw2_1 .x6 (by decide), ht1_w1, bv64_add_off _ 16 _ rfl]; exact (hslot_m.acc16).1)
    (by rw [hfrw2_1 .x6 (by decide), ht1_w1, bv64_add_off _ 16 _ rfl]; exact (hslot_m.acc16).2 false)
    with ⟨sw2_2, hrw2_2, hpcw2_2, hmw2_2, hrdw2_2, hfrw2_2⟩
  have ht3_w2 : sw2_2.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨2, by decide⟩) := by
    rw [hrdw2_2 (by decide), hfrw2_1 .x6 (by decide), ht1_w1, bv64_add_off _ 16 _ rfl]
    simp only [MachineState.getMem, hmw2_1]; exact hBm_w1 ⟨2, by decide⟩ (by decide)
  have ht0_w2a : sw2_2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by
    rw [hfrw2_2 .x5 (by decide), hfrw2_1 .x5 (by decide), ht0_w1]
  have ht1_w2a : sw2_2.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfrw2_2 .x6 (by decide), hfrw2_1 .x6 (by decide), ht1_w1]
  rcases step_sd (Prog.f_279 sw2_2 hpcw2_2) hpcw2_2
    (by rw [ht0_w2a, bv64_add_off _ 16 _ rfl]; exact (hslot_m1.acc16).1)
    (by rw [ht0_w2a, bv64_add_off _ 16 _ rfl]; exact (hslot_m1.acc16).2 true)
    with ⟨sw2_3, hrw2_3, hpcw2_3, hmw2_eq1, hmw2_ne1, hregw2_3⟩
  rw [ht0_w2a, bv64_add_off _ 16 _ rfl, ht3_w2] at hmw2_eq1
  rw [ht0_w2a, bv64_add_off _ 16 _ rfl] at hmw2_ne1
  rcases step_sd (Prog.f_280 sw2_3 hpcw2_3) hpcw2_3
    (by rw [hregw2_3, ht1_w2a, bv64_add_off _ 16 _ rfl]; exact (hslot_m.acc16).1)
    (by rw [hregw2_3, ht1_w2a, bv64_add_off _ 16 _ rfl]; exact (hslot_m.acc16).2 true)
    with ⟨sw2_4, hrw2_4, hpcw2_4, hmw2_eq2, hmw2_ne2, hregw2_4⟩
  rw [hregw2_3, ht1_w2a, bv64_add_off _ 16 _ rfl, hregw2_3, hfrw2_2 .x7 (by decide), ht2_w2] at hmw2_eq2
  rw [hregw2_3, ht1_w2a, bv64_add_off _ 16 _ rfl] at hmw2_ne2
  have hmw2_20 : sw2_2.mem = sw1_4.mem := hmw2_2.trans hmw2_1
  have ht0_w2 : sw2_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by rw [hregw2_4, hregw2_3, ht0_w2a]
  have ht1_w2 : sw2_4.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hregw2_4, hregw2_3, ht1_w2a]
  have hsregs_w2 : PreservesSRegs sw1_4 sw2_4 :=
    ((((PreservesSRegs.refl sw1_4).step hfrw2_1 (by decide)).step hfrw2_2 (by decide)).of_all hregw2_3).of_all hregw2_4
  have hBm1_w2 : ∀ row : Fin 4, 2 < row.val → sw2_4.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ row) := by
    intro row hgt
    rw [hmw2_ne2 _ (hne_m1m (8 * row.val) 16 (by omega) (by decide)),
        hmw2_ne1 _ (hne_same (m - 1) (by omega) (8 * row.val) 16 (by omega) (by decide) (by omega))]
    simp only [MachineState.getMem, hmw2_20]; exact hBm1_w1 row (by omega)
  have hBm_w2 : ∀ row : Fin 4, 2 < row.val → sw2_4.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row hgt
    rw [hmw2_ne2 _ (hne_same m hm (8 * row.val) 16 (by omega) (by decide) (by omega)),
        hmw2_ne1 _ (Ne.symm (hne_m1m 16 (8 * row.val) (by decide) (by omega)))]
    simp only [MachineState.getMem, hmw2_20]; exact hBm_w1 row (by omega)
  -- swap row 3 (insns 281..284, off = 24)
  rcases step_ld (Prog.f_281 sw2_4 hpcw2_4) hpcw2_4
    (by rw [ht0_w2, bv64_add_off _ 24 _ rfl]; exact (hslot_m1.acc24).1)
    (by rw [ht0_w2, bv64_add_off _ 24 _ rfl]; exact (hslot_m1.acc24).2 false)
    with ⟨sw3_1, hrw3_1, hpcw3_1, hmw3_1, hrdw3_1, hfrw3_1⟩
  have ht2_w3 : sw3_1.getReg .x7 = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ ⟨3, by decide⟩) := by
    rw [hrdw3_1 (by decide), ht0_w2, bv64_add_off _ 24 _ rfl]; exact hBm1_w2 ⟨3, by decide⟩ (by decide)
  rcases step_ld (Prog.f_282 sw3_1 hpcw3_1) hpcw3_1
    (by rw [hfrw3_1 .x6 (by decide), ht1_w2, bv64_add_off _ 24 _ rfl]; exact (hslot_m.acc24).1)
    (by rw [hfrw3_1 .x6 (by decide), ht1_w2, bv64_add_off _ 24 _ rfl]; exact (hslot_m.acc24).2 false)
    with ⟨sw3_2, hrw3_2, hpcw3_2, hmw3_2, hrdw3_2, hfrw3_2⟩
  have ht3_w3 : sw3_2.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨3, by decide⟩) := by
    rw [hrdw3_2 (by decide), hfrw3_1 .x6 (by decide), ht1_w2, bv64_add_off _ 24 _ rfl]
    simp only [MachineState.getMem, hmw3_1]; exact hBm_w2 ⟨3, by decide⟩ (by decide)
  have ht0_w3a : sw3_2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by
    rw [hfrw3_2 .x5 (by decide), hfrw3_1 .x5 (by decide), ht0_w2]
  have ht1_w3a : sw3_2.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfrw3_2 .x6 (by decide), hfrw3_1 .x6 (by decide), ht1_w2]
  rcases step_sd (Prog.f_283 sw3_2 hpcw3_2) hpcw3_2
    (by rw [ht0_w3a, bv64_add_off _ 24 _ rfl]; exact (hslot_m1.acc24).1)
    (by rw [ht0_w3a, bv64_add_off _ 24 _ rfl]; exact (hslot_m1.acc24).2 true)
    with ⟨sw3_3, hrw3_3, hpcw3_3, hmw3_eq1, hmw3_ne1, hregw3_3⟩
  rw [ht0_w3a, bv64_add_off _ 24 _ rfl, ht3_w3] at hmw3_eq1
  rw [ht0_w3a, bv64_add_off _ 24 _ rfl] at hmw3_ne1
  rcases step_sd (Prog.f_284 sw3_3 hpcw3_3) hpcw3_3
    (by rw [hregw3_3, ht1_w3a, bv64_add_off _ 24 _ rfl]; exact (hslot_m.acc24).1)
    (by rw [hregw3_3, ht1_w3a, bv64_add_off _ 24 _ rfl]; exact (hslot_m.acc24).2 true)
    with ⟨sw3_4, hrw3_4, hpcw3_4, hmw3_eq2, hmw3_ne2, hregw3_4⟩
  rw [hregw3_3, ht1_w3a, bv64_add_off _ 24 _ rfl, hregw3_3, hfrw3_2 .x7 (by decide), ht2_w3] at hmw3_eq2
  rw [hregw3_3, ht1_w3a, bv64_add_off _ 24 _ rfl] at hmw3_ne2
  have hmw3_20 : sw3_2.mem = sw2_4.mem := hmw3_2.trans hmw3_1
  have ht0_w3 : sw3_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1)) := by rw [hregw3_4, hregw3_3, ht0_w3a]
  have ht1_w3 : sw3_4.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hregw3_4, hregw3_3, ht1_w3a]
  have hsregs_w3 : PreservesSRegs sw2_4 sw3_4 :=
    ((((PreservesSRegs.refl sw2_4).step hfrw3_1 (by decide)).step hfrw3_2 (by decide)).of_all hregw3_3).of_all hregw3_4
  have hBm1_w3 : ∀ row : Fin 4, 3 < row.val → sw3_4.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ row) := by
    intro row hgt
    rw [hmw3_ne2 _ (hne_m1m (8 * row.val) 24 (by omega) (by decide)),
        hmw3_ne1 _ (hne_same (m - 1) (by omega) (8 * row.val) 24 (by omega) (by decide) (by omega))]
    simp only [MachineState.getMem, hmw3_20]; exact hBm1_w2 row (by omega)
  have hBm_w3 : ∀ row : Fin 4, 3 < row.val → sw3_4.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row) := by
    intro row hgt
    rw [hmw3_ne2 _ (hne_same m hm (8 * row.val) 24 (by omega) (by decide) (by omega)),
        hmw3_ne1 _ (Ne.symm (hne_m1m 24 (8 * row.val) (by decide) (by omega)))]
    simp only [MachineState.getMem, hmw3_20]; exact hBm_w2 row (by omega)
  have hrun : RunsWithin regions Prog.image s sw3_4 21 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5
      |>.thenDo hrw0_1 |>.thenDo hrw0_2 |>.thenDo hrw0_3 |>.thenDo hrw0_4
      |>.thenDo hrw1_1 |>.thenDo hrw1_2 |>.thenDo hrw1_3 |>.thenDo hrw1_4
      |>.thenDo hrw2_1 |>.thenDo hrw2_2 |>.thenDo hrw2_3 |>.thenDo hrw2_4
      |>.thenDo hrw3_1 |>.thenDo hrw3_2 |>.thenDo hrw3_3 |>.thenDo hrw3_4).mono (by decide)
  have hmem_out : ∀ a : Word,
      (a.toNat < s0 + 32 * (m - 1) ∨ s0 + 32 * (m - 1) + 32 ≤ a.toNat) →
      (a.toNat < s0 + 32 * m ∨ s0 + 32 * m + 32 ≤ a.toNat) →
      sw3_4.getMem a = s.getMem a := by
    intro a h1 h2
    have hna : ∀ c, c < 4 → (a.toNat < s0 + 32 * c ∨ s0 + 32 * c + 32 ≤ a.toNat) →
        ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (s0 + 32 * c + d) := by
      intro c hc hc_out d hd h; subst h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at hc_out; omega
    have hna0 : ∀ c, c < 4 → (a.toNat < s0 + 32 * c ∨ s0 + 32 * c + 32 ≤ a.toNat) →
        a ≠ BitVec.ofNat 64 (s0 + 32 * c) := by
      intro c hc hc_out h; subst h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at hc_out; omega
    rw [hmw3_ne2 a (hna m hm h2 24 (by omega)), hmw3_ne1 a (hna (m - 1) (by omega) h1 24 (by omega))]
    simp only [MachineState.getMem, hmw3_20]; change sw2_4.getMem a = _
    rw [hmw2_ne2 a (hna m hm h2 16 (by omega)), hmw2_ne1 a (hna (m - 1) (by omega) h1 16 (by omega))]
    simp only [MachineState.getMem, hmw2_20]; change sw1_4.getMem a = _
    rw [hmw1_ne2 a (hna m hm h2 8 (by omega)), hmw1_ne1 a (hna (m - 1) (by omega) h1 8 (by omega))]
    simp only [MachineState.getMem, hmw1_20]; change sw0_4.getMem a = _
    rw [hmw0_ne2 a (hna0 m hm h2), hmw0_ne1 a (hna0 (m - 1) (by omega) h1)]
    simp only [MachineState.getMem, hmw0_20, hm50]
  refine ⟨sw3_4, hrun, hpcw3_4,
    (((hsregs5.trans hsregs_w0).trans hsregs_w1).trans hsregs_w2).trans hsregs_w3, ?_,
    fun a ha => hmem_out a (by omega) (by omega)⟩
  intro c row
  unfold colSwap
  by_cases hc1 : c = ⟨m - 1, by omega⟩
  · subst hc1; simp only [↓reduceIte]
    fin_cases row <;> dsimp
    · rw [hmw3_ne2 _ (by simpa using hne_m1m 0 24 (by omega) (by omega)), hmw3_ne1 _ (by simpa using hne_same (m - 1) (by omega) 0 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw3_20]; change sw2_4.getMem _ = _
      rw [hmw2_ne2 _ (by simpa using hne_m1m 0 16 (by omega) (by omega)), hmw2_ne1 _ (by simpa using hne_same (m - 1) (by omega) 0 16 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw2_20]; change sw1_4.getMem _ = _
      rw [hmw1_ne2 _ (by simpa using hne_m1m 0 8 (by omega) (by omega)), hmw1_ne1 _ (by simpa using hne_same (m - 1) (by omega) 0 8 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw1_20]; change sw0_4.getMem _ = _
      rw [hmw0_ne2 _ (by simpa using hne_m1m 0 0 (by omega) (by omega))]; simpa using hmw0_eq1
    · rw [hmw3_ne2 _ (hne_m1m 8 24 (by omega) (by omega)), hmw3_ne1 _ (hne_same (m - 1) (by omega) 8 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw3_20]; change sw2_4.getMem _ = _
      rw [hmw2_ne2 _ (hne_m1m 8 16 (by omega) (by omega)), hmw2_ne1 _ (hne_same (m - 1) (by omega) 8 16 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw2_20]; change sw1_4.getMem _ = _
      rw [hmw1_ne2 _ (hne_m1m 8 8 (by omega) (by omega))]; exact hmw1_eq1
    · rw [hmw3_ne2 _ (hne_m1m 16 24 (by omega) (by omega)), hmw3_ne1 _ (hne_same (m - 1) (by omega) 16 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw3_20]; change sw2_4.getMem _ = _
      rw [hmw2_ne2 _ (hne_m1m 16 16 (by omega) (by omega))]; exact hmw2_eq1
    · rw [hmw3_ne2 _ (hne_m1m 24 24 (by omega) (by omega))]; exact hmw3_eq1
  · by_cases hc2 : c = ⟨m, hm⟩
    · subst hc2; simp only [hc1, ↓reduceIte]
      fin_cases row <;> dsimp
      · rw [hmw3_ne2 _ (by simpa using hne_same m hm 0 24 (by omega) (by omega) (by omega)), hmw3_ne1 _ (by simpa using Ne.symm (hne_m1m 24 0 (by omega) (by omega)))]
        simp only [MachineState.getMem, hmw3_20]; change sw2_4.getMem _ = _
        rw [hmw2_ne2 _ (by simpa using hne_same m hm 0 16 (by omega) (by omega) (by omega)), hmw2_ne1 _ (by simpa using Ne.symm (hne_m1m 16 0 (by omega) (by omega)))]
        simp only [MachineState.getMem, hmw2_20]; change sw1_4.getMem _ = _
        rw [hmw1_ne2 _ (by simpa using hne_same m hm 0 8 (by omega) (by omega) (by omega)), hmw1_ne1 _ (by simpa using Ne.symm (hne_m1m 8 0 (by omega) (by omega)))]
        simp only [MachineState.getMem, hmw1_20]; change sw0_4.getMem _ = _
        simpa using hmw0_eq2
      · rw [hmw3_ne2 _ (hne_same m hm 8 24 (by omega) (by omega) (by omega)), hmw3_ne1 _ (Ne.symm (hne_m1m 24 8 (by omega) (by omega)))]
        simp only [MachineState.getMem, hmw3_20]; change sw2_4.getMem _ = _
        rw [hmw2_ne2 _ (hne_same m hm 8 16 (by omega) (by omega) (by omega)), hmw2_ne1 _ (Ne.symm (hne_m1m 16 8 (by omega) (by omega)))]
        simp only [MachineState.getMem, hmw2_20]; change sw1_4.getMem _ = _
        exact hmw1_eq2
      · rw [hmw3_ne2 _ (hne_same m hm 16 24 (by omega) (by omega) (by omega)), hmw3_ne1 _ (Ne.symm (hne_m1m 24 16 (by omega) (by omega)))]
        simp only [MachineState.getMem, hmw3_20]; change sw2_4.getMem _ = _
        exact hmw2_eq2
      · exact hmw3_eq2
    · simp only [hc1, hc2, ↓reduceIte]
      have hne1 : c.val ≠ m - 1 := fun h => hc1 (Fin.ext h)
      have hne2 : c.val ≠ m := fun h => hc2 (Fin.ext h)
      have hto : (BitVec.ofNat 64 (s0 + 32 * c.val + 8 * row.val)).toNat = s0 + 32 * c.val + 8 * row.val := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]
      rw [hmem_out _ (by rw [hto]; by_cases hlt : c.val < m - 1 <;> omega) (by rw [hto]; by_cases hlt : c.val < m <;> omega)]
      exact hB c row

/-! ## LLL Loop Invariant & Full Outer Loop Proof (`21..291`) -/

/-- Full LLL loop invariant at `pcOf 21` (`lll_loop`). -/
structure LLLInv {k : Nat} (hk4 : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int) (s0 : Nat) (P0 : Int)
    (s : State) (B : Mat4) (m swaps : Nat) : Prop where
  hm1 : 1 ≤ m
  hmk : m ≤ k
  hB : BasisInMem s s0 B
  hd0 : read256Int s (dAddr s0 0) = 1
  hlat : ColumnsInLattice hk4 basis B
  hpad : RowPadded k B
  hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0
  hdet : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2
  hgso : GsoBounded k (2 ^ 36) B
  hlll : IsLLLPrefix m B
  hnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37
  hswaps : swaps ≤ 521
  hdecay : (4 : Int) ^ swaps * lllPotential k B ≤ (3 : Int) ^ swaps * P0

/-- One iteration of `lll_loop` when `m < k` (`21 -> 21`, ≤ 90510 cycles), decreasing `2 * (521 - swaps) + (k - m)`. -/
private theorem step_lll_iter {regions : MemoryRegions} {s : State}
    {s0 k outBase m swaps : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4} {P0 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hbdet : basis.det ≠ 0) (hP0 : P0 ≤ 2 ^ 216)
    (hinv : LLLInv hk4 basis s0 P0 s B m swaps) (hmk : m < k)
    (hpc : s.pc = pcOf 21)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m) :
    ∃ s' B' m' swaps', RunsWithin regions Prog.image s s' 90560 ∧
      s'.pc = pcOf 21 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m' ∧
      LLLInv hk4 basis s0 P0 s' B' m' swaps' ∧
      2 * (521 - swaps') + (k - m') < 2 * (521 - swaps) + (k - m) ∧
      MemEqOutside s s' s0 (s0 + 1536) := by
  have hm1 := hinv.hm1
  have hm4 : m < 4 := by omega
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by
    intro h; have hd := hinv.hdet; rw [h] at hd; exact hbdet (by nlinarith)
  -- 21: bge s3, s1, lll_done (false since m < k)
  have hlt_mk : BitVec.slt (s.getReg .x19) (s.getReg .x9) = true := by
    rw [hs3, hs1, bv64_slt_ofNat_iff m k (by omega) (by omega)]; simp [hmk]
  rcases step_bge_false (regions := regions) (Prog.f_21 s hpc) hpc hlt_mk with ⟨s1, hr1, hpc1, hm1s, hreg1⟩
  -- Stage 1: Gram (22..57, ≤ 600)
  rcases spec_gram hlay (by omega) hk4 hinv.hnorm hpc1
    (by rw [hreg1, hs0]) (by rw [hreg1, hs1]) (by rw [hreg1, hs2]) (by rw [hreg1, hs3])
    (fun c row => by simp only [MachineState.getMem, hm1s]; exact hinv.hB c row)
    with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hM2, hmo2⟩
  have hmo2_s : MemEqOutside s s2 (s0 + 128) (s0 + 640) := (MemEqOutside.of_eq hm1s _ _).trans hmo2
  have hd0_2 : read256Int s2 (dAddr s0 0) = 1 := by
    rw [read256Int_of_memEqOutside hmo2_s (dSlot hlay (p := 0) (by decide)).hlt (Or.inr (by unfold dAddr; omega)), hinv.hd0]
  -- Stage 2: Bareiss (57..139, ≤ 52000)
  rcases spec_bareiss hlay hk2 hk4 hinv.hpad hdet_ne hinv.hgso hinv.hnorm hpc2
    hs0_2 hs1_2 hs2_2 hs3_2 hM2 hd0_2
    with ⟨s3, hr3, hpc3, hs0_3, hs1_3, hs2_3, hs3_3, hd3, hnu3, hmo3⟩
  have hmo3_s : MemEqOutside s s3 (s0 + 128) (s0 + 1464) :=
    (hmo2_s.widen le_rfl (by omega)).trans hmo3
  have hB3 : BasisInMem s3 s0 B := basisInMem_of_memEqOutside hlay hinv.hB hmo3_s le_rfl
  -- Stage 3: Size-reduction (139..215, ≤ 37400)
  rcases spec_size_reduce hlay hk4 hinv.hm1 hmk hinv.hlat hinv.hpad hinv.hzero hinv.hdet hbdet
    hinv.hgso hinv.hlll hinv.hnorm hpc3 hs0_3 hs1_3 hs2_3 hs3_3 hB3 hd3
    (fun i l hli him => hnu3 i l hli (by omega))
    with ⟨s4, B1, hr4, hpc4, hs0_4, hs1_4, hs2_4, hs3_4, hB4, hd4, hnu4, hsr4, hlat4, hpad4, hzero4, hdet4, hgso4, hlll4, hpot4, hnorm4, hmo4⟩
  have hdet4_ne : (extractBasis hk4 B1).det ≠ 0 := by intro h; rw [h] at hdet4; exact hbdet (by nlinarith)
  have hsr_m1 : |2 * barNu B1 ⟨m, hm4⟩ ⟨m - 1, by omega⟩| ≤ barD B1 ⟨m, by omega⟩ := by
    have h := hsr4 ⟨m - 1, by omega⟩ (by dsimp; omega)
    have hidx : (⟨(⟨m - 1, by omega⟩ : Fin 4).val + 1, by omega⟩ : Fin 5) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hidx] at h
  -- Stage 4a: Lovász comparison (215..263, ≤ 465)
  rcases step_lovasz_cmp hlay hk4 hinv.hm1 hmk hpad4 hdet4_ne hgso4 hsr_m1 hpc4 hs0_4 hs3_4 hd4
    (hnu4 ⟨m, hm4⟩ ⟨m - 1, by omega⟩ (by dsimp; omega) le_rfl)
    with ⟨s5, hr5, hpc5, hsregs5, ha0_5, hmo5⟩
  have hmo5_s : MemEqOutside s s5 s0 (s0 + 1536) :=
    (hmo3_s.widen (by omega) (by omega)).trans (hmo4.trans (hmo5.widen (by omega) (by omega)))
  have hB5 : BasisInMem s5 s0 B1 := basisInMem_of_memEqOutside hlay hB4 hmo5 (by omega)
  have hd0_5 : read256Int s5 (dAddr s0 0) = 1 := by
    rw [read256Int_of_memEqOutside hmo5 (dSlot hlay (p := 0) (by decide)).hlt (Or.inl (by unfold dAddr; omega))]
    exact hd4 0 (Nat.zero_le _)
  -- Stage 4b: Branch at 263 (Lovász passes vs Lovász fails & swap)
  set lhs := 4 * (barD B1 ⟨m - 1, by omega⟩ * barD B1 ⟨m + 1, by omega⟩ + barNu B1 ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2)
  set rhs := 3 * barD B1 ⟨m, by omega⟩ ^ 2
  by_cases hfail : lhs < rhs
  · -- Lovász fails: swap columns m-1, m!
    have hne0 : s5.getReg .x10 ≠ s5.getReg .x0 := by
      rw [ha0_5, if_pos hfail, getReg_x0]; decide
    rcases step_beq_false (regions := regions) (Prog.f_263 s5 hpc5) hpc5 hne0 with ⟨s6, hr6, hpc6, hm6, hreg6⟩
    rcases step_col_swap hlay hinv.hm1 hm4 hpc6
      (by rw [hreg6, hsregs5 .x8 (by decide), hs0_4])
      (by rw [hreg6, hsregs5 .x19 (by decide), hs3_4])
      (fun c row => by simp only [MachineState.getMem, hm6]; exact hB5 c row)
      with ⟨s7, hr7, hpc7, hsregs7, hB7, hmo7⟩
    set B2 := colSwap B1 ⟨m - 1, by omega⟩ ⟨m, hm4⟩
    -- 285..288: m' = if m = 1 then 1 else m - 1, jump to 21
    rcases step_addi (regions := regions) (Prog.f_285 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    have ht0_8 : s8.getReg .x5 = BitVec.ofNat 64 1 := by rw [hrd8 (by decide), getReg_x0]; rfl
    have hs3_8 : s8.getReg .x19 = BitVec.ofNat 64 m := by
      rw [hfr8 .x19 (by decide), hsregs7 .x19 (by decide), hreg6, hsregs5 .x19 (by decide), hs3_4]
    have hto21 : ∃ s9, RunsWithin regions Prog.image s8 s9 3 ∧ s9.pc = pcOf 21 ∧ s9.mem = s8.mem ∧
        s9.getReg .x8 = BitVec.ofNat 64 s0 ∧ s9.getReg .x9 = BitVec.ofNat 64 k ∧
        s9.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s9.getReg .x19 = BitVec.ofNat 64 (if m = 1 then 1 else m - 1) := by
      by_cases hm_eq : m = 1
      · rcases step_beq_true (regions := regions) (target := 21) (Prog.f_286 s8 hpc8) hpc8
          (by rw [hs3_8, ht0_8, hm_eq]) (by decide)
          with ⟨s9, hr9, hpc9, hm9, hreg9⟩
        exact ⟨s9, hr9.mono (by decide), hpc9, hm9,
          by rw [hreg9, hfr8 .x8 (by decide), hsregs7 .x8 (by decide), hreg6, hsregs5 .x8 (by decide), hs0_4],
          by rw [hreg9, hfr8 .x9 (by decide), hsregs7 .x9 (by decide), hreg6, hsregs5 .x9 (by decide), hs1_4],
          by rw [hreg9, hfr8 .x18 (by decide), hsregs7 .x18 (by decide), hreg6, hsregs5 .x18 (by decide), hs2_4],
          by rw [hreg9, hs3_8, hm_eq]; simp⟩
      · have hne1 : s8.getReg .x19 ≠ s8.getReg .x5 := by
          rw [hs3_8, ht0_8]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
        rcases step_beq_false (regions := regions) (Prog.f_286 s8 hpc8) hpc8 hne1 with ⟨s8b, hr8b, hpc8b, hm8b, hreg8b⟩
        rcases step_addi (regions := regions) (Prog.f_287 s8b hpc8b) hpc8b with ⟨s8c, hr8c, hpc8c, hm8c, hrd8c, hfr8c⟩
        rcases step_jal (regions := regions) (Prog.f_288 s8c hpc8c) hpc8c
          (by decide : pcOf 288 + signExtend21 _ = pcOf 21)
          with ⟨s9, hr9, hpc9, hm9, _, hfr9⟩
        have hs3_9 : s9.getReg .x19 = BitVec.ofNat 64 (if m = 1 then 1 else m - 1) := by
          simp only [hm_eq, ↓reduceIte]
          rw [hfr9 .x19 (by decide), hrd8c (by decide), hreg8b, hs3_8, show signExtend12 (4095#12) = (-1#64) by decide]
          have hsub : m - 1 + 1 = m := by omega
          rw [← hsub]; exact bv64_add_neg1 (m - 1)
        exact ⟨s9, (hr8b.thenDo hr8c |>.thenDo hr9).mono (by decide), hpc9, hm9.trans (hm8c.trans hm8b),
          by rw [hfr9 .x8 (by decide), hfr8c .x8 (by decide), hreg8b, hfr8 .x8 (by decide), hsregs7 .x8 (by decide), hreg6, hsregs5 .x8 (by decide), hs0_4],
          by rw [hfr9 .x9 (by decide), hfr8c .x9 (by decide), hreg8b, hfr8 .x9 (by decide), hsregs7 .x9 (by decide), hreg6, hsregs5 .x9 (by decide), hs1_4],
          by rw [hfr9 .x18 (by decide), hfr8c .x18 (by decide), hreg8b, hfr8 .x18 (by decide), hsregs7 .x18 (by decide), hreg6, hsregs5 .x18 (by decide), hs2_4],
          hs3_9⟩
    rcases hto21 with ⟨s9, hr9, hpc9, hm9, hs0_9, hs1_9, hs2_9, hs3_9⟩
    -- Prove LLLInv for (s9, B2, m', swaps + 1)
    have hlat2 : ColumnsInLattice hk4 basis B2 :=
      columnsInLattice_colSwap hk4 basis B1 hlat4 ⟨m - 1, by omega⟩ ⟨m, hm4⟩ (by dsimp; omega) hmk
    have hpad2 : RowPadded k B2 :=
      rowPadded_colSwap B1 hpad4 ⟨m - 1, by omega⟩ ⟨m, hm4⟩ (by dsimp; omega) hmk
    have hzero2 : ∀ c : Fin 4, k ≤ c.val → ∀ r, B2 c r = 0 := by
      intro c hc r; unfold B2 colSwap
      have hne1 : c ≠ ⟨m - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : c ≠ ⟨m, hm4⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne1, hne2, ↓reduceIte]; exact hzero4 c hc r
    have hdet2 : (extractBasis hk4 B2).det ^ 2 = basis.det ^ 2 := by
      rw [det_colSwap hk4 B1 ⟨m - 1, by omega⟩ ⟨m, hm4⟩ (by dsimp; omega) hmk
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega), neg_sq]; exact hdet4
    have hdet2_ne : (extractBasis hk4 B2).det ≠ 0 := by intro h; rw [h] at hdet2; exact hbdet (by nlinarith)
    have hdm_dec : barD B2 ⟨m, by omega⟩ < barD B1 ⟨m, by omega⟩ := by
      have hsw := barD_colSwap_at B1 ⟨m, hm4⟩ hinv.hm1
      have hdm_pos := barD_pos (by omega) hk4 B1 hpad4 hdet4_ne ⟨m, by omega⟩ (by dsimp; omega)
      change barD B1 ⟨m, by omega⟩ * barD B2 ⟨m, by omega⟩ = _ at hsw
      nlinarith [hsw, hfail, hdm_pos]
    have hgso2 : GsoBounded k (2 ^ 36) B2 :=
      gsoBounded_colSwap (by omega) hk4 (2 ^ 36) B1 hpad4 hdet4_ne hgso4 ⟨m, hm4⟩ hinv.hm1 hmk hdm_dec
    have hpot_dec : 4 * lllPotential k B2 < 3 * lllPotential k B1 :=
      lllPotential_colSwap (by omega) hk4 B1 hpad4 hdet4_ne ⟨m, hm4⟩ hinv.hm1 hmk hfail
    have hdecay2 : (4 : Int) ^ (swaps + 1) * lllPotential k B2 ≤ (3 : Int) ^ (swaps + 1) * P0 := by
      have hprev : (4 : Int) ^ swaps * lllPotential k B1 ≤ (3 : Int) ^ swaps * P0 := by
        rw [hpot4]; exact hinv.hdecay
      have h4p : (0 : Int) < 4 ^ swaps := by positivity
      have h1 : (4 : Int) ^ swaps * (4 * lllPotential k B2) ≤ (4 : Int) ^ swaps * (3 * lllPotential k B1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hpot_dec) (le_of_lt h4p)
      rw [pow_succ, pow_succ]; linarith
    have hswaps2 : swaps + 1 ≤ 521 :=
      max_swaps_521 hP0 (lllPotential_pos (by omega) hk4 B2 hpad2 hdet2_ne) hdecay2
    have hnorm2 : ∀ c : Fin 4, c.val < k → normSq4 (B2 c) ≤ 2 ^ 37 := by
      intro c hck; unfold B2 colSwap
      by_cases hc1 : c = ⟨m - 1, by omega⟩
      · simp only [hc1, ↓reduceIte]; exact hnorm4 ⟨m, hm4⟩ hmk
      · by_cases hc2 : c = ⟨m, hm4⟩
        · simp only [hc1, ↓reduceIte]; simp only [hc2, ↓reduceIte]; exact hnorm4 ⟨m - 1, by omega⟩ (by dsimp; omega)
        · simp only [hc1, hc2, ↓reduceIte]; exact hnorm4 c hck
    have hm9_7 : s9.mem = s7.mem := hm9.trans hm8
    refine ⟨s9, B2, (if m = 1 then 1 else m - 1), swaps + 1,
      (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7 |>.thenDo hr8 |>.thenDo hr9).mono (by decide),
      hpc9, hs0_9, hs1_9, hs2_9, hs3_9,
      ⟨by split_ifs <;> omega, by split_ifs <;> omega,
       fun c row => by simp only [MachineState.getMem, hm9_7]; exact hB7 c row,
       by rw [read256Int_of_mem_eq hm9_7, read256Int_of_memEqOutside hmo7 (dSlot hlay (p := 0) (by decide)).hlt (Or.inr (by unfold dAddr; omega)),
              read256Int_of_mem_eq hm6, hd0_5],
       hlat2, hpad2, hzero2, hdet2, hgso2, isLLLPrefix_colSwap_down B1 ⟨m, hm4⟩ hinv.hm1 hlll4, hnorm2, hswaps2, hdecay2⟩,
      by split_ifs <;> omega,
      hmo5_s.trans ((MemEqOutside.of_eq hm6 _ _).trans ((hmo7.widen le_rfl (by omega)).trans (MemEqOutside.of_eq hm9_7 _ _)))⟩
  · -- Lovász passes: m := m + 1!
    have hpass : rhs ≤ lhs := by omega
    rcases step_beq_true (regions := regions) (target := 289) (Prog.f_263 s5 hpc5) hpc5
      (by rw [ha0_5, if_neg hfail, getReg_x0]) (by decide)
      with ⟨s6, hr6, hpc6, hm6, hreg6⟩
    rcases step_addi (regions := regions) (Prog.f_289 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    rcases step_jal (regions := regions) (Prog.f_290 s7 hpc7) hpc7
      (by decide : pcOf 290 + signExtend21 _ = pcOf 21)
      with ⟨s8, hr8, hpc8, hm8, _, hfr8⟩
    have hm8_5 : s8.mem = s5.mem := hm8.trans (hm7.trans hm6)
    have hlll_next : IsLLLPrefix (m + 1) B1 := by
      constructor
      · intro i l hli him1
        by_cases him : i.val < m
        · exact hlll4.1 i l hli him
        · have hieq : i = ⟨m, hm4⟩ := Fin.ext (by dsimp; omega); rw [hieq]; exact hsr4 l (by omega)
      · intro i hi1 him1
        by_cases him : i.val < m
        · exact hlll4.2 i hi1 him
        · have hieq : i = ⟨m, hm4⟩ := Fin.ext (by dsimp; omega); rw [hieq]; exact hpass
    refine ⟨s8, B1, m + 1, swaps,
      (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7 |>.thenDo hr8).mono (by decide),
      hpc8,
      by rw [hfr8 .x8 (by decide), hfr7 .x8 (by decide), hreg6, hsregs5 .x8 (by decide), hs0_4],
      by rw [hfr8 .x9 (by decide), hfr7 .x9 (by decide), hreg6, hsregs5 .x9 (by decide), hs1_4],
      by rw [hfr8 .x18 (by decide), hfr7 .x18 (by decide), hreg6, hsregs5 .x18 (by decide), hs2_4],
      by rw [hfr8 .x19 (by decide), hrd7 (by decide), hreg6, hsregs5 .x19 (by decide), hs3_4, bv64_add_one],
      ⟨by omega, by omega,
       fun c row => by simp only [MachineState.getMem, hm8_5]; exact hB5 c row,
       by rw [read256Int_of_mem_eq hm8_5, hd0_5],
       hlat4, hpad4, hzero4, hdet4, hgso4, hlll_next, hnorm4, hinv.hswaps, by rw [hpot4]; exact hinv.hdecay⟩,
      by omega, hmo5_s.trans (MemEqOutside.of_eq hm8_5 _ _)⟩

/-- Fuel-based induction for `lll_loop` (`21 -> 291`). -/
private theorem lll_loop_fuel {regions : MemoryRegions}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {P0 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hbdet : basis.det ≠ 0) (hP0 : P0 ≤ 2 ^ 216) (fuel : Nat) :
    ∀ {s : State} {B : Mat4} {m swaps : Nat},
      2 * (521 - swaps) + (k - m) ≤ fuel →
      LLLInv hk4 basis s0 P0 s B m swaps →
      s.pc = pcOf 21 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase → s.getReg .x19 = BitVec.ofNat 64 m →
      ∃ s' B', RunsWithin regions Prog.image s s' (90560 * fuel + 1) ∧
        s'.pc = pcOf Prog.L_lll_done ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        BasisInMem s' s0 B' ∧
        ColumnsInLattice hk4 basis B' ∧
        RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
        (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
        IsLLLPrefix k B' ∧
        (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37) ∧
        MemEqOutside s s' s0 (s0 + 1536) := by
  induction fuel with
  | zero =>
    intro s B m swaps hfuel hinv hpc hs0 hs1 hs2 hs3
    have hmk : m = k := by have := hinv.hmk; omega
    have hge : BitVec.slt (s.getReg .x19) (s.getReg .x9) = false := by
      rw [hs3, hs1, bv64_slt_ofNat_iff m k (by omega) (by omega)]; simp [hmk]
    rcases step_bge_true (regions := regions) (target := Prog.L_lll_done) (Prog.f_21 s hpc) hpc hge (by decide)
      with ⟨s1, hr1, hpc1, hm1s, hreg1⟩
    exact ⟨s1, B, hr1.mono (by decide), hpc1,
      by rw [hreg1, hs0], by rw [hreg1, hs1], by rw [hreg1, hs2],
      fun c row => by simp only [MachineState.getMem, hm1s]; exact hinv.hB c row,
      hinv.hlat, hinv.hpad, hinv.hzero, hinv.hdet, hmk ▸ hinv.hlll, hinv.hnorm,
      MemEqOutside.of_eq hm1s _ _⟩
  | succ f ih =>
    intro s B m swaps hfuel hinv hpc hs0 hs1 hs2 hs3
    by_cases hmk : m < k
    · rcases step_lll_iter hlay hk2 hk4 hbdet hP0 hinv hmk hpc hs0 hs1 hs2 hs3
        with ⟨s1, B1, m1, swaps1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hinv1, hdec, hmo1⟩
      rcases ih (by omega) hinv1 hpc1 hs0_1 hs1_1 hs2_1 hs3_1
        with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmof⟩
      exact ⟨sf, Bf, (hr1.thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf, hs0f, hs1f, hs2f,
        hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmo1.trans hmof⟩
    · have hmeq : m = k := by have := hinv.hmk; omega
      have hge : BitVec.slt (s.getReg .x19) (s.getReg .x9) = false := by
        rw [hs3, hs1, bv64_slt_ofNat_iff m k (by omega) (by omega)]; simp [hmeq]
      rcases step_bge_true (regions := regions) (target := Prog.L_lll_done) (Prog.f_21 s hpc) hpc hge (by decide)
        with ⟨s1, hr1, hpc1, hm1s, hreg1⟩
      exact ⟨s1, B, hr1.mono (by omega), hpc1,
        by rw [hreg1, hs0], by rw [hreg1, hs1], by rw [hreg1, hs2],
        fun c row => by simp only [MachineState.getMem, hm1s]; exact hinv.hB c row,
        hinv.hlat, hinv.hpad, hinv.hzero, hinv.hdet, hmeq ▸ hinv.hlll, hinv.hnorm,
        MemEqOutside.of_eq hm1s _ _⟩

/-- Full LLL stage (`21 -> 291`, ≤ 94,600,000 cycles) from freshly loaded `embedBasis hk4 basis`. -/
theorem spec_lll_full {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hbdet : basis.det ≠ 0)
    (hbd : ∀ r c : Fin k, |basis r c| < 2 ^ 17)
    (hpc : s.pc = pcOf 21)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 1)
    (hB : BasisInMem s s0 (embedBasis hk4 basis))
    (hd0 : read256Int s (dAddr s0 0) = 1) :
    ∃ s' B', RunsWithin regions Prog.image s s' 94650000 ∧
      s'.pc = pcOf Prog.L_lll_done ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      BasisInMem s' s0 B' ∧
      ColumnsInLattice hk4 basis B' ∧
      RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
      (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
      IsLLLPrefix k B' ∧
      (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37) ∧
      MemEqOutside s s' s0 (s0 + 1536) := by
  let B0 := embedBasis hk4 basis
  have hpad0 : RowPadded k B0 := embed_rowPadded hk4 basis
  have hzero0 : ∀ c : Fin 4, k ≤ c.val → ∀ r, B0 c r = 0 := by
    intro c hc r; unfold B0 embedBasis
    have hnot : ¬(c.val < k) := by omega
    simp [hnot]
  have hext0 : extractBasis hk4 B0 = basis := extract_embed hk4 basis
  have hdet0 : (extractBasis hk4 B0).det ^ 2 = basis.det ^ 2 := by rw [hext0]
  have hdet0_ne : (extractBasis hk4 B0).det ≠ 0 := by rw [hext0]; exact hbdet
  have hnorm36 : ∀ c : Fin 4, c.val < k → normSq4 (B0 c) ≤ 2 ^ 36 := by
    intro c hc
    have hterm : ∀ r : Fin 4, B0 c r ^ 2 ≤ 2 ^ 34 := by
      intro r; unfold B0 embedBasis
      by_cases hr : r.val < k
      · simp only [hr, hc, ↓reduceDIte]
        have h1 := hbd ⟨r.val, hr⟩ ⟨c.val, hc⟩
        have h2 : |basis ⟨r.val, hr⟩ ⟨c.val, hc⟩| ≤ 2 ^ 17 := le_of_lt h1
        have h3 : (basis ⟨r.val, hr⟩ ⟨c.val, hc⟩) ^ 2 ≤ (2 ^ 17) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have h4 : ((2 ^ 17 : Int)) ^ 2 = 2 ^ 34 := by decide
        linarith
      · simp [hr]
    unfold normSq4 dot4
    have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2; have h3 := hterm 3
    have h4 : (4 : Int) * 2 ^ 34 = 2 ^ 36 := by decide
    linarith
  have hgso0 : GsoBounded k (2 ^ 36) B0 :=
    gsoBounded_init (by omega) hk4 B0 hpad0 hdet0_ne (2 ^ 36) hnorm36
  have hP0 : lllPotential k B0 ≤ 2 ^ 216 :=
    lllPotential_init_bound (by omega) hk4 B0 hpad0 hdet0_ne hnorm36
  have hlll0 : IsLLLPrefix 1 B0 := ⟨fun _ _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩
  have hinv0 : LLLInv hk4 basis s0 (lllPotential k B0) s B0 1 0 :=
    ⟨le_rfl, by omega, hB, hd0, columnsInLattice_embed hk4 basis, hpad0, hzero0, hdet0,
     hgso0, hlll0, fun c hc => le_trans (hnorm36 c hc) (by decide), by decide, by simp⟩
  rcases lll_loop_fuel hlay hk2 hk4 hbdet hP0 1045 (by omega) hinv0 hpc hs0 hs1 hs2 hs3
    with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmof⟩
  exact ⟨sf, Bf, hrf.mono (by decide), hpcf, hs0f, hs1f, hs2f, hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmof⟩

end HermiteSVP.Dim4
