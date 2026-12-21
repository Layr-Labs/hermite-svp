import Submission.LLLStages

/-!
# v3 Hyper-Fast 4D LLL (`δ = 1/2`): Size-Reduction, Lovász Swap, and Outer Loop Proof

Opaque-state RV64IM verification of v3 `Submission.Program`:
- Stage 3: Unrolled 4-row basis update + hoisted sequential `sr_m_loop` + 3-tier `udivBound` (`111..172`, `≤ 2,264` cycles)
- Stage 4: Unrolled `m=1` copy + fast Lovász test (`δ = 1/2`) & column swap (`172..243`, `≤ 426` cycles)
- Full `lll_loop` (`19..243`, `≤ 1,109,430` cycles) establishing `IsLLLPrefixAB 65 256 k B`
-/

namespace HermiteSVP.Dim4

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.Starter

/-! ## Arithmetic, BitVec, and `IsLLLPrefixAB 65 256` Helpers -/

def TriBareissPrefix (s : State) (s0 m : Nat) (B : Mat4) : Prop :=
  (∀ r : Fin 4, r.val ≤ m → read256Int s (triAddr s0 r.val r.val) = barD B ⟨r.val + 1, by omega⟩) ∧
  (∀ r c : Fin 4, c.val < r.val → r.val ≤ m → read256Int s (triAddr s0 r.val c.val) = barNu B r c)

theorem bv64_ofInt_eq_zero_iff {q : Int} (hlo : -(2 ^ 63) ≤ q) (hhi : q < 2 ^ 63) :
    BitVec.ofInt 64 q = 0#64 ↔ q = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rw [bitvec64_ofInt_toInt_eq hlo hhi] at this
    simpa using this
  · intro h; subst h; rfl

theorem bv64_add_neg2 (n : Nat) :
    BitVec.ofNat 64 (n + 2) + signExtend12 4094#12 = BitVec.ofNat 64 n := by
  have h : signExtend12 4094#12 = -2#64 := rfl
  rw [h, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 2 + (-2#64) = 0#64 from rfl, BitVec.add_zero]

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
  have h2 : |q| * |2 * y| ≤ (R + 1) * d := mul_le_mul hq hy (abs_nonneg _) (by omega)
  have h3 : 2 * |x| + |q| * |2 * y| ≤ (3 * R + 1) * d := by linarith
  have h4 : (3 * R + 1) * d ≤ 4 * R * d := mul_le_mul_of_nonneg_right (by omega) (le_of_lt hd)
  linarith

theorem gsoBounded_colSub {k : Nat} {M0 : Int} (B : Mat4) (hgso : GsoBounded k M0 B)
    (m j : Fin 4) (hjm : j.val < m.val) (q : Int) :
    GsoBounded k M0 (colSub B m j q) := by
  intro i hi
  rw [barD_colSub B m j hjm q ⟨i.val + 1, by omega⟩, barD_colSub B m j hjm q ⟨i.val, by omega⟩]
  exact hgso i hi

theorem isLLLPrefixHalf_colSub (B : Mat4) (m j : Fin 4) (hjm : j.val < m.val) (q : Int)
    (hlll : IsLLLPrefixAB 65 256 m.val B) :
    IsLLLPrefixAB 65 256 m.val (colSub B m j q) := by
  constructor
  · intro i l hli him
    rw [barNu_colSub_prefix B m j i l him hli q, barD_colSub B m j hjm q ⟨l.val + 1, by omega⟩]
    exact hlll.1 i l hli him
  · intro i hi1 him
    rw [barD_colSub B m j hjm q ⟨i.val, by omega⟩, barD_colSub B m j hjm q ⟨i.val - 1, by omega⟩,
        barD_colSub B m j hjm q ⟨i.val + 1, by omega⟩,
        barNu_colSub_prefix B m j i ⟨i.val - 1, by omega⟩ him (by dsimp; omega) q]
    exact hlll.2 i hi1 him

theorem isLLLPrefixHalf_colSwap_down (B : Mat4) (m : Fin 4) (hm1 : 1 ≤ m.val)
    (hlll : IsLLLPrefixAB 65 256 m.val B) :
    IsLLLPrefixAB 65 256 (if m.val = 1 then 1 else m.val - 1) (colSwap B ⟨m.val - 1, by omega⟩ m) := by
  split_ifs with hm_eq
  · constructor <;> intro i <;> omega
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

/-! ## Stage 3 (v3): Size-Reduction (`111..172`) -/

/-- Unrolled 4-row column subtraction `B[m][0..3] -= q * B[j][0..3]` (`125..148 -> 149`, `28` cycles). -/
private theorem step_sr_b_unrolled {regions : MemoryRegions} {s : State} {s0 m j : Nat} {B : Mat4} {q : Int}
    (hlay : ValidScratch regions s0) (hm : m < 4) (hj : j < 4) (hjm : j < m)
    (hpc : s.pc = pcOf 125)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 j)
    (hs5 : s.getReg .x21 = BitVec.ofInt 64 q)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 28 ∧
      s'.pc = pcOf 149 ∧
      RegsEqExcept s s' [.x5, .x6, .x28, .x29] ∧
      BasisInMem s' s0 (colSub B ⟨m, hm⟩ ⟨j, hj⟩ q) ∧
      MemEqOutside s s' (s0 + 32 * m) (s0 + 32 * m + 32) := by
  have hsm := bSlot hlay hm
  have hsj := bSlot hlay hj
  have hlt_m := hsm.hlt
  -- 125..128: t0 = s0 + 32*m, t1 = s0 + 32*j
  rcases step_slli (regions := regions) (Prog.f_125 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_add (regions := regions) (Prog.f_126 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_slli (regions := regions) (Prog.f_127 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases step_add (regions := regions) (Prog.f_128 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have ht0_4 : s4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by
    rw [hfr4 .x5 (by decide), hfr3 .x5 (by decide), hrd2 (by decide), hfr1 .x8 (by decide), hs0, hrd1 (by decide), hs3]
    change BitVec.ofNat 64 s0 + BitVec.ofNat 64 m <<< 5 = _
    rw [show BitVec.ofNat 64 m <<< 5 = BitVec.ofNat 64 (32 * m) by simpa [Nat.mul_comm] using bv64_shl_nat m 5 (by omega), bv64_add_nat]
  have ht1_4 : s4.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by
    rw [hrd4 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0,
        hrd3 (by decide), hfr2 .x20 (by decide), hfr1 .x20 (by decide), hs4]
    change BitVec.ofNat 64 s0 + BitVec.ofNat 64 j <<< 5 = _
    rw [show BitVec.ofNat 64 j <<< 5 = BitVec.ofNat 64 (32 * j) by simpa [Nat.mul_comm] using bv64_shl_nat j 5 (by omega), bv64_add_nat]
  have hs5_4 : s4.getReg .x21 = BitVec.ofInt 64 q := by
    rw [hfr4 .x21 (by decide), hfr3 .x21 (by decide), hfr2 .x21 (by decide), hfr1 .x21 (by decide), hs5]
  -- Row 0 (129..133)
  rcases step_ld (Prog.f_129 s4 hpc4) hpc4 (by rw [ht0_4, bv64_add_zero]; exact hsm.acc0.1) (by rw [ht0_4, bv64_add_zero]; exact hsm.acc0.2 false) with ⟨r0_1, hrr0_1, hpcr0_1, hmr0_1, hdr0_1, hfr0_1⟩
  rcases step_ld (Prog.f_130 r0_1 hpcr0_1) hpcr0_1 (by rw [hfr0_1 .x6 (by decide), ht1_4, bv64_add_zero]; exact hsj.acc0.1) (by rw [hfr0_1 .x6 (by decide), ht1_4, bv64_add_zero]; exact hsj.acc0.2 false) with ⟨r0_2, hrr0_2, hpcr0_2, hmr0_2, hdr0_2, hfr0_2⟩
  rcases step_mul (regions := regions) (Prog.f_131 r0_2 hpcr0_2) hpcr0_2 with ⟨r0_3, hrr0_3, hpcr0_3, hmr0_3, hdr0_3, hfr0_3⟩
  rcases step_sub (regions := regions) (Prog.f_132 r0_3 hpcr0_3) hpcr0_3 with ⟨r0_4, hrr0_4, hpcr0_4, hmr0_4, hdr0_4, hfr0_4⟩
  have hmr0_40 : r0_4.mem = s.mem := hmr0_4.trans (hmr0_3.trans (hmr0_2.trans (hmr0_1.trans hm40)))
  have ht0_r0 : r0_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hfr0_4 .x5 (by decide), hfr0_3 .x5 (by decide), hfr0_2 .x5 (by decide), hfr0_1 .x5 (by decide), ht0_4]
  have ht3_r0 : r0_4.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ 0 - q * B ⟨j, hj⟩ 0) := by
    rw [hdr0_4 (by decide), hfr0_3 .x28 (by decide), hfr0_2 .x28 (by decide), hdr0_1 (by decide), ht0_4, bv64_add_zero, getMem_of_mem_eq hm40,
        hdr0_3 (by decide), hfr0_2 .x21 (by decide), hfr0_1 .x21 (by decide), hs5_4,
        hdr0_2 (by decide), hfr0_1 .x6 (by decide), ht1_4, bv64_add_zero, getMem_of_mem_eq (hmr0_1.trans hm40)]
    have h1 := hB ⟨m, hm⟩ 0; have h2 := hB ⟨j, hj⟩ 0; simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero] at h1 h2
    rw [h1, h2, bitvec64_ofInt_sub_mul]
  rcases step_sd (Prog.f_133 r0_4 hpcr0_4) hpcr0_4 (by rw [ht0_r0, bv64_add_zero]; exact hsm.acc0.1) (by rw [ht0_r0, bv64_add_zero]; exact hsm.acc0.2 true) with ⟨u0, hru0, hpcu0, hme0, hmn0, hfu0⟩
  rw [ht0_r0, bv64_add_zero, ht3_r0] at hme0; rw [ht0_r0, bv64_add_zero] at hmn0
  have hmo_u0 : MemEqOutside s u0 (s0 + 32 * m) (s0 + 32 * m + 32) :=
    (memEqOutside_of_mem_eq hmr0_40).trans (memEqOutside_of_store hmn0 (by omega) (by omega) hlt_m)
  have ht0_u0 : u0.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := (hfu0 .x5).trans ht0_r0
  have ht1_u0 : u0.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by rw [hfu0, hfr0_4 .x6 (by decide), hfr0_3 .x6 (by decide), hfr0_2 .x6 (by decide), hfr0_1 .x6 (by decide), ht1_4]
  have hs5_u0 : u0.getReg .x21 = BitVec.ofInt 64 q := by rw [hfu0, hfr0_4 .x21 (by decide), hfr0_3 .x21 (by decide), hfr0_2 .x21 (by decide), hfr0_1 .x21 (by decide), hs5_4]
  -- Row 1 (134..138)
  rcases step_ld (Prog.f_134 u0 hpcu0) hpcu0 (by rw [ht0_u0, bv64_add_off _ 8 _ rfl]; exact hsm.acc8.1) (by rw [ht0_u0, bv64_add_off _ 8 _ rfl]; exact hsm.acc8.2 false) with ⟨r1_1, hrr1_1, hpcr1_1, hmr1_1, hdr1_1, hfr1_1⟩
  rcases step_ld (Prog.f_135 r1_1 hpcr1_1) hpcr1_1 (by rw [hfr1_1 .x6 (by decide), ht1_u0, bv64_add_off _ 8 _ rfl]; exact hsj.acc8.1) (by rw [hfr1_1 .x6 (by decide), ht1_u0, bv64_add_off _ 8 _ rfl]; exact hsj.acc8.2 false) with ⟨r1_2, hrr1_2, hpcr1_2, hmr1_2, hdr1_2, hfr1_2⟩
  rcases step_mul (regions := regions) (Prog.f_136 r1_2 hpcr1_2) hpcr1_2 with ⟨r1_3, hrr1_3, hpcr1_3, hmr1_3, hdr1_3, hfr1_3⟩
  rcases step_sub (regions := regions) (Prog.f_137 r1_3 hpcr1_3) hpcr1_3 with ⟨r1_4, hrr1_4, hpcr1_4, hmr1_4, hdr1_4, hfr1_4⟩
  have hmr1_4u : r1_4.mem = u0.mem := hmr1_4.trans (hmr1_3.trans (hmr1_2.trans hmr1_1))
  have ht0_r1 : r1_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hfr1_4 .x5 (by decide), hfr1_3 .x5 (by decide), hfr1_2 .x5 (by decide), hfr1_1 .x5 (by decide), ht0_u0]
  have ht3_r1 : r1_4.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ 1 - q * B ⟨j, hj⟩ 1) := by
    rw [hdr1_4 (by decide), hfr1_3 .x28 (by decide), hfr1_2 .x28 (by decide), hdr1_1 (by decide), ht0_u0, bv64_add_off _ 8 _ rfl,
        hmn0 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr0_40,
        hdr1_3 (by decide), hfr1_2 .x21 (by decide), hfr1_1 .x21 (by decide), hs5_u0,
        hdr1_2 (by decide), hfr1_1 .x6 (by decide), ht1_u0, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq hmr1_1,
        hmo_u0 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsj.hlt; omega)]; omega))]
    have h1 := hB ⟨m, hm⟩ 1; have h2 := hB ⟨j, hj⟩ 1; simp only [Fin.val_one, Nat.mul_one] at h1 h2
    rw [h1, h2, bitvec64_ofInt_sub_mul]
  rcases step_sd (Prog.f_138 r1_4 hpcr1_4) hpcr1_4 (by rw [ht0_r1, bv64_add_off _ 8 _ rfl]; exact hsm.acc8.1) (by rw [ht0_r1, bv64_add_off _ 8 _ rfl]; exact hsm.acc8.2 true) with ⟨u1, hru1, hpcu1, hme1, hmn1, hfu1⟩
  rw [ht0_r1, bv64_add_off _ 8 _ rfl, ht3_r1] at hme1; rw [ht0_r1, bv64_add_off _ 8 _ rfl] at hmn1
  have hmo_u1 : MemEqOutside s u1 (s0 + 32 * m) (s0 + 32 * m + 32) :=
    hmo_u0.trans ((memEqOutside_of_mem_eq hmr1_4u).trans (memEqOutside_of_store hmn1 (by omega) (by omega) hlt_m))
  have ht0_u1 : u1.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := (hfu1 .x5).trans ht0_r1
  have ht1_u1 : u1.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by rw [hfu1, hfr1_4 .x6 (by decide), hfr1_3 .x6 (by decide), hfr1_2 .x6 (by decide), hfr1_1 .x6 (by decide), ht1_u0]
  have hs5_u1 : u1.getReg .x21 = BitVec.ofInt 64 q := by rw [hfu1, hfr1_4 .x21 (by decide), hfr1_3 .x21 (by decide), hfr1_2 .x21 (by decide), hfr1_1 .x21 (by decide), hs5_u0]
  -- Row 2 (139..143)
  rcases step_ld (Prog.f_139 u1 hpcu1) hpcu1 (by rw [ht0_u1, bv64_add_off _ 16 _ rfl]; exact hsm.acc16.1) (by rw [ht0_u1, bv64_add_off _ 16 _ rfl]; exact hsm.acc16.2 false) with ⟨r2_1, hrr2_1, hpcr2_1, hmr2_1, hdr2_1, hfr2_1⟩
  rcases step_ld (Prog.f_140 r2_1 hpcr2_1) hpcr2_1 (by rw [hfr2_1 .x6 (by decide), ht1_u1, bv64_add_off _ 16 _ rfl]; exact hsj.acc16.1) (by rw [hfr2_1 .x6 (by decide), ht1_u1, bv64_add_off _ 16 _ rfl]; exact hsj.acc16.2 false) with ⟨r2_2, hrr2_2, hpcr2_2, hmr2_2, hdr2_2, hfr2_2⟩
  rcases step_mul (regions := regions) (Prog.f_141 r2_2 hpcr2_2) hpcr2_2 with ⟨r2_3, hrr2_3, hpcr2_3, hmr2_3, hdr2_3, hfr2_3⟩
  rcases step_sub (regions := regions) (Prog.f_142 r2_3 hpcr2_3) hpcr2_3 with ⟨r2_4, hrr2_4, hpcr2_4, hmr2_4, hdr2_4, hfr2_4⟩
  have hmr2_4u : r2_4.mem = u1.mem := hmr2_4.trans (hmr2_3.trans (hmr2_2.trans hmr2_1))
  have ht0_r2 : r2_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hfr2_4 .x5 (by decide), hfr2_3 .x5 (by decide), hfr2_2 .x5 (by decide), hfr2_1 .x5 (by decide), ht0_u1]
  have ht3_r2 : r2_4.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ 2 - q * B ⟨j, hj⟩ 2) := by
    rw [hdr2_4 (by decide), hfr2_3 .x28 (by decide), hfr2_2 .x28 (by decide), hdr2_1 (by decide), ht0_u1, bv64_add_off _ 16 _ rfl,
        hmn1 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr1_4u,
        hmn0 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr0_40,
        hdr2_3 (by decide), hfr2_2 .x21 (by decide), hfr2_1 .x21 (by decide), hs5_u1,
        hdr2_2 (by decide), hfr2_1 .x6 (by decide), ht1_u1, bv64_add_off _ 16 _ rfl, getMem_of_mem_eq hmr2_1,
        hmo_u1 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsj.hlt; omega)]; omega))]
    have h1 := hB ⟨m, hm⟩ 2; have h2 := hB ⟨j, hj⟩ 2; simp only [Fin.val_two] at h1 h2
    rw [h1, h2, bitvec64_ofInt_sub_mul]
  rcases step_sd (Prog.f_143 r2_4 hpcr2_4) hpcr2_4 (by rw [ht0_r2, bv64_add_off _ 16 _ rfl]; exact hsm.acc16.1) (by rw [ht0_r2, bv64_add_off _ 16 _ rfl]; exact hsm.acc16.2 true) with ⟨u2, hru2, hpcu2, hme2, hmn2, hfu2⟩
  rw [ht0_r2, bv64_add_off _ 16 _ rfl, ht3_r2] at hme2; rw [ht0_r2, bv64_add_off _ 16 _ rfl] at hmn2
  have hmo_u2 : MemEqOutside s u2 (s0 + 32 * m) (s0 + 32 * m + 32) :=
    hmo_u1.trans ((memEqOutside_of_mem_eq hmr2_4u).trans (memEqOutside_of_store hmn2 (by omega) (by omega) hlt_m))
  have ht0_u2 : u2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := (hfu2 .x5).trans ht0_r2
  have ht1_u2 : u2.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j) := by rw [hfu2, hfr2_4 .x6 (by decide), hfr2_3 .x6 (by decide), hfr2_2 .x6 (by decide), hfr2_1 .x6 (by decide), ht1_u1]
  have hs5_u2 : u2.getReg .x21 = BitVec.ofInt 64 q := by rw [hfu2, hfr2_4 .x21 (by decide), hfr2_3 .x21 (by decide), hfr2_2 .x21 (by decide), hfr2_1 .x21 (by decide), hs5_u1]
  -- Row 3 (144..148)
  rcases step_ld (Prog.f_144 u2 hpcu2) hpcu2 (by rw [ht0_u2, bv64_add_off _ 24 _ rfl]; exact hsm.acc24.1) (by rw [ht0_u2, bv64_add_off _ 24 _ rfl]; exact hsm.acc24.2 false) with ⟨r3_1, hrr3_1, hpcr3_1, hmr3_1, hdr3_1, hfr3_1⟩
  rcases step_ld (Prog.f_145 r3_1 hpcr3_1) hpcr3_1 (by rw [hfr3_1 .x6 (by decide), ht1_u2, bv64_add_off _ 24 _ rfl]; exact hsj.acc24.1) (by rw [hfr3_1 .x6 (by decide), ht1_u2, bv64_add_off _ 24 _ rfl]; exact hsj.acc24.2 false) with ⟨r3_2, hrr3_2, hpcr3_2, hmr3_2, hdr3_2, hfr3_2⟩
  rcases step_mul (regions := regions) (Prog.f_146 r3_2 hpcr3_2) hpcr3_2 with ⟨r3_3, hrr3_3, hpcr3_3, hmr3_3, hdr3_3, hfr3_3⟩
  rcases step_sub (regions := regions) (Prog.f_147 r3_3 hpcr3_3) hpcr3_3 with ⟨r3_4, hrr3_4, hpcr3_4, hmr3_4, hdr3_4, hfr3_4⟩
  have hmr3_4u : r3_4.mem = u2.mem := hmr3_4.trans (hmr3_3.trans (hmr3_2.trans hmr3_1))
  have ht0_r3 : r3_4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m) := by rw [hfr3_4 .x5 (by decide), hfr3_3 .x5 (by decide), hfr3_2 .x5 (by decide), hfr3_1 .x5 (by decide), ht0_u2]
  have ht3_r3 : r3_4.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ 3 - q * B ⟨j, hj⟩ 3) := by
    rw [hdr3_4 (by decide), hfr3_3 .x28 (by decide), hfr3_2 .x28 (by decide), hdr3_1 (by decide), ht0_u2, bv64_add_off _ 24 _ rfl,
        hmn2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr2_4u,
        hmn1 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr1_4u,
        hmn0 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr0_40,
        hdr3_3 (by decide), hfr3_2 .x21 (by decide), hfr3_1 .x21 (by decide), hs5_u2,
        hdr3_2 (by decide), hfr3_1 .x6 (by decide), ht1_u2, bv64_add_off _ 24 _ rfl, getMem_of_mem_eq hmr3_1,
        hmo_u2 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsj.hlt; omega)]; omega))]
    have h1 := hB ⟨m, hm⟩ 3; have h2 := hB ⟨j, hj⟩ 3
    rw [show (3 : Fin 4).val = 3 from rfl] at h1 h2
    rw [h1, h2, bitvec64_ofInt_sub_mul]
  rcases step_sd (Prog.f_148 r3_4 hpcr3_4) hpcr3_4 (by rw [ht0_r3, bv64_add_off _ 24 _ rfl]; exact hsm.acc24.1) (by rw [ht0_r3, bv64_add_off _ 24 _ rfl]; exact hsm.acc24.2 true) with ⟨sf, hrf, hpcf, hme3, hmn3, hfu3⟩
  rw [ht0_r3, bv64_add_off _ 24 _ rfl, ht3_r3] at hme3; rw [ht0_r3, bv64_add_off _ 24 _ rfl] at hmn3
  have hmo_sf : MemEqOutside s sf (s0 + 32 * m) (s0 + 32 * m + 32) :=
    hmo_u2.trans ((memEqOutside_of_mem_eq hmr3_4u).trans (memEqOutside_of_store hmn3 (by omega) (by omega) hlt_m))
  have hrun_a := ((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrr0_1).thenDo hrr0_2).thenDo hrr0_3).thenDo hrr0_4).thenDo hru0)
  have hrun_b := ((((((((((hrun_a.thenDo hrr1_1).thenDo hrr1_2).thenDo hrr1_3).thenDo hrr1_4).thenDo hru1).thenDo hrr2_1).thenDo hrr2_2).thenDo hrr2_3).thenDo hrr2_4).thenDo hru2)
  have hrun_all : RunsWithin regions Prog.image s sf 28 :=
    RunsWithin.mono (((((hrun_b.thenDo hrr3_1).thenDo hrr3_2).thenDo hrr3_3).thenDo hrr3_4).thenDo hrf) (by decide)
  refine ⟨sf, hrun_all, hpcf, ?_, ?_, hmo_sf⟩
  · intro reg hreg
    have h5 : reg ≠ .x5 := fun h => hreg (by simp [h])
    have h6 : reg ≠ .x6 := fun h => hreg (by simp [h])
    have h28 : reg ≠ .x28 := fun h => hreg (by simp [h])
    have h29 : reg ≠ .x29 := fun h => hreg (by simp [h])
    rw [hfu3, hfr3_4 reg (by simp [h28]), hfr3_3 reg (by simp [h29]), hfr3_2 reg (by simp [h29]), hfr3_1 reg (by simp [h28]),
        hfu2, hfr2_4 reg (by simp [h28]), hfr2_3 reg (by simp [h29]), hfr2_2 reg (by simp [h29]), hfr2_1 reg (by simp [h28]),
        hfu1, hfr1_4 reg (by simp [h28]), hfr1_3 reg (by simp [h29]), hfr1_2 reg (by simp [h29]), hfr1_1 reg (by simp [h28]),
        hfu0, hfr0_4 reg (by simp [h28]), hfr0_3 reg (by simp [h29]), hfr0_2 reg (by simp [h29]), hfr0_1 reg (by simp [h28]),
        hfr4 reg (by simp [h6]), hfr3 reg (by simp [h6]), hfr2 reg (by simp [h5]), hfr1 reg (by simp [h5])]
  · intro c row; unfold colSub
    by_cases hcm : c = ⟨m, hm⟩
    · subst hcm; simp only [↓reduceIte]
      fin_cases row
      · simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
        rw [hmn3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr3_4u,
            hmn2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr2_4u,
            hmn1 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr1_4u]; exact hme0
      · simp only [Fin.val_one, Nat.mul_one]
        rw [hmn3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr3_4u,
            hmn2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr2_4u]; exact hme1
      · simp only [Fin.val_two]
        rw [hmn3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr3_4u]; exact hme2
      · dsimp; exact hme3
    · simp only [hcm, ↓reduceIte]
      have hlt_a : s0 + 32 * c.val + 8 * row.val < 2 ^ 64 := by have := hlay.2.2.2; unfold Prog.SCRATCH_BYTES at this; omega
      have hcne : c.val ≠ m := fun h => hcm (Fin.ext h)
      rw [hmo_sf _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; by_cases hlt : c.val < m <;> omega)]
      exact hB c row

/-- Sequential lower-triangle `nu` update loop `sr_m_loop` (`158..169 -> 170`, `113 * rem` cycles). -/
private theorem step_sr_m_loop {regions : MemoryRegions} {s0 m j : Nat} {B : Mat4} {q : Int}
    (hlay : ValidScratch regions s0) (hm : m < 4) (hjm : j < m)
    (hbd : ∀ r' : Fin 4, r'.val ≤ j →
      let y := if r'.val = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, by omega⟩ r';
      -(2 ^ 254) < q * y ∧ q * y < 2 ^ 254 ∧
      -(2 ^ 254) < barNu B ⟨m, hm⟩ r' ∧ barNu B ⟨m, hm⟩ r' < 2 ^ 254)
    (rem : Nat) :
    ∀ {s : State} (r : Nat),
      r + rem = j + 1 → 1 ≤ rem →
      s.pc = pcOf 158 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 j →
      s.getReg .x22 = BitVec.ofNat 64 r →
      s.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m r) →
      s.getReg .x24 = BitVec.ofNat 64 (triAddr s0 j r) →
      read256Int s (s0 + Prog.OFF_TMP0) = q →
      (∀ r' : Fin 4, r ≤ r'.val → r'.val ≤ j →
        read256Int s (triAddr s0 m r'.val) = barNu B ⟨m, hm⟩ r') →
      (∀ r' : Fin 4, r ≤ r'.val → r'.val ≤ j →
        read256Int s (triAddr s0 j r'.val) = if r'.val = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, by omega⟩ r') →
      ∃ s', RunsWithin regions Prog.image s s' (113 * rem) ∧
        s'.pc = pcOf 170 ∧
        (∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s'.getReg reg = s.getReg reg) ∧
        (∀ r' : Fin 4, r ≤ r'.val → r'.val ≤ j →
          read256Int s' (triAddr s0 m r'.val) = barNu (colSub B ⟨m, hm⟩ ⟨j, by omega⟩ q) ⟨m, hm⟩ r') ∧
        MemEqOutside s s' (s0 + 128) (s0 + 512) ∧
        (∀ a b : Nat, a < 4 → b ≤ a → (a ≠ m ∨ b < r ∨ j < b) →
          read256Int s' (triAddr s0 a b) = read256Int s (triAddr s0 a b)) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s r hrj _ hpc hs0 hs3 hs4 hs6 hs7 hs8 htmp0 hm_all hj_all
    have hrj_le : r ≤ j := by omega
    have hj4 : j < 4 := by omega
    have hr_lt4 : r < 4 := by omega
    have hsl_mr := ScratchSlot.tri (r := m) (c := r) hlay hm (by omega)
    have hsl_jr := ScratchSlot.tri (r := j) (c := r) hlay hj4 hrj_le
    have hsl_t0 := ScratchSlot.tmp0 hlay
    have hsl_t1 := ScratchSlot.tmp1 hlay
    -- 158..161: TMP1 = TMP0 * M[j][r] (78 cyc)
    rcases step_addi (regions := regions) (Prog.f_158 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases step_addi (regions := regions) (Prog.f_159 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_addi (regions := regions) (Prog.f_160 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_jal (regions := regions) (target := 371) (Prog.f_161 s3 hpc3) hpc3 (by decide) with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hp4 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x22, .x23, .x24] : List Reg), s4.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfr4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
    rcases spec_i256_mul regions s4 (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_TMP0) (triAddr s0 j r) 162 hpc4
      (by rw [hfr4 .x10 (by decide), hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
      (by rw [hfr4 .x11 (by decide), hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfr4 .x12 (by decide), hrd3 (by decide), hfr2 .x24 (by decide), hfr1 .x24 (by decide), hs8, bv64_add_zero])
      (hrd4 (by decide)) (by decide) hsl_t1 hsl_t0 hsl_jr
      (Or.inr (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)) (Or.inr (triAddr_lt_tmp1 (r := j) (c := r) hj4 hrj_le))
      with ⟨s5, hr5, hpc5, hmul_bv, hmo5, hcs5⟩
    have hbd_r := hbd ⟨r, hr_lt4⟩ hrj_le; dsimp only at hbd_r
    set y_r : Int := if r = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, hj4⟩ ⟨r, hr_lt4⟩
    have htmp1_5 : read256Int s5 (s0 + Prog.OFF_TMP1) = q * y_r :=
      read256Int_mul (by rw [read256Int_of_mem_eq hm40]; exact htmp0)
        (by rw [read256Int_of_mem_eq hm40]; exact hj_all ⟨r, hr_lt4⟩ le_rfl hrj_le)
        hmul_bv (by omega) (by omega)
    have hmo5_0 : MemEqOutside s s5 (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_TMP1 + 32) := (memEqOutside_of_mem_eq hm40).trans hmo5
    -- 162..165: M[m][r] -= TMP1 (31 cyc)
    rcases step_addi (regions := regions) (Prog.f_162 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    rcases step_addi (regions := regions) (Prog.f_163 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    rcases step_addi (regions := regions) (Prog.f_164 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    rcases step_jal (regions := regions) (target := 325) (Prog.f_165 s8 hpc8) hpc8 (by decide) with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
    have hm9_5 : s9.mem = s5.mem := hm9.trans (hm8.trans (hm7.trans hm6))
    rcases spec_i256_sub regions s9 (triAddr s0 m r) (triAddr s0 m r) (s0 + Prog.OFF_TMP1) 166 hpc9
      (by rw [hfr9 .x10 (by decide), hfr8 .x10 (by decide), hfr7 .x10 (by decide), hrd6 (by decide), hcs5 .x23 (by decide), hp4 .x23 (by decide), hs7, bv64_add_zero])
      (by rw [hfr9 .x11 (by decide), hfr8 .x11 (by decide), hrd7 (by decide), hfr6 .x23 (by decide), hcs5 .x23 (by decide), hp4 .x23 (by decide), hs7, bv64_add_zero])
      (by rw [hfr9 .x12 (by decide), hrd8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hcs5 .x8 (by decide), hp4 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
      (hrd9 (by decide)) (by decide) hsl_mr hsl_mr hsl_t1
      (Or.inl rfl) (Or.inr (Or.inl (triAddr_lt_tmp1 (r := m) (c := r) hm (by omega))))
      with ⟨s10, hr10, hpc10, hsub_bv, hmo10, hcs10⟩
    have hmr_10 : read256Int s10 (triAddr s0 m r) = barNu (colSub B ⟨m, hm⟩ ⟨j, hj4⟩ q) ⟨m, hm⟩ ⟨r, hr_lt4⟩ := by
      have hmr_9 : read256Int s9 (triAddr s0 m r) = barNu B ⟨m, hm⟩ ⟨r, hr_lt4⟩ := by
        rw [read256Int_of_mem_eq hm9_5,
            read256Int_of_memEqOutside hmo5_0 hsl_mr.hlt (Or.inl (by have := triAddr_lt_tmp1 (s0 := s0) (r := m) (c := r) hm (by omega); omega))]
        exact hm_all ⟨r, hr_lt4⟩ le_rfl hrj_le
      have hsub_val : read256Int s10 (triAddr s0 m r) = barNu B ⟨m, hm⟩ ⟨r, hr_lt4⟩ - q * y_r :=
        read256Int_sub hmr_9 (by rw [read256Int_of_mem_eq hm9_5]; exact htmp1_5) hsub_bv (by omega) (by omega)
      rw [hsub_val]; dsimp only [y_r]
      split_ifs with hreq
      · subst hreq; exact (barNu_colSub_eq B ⟨m, hm⟩ ⟨r, hr_lt4⟩ hjm q).symm
      · exact (barNu_colSub_lt B ⟨m, hm⟩ ⟨j, hj4⟩ ⟨r, hr_lt4⟩ (by dsimp; omega) hjm q).symm
    have hmo10_5 : MemEqOutside s5 s10 (triAddr s0 m r) (triAddr s0 m r + 32) := (memEqOutside_of_mem_eq hm9_5).trans hmo10
    have hp10 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x22, .x23, .x24] : List Reg), s10.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hcs10 _ (by decide), hfr9 _ (by decide), hfr8 _ (by decide), hfr7 _ (by decide), hfr6 _ (by decide), hcs5 _ (by decide), hp4 _ (by decide)]
    -- 166..168: s7 += 32, s8 += 32, s6 += 1 (3 cyc)
    rcases step_addi (regions := regions) (Prog.f_166 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
    rcases step_addi (regions := regions) (Prog.f_167 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
    rcases step_addi (regions := regions) (Prog.f_168 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
    have hm13_10 : s13.mem = s10.mem := hm13.trans (hm12.trans hm11)
    have hs7_13 : s13.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m (r + 1)) := by
      rw [hfr13 .x23 (by decide), hfr12 .x23 (by decide), hrd11 (by decide), hp10 .x23 (by decide), hs7, bv64_add_off _ 32 _ rfl]; unfold triAddr triIdx; congr 1
    have hs8_13 : s13.getReg .x24 = BitVec.ofNat 64 (triAddr s0 j (r + 1)) := by
      rw [hfr13 .x24 (by decide), hrd12 (by decide), hfr11 .x24 (by decide), hp10 .x24 (by decide), hs8, bv64_add_off _ 32 _ rfl]; unfold triAddr triIdx; congr 1
    have hs6_13 : s13.getReg .x22 = BitVec.ofNat 64 (r + 1) := by
      rw [hrd13 (by decide), hfr12 .x22 (by decide), hfr11 .x22 (by decide), hp10 .x22 (by decide), hs6, bv64_add_one]
    have hs4_13 : s13.getReg .x20 = BitVec.ofNat 64 j := by
      rw [hfr13 .x20 (by decide), hfr12 .x20 (by decide), hfr11 .x20 (by decide), hp10 .x20 (by decide), hs4]
    have hp13 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s13.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hfr13 _ (by decide), hfr12 _ (by decide), hfr11 _ (by decide), hp10 _ (by decide)]
    have hrun13 : RunsWithin regions Prog.image s s13 112 :=
      RunsWithin.mono ((((((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12).thenDo hr13) (by decide)
    have hmo13_all : MemEqOutside s s13 (s0 + 128) (s0 + 512) :=
      (memEqOutside_widen hmo5_0 (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)).trans
        ((memEqOutside_widen hmo10_5 triAddr_ge_offM (by have := triAddr_lt_tmp0 (s0 := s0) (r := m) (c := r) hm (by omega); unfold Prog.OFF_TMP0 at this; omega)).trans
          (memEqOutside_of_mem_eq hm13_10))
    have hkeep13 : ∀ a b : Nat, a < 4 → b ≤ a → (a ≠ m ∨ b ≠ r) →
        read256Int s13 (triAddr s0 a b) = read256Int s (triAddr s0 a b) := by
      intro a b ha hb hne
      have hsl' := ScratchSlot.tri (r := a) (c := b) hlay ha hb
      rw [read256Int_of_mem_eq hm13_10,
          read256Int_of_memEqOutside hmo10_5 hsl'.hlt (triAddr_disj ha hb hm (by omega) hne),
          read256Int_of_memEqOutside hmo5_0 hsl'.hlt (Or.inl (by have := triAddr_lt_tmp1 (s0 := s0) (r := a) (c := b) ha hb; omega))]
    cases rem' with
    | zero =>
      have hrj_eq : r = j := by omega
      have hlt_bv : BitVec.slt (s13.getReg .x20) (s13.getReg .x22) = true := by
        rw [hs4_13, hs6_13, bv64_slt_ofNat_iff j (r + 1) (by omega) (by omega)]; simp [hrj_eq]
      rcases step_bge_false (regions := regions) (Prog.f_169 s13 hpc13) hpc13 hlt_bv with ⟨s14, hr14, hpc14, hm14, hreg14⟩
      refine ⟨s14, RunsWithin.mono (hrun13.thenDo hr14) (by decide), hpc14,
        fun reg hreg => (hreg14 reg).trans (hp13 reg hreg), ?_,
        hmo13_all.trans (memEqOutside_of_mem_eq hm14), ?_⟩
      · intro r' h1 h2
        have hre : r' = ⟨r, hr_lt4⟩ := Fin.ext (by dsimp; omega)
        rw [hre, read256Int_of_mem_eq (hm14.trans hm13_10)]; exact hmr_10
      · intro a b ha hb hne
        rw [read256Int_of_mem_eq hm14]
        exact hkeep13 a b ha hb (by rcases hne with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (by omega); exact Or.inr (by omega))
    | succ rem'' =>
      have hge_bv : BitVec.slt (s13.getReg .x20) (s13.getReg .x22) = false := by
        rw [hs4_13, hs6_13, bv64_slt_ofNat_iff j (r + 1) (by omega) (by omega)]; simp [show ¬(j < r + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 158) (Prog.f_169 s13 hpc13) hpc13 hge_bv (by decide)
        with ⟨s14, hr14, hpc14, hm14, hreg14⟩
      have htmp0_14 : read256Int s14 (s0 + Prog.OFF_TMP0) = q := by
        rw [read256Int_of_mem_eq (hm14.trans hm13_10),
            read256Int_of_memEqOutside hmo10_5 hsl_t0.hlt (Or.inr (triAddr_lt_tmp0 (s0 := s0) (r := m) (c := r) hm (by omega))),
            read256Int_of_memEqOutside hmo5_0 hsl_t0.hlt (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega))]
        exact htmp0
      rcases ih (r + 1) (by omega) (by omega) hpc14
        (by rw [hreg14, hp13 .x8 (by decide), hs0]) (by rw [hreg14, hp13 .x19 (by decide), hs3])
        (by rw [hreg14, hs4_13]) (by rw [hreg14, hs6_13]) (by rw [hreg14, hs7_13]) (by rw [hreg14, hs8_13]) htmp0_14
        (fun r' h1 h2 => by rw [read256Int_of_mem_eq hm14, hkeep13 m r'.val hm (by omega) (Or.inr (by omega))]; exact hm_all r' (by omega) h2)
        (fun r' h1 h2 => by rw [read256Int_of_mem_eq hm14, hkeep13 j r'.val hj4 h2 (Or.inl (by omega))]; exact hj_all r' (by omega) h2)
        with ⟨sf, hrf, hpcf, hpf, hwf, hmof, hkeepf⟩
      refine ⟨sf, RunsWithin.mono ((hrun13.thenDo hr14).thenDo hrf) (Nat.le_of_eq (by ring)),
        hpcf, fun reg hreg => (hpf reg hreg).trans ((hreg14 reg).trans (hp13 reg hreg)), ?_,
        hmo13_all.trans ((memEqOutside_of_mem_eq hm14).trans hmof), ?_⟩
      · intro r' h1 h2
        by_cases hreq : r'.val = r
        · have hre : r' = ⟨r, hr_lt4⟩ := Fin.ext hreq
          rw [hre, hkeepf m r hm (by omega) (Or.inr (Or.inl (by omega))), read256Int_of_mem_eq (hm14.trans hm13_10)]
          exact hmr_10
        · exact hwf r' (by omega) h2
      · intro a b ha hb hne
        rw [hkeepf a b ha hb (by rcases hne with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr h3)),
            read256Int_of_mem_eq hm14,
            hkeep13 a b ha hb (by rcases hne with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (by omega); exact Or.inr (by omega))]

private def srUdivBound (m j : Nat) : Nat :=
  if m = 1 then 9
  else if j = 0 then 115
  else if m = 2 then 295
  else if j = 2 then 378
  else 621

/-- One step `j` of size-reduction (`112..171`), updating `B` → `colSub B m j q`. -/
private theorem step_sr_step {regions : MemoryRegions} {s : State}
    {s0 k outBase m j : Nat} {B : Mat4} {R : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hjm : j < m) (hmk : m < k)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B) (hlll : IsLLLPrefixAB 65 256 m B)
    (hR1 : 1 ≤ R) (hR_hi : R ≤ 2 ^ 57)
    (hratio : ∀ l : Fin 4, l.val ≤ j → |barNu B ⟨m, by omega⟩ l| ≤ R * barD B ⟨l.val + 1, by omega⟩)
    (hsr_hi : ∀ l : Fin 4, j < l.val → l.val < m → |2 * barNu B ⟨m, by omega⟩ l| ≤ barD B ⟨l.val + 1, by omega⟩)
    (hsmall_m1j0 : m = 1 → |barNu B ⟨m, by omega⟩ 0| ≤ 2 ^ 37)
    (hsmall_j2 : j = 2 → |barNu B ⟨m, by omega⟩ ⟨2, by decide⟩| < 2 ^ 109)
    (hsmall_m2j1 : m = 2 → j = 1 → |barNu B ⟨m, by omega⟩ ⟨1, by decide⟩| < 2 ^ 73)
    (hpc : s.pc = pcOf 112)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 j)
    (hB : BasisInMem s s0 B)
    (hTri : TriBareissPrefix s s0 m B) :
    let q := roundDivSym (barNu B ⟨m, by omega⟩ ⟨j, by omega⟩) (barD B ⟨j + 1, by omega⟩)
    let B' := colSub B ⟨m, by omega⟩ ⟨j, by omega⟩ q
    ∃ s', RunsWithin regions Prog.image s s' (srUdivBound m j + 157 + 113 * (j + 1)) ∧
      s'.pc = (if j = 0 then pcOf 172 else pcOf 112) ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      (1 ≤ j → s'.getReg .x20 = BitVec.ofNat 64 (j - 1)) ∧
      BasisInMem s' s0 B' ∧
      TriBareissPrefix s' s0 m B' ∧
      (∀ l : Fin 4, l.val < j → |barNu B' ⟨m, by omega⟩ l| ≤ (2 * R) * barD B' ⟨l.val + 1, by omega⟩) ∧
      (∀ l : Fin 4, j ≤ l.val → l.val < m → |2 * barNu B' ⟨m, by omega⟩ l| ≤ barD B' ⟨l.val + 1, by omega⟩) ∧
      MemEqOutside s s' s0 (s0 + 512) := by
  intro q B'
  have hm4 : m < 4 := by omega
  have hj4 : j < 4 := by omega
  have hd_pos : ∀ p : Fin 5, p.val ≤ k → 0 < barD B p := fun p hp => barD_pos (by omega) hk4 B hpad hdet p hp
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
  have hnumj_abs : |barNu B ⟨m, hm4⟩ ⟨j, hj4⟩| ≤ R * barD B ⟨j + 1, by omega⟩ := hratio ⟨j, hj4⟩ le_rfl
  have hnumj_165 : |barNu B ⟨m, hm4⟩ ⟨j, hj4⟩| ≤ 2 ^ 165 := by
    have h1 : R * barD B ⟨j + 1, by omega⟩ ≤ 2 ^ 57 * 2 ^ 108 :=
      mul_le_mul hR_hi hdj1_108 (le_of_lt hdj1_pos) (by decide)
    have h2 : (2 ^ 57 : Int) * 2 ^ 108 = 2 ^ 165 := by decide
    linarith
  have hq_abs : |q| ≤ R + 1 := by
    have h1 := roundDivSym_abs_le (a := barNu B ⟨m, hm4⟩ ⟨j, hj4⟩) (b := barD B ⟨j + 1, by omega⟩) hdj1_pos
    have hdiv : |barNu B ⟨m, hm4⟩ ⟨j, hj4⟩| / barD B ⟨j + 1, by omega⟩ ≤ R := by
      rw [Int.ediv_le_iff_le_mul hdj1_pos]; linarith [hnumj_abs, hdj1_pos]
    linarith
  have hq_lo : -(2 ^ 63) ≤ q := by rw [abs_le] at hq_abs; omega
  have hq_hi : q < 2 ^ 63 := by rw [abs_le] at hq_abs; omega
  set N_div : Nat := 2 * (barNu B ⟨m, hm4⟩ ⟨j, hj4⟩).natAbs + (barD B ⟨j + 1, by omega⟩).toNat
  set D_div : Nat := 2 * (barD B ⟨j + 1, by omega⟩).toNat
  have hN_bound : N_div < 2 ^ 248 := by
    dsimp only [N_div]; rw [abs_le] at hnumj_165; omega
  have hud_le : udivBound N_div D_div ≤ srUdivBound m j := by
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · have hj0 : j = 0 := by omega
      subst hj0
      have hnu : |barNu B ⟨1, hm4⟩ ⟨0, hj4⟩| ≤ 2 ^ 37 := hsmall_m1j0 rfl
      have hd1 : barD B ⟨0 + 1, by omega⟩ ≤ 2 ^ 36 := by simpa using hd_le 1 (by omega)
      have hN64 : N_div < 2 ^ 64 := by dsimp only [N_div]; rw [abs_le] at hnu; omega
      have hD64 : D_div < 2 ^ 64 := by dsimp only [D_div]; omega
      unfold udivBound srUdivBound; rw [ite_eq_left ⟨hN64, hD64⟩]; decide
    · have hj_cases : j = 0 ∨ j = 1 := by omega
      rcases hj_cases with rfl | rfl
      · have hd1 : barD B ⟨0 + 1, by omega⟩ ≤ 2 ^ 36 := by simpa using hd_le 1 (by omega)
        have hnu0 : |barNu B ⟨2, hm4⟩ ⟨0, hj4⟩| ≤ 2 ^ 93 := by
          have h1 : R * barD B ⟨0 + 1, by omega⟩ ≤ 2 ^ 57 * 2 ^ 36 := mul_le_mul hR_hi hd1 (le_of_lt hdj1_pos) (by decide)
          have h2 : (2 ^ 57 : Int) * 2 ^ 36 = 2 ^ 93 := by decide
          linarith
        have hD38 : D_div < 2 ^ 38 := by dsimp only [D_div]; omega
        have hN104 : N_div < 2 ^ 104 := by dsimp only [N_div]; rw [abs_le] at hnu0; omega
        unfold udivBound srUdivBound; simp only [show ¬((2 : Nat) = 1) by decide, ↓reduceIte]
        by_cases h64 : N_div < 2 ^ 64 ∧ D_div < 2 ^ 64
        · rw [ite_eq_left h64]; decide
        · rw [ite_eq_right h64, ite_eq_left ⟨hD38, hN104⟩]
      · have hnu1 : |barNu B ⟨2, hm4⟩ ⟨1, hj4⟩| < 2 ^ 73 := hsmall_m2j1 rfl rfl
        have hd2 : barD B ⟨1 + 1, by omega⟩ ≤ (2 ^ 36) ^ 2 := by simpa using hd_le 2 (by omega)
        have h72 : ((2 ^ 36 : Int)) ^ 2 = 2 ^ 72 := by decide
        have hN93 : N_div < 2 ^ 93 := by dsimp only [N_div]; rw [abs_lt] at hnu1; rw [h72] at hd2; omega
        unfold udivBound srUdivBound
        simp only [show ¬((2 : Nat) = 1) by decide, show ¬((1 : Nat) = 0) by decide, ↓reduceIte]
        by_cases h64 : N_div < 2 ^ 64 ∧ D_div < 2 ^ 64
        · rw [ite_eq_left h64]; decide
        · rw [ite_eq_right h64]
          by_cases h104 : D_div < 2 ^ 38 ∧ N_div < 2 ^ 104
          · rw [ite_eq_left h104]; decide
          · rw [ite_eq_right h104]
            by_cases h156 : D_div < 2 ^ 38 ∧ N_div < 2 ^ 156
            · rw [ite_eq_left h156]; decide
            · rw [ite_eq_right h156, ite_eq_left hN93]
    · have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · have hd1 : barD B ⟨0 + 1, by omega⟩ ≤ 2 ^ 36 := by simpa using hd_le 1 (by omega)
        have hnu0 : |barNu B ⟨3, hm4⟩ ⟨0, hj4⟩| ≤ 2 ^ 93 := by
          have h1 : R * barD B ⟨0 + 1, by omega⟩ ≤ 2 ^ 57 * 2 ^ 36 := mul_le_mul hR_hi hd1 (le_of_lt hdj1_pos) (by decide)
          have h2 : (2 ^ 57 : Int) * 2 ^ 36 = 2 ^ 93 := by decide
          linarith
        have hD38 : D_div < 2 ^ 38 := by dsimp only [D_div]; omega
        have hN104 : N_div < 2 ^ 104 := by dsimp only [N_div]; rw [abs_le] at hnu0; omega
        unfold udivBound srUdivBound; simp only [show ¬((3 : Nat) = 1) by decide, ↓reduceIte]
        by_cases h64 : N_div < 2 ^ 64 ∧ D_div < 2 ^ 64
        · rw [ite_eq_left h64]; decide
        · rw [ite_eq_right h64, ite_eq_left ⟨hD38, hN104⟩]
      · have hN217 : N_div < 2 ^ 217 := by dsimp only [N_div]; rw [abs_le] at hnumj_165; omega
        unfold udivBound srUdivBound
        simp only [show ¬((3 : Nat) = 1) by decide, show ¬((1 : Nat) = 0) by decide, show ¬((3 : Nat) = 2) by decide, show ¬((1 : Nat) = 2) by decide, ↓reduceIte]
        by_cases h64 : N_div < 2 ^ 64 ∧ D_div < 2 ^ 64
        · rw [ite_eq_left h64]; decide
        · rw [ite_eq_right h64]
          by_cases h104 : D_div < 2 ^ 38 ∧ N_div < 2 ^ 104
          · rw [ite_eq_left h104]; decide
          · rw [ite_eq_right h104]
            by_cases h156 : D_div < 2 ^ 38 ∧ N_div < 2 ^ 156
            · rw [ite_eq_left h156]; decide
            · rw [ite_eq_right h156]
              by_cases h93 : N_div < 2 ^ 93
              · rw [ite_eq_left h93]; decide
              · rw [ite_eq_right h93]
                by_cases h124 : N_div < 2 ^ 124
                · rw [ite_eq_left h124]; decide
                · rw [ite_eq_right h124, ite_eq_left hN217]
      · have hnu2 : |barNu B ⟨3, hm4⟩ ⟨2, hj4⟩| < 2 ^ 109 := hsmall_j2 rfl
        have hN124 : N_div < 2 ^ 124 := by dsimp only [N_div]; rw [abs_lt] at hnu2; omega
        unfold udivBound srUdivBound
        simp only [show ¬((3 : Nat) = 1) by decide, show ¬((2 : Nat) = 0) by decide, show ¬((3 : Nat) = 2) by decide, ↓reduceIte]
        by_cases h64 : N_div < 2 ^ 64 ∧ D_div < 2 ^ 64
        · rw [ite_eq_left h64]; decide
        · rw [ite_eq_right h64]
          by_cases h104 : D_div < 2 ^ 38 ∧ N_div < 2 ^ 104
          · rw [ite_eq_left h104]; decide
          · rw [ite_eq_right h104]
            by_cases h156 : D_div < 2 ^ 38 ∧ N_div < 2 ^ 156
            · rw [ite_eq_left h156]; decide
            · rw [ite_eq_right h156]
              by_cases h93 : N_div < 2 ^ 93
              · rw [ite_eq_left h93]; decide
              · rw [ite_eq_right h93, ite_eq_left hN124]
  have hratio' : ∀ l : Fin 4, l.val < j → |barNu B' ⟨m, hm4⟩ l| ≤ (2 * R) * barD B' ⟨l.val + 1, by omega⟩ := by
    intro l hl
    rw [barNu_colSub_lt B ⟨m, hm4⟩ ⟨j, hj4⟩ l hl hjm q,
        barD_colSub B ⟨m, hm4⟩ ⟨j, hj4⟩ hjm q ⟨l.val + 1, by omega⟩]
    exact ratio_bound_step (hd_pos ⟨l.val + 1, by omega⟩ (by dsimp; omega)) hR1 (hratio l (by omega)) (hlll.1 ⟨j, hj4⟩ l hl hjm) hq_abs
  have hsr_hi' : ∀ l : Fin 4, j ≤ l.val → l.val < m → |2 * barNu B' ⟨m, hm4⟩ l| ≤ barD B' ⟨l.val + 1, by omega⟩ := by
    intro l hjl hlm
    rw [barD_colSub B ⟨m, hm4⟩ ⟨j, hj4⟩ hjm q ⟨l.val + 1, by omega⟩]
    by_cases heq : l.val = j
    · have hleq : l = ⟨j, hj4⟩ := Fin.ext heq; rw [hleq, barNu_colSub_eq B ⟨m, hm4⟩ ⟨j, hj4⟩ hjm q]
      exact roundDivSym_spec hdj1_pos
    · rw [barNu_colSub_gt B ⟨m, hm4⟩ ⟨j, hj4⟩ l (by dsimp; omega) hlm q]; exact hsr_hi l (by omega) hlm
  have hsl_mj := ScratchSlot.tri (r := m) (c := j) hlay hm4 (by omega)
  have hsl_jj := ScratchSlot.tri (r := j) (c := j) hlay hj4 le_rfl
  have hsl_t0 := ScratchSlot.tmp0 hlay
  -- 112..122: tri_ptr(m,j), tri_ptr(j,j), i256_round_div
  rcases step_addi (regions := regions) (Prog.f_112 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_113 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_jal (regions := regions) (target := 290) (Prog.f_114 s2 hpc2) hpc2 (by decide) with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases spec_tri_ptr regions s3 s0 m j 115 hpc3
    (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs3, bv64_add_zero])
    (by rw [hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x20 (by decide), hs4, bv64_add_zero])
    (hrd3 (by decide)) (by decide) hm4 (by omega) with ⟨s4, hr4s, hpc4, hm4s, ha0_4, hreg4⟩
  rcases step_addi (regions := regions) (Prog.f_115 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have hs7_5 : s5.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m j) := by rw [hrd5 (by decide), ha0_4, bv64_add_zero]
  have hp5 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s5.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hfr5 _ (by decide), hreg4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
  rcases step_addi (regions := regions) (Prog.f_116 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  rcases step_addi (regions := regions) (Prog.f_117 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  rcases step_jal (regions := regions) (target := 290) (Prog.f_118 s7 hpc7) hpc7 (by decide) with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  rcases spec_tri_ptr regions s8 s0 j j 119 hpc8
    (by rw [hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hp5 .x8 (by decide), hs0])
    (by rw [hfr8 .x10 (by decide), hfr7 .x10 (by decide), hrd6 (by decide), hp5 .x20 (by decide), hs4, bv64_add_zero])
    (by rw [hfr8 .x11 (by decide), hrd7 (by decide), hfr6 .x20 (by decide), hp5 .x20 (by decide), hs4, bv64_add_zero])
    (hrd8 (by decide)) (by decide) hj4 le_rfl with ⟨s9, hr9, hpc9, hm9, ha0_9, hreg9⟩
  rcases step_addi (regions := regions) (Prog.f_119 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
  rcases step_addi (regions := regions) (Prog.f_120 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
  rcases step_addi (regions := regions) (Prog.f_121 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
  rcases step_jal (regions := regions) (target := 645) (Prog.f_122 s12 hpc12) hpc12 (by decide) with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
  have hm13_0 : s13.mem = s.mem :=
    hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4s.trans (hm3.trans (hm2.trans hm1)))))))))))
  have hp13 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s13.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl <;>
      rw [hfr13 _ (by decide), hfr12 _ (by decide), hfr11 _ (by decide), hfr10 _ (by decide),
          hreg9 _ (by decide), hfr8 _ (by decide), hfr7 _ (by decide), hfr6 _ (by decide), hp5 _ (by decide)]
  have hmj_13 : read256Int s13 (triAddr s0 m j) = barNu B ⟨m, hm4⟩ ⟨j, hj4⟩ := by
    rw [read256Int_of_mem_eq hm13_0]; exact hTri.2 ⟨m, hm4⟩ ⟨j, hj4⟩ hjm le_rfl
  have hjj_13 : read256Int s13 (triAddr s0 j j) = barD B ⟨j + 1, by omega⟩ := by
    rw [read256Int_of_mem_eq hm13_0]; exact hTri.1 ⟨j, hj4⟩ (by dsimp; omega)
  rcases spec_i256_round_div regions s13 (s0 + Prog.OFF_TMP0) (triAddr s0 m j) (triAddr s0 j j) 123 hpc13
    (by rw [hfr13 .x10 (by decide), hfr12 .x10 (by decide), hrd11 (by decide), hfr10 .x8 (by decide), hreg9 .x8 (by decide), hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hp5 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfr13 .x11 (by decide), hrd12 (by decide), hfr11 .x23 (by decide), hfr10 .x23 (by decide), hreg9 .x23 (by decide), hfr8 .x23 (by decide), hfr7 .x23 (by decide), hfr6 .x23 (by decide), hs7_5, bv64_add_zero])
    (by rw [hfr13 .x12 (by decide), hfr12 .x12 (by decide), hfr11 .x12 (by decide), hrd10 (by decide), ha0_9, bv64_add_zero])
    (hrd13 (by decide)) (by decide) hsl_t0 hsl_mj hsl_jj
    (by rw [hjj_13]; omega) (by rw [hjj_13]; omega) (by rw [hmj_13, hjj_13]; exact hN_bound)
    with ⟨s14, hr14, hpc14, htmp0_14, ha0_14, hmo14, hps14⟩
  rw [hmj_13, hjj_13] at hr14 htmp0_14 ha0_14
  have hr14' : RunsWithin regions Prog.image s13 s14 (srUdivBound m j + 69) :=
    RunsWithin.mono hr14 (by dsimp only [N_div, D_div] at hud_le; omega)
  have hrun14 : RunsWithin regions Prog.image s s14 (srUdivBound m j + 98) :=
    RunsWithin.mono (((((((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4s).thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12).thenDo hr13).thenDo hr14') (by omega)
  have hmo14_0 : MemEqOutside s s14 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0 + 32) :=
    (memEqOutside_of_mem_eq hm13_0).trans hmo14
  have hp14 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s14.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hps14 _ (by decide), hp13 _ (by decide)]
  change s14.getReg .x10 = BitVec.ofInt 64 q at ha0_14
  have hto170 : ∃ s170, RunsWithin regions Prog.image s14 s170 (57 + 113 * (j + 1)) ∧
      s170.pc = pcOf 170 ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s170.getReg reg = s.getReg reg) ∧
      BasisInMem s170 s0 B' ∧
      TriBareissPrefix s170 s0 m B' ∧
      MemEqOutside s s170 s0 (s0 + 512) := by
    by_cases hq0 : q = 0
    · have hB'eq : B' = B := by change colSub B ⟨m, hm4⟩ ⟨j, hj4⟩ q = B; rw [hq0]; exact colSub_zero _ _ _
      rcases step_beq_true (regions := regions) (target := 170) (Prog.f_123 s14 hpc14) hpc14
        (by rw [ha0_14, hq0, getReg_x0]; rfl) (by decide) with ⟨s15, hr15, hpc15, hm15, hreg15⟩
      have hmo15 : MemEqOutside s s15 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0 + 32) :=
        hmo14_0.trans (memEqOutside_of_mem_eq hm15)
      refine ⟨s15, RunsWithin.mono hr15 (by omega), hpc15,
        fun reg hreg => (hreg15 reg).trans (hp14 reg hreg),
        by rw [hB'eq]; exact basisInMem_of_memEqOutside hlay hB hmo15 (by unfold Prog.OFF_TMP0; omega),
        ⟨fun r hr => by
           rw [hB'eq, read256Int_of_memEqOutside hmo15 (ScratchSlot.tri (r := r.val) (c := r.val) hlay r.isLt le_rfl).hlt
             (Or.inl (by have := triAddr_lt_tmp0 (s0 := s0) (r := r.val) (c := r.val) r.isLt le_rfl; omega))]
           exact hTri.1 r hr,
         fun r c hcr hrm => by
           rw [hB'eq, read256Int_of_memEqOutside hmo15 (ScratchSlot.tri (r := r.val) (c := c.val) hlay r.isLt (by omega)).hlt
             (Or.inl (by have := triAddr_lt_tmp0 (s0 := s0) (r := r.val) (c := c.val) r.isLt (by omega); omega))]
           exact hTri.2 r c hcr hrm⟩,
        memEqOutside_widen hmo15 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)⟩
    · have hne0 : s14.getReg .x10 ≠ s14.getReg .x0 := by
        rw [ha0_14, getReg_x0]; intro h; exact hq0 ((bv64_ofInt_eq_zero_iff hq_lo hq_hi).mp h)
      rcases step_beq_false (regions := regions) (Prog.f_123 s14 hpc14) hpc14 hne0 with ⟨s15, hr15, hpc15, hm15, hreg15⟩
      rcases step_addi (regions := regions) (Prog.f_124 s15 hpc15) hpc15 with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
      have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
      have hp16 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s16.getReg reg = s.getReg reg := by
        intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hfr16 _ (by decide), hreg15, hp14 _ (by decide)]
      have hs5_16 : s16.getReg .x21 = BitVec.ofInt 64 q := by
        rw [hrd16 (by decide), hreg15, ha0_14, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have hB16 : BasisInMem s16 s0 B :=
        basisInMem_of_memEqOutside hlay hB (hmo14_0.trans (memEqOutside_of_mem_eq hm16_14)) (by unfold Prog.OFF_TMP0; omega)
      -- 125..148 -> 149: unrolled 4-row B[m] -= q * B[j] (28 cyc)
      rcases step_sr_b_unrolled hlay hm4 hj4 hjm hpc16
        ((hp16 .x8 (by decide)).trans hs0) ((hp16 .x19 (by decide)).trans hs3)
        ((hp16 .x20 (by decide)).trans hs4) hs5_16 hB16
        with ⟨s17, hr17, hpc17, hreg17, hB17, hmo17⟩
      have hp17 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s17.getReg reg = s.getReg reg := by
        intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hreg17 _ (by decide), hp16 _ (by decide)]
      -- 149..157: s7 = triAddr s0 m 0, s8 = triAddr s0 j 0, s6 = 0 (27 cyc)
      rcases step_addi (regions := regions) (Prog.f_149 s17 hpc17) hpc17 with ⟨t1, hrt1, hpct1, hmt1, hrdt1, hfrt1⟩
      rcases step_addi (regions := regions) (Prog.f_150 t1 hpct1) hpct1 with ⟨t2, hrt2, hpct2, hmt2, hrdt2, hfrt2⟩
      rcases step_jal (regions := regions) (target := 290) (Prog.f_151 t2 hpct2) hpct2 (by decide) with ⟨t3, hrt3, hpct3, hmt3, hrdt3, hfrt3⟩
      rcases spec_tri_ptr regions t3 s0 m 0 152 hpct3
        (by rw [hfrt3 .x8 (by decide), hfrt2 .x8 (by decide), hfrt1 .x8 (by decide), hp17 .x8 (by decide), hs0])
        (by rw [hfrt3 .x10 (by decide), hfrt2 .x10 (by decide), hrdt1 (by decide), hp17 .x19 (by decide), hs3, bv64_add_zero])
        (by rw [hfrt3 .x11 (by decide), hrdt2 (by decide), getReg_x0]; rfl)
        (hrdt3 (by decide)) (by decide) hm4 (Nat.zero_le _) with ⟨t4, hrt4, hpct4, hmt4, ha0_t4, hregt4⟩
      rcases step_addi (regions := regions) (Prog.f_152 t4 hpct4) hpct4 with ⟨t5, hrt5, hpct5, hmt5, hrdt5, hfrt5⟩
      have hs7_t5 : t5.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m 0) := by rw [hrdt5 (by decide), ha0_t4, bv64_add_zero]
      have hpt5 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), t5.getReg reg = s.getReg reg := by
        intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hfrt5 _ (by decide), hregt4 _ (by decide), hfrt3 _ (by decide), hfrt2 _ (by decide), hfrt1 _ (by decide), hp17 _ (by decide)]
      rcases step_addi (regions := regions) (Prog.f_153 t5 hpct5) hpct5 with ⟨t6, hrt6, hpct6, hmt6, hrdt6, hfrt6⟩
      rcases step_addi (regions := regions) (Prog.f_154 t6 hpct6) hpct6 with ⟨t7, hrt7, hpct7, hmt7, hrdt7, hfrt7⟩
      rcases step_jal (regions := regions) (target := 290) (Prog.f_155 t7 hpct7) hpct7 (by decide) with ⟨t8, hrt8, hpct8, hmt8, hrdt8, hfrt8⟩
      rcases spec_tri_ptr regions t8 s0 j 0 156 hpct8
        (by rw [hfrt8 .x8 (by decide), hfrt7 .x8 (by decide), hfrt6 .x8 (by decide), hpt5 .x8 (by decide), hs0])
        (by rw [hfrt8 .x10 (by decide), hfrt7 .x10 (by decide), hrdt6 (by decide), hpt5 .x20 (by decide), hs4, bv64_add_zero])
        (by rw [hfrt8 .x11 (by decide), hrdt7 (by decide), getReg_x0]; rfl)
        (hrdt8 (by decide)) (by decide) hj4 (Nat.zero_le _) with ⟨t9, hrt9, hpct9, hmt9, ha0_t9, hregt9⟩
      rcases step_addi (regions := regions) (Prog.f_156 t9 hpct9) hpct9 with ⟨t10, hrt10, hpct10, hmt10, hrdt10, hfrt10⟩
      rcases step_addi (regions := regions) (Prog.f_157 t10 hpct10) hpct10 with ⟨s18, hr18, hpc18, hm18, hrd18, hfr18⟩
      have hm18_17 : s18.mem = s17.mem := hm18.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))))))))
      have hmo18_14 : MemEqOutside s14 s18 s0 (s0 + 128) :=
        (memEqOutside_of_mem_eq hm16_14).trans ((memEqOutside_widen hmo17 (by omega) (by omega)).trans (memEqOutside_of_mem_eq hm18_17))
      have hp18 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s18.getReg reg = s.getReg reg := by
        intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl|rfl|rfl|rfl|rfl <;>
          rw [hfr18 _ (by decide), hfrt10 _ (by decide), hregt9 _ (by decide), hfrt8 _ (by decide), hfrt7 _ (by decide), hfrt6 _ (by decide), hpt5 _ (by decide)]
      have hs7_18 : s18.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m 0) := by
        rw [hfr18 .x23 (by decide), hfrt10 .x23 (by decide), hregt9 .x23 (by decide), hfrt8 .x23 (by decide), hfrt7 .x23 (by decide), hfrt6 .x23 (by decide), hs7_t5]
      have hs8_18 : s18.getReg .x24 = BitVec.ofNat 64 (triAddr s0 j 0) := by
        rw [hfr18 .x24 (by decide), hrdt10 (by decide), ha0_t9, bv64_add_zero]
      have hs6_18 : s18.getReg .x22 = BitVec.ofNat 64 0 := by rw [hrd18 (by decide), getReg_x0]; rfl
      have hbd_nu : ∀ r' : Fin 4, r'.val ≤ j →
          let y := if r'.val = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, hj4⟩ r';
          -(2 ^ 254) < q * y ∧ q * y < 2 ^ 254 ∧ -(2 ^ 254) < barNu B ⟨m, hm4⟩ r' ∧ barNu B ⟨m, hm4⟩ r' < 2 ^ 254 := by
        intro r' hr'; dsimp only
        have hdl1_108 := hd_le108 r' (by omega)
        have hy_abs : |(if r'.val = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, hj4⟩ r')| ≤ 2 ^ 108 := by
          split_ifs with hreq
          · rw [abs_of_pos hdj1_pos]; exact hdj1_108
          · have hsr := hlll.1 ⟨j, hj4⟩ r' (by dsimp; omega) hjm
            rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at hsr; omega
        have hqy : |q * (if r'.val = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, hj4⟩ r')| ≤ (R + 1) * 2 ^ 108 := by
          rw [abs_mul]; exact mul_le_mul hq_abs hy_abs (abs_nonneg _) (by omega)
        have hmr_abs : |barNu B ⟨m, hm4⟩ r'| ≤ R * 2 ^ 108 := by
          have h1 := hratio r' hr'
          have h2 : R * barD B ⟨r'.val + 1, by omega⟩ ≤ R * 2 ^ 108 := mul_le_mul_of_nonneg_left hdl1_108 (by omega)
          linarith
        have h59 : (R + 1) * 2 ^ 108 ≤ 2 ^ 59 * 2 ^ 108 := by omega
        have h57 : R * 2 ^ 108 ≤ 2 ^ 57 * 2 ^ 108 := by omega
        have h167 : (2 ^ 59 : Int) * 2 ^ 108 < 2 ^ 254 := by decide
        have h165 : (2 ^ 57 : Int) * 2 ^ 108 < 2 ^ 254 := by decide
        rw [abs_le] at hqy hmr_abs; exact ⟨by omega, by omega, by omega, by omega⟩
      have hread18_tri : ∀ a b : Nat, a < 4 → b ≤ a → read256Int s18 (triAddr s0 a b) = read256Int s (triAddr s0 a b) := by
        intro a b ha hb
        have hsl := ScratchSlot.tri (r := a) (c := b) hlay ha hb
        rw [read256Int_of_memEqOutside hmo18_14 hsl.hlt (Or.inr triAddr_ge_offM),
            read256Int_of_memEqOutside hmo14_0 hsl.hlt (Or.inl (by have := triAddr_lt_tmp0 (s0 := s0) (r := a) (c := b) ha hb; omega))]
      rcases step_sr_m_loop hlay hm4 hjm hbd_nu (j + 1) 0 (by omega) (by omega) hpc18
        ((hp18 .x8 (by decide)).trans hs0) ((hp18 .x19 (by decide)).trans hs3)
        ((hp18 .x20 (by decide)).trans hs4) hs6_18 hs7_18 hs8_18
        (by rw [read256Int_of_memEqOutside hmo18_14 hsl_t0.hlt (Or.inr (by unfold Prog.OFF_TMP0; omega))]; exact htmp0_14)
        (fun r' _ hr' => by rw [hread18_tri m r'.val hm4 (by omega)]; exact hTri.2 ⟨m, hm4⟩ r' (by dsimp; omega) le_rfl)
        (fun r' _ hr' => by
          rw [hread18_tri j r'.val hj4 hr']
          split_ifs with hreq
          · rw [hreq]; exact hTri.1 ⟨j, hj4⟩ (by dsimp; omega)
          · exact hTri.2 ⟨j, hj4⟩ r' (by dsimp; omega) (by dsimp; omega))
        with ⟨s19, hr19, hpc19, hp19, hnu19, hmo19, hkeep19⟩
      have hrun_hd := (((((((((((((hr15.thenDo hr16).thenDo hr17).thenDo hrt1).thenDo hrt2).thenDo hrt3).thenDo hrt4).thenDo hrt5).thenDo hrt6).thenDo hrt7).thenDo hrt8).thenDo hrt9).thenDo hrt10).thenDo hr18)
      refine ⟨s19, RunsWithin.mono (hrun_hd.thenDo hr19) (by omega), hpc19,
        fun reg hreg => (hp19 reg hreg).trans (hp18 reg hreg),
        basisInMem_of_memEqOutside hlay (fun c row => by rw [getMem_of_mem_eq hm18_17]; exact hB17 c row) hmo19 le_rfl,
        ⟨fun r hr => by
           rw [barD_colSub B ⟨m, hm4⟩ ⟨j, hj4⟩ hjm q ⟨r.val + 1, by omega⟩,
               hkeep19 r.val r.val r.isLt le_rfl (by by_cases hrm : r.val = m; exact Or.inr (Or.inr (by omega)); exact Or.inl hrm),
               hread18_tri r.val r.val r.isLt le_rfl]
           exact hTri.1 r hr,
         fun r c hcr hrm => by
           by_cases hrm_eq : r.val = m
           · have hre : r = ⟨m, hm4⟩ := Fin.ext hrm_eq; subst hre
             by_cases hcj : c.val ≤ j
             · exact hnu19 c (Nat.zero_le _) hcj
             · rw [barNu_colSub_gt B ⟨m, hm4⟩ ⟨j, hj4⟩ c (by dsimp; omega) hcr q,
                   hkeep19 m c.val hm4 (by omega) (Or.inr (Or.inr (by omega))),
                   hread18_tri m c.val hm4 (by omega)]
               exact hTri.2 ⟨m, hm4⟩ c hcr le_rfl
           · rw [barNu_colSub_prefix B ⟨m, hm4⟩ ⟨j, hj4⟩ r c (by dsimp; omega) hcr q,
                 hkeep19 r.val c.val r.isLt (by omega) (Or.inl hrm_eq),
                 hread18_tri r.val c.val r.isLt (by omega)]
             exact hTri.2 r c hcr hrm⟩,
        (memEqOutside_widen hmo14_0 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)).trans
          ((memEqOutside_widen hmo18_14 le_rfl (by omega)).trans (memEqOutside_widen hmo19 (by omega) le_rfl))⟩
  rcases hto170 with ⟨s170, hr170, hpc170, hp170, hB170, hTri170, hmo170⟩
  rcases step_addi (regions := regions) (Prog.f_170 s170 hpc170) hpc170 with ⟨s171, hr171, hpc171, hm171, hrd171, hfr171⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hs4_neg : s171.getReg .x20 = -1#64 := by rw [hrd171 (by decide), hp170 .x20 (by decide), hs4]; decide
    rcases step_bge_false (regions := regions) (Prog.f_171 s171 hpc171) hpc171
      (by rw [hs4_neg, getReg_x0]; decide) with ⟨sf, hrf, hpcf, hmf, hregf⟩
    refine ⟨sf, RunsWithin.mono (((hrun14.thenDo hr170).thenDo hr171).thenDo hrf) (by omega),
      by simpa using hpcf,
      by rw [hregf, hfr171 .x8 (by decide), hp170 .x8 (by decide), hs0],
      by rw [hregf, hfr171 .x9 (by decide), hp170 .x9 (by decide), hs1],
      by rw [hregf, hfr171 .x18 (by decide), hp170 .x18 (by decide), hs2],
      by rw [hregf, hfr171 .x19 (by decide), hp170 .x19 (by decide), hs3],
      fun h => by omega,
      fun c row => by rw [getMem_of_mem_eq (hmf.trans hm171)]; exact hB170 c row,
      ⟨fun r hr => by rw [read256Int_of_mem_eq (hmf.trans hm171)]; exact hTri170.1 r hr,
       fun r c hcr hrm => by rw [read256Int_of_mem_eq (hmf.trans hm171)]; exact hTri170.2 r c hcr hrm⟩,
      hratio', hsr_hi', hmo170.trans (memEqOutside_of_mem_eq (hmf.trans hm171))⟩
  · have hj1 : 1 ≤ j := by omega
    have hs4_dec : s171.getReg .x20 = BitVec.ofNat 64 (j - 1) := by
      rw [hrd171 (by decide), hp170 .x20 (by decide), hs4, show j = (j - 1) + 1 by omega]; exact bv64_add_neg1 (j - 1)
    rcases step_bge_true (regions := regions) (target := 112) (Prog.f_171 s171 hpc171) hpc171
      (by rw [hs4_dec, getReg_x0, show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv64_slt_ofNat_iff (j - 1) 0 (by omega) (by decide)]; simp)
      (by decide) with ⟨sf, hrf, hpcf, hmf, hregf⟩
    refine ⟨sf, RunsWithin.mono (((hrun14.thenDo hr170).thenDo hr171).thenDo hrf) (by omega),
      by rw [ite_eq_right hj0]; exact hpcf,
      by rw [hregf, hfr171 .x8 (by decide), hp170 .x8 (by decide), hs0],
      by rw [hregf, hfr171 .x9 (by decide), hp170 .x9 (by decide), hs1],
      by rw [hregf, hfr171 .x18 (by decide), hp170 .x18 (by decide), hs2],
      by rw [hregf, hfr171 .x19 (by decide), hp170 .x19 (by decide), hs3],
      fun _ => by rw [hregf, hs4_dec],
      fun c row => by rw [getMem_of_mem_eq (hmf.trans hm171)]; exact hB170 c row,
      ⟨fun r hr => by rw [read256Int_of_mem_eq (hmf.trans hm171)]; exact hTri170.1 r hr,
       fun r c hcr hrm => by rw [read256Int_of_mem_eq (hmf.trans hm171)]; exact hTri170.2 r c hcr hrm⟩,
      hratio', hsr_hi', hmo170.trans (memEqOutside_of_mem_eq (hmf.trans hm171))⟩

private def srRemBound (m : Nat) : Nat → Nat
  | 0 => if m = 1 then 279 else 385
  | 1 => if m = 3 then 1389 else 1063
  | _ => 2263

def srBound : Nat → Nat | 1 => 280 | 2 => 1064 | _ => 2264

/-- Stage 3 (v3): Full size reduction of column `m` (`111..171 -> 172`, `≤ srBound m` cycles). -/
theorem spec_size_reduce {regions : MemoryRegions} {s : State}
    {s0 k outBase m : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hlat : ColumnsInLattice hk4 basis B)
    (hpad : RowPadded k B) (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2) (hbdet : basis.det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B) (hlll : IsLLLPrefixAB 65 256 m B)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 111)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B)
    (hTri : TriBareissInMem s s0 (m + 1) B) :
    ∃ s' B', RunsWithin regions Prog.image s s' (srBound m) ∧
      s'.pc = pcOf 172 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      BasisInMem s' s0 B' ∧
      TriBareissPrefix s' s0 m B' ∧
      (∀ l : Fin 4, l.val < m → |2 * barNu B' ⟨m, by omega⟩ l| ≤ barD B' ⟨l.val + 1, by omega⟩) ∧
      ColumnsInLattice hk4 basis B' ∧
      RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
      (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
      GsoBounded k (2 ^ 36) B' ∧
      IsLLLPrefixAB 65 256 m B' ∧
      (∀ p : Fin 5, barD B' p = barD B p) ∧
      (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37) ∧
      MemEqOutside s s' s0 (s0 + 512) := by
  have hm4 : m < 4 := by omega
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by intro h; rw [h] at hdet; exact hbdet (by nlinarith)
  have hloop : ∀ (j : Nat), ∀ {st : State} {Bc : Mat4} (R : Int),
      j < m → 1 ≤ R → R * 2 ^ (j + 1) ≤ 2 ^ 58 →
      (m = 1 → |barNu Bc ⟨m, hm4⟩ 0| ≤ 2 ^ 37) →
      (j = 2 → |barNu Bc ⟨m, hm4⟩ ⟨2, by decide⟩| < 2 ^ 109) →
      (m = 2 → j = 1 → |barNu Bc ⟨m, hm4⟩ ⟨1, by decide⟩| < 2 ^ 73) →
      st.pc = pcOf 112 →
      st.getReg .x8 = BitVec.ofNat 64 s0 → st.getReg .x9 = BitVec.ofNat 64 k →
      st.getReg .x18 = BitVec.ofNat 64 outBase → st.getReg .x19 = BitVec.ofNat 64 m →
      st.getReg .x20 = BitVec.ofNat 64 j →
      BasisInMem st s0 Bc →
      TriBareissPrefix st s0 m Bc →
      ColumnsInLattice hk4 basis Bc → RowPadded k Bc → (∀ c : Fin 4, k ≤ c.val → ∀ r, Bc c r = 0) →
      (extractBasis hk4 Bc).det ^ 2 = basis.det ^ 2 →
      GsoBounded k (2 ^ 36) Bc → IsLLLPrefixAB 65 256 m Bc → (∀ p : Fin 5, barD Bc p = barD B p) →
      (∀ c : Fin 4, c.val < k → c.val ≠ m → normSq4 (Bc c) ≤ 2 ^ 37) →
      (∀ l : Fin 4, l.val ≤ j → |barNu Bc ⟨m, hm4⟩ l| ≤ R * barD Bc ⟨l.val + 1, by omega⟩) →
      (∀ l : Fin 4, j < l.val → l.val < m → |2 * barNu Bc ⟨m, hm4⟩ l| ≤ barD Bc ⟨l.val + 1, by omega⟩) →
      ∃ sf Bf, RunsWithin regions Prog.image st sf (srRemBound m j) ∧
        sf.pc = pcOf 172 ∧
        sf.getReg .x8 = BitVec.ofNat 64 s0 ∧ sf.getReg .x9 = BitVec.ofNat 64 k ∧
        sf.getReg .x18 = BitVec.ofNat 64 outBase ∧ sf.getReg .x19 = BitVec.ofNat 64 m ∧
        BasisInMem sf s0 Bf ∧
        TriBareissPrefix sf s0 m Bf ∧
        (∀ l : Fin 4, l.val < m → |2 * barNu Bf ⟨m, hm4⟩ l| ≤ barD Bf ⟨l.val + 1, by omega⟩) ∧
        ColumnsInLattice hk4 basis Bf ∧ RowPadded k Bf ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, Bf c r = 0) ∧
        (extractBasis hk4 Bf).det ^ 2 = basis.det ^ 2 ∧
        GsoBounded k (2 ^ 36) Bf ∧ IsLLLPrefixAB 65 256 m Bf ∧ (∀ p : Fin 5, barD Bf p = barD B p) ∧
        (∀ c : Fin 4, c.val < k → c.val ≠ m → normSq4 (Bf c) ≤ 2 ^ 37) ∧
        MemEqOutside st sf s0 (s0 + 512) := by
    intro j; induction j with
    | zero =>
      intro st Bc R hjm hR1 hRpow hsm10 hsm2 hsm21 hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hTrit hlat_t hpad_t hzero_t hdet_t hgso_t hlll_t hd_eq hnorm_t hrat_t hsr_t
      have hdet_tc : (extractBasis hk4 Bc).det ≠ 0 := by intro h; rw [h] at hdet_t; exact hbdet (by nlinarith)
      have hR_hi : R ≤ 2 ^ 57 := by omega
      rcases step_sr_step hlay hk4 hjm hmk hpad_t hdet_tc hgso_t hlll_t hR1 hR_hi hrat_t hsr_t hsm10 hsm2 hsm21
        hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hTrit
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, _, hBf, hTrif, _, hsr_f, hmof⟩
      set q := roundDivSym (barNu Bc ⟨m, hm4⟩ 0) (barD Bc 1)
      set Bf := colSub Bc ⟨m, hm4⟩ 0 q
      have hcyc : srUdivBound m 0 + 157 + 113 * (0 + 1) ≤ srRemBound m 0 := by
        have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      refine ⟨sf, Bf, RunsWithin.mono hrf hcyc, by simpa using hpcf, hs0f, hs1f, hs2f, hs3f, hBf, hTrif,
        fun l hl => hsr_f l (Nat.zero_le _) hl,
        columnsInLattice_colSub hk4 basis Bc hlat_t ⟨m, hm4⟩ 0 hmk (by dsimp; omega) q,
        rowPadded_colSub Bc hpad_t ⟨m, hm4⟩ 0 (by dsimp; omega) q,
        fun c hc row => by
          unfold Bf colSub
          have hne : c ≠ ⟨m, hm4⟩ := fun h => by subst h; dsimp at hc; omega
          simp [hne, hzero_t c hc row],
        by rw [det_colSub hk4 Bc ⟨m, hm4⟩ 0 hmk (by dsimp; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) q]; exact hdet_t,
        gsoBounded_colSub Bc hgso_t ⟨m, hm4⟩ 0 hjm q,
        isLLLPrefixHalf_colSub Bc ⟨m, hm4⟩ 0 hjm q hlll_t,
        fun p => by rw [barD_colSub Bc ⟨m, hm4⟩ 0 hjm q p]; exact hd_eq p,
        fun c hck hcm => by
          unfold Bf colSub
          have hne : c ≠ ⟨m, hm4⟩ := fun h => hcm (congrArg Fin.val h)
          simpa [hne] using hnorm_t c hck hcm,
        hmof⟩
    | succ j' ih =>
      intro st Bc R hjm hR1 hRpow hsm10 hsm2 hsm21 hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hTrit hlat_t hpad_t hzero_t hdet_t hgso_t hlll_t hd_eq hnorm_t hrat_t hsr_t
      have hdet_tc : (extractBasis hk4 Bc).det ≠ 0 := by intro h; rw [h] at hdet_t; exact hbdet (by nlinarith)
      have hR_hi : R ≤ 2 ^ 57 := by
        have h2 : (2 : Int) ≤ 2 ^ (j' + 1 + 1) := by
          calc (2 : Int) = 2 ^ 1 := by decide
            _ ≤ 2 ^ (j' + 1 + 1) := pow_le_pow_right₀ (by decide) (by omega)
        nlinarith
      rcases step_sr_step hlay hk4 hjm hmk hpad_t hdet_tc hgso_t hlll_t hR1 hR_hi hrat_t hsr_t hsm10 hsm2 hsm21
        hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hTrit
        with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hB1, hTri1, hrat1, hsr1, hmo1⟩
      set q := roundDivSym (barNu Bc ⟨m, hm4⟩ ⟨j' + 1, by omega⟩) (barD Bc ⟨j' + 2, by omega⟩)
      set B1 := colSub Bc ⟨m, hm4⟩ ⟨j' + 1, by omega⟩ q
      have hpc1' : s1.pc = pcOf 112 := by simpa using hpc1
      have hs4_1' : s1.getReg .x20 = BitVec.ofNat 64 j' := by simpa using hs4_1 (by omega)
      have hRpow' : (2 * R) * 2 ^ (j' + 1) ≤ 2 ^ 58 := by
        have heq : (2 * R) * 2 ^ (j' + 1) = R * 2 ^ (j' + 1 + 1) := by rw [pow_succ]; ring
        linarith
      rcases ih (2 * R) (by omega) (by omega) hRpow' (fun h => by omega) (fun h => by omega) (fun _ h => by omega) hpc1' hs0_1 hs1_1 hs2_1 hs3_1 hs4_1'
        hB1 hTri1
        (columnsInLattice_colSub hk4 basis Bc hlat_t ⟨m, hm4⟩ ⟨j' + 1, by omega⟩ hmk (by dsimp; omega) q)
        (rowPadded_colSub Bc hpad_t ⟨m, hm4⟩ ⟨j' + 1, by omega⟩ (by dsimp; omega) q)
        (fun c hc row => by
          unfold B1 colSub
          have hne : c ≠ ⟨m, hm4⟩ := fun h => by subst h; dsimp at hc; omega
          simp [hne, hzero_t c hc row])
        (by rw [det_colSub hk4 Bc ⟨m, hm4⟩ ⟨j' + 1, by omega⟩ hmk (by dsimp; omega) (by intro h; have := congrArg Fin.val h; dsimp at this; omega) q]; exact hdet_t)
        (gsoBounded_colSub Bc hgso_t ⟨m, hm4⟩ ⟨j' + 1, by omega⟩ hjm q)
        (isLLLPrefixHalf_colSub Bc ⟨m, hm4⟩ ⟨j' + 1, by omega⟩ hjm q hlll_t)
        (fun p => by rw [barD_colSub Bc ⟨m, hm4⟩ ⟨j' + 1, by omega⟩ hjm q p]; exact hd_eq p)
        (fun c hck hcm => by
          unfold B1 colSub
          have hne : c ≠ ⟨m, hm4⟩ := fun h => hcm (congrArg Fin.val h)
          simpa [hne] using hnorm_t c hck hcm)
        (fun l hl => hrat1 l (by omega)) (fun l h1 h2 => hsr1 l (by omega) h2)
        with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hBf, hTrif, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hdeqf, hnormf, hmof⟩
      have hcyc : (srUdivBound m (j' + 1) + 157 + 113 * (j' + 1 + 1)) + srRemBound m j' ≤ srRemBound m (j' + 1) := by
        have hm_cases : m = 2 ∨ m = 3 := by omega
        have hj'_cases : j' = 0 ∨ j' = 1 := by omega
        rcases hm_cases with rfl | rfl <;> rcases hj'_cases with rfl | rfl <;> decide
      exact ⟨sf, Bf, RunsWithin.mono (hr1.thenDo hrf) hcyc, hpcf, hs0f, hs1f, hs2f, hs3f,
        hBf, hTrif, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hdeqf, hnormf, hmo1.trans hmof⟩
  -- 111: addi s4, s3, -1
  rcases step_addi (regions := regions) (Prog.f_111 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  have hs4_1 : s1.getReg .x20 = BitVec.ofNat 64 (m - 1) := by
    rw [hrd1 (by decide), hs3, show m = (m - 1) + 1 by omega]; exact bv64_add_neg1 (m - 1)
  have hsmall_m1j0_init : m = 1 → |barNu B ⟨m, hm4⟩ 0| ≤ 2 ^ 37 := by
    intro hm1'; subst hm1'
    have hdot : |dot4 (B 1) (B 0)| ≤ 2 ^ 37 :=
      dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm 1 (by omega)) (hBnorm 0 (by omega))
    have hnu : barNu B ⟨1, hm4⟩ 0 = dot4 (B 1) (B 0) := by simp [barNu, gram, dot4]
    rw [hnu]; exact hdot
  have hsmall_init : m - 1 = 2 → |barNu B ⟨m, hm4⟩ ⟨2, by decide⟩| < 2 ^ 109 := by
    intro hm2
    have hsq := barNu_sq_le (by omega) hk4 B hpad hdet_ne ⟨m, hm4⟩ ⟨2, by decide⟩ (by dsimp; omega) hmk
    have hd2 : barD B 2 ≤ (2 ^ 36) ^ 2 := barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet_ne hgso 2 (by omega)
    have hd3 : barD B 3 ≤ (2 ^ 36) ^ 3 := barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet_ne hgso 3 (by omega)
    have hd2p : 0 < barD B 2 := barD_pos (by omega) hk4 B hpad hdet_ne 2 (by omega)
    have hd3p : 0 < barD B 3 := barD_pos (by omega) hk4 B hpad hdet_ne 3 (by omega)
    have hnm : normSq4 (B ⟨m, hm4⟩) ≤ 2 ^ 37 := hBnorm ⟨m, hm4⟩ hmk
    have hprod1 : normSq4 (B ⟨m, hm4⟩) * barD B 2 ≤ 2 ^ 37 * 2 ^ 72 := by
      have h72 : ((2 ^ 36 : Int)) ^ 2 = 2 ^ 72 := by decide
      rw [h72] at hd2; exact mul_le_mul hnm hd2 (le_of_lt hd2p) (by decide)
    have hprod2 : normSq4 (B ⟨m, hm4⟩) * barD B 2 * barD B 3 ≤ (2 ^ 37 * 2 ^ 72) * 2 ^ 108 := by
      have h108 : ((2 ^ 36 : Int)) ^ 3 = 2 ^ 108 := by decide
      rw [h108] at hd3; exact mul_le_mul hprod1 hd3 (le_of_lt hd3p) (by decide)
    have hlt : (2 ^ 37 * 2 ^ 72 : Int) * 2 ^ 108 < (2 ^ 109) ^ 2 := by decide
    have hsq_lt : barNu B ⟨m, hm4⟩ ⟨2, by decide⟩ ^ 2 < (2 ^ 109) ^ 2 := by
      change barNu B ⟨m, hm4⟩ ⟨2, by decide⟩ ^ 2 ≤ normSq4 (B ⟨m, hm4⟩) * barD B 2 * barD B 3 at hsq
      linarith
    rw [abs_lt]; constructor <;> nlinarith
  have hsmall_m2j1_init : m = 2 → m - 1 = 1 → |barNu B ⟨m, hm4⟩ ⟨1, by decide⟩| < 2 ^ 73 := by
    intro hm2 _
    have hsq := barNu_sq_le (by omega) hk4 B hpad hdet_ne ⟨m, hm4⟩ ⟨1, by decide⟩ (by dsimp; omega) hmk
    have hd1 : barD B 1 ≤ (2 ^ 36) ^ 1 := barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet_ne hgso 1 (by omega)
    have hd2 : barD B 2 ≤ (2 ^ 36) ^ 2 := barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet_ne hgso 2 (by omega)
    have hd1p : 0 < barD B 1 := barD_pos (by omega) hk4 B hpad hdet_ne 1 (by omega)
    have hd2p : 0 < barD B 2 := barD_pos (by omega) hk4 B hpad hdet_ne 2 (by omega)
    have hnm : normSq4 (B ⟨m, hm4⟩) ≤ 2 ^ 37 := hBnorm ⟨m, hm4⟩ hmk
    have hprod1 : normSq4 (B ⟨m, hm4⟩) * barD B 1 ≤ 2 ^ 37 * 2 ^ 36 := by
      have h36 : ((2 ^ 36 : Int)) ^ 1 = 2 ^ 36 := by decide
      rw [h36] at hd1; exact mul_le_mul hnm hd1 (le_of_lt hd1p) (by decide)
    have hprod2 : normSq4 (B ⟨m, hm4⟩) * barD B 1 * barD B 2 ≤ (2 ^ 37 * 2 ^ 36) * 2 ^ 72 := by
      have h72 : ((2 ^ 36 : Int)) ^ 2 = 2 ^ 72 := by decide
      rw [h72] at hd2; exact mul_le_mul hprod1 hd2 (le_of_lt hd2p) (by decide)
    have hlt : (2 ^ 37 * 2 ^ 36 : Int) * 2 ^ 72 < (2 ^ 73) ^ 2 := by decide
    have hsq_lt : barNu B ⟨m, hm4⟩ ⟨1, by decide⟩ ^ 2 < (2 ^ 73) ^ 2 := by
      change barNu B ⟨m, hm4⟩ ⟨1, by decide⟩ ^ 2 ≤ normSq4 (B ⟨m, hm4⟩) * barD B 1 * barD B 2 at hsq
      linarith
    rw [abs_lt]; constructor <;> nlinarith
  have hRpow0 : (2 ^ 55 : Int) * 2 ^ (m - 1 + 1) ≤ 2 ^ 58 := by
    have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  rcases hloop (m - 1) (2 ^ 55) (by omega) (by decide) hRpow0 hsmall_m1j0_init hsmall_init hsmall_m2j1_init hpc1
    (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
    (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x19 (by decide), hs3]) hs4_1
    (fun c row => by rw [getMem_of_mem_eq hm1s]; exact hB c row)
    ⟨fun r hr => by rw [read256Int_of_mem_eq hm1s]; exact hTri.1 r (by omega),
     fun r c hcr hrm => by rw [read256Int_of_mem_eq hm1s]; exact hTri.2 r c hcr (by omega)⟩
    hlat hpad hzero hdet hgso hlll (fun _ => rfl)
    (fun c hck _ => hBnorm c hck)
    (fun l hl => barNu_init_ratio_bound (by omega) hk4 B hpad hdet_ne hgso ⟨m, hm4⟩ l (by dsimp; omega) hmk (hBnorm ⟨m, hm4⟩ hmk))
    (fun l h1 h2 => by omega)
    with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hBf, hTrif, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hdeqf, hnormf, hmof⟩
  have hnorm_all : ∀ c : Fin 4, c.val < k → normSq4 (Bf c) ≤ 2 ^ 37 := by
    intro c hck
    by_cases hcm : c.val = m
    · have hce : c = ⟨m, hm4⟩ := Fin.ext hcm; subst hce
      have hdetf_ne : (extractBasis hk4 Bf).det ≠ 0 := by intro h; rw [h] at hdetf; exact hbdet (by nlinarith)
      have hbm := normSq4_le_of_sizeReduced (by omega) hk4 (2 ^ 36) Bf hpadf hdetf_ne hgsof ⟨m, hm4⟩ hmk hsrf
      have hle : (4 + m : Int) * (2 ^ 36) ≤ 8 * (2 ^ 36) := by omega
      have h237 : (8 : Int) * (2 ^ 36) = 4 * (2 ^ 37) := by decide
      linarith
    · exact hnormf c hck hcm
  have hcyc : 1 + srRemBound m (m - 1) ≤ srBound m := by
    have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  exact ⟨sf, Bf, RunsWithin.mono (hr1.thenDo hrf) hcyc, hpcf, hs0f, hs1f, hs2f, hs3f,
    hBf, hTrif, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hdeqf, hnorm_all,
    (memEqOutside_of_mem_eq hm1s).trans hmof⟩

/-! ## Stage 4 (v3): Lovász Test (`δ = 1/2`) & Column Swap (`172..243`) -/

/-- Stage 4a (v3): Lovász (`δ = 1/2`) comparison (`172..220 -> 221`, `≤ if m = 1 then 301 else 382` cycles). -/
private theorem step_shl8_tmp0 {regions : MemoryRegions} {s : State} {s0 : Nat} {val : Int}
    (hlay : ValidScratch regions s0)
    (hpc : s.pc = pcOf 206)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hsrc_sl : ScratchSlot regions (s0 + Prog.OFF_TMP0))
    (hdst_sl : ScratchSlot regions (s0 + Prog.OFF_TMP0))
    (hval : read256Int s (s0 + Prog.OFF_TMP0) = val)
    (hnn : 0 ≤ val) (hle : val < 2 ^ 220) :
    ∃ sf, RunsWithin regions Prog.image s sf 18 ∧
      sf.pc = pcOf 224 ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), sf.getReg reg = s.getReg reg) ∧
      read256Int sf (s0 + Prog.OFF_TMP0) = 2 ^ 8 * val ∧
      MemEqOutside s sf (s0 + 448) (s0 + 448 + 32) := by
  have h_acc_s0 := hsrc_sl.acc0
  have h_acc_s1 := hsrc_sl.acc8
  have h_acc_s2 := hsrc_sl.acc16
  have h_acc_s3 := hsrc_sl.acc24
  have h_acc_d0 := hdst_sl.acc0
  have h_acc_d1 := hdst_sl.acc8
  have h_acc_d2 := hdst_sl.acc16
  have h_acc_d3 := hdst_sl.acc24
  have h_dst_lt : s0 + 448 + 32 < 2 ^ 64 := by
    have := hdst_sl.hlt; unfold Prog.OFF_TMP0 at this; omega
  rcases step_ld (Prog.f_206 s hpc) hpc (by rw [hs0, bv64_add_off _ 448 _ rfl]; simpa [Prog.OFF_TMP0] using h_acc_s0.1) (by rw [hs0, bv64_add_off _ 448 _ rfl]; simpa [Prog.OFF_TMP0] using h_acc_s0.2 false) with ⟨p1, hr_p1, hpc_p1, hm_p1, hrd_p1, hfr_p1⟩
  rcases step_ld (Prog.f_207 p1 hpc_p1) hpc_p1 (by rw [hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 456 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_s1.1) (by rw [hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 456 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_s1.2 false) with ⟨p2, hr_p2, hpc_p2, hm_p2, hrd_p2, hfr_p2⟩
  rcases step_ld (Prog.f_208 p2 hpc_p2) hpc_p2 (by rw [hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 464 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_s2.1) (by rw [hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 464 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_s2.2 false) with ⟨p3, hr_p3, hpc_p3, hm_p3, hrd_p3, hfr_p3⟩
  rcases step_ld (Prog.f_209 p3 hpc_p3) hpc_p3 (by rw [hfr_p3 .x8 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 472 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_s3.1) (by rw [hfr_p3 .x8 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 472 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_s3.2 false) with ⟨p4, hr_p4, hpc_p4, hm_p4, hrd_p4, hfr_p4⟩
  have hm_p4 : p4.mem = s.mem := hm_p4.trans (hm_p3.trans (hm_p2.trans hm_p1))
  let w0 := s.getMem (BitVec.ofNat 64 (s0 + 448))
  let w1 := s.getMem (BitVec.ofNat 64 (s0 + 448 + 8))
  let w2 := s.getMem (BitVec.ofNat 64 (s0 + 448 + 16))
  let w3 := s.getMem (BitVec.ofNat 64 (s0 + 448 + 24))
  have h_t0 : p4.getReg .x5 = w0 := by rw [hfr_p4 .x5 (by decide), hfr_p3 .x5 (by decide), hfr_p2 .x5 (by decide), hrd_p1 (by decide), hs0, bv64_add_off _ 448 _ rfl]
  have h_t1 : p4.getReg .x6 = w1 := by rw [hfr_p4 .x6 (by decide), hfr_p3 .x6 (by decide), hrd_p2 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 456 _ rfl, getMem_of_mem_eq hm_p1]
  have h_t2 : p4.getReg .x7 = w2 := by rw [hfr_p4 .x7 (by decide), hrd_p3 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 464 _ rfl, getMem_of_mem_eq (hm_p2.trans hm_p1)]
  have h_t3 : p4.getReg .x28 = w3 := by rw [hrd_p4 (by decide), hfr_p3 .x8 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 472 _ rfl, getMem_of_mem_eq (hm_p3.trans (hm_p2.trans hm_p1))]
  have h_s0_4 : p4.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p4 .x8 (by decide), hfr_p3 .x8 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0]
  rcases step_slli (regions := regions) (Prog.f_210 p4 hpc_p4) hpc_p4 with ⟨p5, hr_p5, hpc_p5, hm_p5, hrd_p5, hfr_p5⟩
  rcases step_srli (regions := regions) (Prog.f_211 p5 hpc_p5) hpc_p5 with ⟨p6, hr_p6, hpc_p6, hm_p6, hrd_p6, hfr_p6⟩
  rcases step_or (regions := regions) (Prog.f_212 p6 hpc_p6) hpc_p6 with ⟨p7, hr_p7, hpc_p7, hm_p7, hrd_p7, hfr_p7⟩
  have h_s0_7 : p7.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p7 .x8 (by decide), hfr_p6 .x8 (by decide), hfr_p5 .x8 (by decide), h_s0_4]
  have h_v3 : p7.getReg .x28 = (w3 <<< 8) ||| (w2 >>> 56) := by
    rw [hrd_p7 (by decide), hfr_p6 .x28 (by decide), hrd_p5 (by decide), h_t3, hrd_p6 (by decide), hfr_p5 .x7 (by decide), h_t2]; rfl
  rcases step_sd (Prog.f_213 p7 hpc_p7) hpc_p7 (by rw [h_s0_7, bv64_add_off _ 472 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_d3.1) (by rw [h_s0_7, bv64_add_off _ 472 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_d3.2 true) with ⟨p8, hr_p8, hpc_p8, hme_p8, hmn_p8, hfu_p8⟩
  rw [h_s0_7, bv64_add_off _ 472 _ rfl, h_v3] at hme_p8
  rw [h_s0_7, bv64_add_off _ 472 _ rfl] at hmn_p8
  rcases step_slli (regions := regions) (Prog.f_214 p8 hpc_p8) hpc_p8 with ⟨p9, hr_p9, hpc_p9, hm_p9, hrd_p9, hfr_p9⟩
  rcases step_srli (regions := regions) (Prog.f_215 p9 hpc_p9) hpc_p9 with ⟨p10, hr_p10, hpc_p10, hm_p10, hrd_p10, hfr_p10⟩
  rcases step_or (regions := regions) (Prog.f_216 p10 hpc_p10) hpc_p10 with ⟨p11, hr_p11, hpc_p11, hm_p11, hrd_p11, hfr_p11⟩
  have h_s0_11 : p11.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p11 .x8 (by decide), hfr_p10 .x8 (by decide), hfr_p9 .x8 (by decide), hfu_p8, h_s0_7]
  have h_v2 : p11.getReg .x7 = (w2 <<< 8) ||| (w1 >>> 56) := by
    rw [hrd_p11 (by decide), hfr_p10 .x7 (by decide), hrd_p9 (by decide), hfu_p8, hfr_p7 .x7 (by decide), hfr_p6 .x7 (by decide), hfr_p5 .x7 (by decide), h_t2,
        hrd_p10 (by decide), hfr_p9 .x6 (by decide), hfu_p8, hfr_p7 .x6 (by decide), hfr_p6 .x6 (by decide), hfr_p5 .x6 (by decide), h_t1]; rfl
  rcases step_sd (Prog.f_217 p11 hpc_p11) hpc_p11 (by rw [h_s0_11, bv64_add_off _ 464 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_d2.1) (by rw [h_s0_11, bv64_add_off _ 464 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_d2.2 true) with ⟨p12, hr_p12, hpc_p12, hme_p12, hmn_p12, hfu_p12⟩
  rw [h_s0_11, bv64_add_off _ 464 _ rfl, h_v2] at hme_p12
  rw [h_s0_11, bv64_add_off _ 464 _ rfl] at hmn_p12
  rcases step_slli (regions := regions) (Prog.f_218 p12 hpc_p12) hpc_p12 with ⟨p13, hr_p13, hpc_p13, hm_p13, hrd_p13, hfr_p13⟩
  rcases step_srli (regions := regions) (Prog.f_219 p13 hpc_p13) hpc_p13 with ⟨p14, hr_p14, hpc_p14, hm_p14, hrd_p14, hfr_p14⟩
  rcases step_or (regions := regions) (Prog.f_220 p14 hpc_p14) hpc_p14 with ⟨p15, hr_p15, hpc_p15, hm_p15, hrd_p15, hfr_p15⟩
  have h_s0_15 : p15.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p15 .x8 (by decide), hfr_p14 .x8 (by decide), hfr_p13 .x8 (by decide), hfu_p12, h_s0_11]
  have h_v1 : p15.getReg .x6 = (w1 <<< 8) ||| (w0 >>> 56) := by
    rw [hrd_p15 (by decide), hfr_p14 .x6 (by decide), hrd_p13 (by decide), hfu_p12, hfr_p11 .x6 (by decide), hfr_p10 .x6 (by decide), hfr_p9 .x6 (by decide), hfu_p8, hfr_p7 .x6 (by decide), hfr_p6 .x6 (by decide), hfr_p5 .x6 (by decide), h_t1,
        hrd_p14 (by decide), hfr_p13 .x5 (by decide), hfu_p12, hfr_p11 .x5 (by decide), hfr_p10 .x5 (by decide), hfr_p9 .x5 (by decide), hfu_p8, hfr_p7 .x5 (by decide), hfr_p6 .x5 (by decide), hfr_p5 .x5 (by decide), h_t0]; rfl
  rcases step_sd (Prog.f_221 p15 hpc_p15) hpc_p15 (by rw [h_s0_15, bv64_add_off _ 456 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_d1.1) (by rw [h_s0_15, bv64_add_off _ 456 _ rfl]; simpa [Prog.OFF_TMP0, Nat.add_assoc] using h_acc_d1.2 true) with ⟨p16, hr_p16, hpc_p16, hme_p16, hmn_p16, hfu_p16⟩
  rw [h_s0_15, bv64_add_off _ 456 _ rfl, h_v1] at hme_p16
  rw [h_s0_15, bv64_add_off _ 456 _ rfl] at hmn_p16
  rcases step_slli (regions := regions) (Prog.f_222 p16 hpc_p16) hpc_p16 with ⟨p17, hr_p17, hpc_p17, hm_p17, hrd_p17, hfr_p17⟩
  have h_s0_17 : p17.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p17 .x8 (by decide), hfu_p16, h_s0_15]
  have h_v0 : p17.getReg .x5 = (w0 <<< 8) := by
    rw [hrd_p17 (by decide), hfu_p16, hfr_p15 .x5 (by decide), hfr_p14 .x5 (by decide), hfr_p13 .x5 (by decide), hfu_p12, hfr_p11 .x5 (by decide), hfr_p10 .x5 (by decide), hfr_p9 .x5 (by decide), hfu_p8, hfr_p7 .x5 (by decide), hfr_p6 .x5 (by decide), hfr_p5 .x5 (by decide), h_t0]; rfl
  rcases step_sd (Prog.f_223 p17 hpc_p17) hpc_p17 (by rw [h_s0_17, bv64_add_off _ 448 _ rfl]; simpa [Prog.OFF_TMP0] using h_acc_d0.1) (by rw [h_s0_17, bv64_add_off _ 448 _ rfl]; simpa [Prog.OFF_TMP0] using h_acc_d0.2 true) with ⟨p18, hr_p18, hpc_p18, hme_p18, hmn_p18, hfu_p18⟩
  rw [h_s0_17, bv64_add_off _ 448 _ rfl, h_v0] at hme_p18
  rw [h_s0_17, bv64_add_off _ 448 _ rfl] at hmn_p18
  have h_run : RunsWithin regions Prog.image s p18 18 :=
    (((((((((((((((((hr_p1.thenDo hr_p2).thenDo hr_p3).thenDo hr_p4).thenDo hr_p5).thenDo hr_p6).thenDo hr_p7).thenDo hr_p8).thenDo hr_p9).thenDo hr_p10).thenDo hr_p11).thenDo hr_p12).thenDo hr_p13).thenDo hr_p14).thenDo hr_p15).thenDo hr_p16).thenDo hr_p17).thenDo hr_p18)
  have h_hp : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), p18.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;>
      rw [hfu_p18, hfr_p17 _ (by decide), hfu_p16, hfr_p15 _ (by decide), hfr_p14 _ (by decide), hfr_p13 _ (by decide), hfu_p12, hfr_p11 _ (by decide), hfr_p10 _ (by decide), hfr_p9 _ (by decide), hfu_p8, hfr_p7 _ (by decide), hfr_p6 _ (by decide), hfr_p5 _ (by decide), hfr_p4 _ (by decide), hfr_p3 _ (by decide), hfr_p2 _ (by decide), hfr_p1 _ (by decide)]
  have h_mo : MemEqOutside s p18 (s0 + 448) (s0 + 448 + 32) := by
    have hm7 : p7.mem = s.mem := hm_p7.trans (hm_p6.trans (hm_p5.trans hm_p4))
    have hm11 : p11.mem = p8.mem := hm_p11.trans (hm_p10.trans hm_p9)
    have hm15 : p15.mem = p12.mem := hm_p15.trans (hm_p14.trans hm_p13)
    exact (memEqOutside_of_mem_eq hm7).trans
      ((memEqOutside_of_store (by simpa [Nat.add_assoc] using hmn_p8) (lo := s0 + 448) (hi := s0 + 448 + 32) (by omega) (by omega) h_dst_lt).trans
      ((memEqOutside_of_mem_eq hm11).trans
      ((memEqOutside_of_store (by simpa [Nat.add_assoc] using hmn_p12) (lo := s0 + 448) (hi := s0 + 448 + 32) (by omega) (by omega) h_dst_lt).trans
      ((memEqOutside_of_mem_eq hm15).trans
      ((memEqOutside_of_store (by simpa [Nat.add_assoc] using hmn_p16) (lo := s0 + 448) (hi := s0 + 448 + 32) (by omega) (by omega) h_dst_lt).trans
      ((memEqOutside_of_mem_eq hm_p17).trans
      (memEqOutside_of_store hmn_p18 (lo := s0 + 448) (hi := s0 + 448 + 32) le_rfl (by omega) h_dst_lt)))))))
  have h_val : read256Int p18 (s0 + Prog.OFF_TMP0) = 2 ^ 8 * val := by
    have hlt_s0 := hlay.2.2.2
    have hsrc_nat : pack4 w0 w1 w2 w3 = val.toNat := by
      have hrv : read256Int s (s0 + 448) = val := by simpa [Prog.OFF_TMP0] using hval
      unfold read256Int read256Bv at hrv
      have hlt256 : read256Nat s (s0 + 448) < 2 ^ 256 := pack4_lt w0 w1 w2 w3
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256] at hrv
      have hnat_p4 : read256Nat s (s0 + 448) = pack4 w0 w1 w2 w3 := read256Nat_eq_pack4 s (s0 + 448)
      rw [hnat_p4] at hrv
      split_ifs at hrv with h <;> omega
    have hl0 : p18.getMem (BitVec.ofNat 64 (s0 + 448)) = (w0 <<< 8) := hme_p18
    have hl1 : p18.getMem (BitVec.ofNat 64 (s0 + 448 + 8)) = (w1 <<< 8) ||| (w0 >>> 56) := by
      rw [hmn_p18 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)), getMem_of_mem_eq hm_p17]
      simpa [Nat.add_assoc] using hme_p16
    have hl2 : p18.getMem (BitVec.ofNat 64 (s0 + 448 + 16)) = (w2 <<< 8) ||| (w1 >>> 56) := by
      rw [hmn_p18 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)), getMem_of_mem_eq hm_p17,
          hmn_p16 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)),
          getMem_of_mem_eq (hm_p15.trans (hm_p14.trans hm_p13))]
      simpa [Nat.add_assoc] using hme_p12
    have hl3 : p18.getMem (BitVec.ofNat 64 (s0 + 448 + 24)) = (w3 <<< 8) ||| (w2 >>> 56) := by
      rw [hmn_p18 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)), getMem_of_mem_eq hm_p17,
          hmn_p16 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)),
          getMem_of_mem_eq (hm_p15.trans (hm_p14.trans hm_p13)),
          hmn_p12 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)),
          getMem_of_mem_eq (hm_p11.trans (hm_p10.trans hm_p9))]
      simpa [Nat.add_assoc] using hme_p8
    have hpack := pack4_shl_k w0 w1 w2 w3 0#64 8 (by decide) (by decide) (by decide)
    simp only [BitVec.or_zero, BitVec.toNat_ofNat] at hpack
    have hnat_eq : read256Nat p18 (s0 + 448) = 2 ^ 8 * val.toNat := by
      rw [read256Nat_eq_pack4, hl0, hl1, hl2, hl3, hpack, hsrc_nat]
      exact Nat.mod_eq_of_lt (by omega)
    unfold Prog.OFF_TMP0 read256Int read256Bv
    rw [hnat_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega)]; omega
  exact ⟨p18, h_run, hpc_p18, h_hp, h_val, h_mo⟩

private theorem step_shl6_tmp1_m00 {regions : MemoryRegions} {s : State} {s0 : Nat} {val : Int}
    (hlay : ValidScratch regions s0)
    (hpc : s.pc = pcOf 232)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hsrc_sl : ScratchSlot regions (s0 + Prog.OFF_TMP1))
    (hdst_sl : ScratchSlot regions (s0 + Prog.OFF_M))
    (hval : read256Int s (s0 + Prog.OFF_TMP1) = val)
    (hnn : 0 ≤ val) (hle : val < 2 ^ 220) :
    ∃ sf, RunsWithin regions Prog.image s sf 18 ∧
      sf.pc = pcOf 250 ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), sf.getReg reg = s.getReg reg) ∧
      read256Int sf (s0 + Prog.OFF_M) = 2 ^ 6 * val ∧
      MemEqOutside s sf (s0 + 128) (s0 + 128 + 32) := by
  have h_acc_s0 := hsrc_sl.acc0
  have h_acc_s1 := hsrc_sl.acc8
  have h_acc_s2 := hsrc_sl.acc16
  have h_acc_s3 := hsrc_sl.acc24
  have h_acc_d0 := hdst_sl.acc0
  have h_acc_d1 := hdst_sl.acc8
  have h_acc_d2 := hdst_sl.acc16
  have h_acc_d3 := hdst_sl.acc24
  have h_dst_lt : s0 + 128 + 32 < 2 ^ 64 := by
    have := hdst_sl.hlt; unfold Prog.OFF_M at this; omega
  rcases step_ld (Prog.f_232 s hpc) hpc (by rw [hs0, bv64_add_off _ 480 _ rfl]; simpa [Prog.OFF_TMP1] using h_acc_s0.1) (by rw [hs0, bv64_add_off _ 480 _ rfl]; simpa [Prog.OFF_TMP1] using h_acc_s0.2 false) with ⟨p1, hr_p1, hpc_p1, hm_p1, hrd_p1, hfr_p1⟩
  rcases step_ld (Prog.f_233 p1 hpc_p1) hpc_p1 (by rw [hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 488 _ rfl]; simpa [Prog.OFF_TMP1, Nat.add_assoc] using h_acc_s1.1) (by rw [hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 488 _ rfl]; simpa [Prog.OFF_TMP1, Nat.add_assoc] using h_acc_s1.2 false) with ⟨p2, hr_p2, hpc_p2, hm_p2, hrd_p2, hfr_p2⟩
  rcases step_ld (Prog.f_234 p2 hpc_p2) hpc_p2 (by rw [hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 496 _ rfl]; simpa [Prog.OFF_TMP1, Nat.add_assoc] using h_acc_s2.1) (by rw [hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 496 _ rfl]; simpa [Prog.OFF_TMP1, Nat.add_assoc] using h_acc_s2.2 false) with ⟨p3, hr_p3, hpc_p3, hm_p3, hrd_p3, hfr_p3⟩
  rcases step_ld (Prog.f_235 p3 hpc_p3) hpc_p3 (by rw [hfr_p3 .x8 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 504 _ rfl]; simpa [Prog.OFF_TMP1, Nat.add_assoc] using h_acc_s3.1) (by rw [hfr_p3 .x8 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 504 _ rfl]; simpa [Prog.OFF_TMP1, Nat.add_assoc] using h_acc_s3.2 false) with ⟨p4, hr_p4, hpc_p4, hm_p4, hrd_p4, hfr_p4⟩
  have hm_p4 : p4.mem = s.mem := hm_p4.trans (hm_p3.trans (hm_p2.trans hm_p1))
  let w0 := s.getMem (BitVec.ofNat 64 (s0 + 480))
  let w1 := s.getMem (BitVec.ofNat 64 (s0 + 480 + 8))
  let w2 := s.getMem (BitVec.ofNat 64 (s0 + 480 + 16))
  let w3 := s.getMem (BitVec.ofNat 64 (s0 + 480 + 24))
  have h_t0 : p4.getReg .x5 = w0 := by rw [hfr_p4 .x5 (by decide), hfr_p3 .x5 (by decide), hfr_p2 .x5 (by decide), hrd_p1 (by decide), hs0, bv64_add_off _ 480 _ rfl]
  have h_t1 : p4.getReg .x6 = w1 := by rw [hfr_p4 .x6 (by decide), hfr_p3 .x6 (by decide), hrd_p2 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 488 _ rfl, getMem_of_mem_eq hm_p1]
  have h_t2 : p4.getReg .x7 = w2 := by rw [hfr_p4 .x7 (by decide), hrd_p3 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 496 _ rfl, getMem_of_mem_eq (hm_p2.trans hm_p1)]
  have h_t3 : p4.getReg .x28 = w3 := by rw [hrd_p4 (by decide), hfr_p3 .x8 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0, bv64_add_off _ 504 _ rfl, getMem_of_mem_eq (hm_p3.trans (hm_p2.trans hm_p1))]
  have h_s0_4 : p4.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p4 .x8 (by decide), hfr_p3 .x8 (by decide), hfr_p2 .x8 (by decide), hfr_p1 .x8 (by decide), hs0]
  rcases step_slli (regions := regions) (Prog.f_236 p4 hpc_p4) hpc_p4 with ⟨p5, hr_p5, hpc_p5, hm_p5, hrd_p5, hfr_p5⟩
  rcases step_srli (regions := regions) (Prog.f_237 p5 hpc_p5) hpc_p5 with ⟨p6, hr_p6, hpc_p6, hm_p6, hrd_p6, hfr_p6⟩
  rcases step_or (regions := regions) (Prog.f_238 p6 hpc_p6) hpc_p6 with ⟨p7, hr_p7, hpc_p7, hm_p7, hrd_p7, hfr_p7⟩
  have h_s0_7 : p7.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p7 .x8 (by decide), hfr_p6 .x8 (by decide), hfr_p5 .x8 (by decide), h_s0_4]
  have h_v3 : p7.getReg .x28 = (w3 <<< 6) ||| (w2 >>> 58) := by
    rw [hrd_p7 (by decide), hfr_p6 .x28 (by decide), hrd_p5 (by decide), h_t3, hrd_p6 (by decide), hfr_p5 .x7 (by decide), h_t2]; rfl
  rcases step_sd (Prog.f_239 p7 hpc_p7) hpc_p7 (by rw [h_s0_7, bv64_add_off _ 152 _ rfl]; simpa [Prog.OFF_M, Nat.add_assoc] using h_acc_d3.1) (by rw [h_s0_7, bv64_add_off _ 152 _ rfl]; simpa [Prog.OFF_M, Nat.add_assoc] using h_acc_d3.2 true) with ⟨p8, hr_p8, hpc_p8, hme_p8, hmn_p8, hfu_p8⟩
  rw [h_s0_7, bv64_add_off _ 152 _ rfl, h_v3] at hme_p8
  rw [h_s0_7, bv64_add_off _ 152 _ rfl] at hmn_p8
  rcases step_slli (regions := regions) (Prog.f_240 p8 hpc_p8) hpc_p8 with ⟨p9, hr_p9, hpc_p9, hm_p9, hrd_p9, hfr_p9⟩
  rcases step_srli (regions := regions) (Prog.f_241 p9 hpc_p9) hpc_p9 with ⟨p10, hr_p10, hpc_p10, hm_p10, hrd_p10, hfr_p10⟩
  rcases step_or (regions := regions) (Prog.f_242 p10 hpc_p10) hpc_p10 with ⟨p11, hr_p11, hpc_p11, hm_p11, hrd_p11, hfr_p11⟩
  have h_s0_11 : p11.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p11 .x8 (by decide), hfr_p10 .x8 (by decide), hfr_p9 .x8 (by decide), hfu_p8, h_s0_7]
  have h_v2 : p11.getReg .x7 = (w2 <<< 6) ||| (w1 >>> 58) := by
    rw [hrd_p11 (by decide), hfr_p10 .x7 (by decide), hrd_p9 (by decide), hfu_p8, hfr_p7 .x7 (by decide), hfr_p6 .x7 (by decide), hfr_p5 .x7 (by decide), h_t2,
        hrd_p10 (by decide), hfr_p9 .x6 (by decide), hfu_p8, hfr_p7 .x6 (by decide), hfr_p6 .x6 (by decide), hfr_p5 .x6 (by decide), h_t1]; rfl
  rcases step_sd (Prog.f_243 p11 hpc_p11) hpc_p11 (by rw [h_s0_11, bv64_add_off _ 144 _ rfl]; simpa [Prog.OFF_M, Nat.add_assoc] using h_acc_d2.1) (by rw [h_s0_11, bv64_add_off _ 144 _ rfl]; simpa [Prog.OFF_M, Nat.add_assoc] using h_acc_d2.2 true) with ⟨p12, hr_p12, hpc_p12, hme_p12, hmn_p12, hfu_p12⟩
  rw [h_s0_11, bv64_add_off _ 144 _ rfl, h_v2] at hme_p12
  rw [h_s0_11, bv64_add_off _ 144 _ rfl] at hmn_p12
  rcases step_slli (regions := regions) (Prog.f_244 p12 hpc_p12) hpc_p12 with ⟨p13, hr_p13, hpc_p13, hm_p13, hrd_p13, hfr_p13⟩
  rcases step_srli (regions := regions) (Prog.f_245 p13 hpc_p13) hpc_p13 with ⟨p14, hr_p14, hpc_p14, hm_p14, hrd_p14, hfr_p14⟩
  rcases step_or (regions := regions) (Prog.f_246 p14 hpc_p14) hpc_p14 with ⟨p15, hr_p15, hpc_p15, hm_p15, hrd_p15, hfr_p15⟩
  have h_s0_15 : p15.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p15 .x8 (by decide), hfr_p14 .x8 (by decide), hfr_p13 .x8 (by decide), hfu_p12, h_s0_11]
  have h_v1 : p15.getReg .x6 = (w1 <<< 6) ||| (w0 >>> 58) := by
    rw [hrd_p15 (by decide), hfr_p14 .x6 (by decide), hrd_p13 (by decide), hfu_p12, hfr_p11 .x6 (by decide), hfr_p10 .x6 (by decide), hfr_p9 .x6 (by decide), hfu_p8, hfr_p7 .x6 (by decide), hfr_p6 .x6 (by decide), hfr_p5 .x6 (by decide), h_t1,
        hrd_p14 (by decide), hfr_p13 .x5 (by decide), hfu_p12, hfr_p11 .x5 (by decide), hfr_p10 .x5 (by decide), hfr_p9 .x5 (by decide), hfu_p8, hfr_p7 .x5 (by decide), hfr_p6 .x5 (by decide), hfr_p5 .x5 (by decide), h_t0]; rfl
  rcases step_sd (Prog.f_247 p15 hpc_p15) hpc_p15 (by rw [h_s0_15, bv64_add_off _ 136 _ rfl]; simpa [Prog.OFF_M, Nat.add_assoc] using h_acc_d1.1) (by rw [h_s0_15, bv64_add_off _ 136 _ rfl]; simpa [Prog.OFF_M, Nat.add_assoc] using h_acc_d1.2 true) with ⟨p16, hr_p16, hpc_p16, hme_p16, hmn_p16, hfu_p16⟩
  rw [h_s0_15, bv64_add_off _ 136 _ rfl, h_v1] at hme_p16
  rw [h_s0_15, bv64_add_off _ 136 _ rfl] at hmn_p16
  rcases step_slli (regions := regions) (Prog.f_248 p16 hpc_p16) hpc_p16 with ⟨p17, hr_p17, hpc_p17, hm_p17, hrd_p17, hfr_p17⟩
  have h_s0_17 : p17.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_p17 .x8 (by decide), hfu_p16, h_s0_15]
  have h_v0 : p17.getReg .x5 = (w0 <<< 6) := by
    rw [hrd_p17 (by decide), hfu_p16, hfr_p15 .x5 (by decide), hfr_p14 .x5 (by decide), hfr_p13 .x5 (by decide), hfu_p12, hfr_p11 .x5 (by decide), hfr_p10 .x5 (by decide), hfr_p9 .x5 (by decide), hfu_p8, hfr_p7 .x5 (by decide), hfr_p6 .x5 (by decide), hfr_p5 .x5 (by decide), h_t0]; rfl
  rcases step_sd (Prog.f_249 p17 hpc_p17) hpc_p17 (by rw [h_s0_17, bv64_add_off _ 128 _ rfl]; simpa [Prog.OFF_M] using h_acc_d0.1) (by rw [h_s0_17, bv64_add_off _ 128 _ rfl]; simpa [Prog.OFF_M] using h_acc_d0.2 true) with ⟨p18, hr_p18, hpc_p18, hme_p18, hmn_p18, hfu_p18⟩
  rw [h_s0_17, bv64_add_off _ 128 _ rfl, h_v0] at hme_p18
  rw [h_s0_17, bv64_add_off _ 128 _ rfl] at hmn_p18
  have h_run : RunsWithin regions Prog.image s p18 18 :=
    (((((((((((((((((hr_p1.thenDo hr_p2).thenDo hr_p3).thenDo hr_p4).thenDo hr_p5).thenDo hr_p6).thenDo hr_p7).thenDo hr_p8).thenDo hr_p9).thenDo hr_p10).thenDo hr_p11).thenDo hr_p12).thenDo hr_p13).thenDo hr_p14).thenDo hr_p15).thenDo hr_p16).thenDo hr_p17).thenDo hr_p18)
  have h_hp : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), p18.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;>
      rw [hfu_p18, hfr_p17 _ (by decide), hfu_p16, hfr_p15 _ (by decide), hfr_p14 _ (by decide), hfr_p13 _ (by decide), hfu_p12, hfr_p11 _ (by decide), hfr_p10 _ (by decide), hfr_p9 _ (by decide), hfu_p8, hfr_p7 _ (by decide), hfr_p6 _ (by decide), hfr_p5 _ (by decide), hfr_p4 _ (by decide), hfr_p3 _ (by decide), hfr_p2 _ (by decide), hfr_p1 _ (by decide)]
  have h_mo : MemEqOutside s p18 (s0 + 128) (s0 + 128 + 32) := by
    have hm7 : p7.mem = s.mem := hm_p7.trans (hm_p6.trans (hm_p5.trans hm_p4))
    have hm11 : p11.mem = p8.mem := hm_p11.trans (hm_p10.trans hm_p9)
    have hm15 : p15.mem = p12.mem := hm_p15.trans (hm_p14.trans hm_p13)
    exact (memEqOutside_of_mem_eq hm7).trans
      ((memEqOutside_of_store (by simpa [Nat.add_assoc] using hmn_p8) (lo := s0 + 128) (hi := s0 + 128 + 32) (by omega) (by omega) h_dst_lt).trans
      ((memEqOutside_of_mem_eq hm11).trans
      ((memEqOutside_of_store (by simpa [Nat.add_assoc] using hmn_p12) (lo := s0 + 128) (hi := s0 + 128 + 32) (by omega) (by omega) h_dst_lt).trans
      ((memEqOutside_of_mem_eq hm15).trans
      ((memEqOutside_of_store (by simpa [Nat.add_assoc] using hmn_p16) (lo := s0 + 128) (hi := s0 + 128 + 32) (by omega) (by omega) h_dst_lt).trans
      ((memEqOutside_of_mem_eq hm_p17).trans
      (memEqOutside_of_store hmn_p18 (lo := s0 + 128) (hi := s0 + 128 + 32) le_rfl (by omega) h_dst_lt)))))))
  have h_val : read256Int p18 (s0 + Prog.OFF_M) = 2 ^ 6 * val := by
    have hlt_s0 := hlay.2.2.2
    have hsrc_nat : pack4 w0 w1 w2 w3 = val.toNat := by
      have hrv : read256Int s (s0 + 480) = val := by simpa [Prog.OFF_TMP1] using hval
      unfold read256Int read256Bv at hrv
      have hlt256 : read256Nat s (s0 + 480) < 2 ^ 256 := pack4_lt w0 w1 w2 w3
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256] at hrv
      have hnat_p4 : read256Nat s (s0 + 480) = pack4 w0 w1 w2 w3 := read256Nat_eq_pack4 s (s0 + 480)
      rw [hnat_p4] at hrv
      split_ifs at hrv with h <;> omega
    have hl0 : p18.getMem (BitVec.ofNat 64 (s0 + 128)) = (w0 <<< 6) := hme_p18
    have hl1 : p18.getMem (BitVec.ofNat 64 (s0 + 128 + 8)) = (w1 <<< 6) ||| (w0 >>> 58) := by
      rw [hmn_p18 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)), getMem_of_mem_eq hm_p17]
      simpa [Nat.add_assoc] using hme_p16
    have hl2 : p18.getMem (BitVec.ofNat 64 (s0 + 128 + 16)) = (w2 <<< 6) ||| (w1 >>> 58) := by
      rw [hmn_p18 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)), getMem_of_mem_eq hm_p17,
          hmn_p16 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)),
          getMem_of_mem_eq (hm_p15.trans (hm_p14.trans hm_p13))]
      simpa [Nat.add_assoc] using hme_p12
    have hl3 : p18.getMem (BitVec.ofNat 64 (s0 + 128 + 24)) = (w3 <<< 6) ||| (w2 >>> 58) := by
      rw [hmn_p18 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)), getMem_of_mem_eq hm_p17,
          hmn_p16 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)),
          getMem_of_mem_eq (hm_p15.trans (hm_p14.trans hm_p13)),
          hmn_p12 _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)),
          getMem_of_mem_eq (hm_p11.trans (hm_p10.trans hm_p9))]
      simpa [Nat.add_assoc] using hme_p8
    have hpack := pack4_shl_k w0 w1 w2 w3 0#64 6 (by decide) (by decide) (by decide)
    simp only [BitVec.or_zero, BitVec.toNat_ofNat] at hpack
    have hnat_eq : read256Nat p18 (s0 + 128) = 2 ^ 6 * val.toNat := by
      rw [read256Nat_eq_pack4, hl0, hl1, hl2, hl3, hpack, hsrc_nat]
      exact Nat.mod_eq_of_lt (by omega)
    unfold Prog.OFF_M read256Int read256Bv
    rw [hnat_eq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega)]; omega
  exact ⟨p18, h_run, hpc_p18, h_hp, h_val, h_mo⟩

private theorem step_lovasz_cmp {regions : MemoryRegions} {s : State}
    {s0 k m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B)
    (hsr_m1 : |2 * barNu B ⟨m, by omega⟩ ⟨m - 1, by omega⟩| ≤ barD B ⟨m, by omega⟩)
    (hpc : s.pc = pcOf 172)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hTri : TriBareissPrefix s s0 m B) :
    let lhs : Int := 256 * (barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ + barNu B ⟨m, by omega⟩ ⟨m - 1, by omega⟩ ^ 2)
    let rhs : Int := 65 * barD B ⟨m, by omega⟩ ^ 2
    ∃ s', RunsWithin regions Prog.image s s' (if m = 1 then 337 else 418) ∧
      s'.pc = pcOf 257 ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s'.getReg reg = s.getReg reg) ∧
      s'.getReg .x10 = (if lhs < rhs then 1#64 else 0#64) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 512) := by
  intro lhs rhs
  have hm4 : m < 4 := by omega
  have hd_pos := barD_pos (by omega) hk4 B hpad hdet
  have hd_le := barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet hgso
  have hdm1_pos : 0 < barD B ⟨m - 1, by omega⟩ := hd_pos ⟨m - 1, by omega⟩ (by dsimp; omega)
  have hdm_pos : 0 < barD B ⟨m, by omega⟩ := hd_pos ⟨m, by omega⟩ (by dsimp; omega)
  have hdmp1_pos : 0 < barD B ⟨m + 1, by omega⟩ := hd_pos ⟨m + 1, by omega⟩ (by dsimp; omega)
  have hdm1_le : barD B ⟨m - 1, by omega⟩ ≤ 2 ^ 72 := by
    have h1 := hd_le ⟨m - 1, by omega⟩ (by dsimp; omega)
    have h2 : ((2 ^ 36 : Int)) ^ (m - 1) ≤ (2 ^ 36) ^ 2 := pow_le_pow_right₀ (by decide) (by omega)
    have h3 : ((2 ^ 36 : Int)) ^ 2 = 2 ^ 72 := by decide
    linarith
  have hdm_le : barD B ⟨m, by omega⟩ ≤ 2 ^ 108 := by
    have h1 := hd_le ⟨m, by omega⟩ (by dsimp; omega)
    have h2 : ((2 ^ 36 : Int)) ^ m ≤ (2 ^ 36) ^ 3 := pow_le_pow_right₀ (by decide) (by omega)
    have h3 : ((2 ^ 36 : Int)) ^ 3 = 2 ^ 108 := by decide
    linarith
  have hdmp1_le : barD B ⟨m + 1, by omega⟩ ≤ 2 ^ 144 := by
    have h1 := hd_le ⟨m + 1, by omega⟩ (by dsimp; omega)
    have h2 : ((2 ^ 36 : Int)) ^ (m + 1) ≤ (2 ^ 36) ^ 4 := pow_le_pow_right₀ (by decide) (by omega)
    have h3 : ((2 ^ 36 : Int)) ^ 4 = 2 ^ 144 := by decide
    linarith
  have hprod_le : barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ ≤ 2 ^ 216 := by
    have h1 : barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ ≤ 2 ^ 72 * 2 ^ 144 :=
      mul_le_mul hdm1_le hdmp1_le (le_of_lt hdmp1_pos) (by decide)
    have h2 : (2 ^ 72 : Int) * 2 ^ 144 = 2 ^ 216 := by decide
    linarith
  have hprod_nn : 0 ≤ barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ := mul_nonneg (le_of_lt hdm1_pos) (le_of_lt hdmp1_pos)
  have hnu_sq_le : barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2 ≤ 2 ^ 216 := by
    have h1 : |barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩| ≤ 2 ^ 108 := by
      rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at hsr_m1; omega
    have h2 : (2 ^ 108 : Int) ^ 2 = 2 ^ 216 := by decide
    rw [abs_le] at h1; nlinarith
  have hdm_sq_le : barD B ⟨m, by omega⟩ ^ 2 ≤ 2 ^ 216 := by
    have h2 : (2 ^ 108 : Int) ^ 2 = 2 ^ 216 := by decide
    nlinarith
  have hnu_sq_nn : 0 ≤ barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2 := sq_nonneg _
  have hsl_mm := ScratchSlot.tri (r := m) (c := m) hlay hm4 le_rfl
  have hsl_mm1 := ScratchSlot.tri (r := m) (c := m - 1) hlay hm4 (by omega)
  have hsl_m1m1 := ScratchSlot.tri (r := m - 1) (c := m - 1) hlay (by omega) le_rfl
  have hsl_t0 := ScratchSlot.tmp0 hlay
  have hsl_t1 := ScratchSlot.tmp1 hlay
  -- 172..176: s7 = triAddr s0 m m, t0 = 1 (14 cyc)
  rcases step_addi (regions := regions) (Prog.f_172 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_173 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2s, hrd2, hfr2⟩
  rcases step_jal (regions := regions) (target := 290) (Prog.f_174 s2 hpc2) hpc2 (by decide) with ⟨s3, hr3, hpc3, hm3s, hrd3, hfr3⟩
  rcases spec_tri_ptr regions s3 s0 m m 175 hpc3
    (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs3, bv64_add_zero])
    (by rw [hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x19 (by decide), hs3, bv64_add_zero])
    (hrd3 (by decide)) (by decide) hm4 le_rfl with ⟨s4, hr4s, hpc4, hm4s, ha0_4, hreg4⟩
  rcases step_addi (regions := regions) (Prog.f_175 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5s, hrd5, hfr5⟩
  rcases step_addi (regions := regions) (Prog.f_176 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
  have hm60 : s6.mem = s.mem := hm6s.trans (hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s))))
  have hs7_6 : s6.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m m) := by rw [hfr6 .x23 (by decide), hrd5 (by decide), ha0_4, bv64_add_zero]
  have ht0_6 : s6.getReg .x5 = BitVec.ofNat 64 1 := by rw [hrd6 (by decide), getReg_x0]; rfl
  have hp6 : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s6.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;>
      rw [hfr6 _ (by decide), hfr5 _ (by decide), hreg4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
  have hrun6 : RunsWithin regions Prog.image s s6 14 :=
    RunsWithin.mono (((((hr1.thenDo hr2).thenDo hr3).thenDo hr4s).thenDo hr5).thenDo hr6) (by decide)
  -- 177..193 -> 194: TMP0 = d_{m-1} * d_{m+1} (10 cyc for m=1, 91 cyc for m>=2)
  have hto194 : ∃ s194, RunsWithin regions Prog.image s6 s194 (if m = 1 then 10 else 91) ∧
      s194.pc = pcOf 194 ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s194.getReg reg = s.getReg reg) ∧
      read256Int s194 (s0 + Prog.OFF_TMP0) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ ∧
      MemEqOutside s s194 (s0 + 448) (s0 + 512) := by
    by_cases hm_eq : m = 1
    · rcases step_bne_false (regions := regions) (Prog.f_177 s6 hpc6) hpc6
        (by rw [hp6 .x19 (by decide), hs3, ht0_6, hm_eq]) with ⟨c0, hrc0, hpcc0, hmc0, hfc0⟩
      have hs7_c0 : c0.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m m) := (hfc0 .x23).trans hs7_6
      have hs0_c0 : c0.getReg .x8 = BitVec.ofNat 64 s0 := (hfc0 .x8).trans ((hp6 .x8 (by decide)).trans hs0)
      have hmc0_0 : c0.mem = s.mem := hmc0.trans hm60
      have ht0_lt : s0 + 512 < 2 ^ 64 := by have := hlay.2.2.2; unfold Prog.SCRATCH_BYTES at this; omega
      have hdisj_mm : triAddr s0 m m + 32 ≤ s0 + Prog.OFF_TMP0 := triAddr_lt_tmp0 (s0 := s0) (r := m) (c := m) hm4 le_rfl
      -- Unrolled 4-limb copy (178..185) + JAL 194 (186)
      rcases step_ld (Prog.f_178 c0 hpcc0) hpcc0 (by rw [hs7_c0, bv64_add_zero]; exact hsl_mm.acc0.1) (by rw [hs7_c0, bv64_add_zero]; exact hsl_mm.acc0.2 false) with ⟨c1, hrc1, hpcc1, hmc1, hdc1, hfc1⟩
      rcases step_sd (Prog.f_179 c1 hpcc1) hpcc1 (by rw [hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 448 _ rfl]; exact hsl_t0.acc0.1) (by rw [hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 448 _ rfl]; exact hsl_t0.acc0.2 true) with ⟨c2, hrc2, hpcc2, hme2, hmn2, hfc2⟩
      rw [hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 448 _ rfl, hdc1 (by decide), hs7_c0, bv64_add_zero, getMem_of_mem_eq hmc0_0] at hme2
      rw [hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 448 _ rfl] at hmn2
      have hmo_c2 : MemEqOutside s c2 (s0 + 448) (s0 + 512) :=
        (memEqOutside_of_mem_eq (hmc1.trans hmc0_0)).trans (memEqOutside_of_store hmn2 le_rfl (by omega) (by omega))
      rcases step_ld (Prog.f_180 c2 hpcc2) hpcc2 (by rw [hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 8 _ rfl]; exact hsl_mm.acc8.1) (by rw [hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 8 _ rfl]; exact hsl_mm.acc8.2 false) with ⟨c3, hrc3, hpcc3, hmc3, hdc3, hfc3⟩
      rcases step_sd (Prog.f_181 c3 hpcc3) hpcc3 (by rw [hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 456 _ rfl]; exact hsl_t0.acc8.1) (by rw [hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 456 _ rfl]; exact hsl_t0.acc8.2 true) with ⟨c4, hrc4, hpcc4, hme4, hmn4, hfc4⟩
      rw [hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 456 _ rfl, hdc3 (by decide), hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 8 _ rfl,
          hmo_c2 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsl_mm.hlt; omega)]; unfold Prog.OFF_TMP0 at hdisj_mm; omega))] at hme4
      rw [hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 456 _ rfl] at hmn4
      have hmo_c4 : MemEqOutside s c4 (s0 + 448) (s0 + 512) :=
        hmo_c2.trans ((memEqOutside_of_mem_eq hmc3).trans (memEqOutside_of_store hmn4 (by omega) (by omega) (by omega)))
      rcases step_ld (Prog.f_182 c4 hpcc4) hpcc4 (by rw [hfc4, hfc3 .x23 (by decide), hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 16 _ rfl]; exact hsl_mm.acc16.1) (by rw [hfc4, hfc3 .x23 (by decide), hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 16 _ rfl]; exact hsl_mm.acc16.2 false) with ⟨c5, hrc5, hpcc5, hmc5, hdc5, hfc5⟩
      rcases step_sd (Prog.f_183 c5 hpcc5) hpcc5 (by rw [hfc5 .x8 (by decide), hfc4, hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 464 _ rfl]; exact hsl_t0.acc16.1) (by rw [hfc5 .x8 (by decide), hfc4, hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 464 _ rfl]; exact hsl_t0.acc16.2 true) with ⟨c6, hrc6, hpcc6, hme6, hmn6, hfc6⟩
      rw [hfc5 .x8 (by decide), hfc4, hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 464 _ rfl, hdc5 (by decide), hfc4, hfc3 .x23 (by decide), hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 16 _ rfl,
          hmo_c4 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsl_mm.hlt; omega)]; unfold Prog.OFF_TMP0 at hdisj_mm; omega))] at hme6
      rw [hfc5 .x8 (by decide), hfc4, hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 464 _ rfl] at hmn6
      have hmo_c6 : MemEqOutside s c6 (s0 + 448) (s0 + 512) :=
        hmo_c4.trans ((memEqOutside_of_mem_eq hmc5).trans (memEqOutside_of_store hmn6 (by omega) (by omega) (by omega)))
      rcases step_ld (Prog.f_184 c6 hpcc6) hpcc6 (by rw [hfc6, hfc5 .x23 (by decide), hfc4, hfc3 .x23 (by decide), hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 24 _ rfl]; exact hsl_mm.acc24.1) (by rw [hfc6, hfc5 .x23 (by decide), hfc4, hfc3 .x23 (by decide), hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 24 _ rfl]; exact hsl_mm.acc24.2 false) with ⟨c7, hrc7, hpcc7, hmc7, hdc7, hfc7⟩
      rcases step_sd (Prog.f_185 c7 hpcc7) hpcc7 (by rw [hfc7 .x8 (by decide), hfc6, hfc5 .x8 (by decide), hfc4, hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 472 _ rfl]; exact hsl_t0.acc24.1) (by rw [hfc7 .x8 (by decide), hfc6, hfc5 .x8 (by decide), hfc4, hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 472 _ rfl]; exact hsl_t0.acc24.2 true) with ⟨c8, hrc8, hpcc8, hme8, hmn8, hfc8⟩
      rw [hfc7 .x8 (by decide), hfc6, hfc5 .x8 (by decide), hfc4, hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 472 _ rfl, hdc7 (by decide), hfc6, hfc5 .x23 (by decide), hfc4, hfc3 .x23 (by decide), hfc2, hfc1 .x23 (by decide), hs7_c0, bv64_add_off _ 24 _ rfl,
          hmo_c6 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsl_mm.hlt; omega)]; unfold Prog.OFF_TMP0 at hdisj_mm; omega))] at hme8
      rw [hfc7 .x8 (by decide), hfc6, hfc5 .x8 (by decide), hfc4, hfc3 .x8 (by decide), hfc2, hfc1 .x8 (by decide), hs0_c0, bv64_add_off _ 472 _ rfl] at hmn8
      rcases step_jal (regions := regions) (target := 194) (Prog.f_186 c8 hpcc8) hpcc8 (by decide) with ⟨c9, hrc9, hpcc9, hmc9, _, hfc9⟩
      have hmo_c9 : MemEqOutside s c9 (s0 + 448) (s0 + 512) :=
        hmo_c6.trans ((memEqOutside_of_mem_eq hmc7).trans ((memEqOutside_of_store hmn8 (by omega) (by omega) (by omega)).trans (memEqOutside_of_mem_eq hmc9)))
      have htmp0_c9 : read256Int c9 (s0 + Prog.OFF_TMP0) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ := by
        have hcp : read256Int c9 (s0 + Prog.OFF_TMP0) = read256Int s (triAddr s0 m m) := by
          rw [read256Int_of_mem_eq hmc9]; unfold read256Int read256Bv read256Nat Prog.OFF_TMP0
          have hl0 : c8.getMem (BitVec.ofNat 64 (s0 + 448)) = s.getMem (BitVec.ofNat 64 (triAddr s0 m m)) := by
            rw [hmn8 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmc7,
                hmn6 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmc5,
                hmn4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmc3]; exact hme2
          have hl1 : c8.getMem (BitVec.ofNat 64 (s0 + 448 + 8)) = s.getMem (BitVec.ofNat 64 (triAddr s0 m m + 8)) := by
            rw [show s0 + 448 + 8 = s0 + 456 by omega,
                hmn8 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmc7,
                hmn6 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmc5]; exact hme4
          have hl2 : c8.getMem (BitVec.ofNat 64 (s0 + 448 + 16)) = s.getMem (BitVec.ofNat 64 (triAddr s0 m m + 16)) := by
            rw [show s0 + 448 + 16 = s0 + 464 by omega,
                hmn8 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmc7]; exact hme6
          have hl3 : c8.getMem (BitVec.ofNat 64 (s0 + 448 + 24)) = s.getMem (BitVec.ofNat 64 (triAddr s0 m m + 24)) := by
            rw [show s0 + 448 + 24 = s0 + 472 by omega]; exact hme8
          rw [hl0, hl1, hl2, hl3]
        rw [hcp, hTri.1 ⟨m, hm4⟩ le_rfl]
        subst hm_eq; change barD B 2 = 1 * barD B 2; ring
      refine ⟨c9, RunsWithin.mono (((((((((hrc0.thenDo hrc1).thenDo hrc2).thenDo hrc3).thenDo hrc4).thenDo hrc5).thenDo hrc6).thenDo hrc7).thenDo hrc8).thenDo hrc9) (by simp only [hm_eq, ↓reduceIte]; decide),
        hpcc9,
        fun reg hreg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl|rfl|rfl|rfl <;>
            rw [hfc9 _ (by decide), hfc8, hfc7 _ (by decide), hfc6, hfc5 _ (by decide), hfc4, hfc3 _ (by decide), hfc2, hfc1 _ (by decide), hfc0, hp6 _ (by decide)],
        htmp0_c9, hmo_c9⟩
    · have hm2 : 2 ≤ m := by omega
      have hne1 : s6.getReg .x19 ≠ s6.getReg .x5 := by
        rw [hp6 .x19 (by decide), hs3, ht0_6]; exact bv64_ne_of_nat_ne (by omega) (by omega) hm_eq
      rcases step_bne_true (regions := regions) (target := 187) (Prog.f_177 s6 hpc6) hpc6 hne1 (by decide) with ⟨s7, hr7, hpc7, hm7s, hreg7⟩
      rcases step_addi (regions := regions) (Prog.f_187 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8s, hrd8, hfr8⟩
      rcases step_addi (regions := regions) (Prog.f_188 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9s, hrd9, hfr9⟩
      rcases step_jal (regions := regions) (target := 290) (Prog.f_189 s9 hpc9) hpc9 (by decide) with ⟨s10, hr10, hpc10, hm10s, hrd10, hfr10⟩
      have ha0_10 : s10.getReg .x10 = BitVec.ofNat 64 (m - 2) := by
        rw [hfr10 .x10 (by decide), hfr9 .x10 (by decide), hrd8 (by decide), hreg7, hp6 .x19 (by decide), hs3, show m = (m - 2) + 2 by omega]
        exact bv64_add_neg2 (m - 2)
      have ha1_10 : s10.getReg .x11 = BitVec.ofNat 64 (m - 2) := by
        rw [hfr10 .x11 (by decide), hrd9 (by decide), hfr8 .x19 (by decide), hreg7, hp6 .x19 (by decide), hs3, show m = (m - 2) + 2 by omega]
        exact bv64_add_neg2 (m - 2)
      rcases spec_tri_ptr regions s10 s0 (m - 2) (m - 2) 190 hpc10
        (by rw [hfr10 .x8 (by decide), hfr9 .x8 (by decide), hfr8 .x8 (by decide), hreg7, hp6 .x8 (by decide), hs0])
        ha0_10 ha1_10 (hrd10 (by decide)) (by decide) (by omega) le_rfl
        with ⟨s11, hr11, hpc11, hm11s, ha0_11, hreg11⟩
      rcases step_addi (regions := regions) (Prog.f_190 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12s, hrd12, hfr12⟩
      rcases step_addi (regions := regions) (Prog.f_191 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13s, hrd13, hfr13⟩
      rcases step_addi (regions := regions) (Prog.f_192 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14s, hrd14, hfr14⟩
      rcases step_jal (regions := regions) (target := 371) (Prog.f_193 s14 hpc14) hpc14 (by decide) with ⟨s15, hr15, hpc15, hm15s, hrd15, hfr15⟩
      have hm15_0 : s15.mem = s.mem :=
        hm15s.trans (hm14s.trans (hm13s.trans (hm12s.trans (hm11s.trans (hm10s.trans (hm9s.trans (hm8s.trans (hm7s.trans hm60))))))))
      have hsl_m2 := ScratchSlot.tri (r := m - 2) (c := m - 2) hlay (by omega) le_rfl
      rcases spec_i256_mul regions s15 (s0 + Prog.OFF_TMP0) (triAddr s0 m m) (triAddr s0 (m - 2) (m - 2)) 194 hpc15
        (by rw [hfr15 .x10 (by decide), hfr14 .x10 (by decide), hrd13 (by decide), hfr12 .x8 (by decide), hreg11 .x8 (by decide), hfr10 .x8 (by decide), hfr9 .x8 (by decide), hfr8 .x8 (by decide), hreg7, hp6 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
        (by rw [hfr15 .x11 (by decide), hrd14 (by decide), hfr13 .x23 (by decide), hfr12 .x23 (by decide), hreg11 .x23 (by decide), hfr10 .x23 (by decide), hfr9 .x23 (by decide), hfr8 .x23 (by decide), hreg7, hs7_6, bv64_add_zero])
        (by rw [hfr15 .x12 (by decide), hfr14 .x12 (by decide), hfr13 .x12 (by decide), hrd12 (by decide), ha0_11, bv64_add_zero])
        (hrd15 (by decide)) (by decide) hsl_t0 hsl_mm hsl_m2
        (Or.inr (triAddr_lt_tmp0 (r := m) (c := m) hm4 le_rfl)) (Or.inr (triAddr_lt_tmp0 (r := m - 2) (c := m - 2) (by omega) le_rfl))
        with ⟨s16, hr16, hpc16, hmul_bv, hmo16, hcs16⟩
      have htmp0_16 : read256Int s16 (s0 + Prog.OFF_TMP0) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ := by
        have h1 : read256Int s15 (triAddr s0 m m) = barD B ⟨m + 1, by omega⟩ := by rw [read256Int_of_mem_eq hm15_0]; exact hTri.1 ⟨m, hm4⟩ le_rfl
        have h2 : read256Int s15 (triAddr s0 (m - 2) (m - 2)) = barD B ⟨m - 1, by omega⟩ := by
          rw [read256Int_of_mem_eq hm15_0]
          have h := hTri.1 ⟨m - 2, by omega⟩ (by dsimp; omega)
          rwa [show (⟨(⟨m - 2, by omega⟩ : Fin 4).val + 1, by omega⟩ : Fin 5) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h
        have hm_val := read256Int_mul h1 h2 hmul_bv (by nlinarith) (by nlinarith)
        rw [hm_val, mul_comm]
      refine ⟨s16, RunsWithin.mono (((((((((hr7.thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12).thenDo hr13).thenDo hr14).thenDo hr15).thenDo hr16) (by simp only [hm_eq, ↓reduceIte]; decide),
        hpc16,
        fun reg hreg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl|rfl|rfl|rfl <;>
            rw [hcs16 _ (by decide), hfr15 _ (by decide), hfr14 _ (by decide), hfr13 _ (by decide), hfr12 _ (by decide),
                hreg11 _ (by decide), hfr10 _ (by decide), hfr9 _ (by decide), hfr8 _ (by decide), hreg7, hp6 _ (by decide)],
        htmp0_16,
        (memEqOutside_of_mem_eq hm15_0).trans (memEqOutside_widen hmo16 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega))⟩
  rcases hto194 with ⟨s7, hr_to194, hpc7, hp7, htmp0_7, hmo7⟩
  -- 194..201: TMP1 = M[m][m-1]^2 (91 cyc)
  rcases step_addi (regions := regions) (Prog.f_194 s7 hpc7) hpc7 with ⟨a1, hra1, hpca1, hma1, hrda1, hfra1⟩
  rcases step_addi (regions := regions) (Prog.f_195 a1 hpca1) hpca1 with ⟨a2, hra2, hpca2, hma2, hrda2, hfra2⟩
  rcases step_jal (regions := regions) (target := 290) (Prog.f_196 a2 hpca2) hpca2 (by decide) with ⟨a3, hra3, hpca3, hma3, hrda3, hfra3⟩
  have ha1_a3 : a3.getReg .x11 = BitVec.ofNat 64 (m - 1) := by
    rw [hfra3 .x11 (by decide), hrda2 (by decide), hfra1 .x19 (by decide), hp7 .x19 (by decide), hs3, show m = (m - 1) + 1 by omega]
    exact bv64_add_neg1 (m - 1)
  rcases spec_tri_ptr regions a3 s0 m (m - 1) 197 hpca3
    (by rw [hfra3 .x8 (by decide), hfra2 .x8 (by decide), hfra1 .x8 (by decide), hp7 .x8 (by decide), hs0])
    (by rw [hfra3 .x10 (by decide), hfra2 .x10 (by decide), hrda1 (by decide), hp7 .x19 (by decide), hs3, bv64_add_zero])
    ha1_a3 (hrda3 (by decide)) (by decide) hm4 (by omega) with ⟨a4, hra4, hpca4, hma4, ha0_a4, hrega4⟩
  rcases step_addi (regions := regions) (Prog.f_197 a4 hpca4) hpca4 with ⟨a5, hra5, hpca5, hma5, hrda5, hfra5⟩
  rcases step_addi (regions := regions) (Prog.f_198 a5 hpca5) hpca5 with ⟨a6, hra6, hpca6, hma6, hrda6, hfra6⟩
  rcases step_addi (regions := regions) (Prog.f_199 a6 hpca6) hpca6 with ⟨a7, hra7, hpca7, hma7, hrda7, hfra7⟩
  rcases step_addi (regions := regions) (Prog.f_200 a7 hpca7) hpca7 with ⟨a8a, hra8a, hpca8a, hma8a, hrda8a, hfra8a⟩
  rcases step_jal (regions := regions) (target := 371) (Prog.f_201 a8a hpca8a) hpca8a (by decide) with ⟨a8, hra8, hpca8, hma8, hrda8, hfra8⟩
  have hma8_7 : a8.mem = s7.mem := hma8.trans (hma8a.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))))
  rcases spec_i256_mul regions a8 (s0 + Prog.OFF_TMP1) (triAddr s0 m (m - 1)) (triAddr s0 m (m - 1)) 202 hpca8
    (by rw [hfra8 .x10 (by decide), hfra8a .x10 (by decide), hfra7 .x10 (by decide), hrda6 (by decide), hfra5 .x8 (by decide), hrega4 .x8 (by decide), hfra3 .x8 (by decide), hfra2 .x8 (by decide), hfra1 .x8 (by decide), hp7 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfra8 .x11 (by decide), hfra8a .x11 (by decide), hrda7 (by decide), hfra6 .x23 (by decide), hrda5 (by decide), ha0_a4, bv64_add_zero, bv64_add_zero])
    (by rw [hfra8 .x12 (by decide), hrda8a (by decide), hfra7 .x23 (by decide), hfra6 .x23 (by decide), hrda5 (by decide), ha0_a4, bv64_add_zero, bv64_add_zero])
    (hrda8 (by decide)) (by decide) hsl_t1 hsl_mm1 hsl_mm1
    (Or.inr (triAddr_lt_tmp1 (r := m) (c := m - 1) hm4 (by omega))) (Or.inr (triAddr_lt_tmp1 (r := m) (c := m - 1) hm4 (by omega)))
    with ⟨s8, hr_mul_nu, hpc8, hmul_nu_bv, hmo8, hcs8⟩
  have hnu_a8 : read256Int a8 (triAddr s0 m (m - 1)) = barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ := by
    rw [read256Int_of_mem_eq hma8_7, read256Int_of_memEqOutside hmo7 hsl_mm1.hlt
      (Or.inl (by have := triAddr_lt_tmp0 (s0 := s0) (r := m) (c := m - 1) hm4 (by omega); unfold Prog.OFF_TMP0 at this; omega))]
    exact hTri.2 ⟨m, hm4⟩ ⟨m - 1, by omega⟩ (by dsimp; omega) le_rfl
  have htmp1_8 : read256Int s8 (s0 + Prog.OFF_TMP1) = barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2 := by
    rw [sq]; exact read256Int_mul hnu_a8 hnu_a8 hmul_nu_bv (by rw [← sq]; omega) (by rw [← sq]; omega)
  have htmp0_8 : read256Int s8 (s0 + Prog.OFF_TMP0) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ := by
    rw [read256Int_of_memEqOutside hmo8 hsl_t0.hlt (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)), read256Int_of_mem_eq hma8_7, htmp0_7]
  have hp8 : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s8.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;>
      rw [hcs8 _ (by decide), hfra8 _ (by decide), hfra8a _ (by decide), hfra7 _ (by decide), hfra6 _ (by decide), hfra5 _ (by decide),
          hrega4 _ (by decide), hfra3 _ (by decide), hfra2 _ (by decide), hfra1 _ (by decide), hp7 _ (by decide)]
  have hmo8_0 : MemEqOutside s s8 (s0 + 448) (s0 + 512) :=
    hmo7.trans ((memEqOutside_of_mem_eq hma8_7).trans (memEqOutside_widen hmo8 (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)))
  -- 202..205: TMP0 = TMP0 + TMP1 (31 cyc)
  rcases step_addi (regions := regions) (Prog.f_202 s8 hpc8) hpc8 with ⟨b1, hrb1, hpcb1, hmb1, hrdb1, hfrb1⟩
  rcases step_addi (regions := regions) (Prog.f_203 b1 hpcb1) hpcb1 with ⟨b2, hrb2, hpcb2, hmb2, hrdb2, hfrb2⟩
  rcases step_addi (regions := regions) (Prog.f_204 b2 hpcb2) hpcb2 with ⟨b3, hrb3, hpcb3, hmb3, hrdb3, hfrb3⟩
  rcases step_jal (regions := regions) (target := 298) (Prog.f_205 b3 hpcb3) hpcb3 (by decide) with ⟨b4, hrb4, hpcb4, hmb4, hrdb4, hfrb4⟩
  have hmb4_8 : b4.mem = s8.mem := hmb4.trans (hmb3.trans (hmb2.trans hmb1))
  rcases spec_i256_add regions b4 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP1) 206 hpcb4
    (by rw [hfrb4 .x10 (by decide), hfrb3 .x10 (by decide), hfrb2 .x10 (by decide), hrdb1 (by decide), hp8 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfrb4 .x11 (by decide), hfrb3 .x11 (by decide), hrdb2 (by decide), hfrb1 .x8 (by decide), hp8 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfrb4 .x12 (by decide), hrdb3 (by decide), hfrb2 .x8 (by decide), hfrb1 .x8 (by decide), hp8 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (hrdb4 (by decide)) (by decide) hsl_t0 hsl_t0 hsl_t1 (Or.inl rfl) (Or.inr (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)))
    with ⟨s9, hr_add1, hpc9, hadd1_bv, hmo9, hcs9⟩
  have htmp0_9 : read256Int s9 (s0 + Prog.OFF_TMP0) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ + barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2 :=
    read256Int_add (by rw [read256Int_of_mem_eq hmb4_8, htmp0_8]) (by rw [read256Int_of_mem_eq hmb4_8, htmp1_8]) hadd1_bv (by omega) (by omega)
  have hp9 : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s9.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;> rw [hcs9 _ (by decide), hfrb4 _ (by decide), hfrb3 _ (by decide), hfrb2 _ (by decide), hfrb1 _ (by decide), hp8 _ (by decide)]
  -- 206..223: inline TMP0 <<= 8 (18 cyc)
  rcases step_shl8_tmp0 hlay hpc9 ((hp9 .x8 (by decide)).trans hs0) hsl_t0 hsl_t0 htmp0_9
    (by omega) (by omega) with ⟨c18, h_c_run, hpc_c18, h_c_hp0, h_c_val, h_c_mo⟩
  have h_c_hp : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), c18.getReg reg = s.getReg reg := by
    intro reg hreg; exact (h_c_hp0 reg hreg).trans (hp9 reg hreg)
  have htmp0_10 : read256Int c18 (s0 + Prog.OFF_TMP0) = lhs := by
    dsimp [lhs]; rw [h_c_val]; ring
  have hmo10_0 : MemEqOutside s c18 (s0 + 448) (s0 + 512) :=
    hmo8_0.trans ((memEqOutside_of_mem_eq hmb4_8).trans ((memEqOutside_widen hmo9 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)).trans
      (memEqOutside_widen h_c_mo le_rfl (by omega))))
  -- 224..231: TMP1 = M[m-1][m-1]^2 (91 cyc)
  rcases step_addi (regions := regions) (Prog.f_224 c18 hpc_c18) hpc_c18 with ⟨d1, hrd1', hpcd1, hmd1, hrdd1, hfrd1⟩
  rcases step_addi (regions := regions) (Prog.f_225 d1 hpcd1) hpcd1 with ⟨d2, hrd2', hpcd2, hmd2, hrdd2, hfrd2⟩
  rcases step_jal (regions := regions) (target := 290) (Prog.f_226 d2 hpcd2) hpcd2 (by decide) with ⟨d3, hrd3', hpcd3, hmd3, hrdd3, hfrd3⟩
  have ha0_d3 : d3.getReg .x10 = BitVec.ofNat 64 (m - 1) := by
    rw [hfrd3 .x10 (by decide), hfrd2 .x10 (by decide), hrdd1 (by decide), h_c_hp .x19 (by decide), hs3, show m = (m - 1) + 1 by omega]
    exact bv64_add_neg1 (m - 1)
  have ha1_d3 : d3.getReg .x11 = BitVec.ofNat 64 (m - 1) := by
    rw [hfrd3 .x11 (by decide), hrdd2 (by decide), hfrd1 .x19 (by decide), h_c_hp .x19 (by decide), hs3, show m = (m - 1) + 1 by omega]
    exact bv64_add_neg1 (m - 1)
  rcases spec_tri_ptr regions d3 s0 (m - 1) (m - 1) 227 hpcd3
    (by rw [hfrd3 .x8 (by decide), hfrd2 .x8 (by decide), hfrd1 .x8 (by decide), h_c_hp .x8 (by decide), hs0])
    ha0_d3 ha1_d3 (hrdd3 (by decide)) (by decide) (by omega) le_rfl with ⟨d4, hrd4', hpcd4, hmd4, ha0_d4, hregd4⟩
  rcases step_addi (regions := regions) (Prog.f_227 d4 hpcd4) hpcd4 with ⟨d5, hrd5', hpcd5, hmd5, hrdd5, hfrd5⟩
  rcases step_addi (regions := regions) (Prog.f_228 d5 hpcd5) hpcd5 with ⟨d6, hrd6', hpcd6, hmd6, hrdd6, hfrd6⟩
  rcases step_addi (regions := regions) (Prog.f_229 d6 hpcd6) hpcd6 with ⟨d7, hrd7', hpcd7, hmd7, hrdd7, hfrd7⟩
  rcases step_addi (regions := regions) (Prog.f_230 d7 hpcd7) hpcd7 with ⟨d8a, hrd8a', hpcd8a, hmd8a, hrdd8a, hfrd8a⟩
  rcases step_jal (regions := regions) (target := 371) (Prog.f_231 d8a hpcd8a) hpcd8a (by decide) with ⟨d8, hrd8', hpcd8, hmd8, hrdd8, hfrd8⟩
  have hmd8_10 : d8.mem = c18.mem := hmd8.trans (hmd8a.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))))))
  rcases spec_i256_mul regions d8 (s0 + Prog.OFF_TMP1) (triAddr s0 (m - 1) (m - 1)) (triAddr s0 (m - 1) (m - 1)) 232 hpcd8
    (by rw [hfrd8 .x10 (by decide), hfrd8a .x10 (by decide), hfrd7 .x10 (by decide), hrdd6 (by decide), hfrd5 .x8 (by decide), hregd4 .x8 (by decide), hfrd3 .x8 (by decide), hfrd2 .x8 (by decide), hfrd1 .x8 (by decide), h_c_hp .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfrd8 .x11 (by decide), hfrd8a .x11 (by decide), hrdd7 (by decide), hfrd6 .x23 (by decide), hrdd5 (by decide), ha0_d4, bv64_add_zero, bv64_add_zero])
    (by rw [hfrd8 .x12 (by decide), hrdd8a (by decide), hfrd7 .x23 (by decide), hfrd6 .x23 (by decide), hrdd5 (by decide), ha0_d4, bv64_add_zero, bv64_add_zero])
    (hrdd8 (by decide)) (by decide) hsl_t1 hsl_m1m1 hsl_m1m1
    (Or.inr (triAddr_lt_tmp1 (r := m - 1) (c := m - 1) (by omega) le_rfl)) (Or.inr (triAddr_lt_tmp1 (r := m - 1) (c := m - 1) (by omega) le_rfl))
    with ⟨s11a, hr_mul_dm, hpc11a, hmul_dm_bv, hmo11a, hcs11a⟩
  have hdm_d8 : read256Int d8 (triAddr s0 (m - 1) (m - 1)) = barD B ⟨m, by omega⟩ := by
    rw [read256Int_of_mem_eq hmd8_10, read256Int_of_memEqOutside hmo10_0 hsl_m1m1.hlt
      (Or.inl (by have := triAddr_lt_tmp0 (s0 := s0) (r := m - 1) (c := m - 1) (by omega) le_rfl; unfold Prog.OFF_TMP0 at this; omega))]
    have h := hTri.1 ⟨m - 1, by omega⟩ (by dsimp; omega)
    rwa [show (⟨(⟨m - 1, by omega⟩ : Fin 4).val + 1, by omega⟩ : Fin 5) = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega)] at h
  have htmp1_11a : read256Int s11a (s0 + Prog.OFF_TMP1) = barD B ⟨m, by omega⟩ ^ 2 := by
    rw [sq]; have hsq_nn : 0 ≤ barD B ⟨m, by omega⟩ ^ 2 := sq_nonneg _
    exact read256Int_mul hdm_d8 hdm_d8 hmul_dm_bv (by rw [← sq]; omega) (by rw [← sq]; omega)
  have htmp0_11a : read256Int s11a (s0 + Prog.OFF_TMP0) = lhs := by
    rw [read256Int_of_memEqOutside hmo11a hsl_t0.hlt (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)), read256Int_of_mem_eq hmd8_10, htmp0_10]
  have hp11a : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s11a.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;>
      rw [hcs11a _ (by decide), hfrd8 _ (by decide), hfrd8a _ (by decide), hfrd7 _ (by decide), hfrd6 _ (by decide), hfrd5 _ (by decide),
          hregd4 _ (by decide), hfrd3 _ (by decide), hfrd2 _ (by decide), hfrd1 _ (by decide), h_c_hp _ (by decide)]
  have hsl_m00 : ScratchSlot regions (s0 + Prog.OFF_M) := by
    simpa [triAddr, triIdx, Prog.OFF_M] using ScratchSlot.tri (r := 0) (c := 0) hlay (by decide) le_rfl
  -- 232..249: inline OFF_M := TMP1 << 6 (18 cyc)
  rcases step_shl6_tmp1_m00 hlay hpc11a ((hp11a .x8 (by decide)).trans hs0) hsl_t1 hsl_m00 htmp1_11a
    (sq_nonneg _) (by omega) with ⟨f18, h_f_run, hpc_f18, h_f_hp0, h_f_val, h_f_mo⟩
  have h_f_hp : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), f18.getReg reg = s.getReg reg := by
    intro reg hreg; exact (h_f_hp0 reg hreg).trans (hp11a reg hreg)
  have htmp1_f18 : read256Int f18 (s0 + Prog.OFF_TMP1) = barD B ⟨m, by omega⟩ ^ 2 := by
    rw [read256Int_of_memEqOutside h_f_mo hsl_t1.hlt (Or.inr (by unfold Prog.OFF_TMP1; omega)), htmp1_11a]
  have htmp0_f18 : read256Int f18 (s0 + Prog.OFF_TMP0) = lhs := by
    rw [read256Int_of_memEqOutside h_f_mo hsl_t0.hlt (Or.inr (by unfold Prog.OFF_TMP0; omega)), htmp0_11a]
  -- 250..253: TMP1 = TMP1 + OFF_M = 65 * d_m^2 = rhs (31 cyc)
  rcases step_addi (regions := regions) (Prog.f_250 f18 hpc_f18) hpc_f18 with ⟨g1, hrg1, hpcg1, hmg1, hrdg1, hfrg1⟩
  rcases step_addi (regions := regions) (Prog.f_251 g1 hpcg1) hpcg1 with ⟨g2, hrg2, hpcg2, hmg2, hrdg2, hfrg2⟩
  rcases step_addi (regions := regions) (Prog.f_252 g2 hpcg2) hpcg2 with ⟨g3, hrg3, hpcg3, hmg3, hrdg3, hfrg3⟩
  rcases step_jal (regions := regions) (target := 298) (Prog.f_253 g3 hpcg3) hpcg3 (by decide) with ⟨g4, hrg4, hpcg4, hmg4, hrdg4, hfrg4⟩
  have hmg4_f18 : g4.mem = f18.mem := hmg4.trans (hmg3.trans (hmg2.trans hmg1))
  rcases spec_i256_add regions g4 (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_M) 254 hpcg4
    (by rw [hfrg4 .x10 (by decide), hfrg3 .x10 (by decide), hfrg2 .x10 (by decide), hrdg1 (by decide), h_f_hp .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfrg4 .x11 (by decide), hfrg3 .x11 (by decide), hrdg2 (by decide), hfrg1 .x8 (by decide), h_f_hp .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfrg4 .x12 (by decide), hrdg3 (by decide), hfrg2 .x8 (by decide), hfrg1 .x8 (by decide), h_f_hp .x8 (by decide), hs0, bv64_add_off _ 128 _ rfl]; rfl)
    (hrdg4 (by decide)) (by decide) hsl_t1 hsl_t1 hsl_m00
    (Or.inl rfl) (Or.inr (Or.inr (by unfold Prog.OFF_M Prog.OFF_TMP1; omega)))
    with ⟨s11, hr_add5, hpc11, hadd5_bv, hmo11, hcs11⟩
  have htmp1_11 : read256Int s11 (s0 + Prog.OFF_TMP1) = rhs := by
    have hsq_nn : 0 ≤ barD B ⟨m, by omega⟩ ^ 2 := sq_nonneg _
    have h := read256Int_add (by rw [read256Int_of_mem_eq hmg4_f18, htmp1_f18]) (by rw [read256Int_of_mem_eq hmg4_f18, h_f_val]) hadd5_bv (by omega) (by omega)
    dsimp [rhs]; linarith
  have htmp0_11 : read256Int s11 (s0 + Prog.OFF_TMP0) = lhs := by
    rw [read256Int_of_memEqOutside hmo11 hsl_t0.hlt (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)), read256Int_of_mem_eq hmg4_f18, htmp0_f18]
  have hp11 : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s11.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;> rw [hcs11 _ (by decide), hfrg4 _ (by decide), hfrg3 _ (by decide), hfrg2 _ (by decide), hfrg1 _ (by decide), h_f_hp _ (by decide)]
  -- 254..256: a0 = i256_lt(TMP0, TMP1) (33 cyc)
  rcases step_addi (regions := regions) (Prog.f_254 s11 hpc11) hpc11 with ⟨e1, hre1, hpce1, hme1, hrde1, hfre1⟩
  rcases step_addi (regions := regions) (Prog.f_255 e1 hpce1) hpce1 with ⟨e2, hre2, hpce2, hme2, hrde2, hfre2⟩
  rcases step_jal (regions := regions) (target := 352) (Prog.f_256 e2 hpce2) hpce2 (by decide) with ⟨e3, hre3, hpce3, hme3, hrde3, hfre3⟩
  have hme3_11 : e3.mem = s11.mem := hme3.trans (hme2.trans hme1)
  rcases spec_i256_lt regions e3 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP1) 257 hpce3
    (by rw [hfre3 .x10 (by decide), hfre2 .x10 (by decide), hrde1 (by decide), hp11 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfre3 .x11 (by decide), hrde2 (by decide), hfre1 .x8 (by decide), hp11 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (hrde3 (by decide)) (by decide) hsl_t0 hsl_t1 with ⟨sf, hr_lt, hpcf, hmf, ha0_f, hcsf⟩
  rw [read256Int_of_mem_eq hme3_11, htmp0_11, read256Int_of_mem_eq hme3_11, htmp1_11] at ha0_f
  have hrun_a := (((((((((((hrun6.thenDo hr_to194).thenDo hra1).thenDo hra2).thenDo hra3).thenDo hra4).thenDo hra5).thenDo hra6).thenDo hra7).thenDo hra8a).thenDo hra8).thenDo hr_mul_nu)
  have hrun_b := ((((((hrun_a.thenDo hrb1).thenDo hrb2).thenDo hrb3).thenDo hrb4).thenDo hr_add1).thenDo h_c_run)
  have hrun_c := (((((((((((hrun_b.thenDo hrd1').thenDo hrd2').thenDo hrd3').thenDo hrd4').thenDo hrd5').thenDo hrd6').thenDo hrd7').thenDo hrd8a').thenDo hrd8').thenDo hr_mul_dm).thenDo h_f_run)
  have hrun_d := (((((((((hrun_c.thenDo hrg1).thenDo hrg2).thenDo hrg3).thenDo hrg4).thenDo hr_add5).thenDo hre1).thenDo hre2).thenDo hre3).thenDo hr_lt)
  have hmo_f : MemEqOutside s sf (s0 + 128) (s0 + 512) :=
    (memEqOutside_widen hmo10_0 (by omega) le_rfl).trans
      ((memEqOutside_of_mem_eq hmd8_10).trans
      ((memEqOutside_widen hmo11a (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)).trans
      ((memEqOutside_widen h_f_mo le_rfl (by omega)).trans
      ((memEqOutside_of_mem_eq hmg4_f18).trans
      ((memEqOutside_widen hmo11 (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)).trans
      (memEqOutside_of_mem_eq (hmf.trans hme3_11)))))))
  refine ⟨sf, RunsWithin.mono hrun_d (by split_ifs <;> decide), hpcf,
    fun reg hreg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl <;> rw [hcsf _ (by decide), hfre3 _ (by decide), hfre2 _ (by decide), hfre1 _ (by decide), hp11 _ (by decide)],
    ha0_f, hmo_f⟩

/-- Rolled 4-row column swap `B[m-1] ↔ B[m]` (`228..235 -> 236`, `8 * rem` cycles). -/
private theorem step_swap_loop {regions : MemoryRegions} {s0 m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hm1 : 1 ≤ m) (hm : m < 4)
    (rem : Nat) :
    ∀ {s : State} (idx : Nat),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 264 →
      s.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * idx) →
      s.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m + 8 * idx) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      (∀ row : Fin 4, idx ≤ row.val → s.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ row)) →
      (∀ row : Fin 4, idx ≤ row.val → s.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row)) →
      ∃ s', RunsWithin regions Prog.image s s' (8 * rem) ∧
        s'.pc = pcOf 272 ∧
        RegsEqExcept s s' [.x5, .x6, .x7, .x28, .x29] ∧
        (∀ row : Fin 4, idx ≤ row.val → s'.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row)) ∧
        (∀ row : Fin 4, idx ≤ row.val → s'.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ row)) ∧
        (∀ a : Word, (∀ i, idx ≤ i → i < 4 → a ≠ BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * i) ∧ a ≠ BitVec.ofNat 64 (s0 + 32 * m + 8 * i)) →
          s'.getMem a = s.getMem a) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s idx hsum _ hpc ht0 ht1 ht2 hBm1 hBm
    have hidx : idx < 4 := by omega
    have hsm1 := bSlot hlay (j := m - 1) (by omega)
    have hsm := bSlot hlay hm
    have hlt_m1 := hsm1.hlt
    have hlt_m := hsm.hlt
    have haccm1 := hsm1.acc_limb idx hidx
    have haccm := hsm.acc_limb idx hidx
    rcases step_ld (Prog.f_264 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact haccm1.1)
      (by rw [ht0, bv64_add_zero]; exact haccm1.2 false) with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
    rcases step_ld (Prog.f_265 s1 hpc1) hpc1 (by rw [hfr1 .x6 (by decide), ht1, bv64_add_zero]; exact haccm.1)
      (by rw [hfr1 .x6 (by decide), ht1, bv64_add_zero]; exact haccm.2 false) with ⟨s2, hr2, hpc2, hm2s, hrd2, hfr2⟩
    have ht0_2 : s2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * idx) := by rw [hfr2 .x5 (by decide), hfr1 .x5 (by decide), ht0]
    have ht1_2 : s2.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m + 8 * idx) := by rw [hfr2 .x6 (by decide), hfr1 .x6 (by decide), ht1]
    have ht3_2 : s2.getReg .x28 = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ ⟨idx, hidx⟩) := by
      rw [hfr2 .x28 (by decide), hrd1 (by decide), ht0, bv64_add_zero]; exact hBm1 ⟨idx, hidx⟩ le_rfl
    have ht4_2 : s2.getReg .x29 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨idx, hidx⟩) := by
      rw [hrd2 (by decide), hfr1 .x6 (by decide), ht1, bv64_add_zero, getMem_of_mem_eq hm1s]; exact hBm ⟨idx, hidx⟩ le_rfl
    rcases step_sd (Prog.f_266 s2 hpc2) hpc2 (by rw [ht0_2, bv64_add_zero]; exact haccm1.1)
      (by rw [ht0_2, bv64_add_zero]; exact haccm1.2 true) with ⟨s3, hr3, hpc3, hm3_eq, hm3_ne, hreg3⟩
    rw [ht0_2, bv64_add_zero, ht4_2] at hm3_eq; rw [ht0_2, bv64_add_zero] at hm3_ne
    rcases step_sd (Prog.f_267 s3 hpc3) hpc3 (by rw [hreg3, ht1_2, bv64_add_zero]; exact haccm.1)
      (by rw [hreg3, ht1_2, bv64_add_zero]; exact haccm.2 true) with ⟨s4, hr4, hpc4, hm4_eq, hm4_ne, hreg4⟩
    rw [hreg3, ht1_2, bv64_add_zero, hreg3, ht3_2] at hm4_eq; rw [hreg3, ht1_2, bv64_add_zero] at hm4_ne
    rcases step_addi (regions := regions) (Prog.f_268 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5s, hrd5, hfr5⟩
    rcases step_addi (regions := regions) (Prog.f_269 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
    rcases step_addi (regions := regions) (Prog.f_270 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7s, hrd7, hfr7⟩
    have hm74 : s7.mem = s4.mem := hm7s.trans (hm6s.trans hm5s)
    have hm20 : s2.mem = s.mem := hm2s.trans hm1s
    have ht0_7 : s7.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * (idx + 1)) := by
      rw [hfr7 .x5 (by decide), hfr6 .x5 (by decide), hrd5 (by decide), hreg4, hreg3, ht0_2, bv64_add_off _ 8 _ rfl]; congr 1
    have ht1_7 : s7.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m + 8 * (idx + 1)) := by
      rw [hfr7 .x6 (by decide), hrd6 (by decide), hfr5 .x6 (by decide), hreg4, hreg3, ht1_2, bv64_add_off _ 8 _ rfl]; congr 1
    have ht2_7 : s7.getReg .x7 = BitVec.ofNat 64 rem' := by
      rw [hrd7 (by decide), hfr6 .x7 (by decide), hfr5 .x7 (by decide), hreg4, hreg3, hfr2 .x7 (by decide), hfr1 .x7 (by decide), ht2, bv64_add_neg1]
    have hreg7 : RegsEqExcept s s7 [.x5, .x6, .x7, .x28, .x29] := by
      intro reg hreg
      have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
      have hn6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have hn7 : reg ≠ .x7 := fun h => hreg (by simp [h])
      have hn28 : reg ≠ .x28 := fun h => hreg (by simp [h])
      have hn29 : reg ≠ .x29 := fun h => hreg (by simp [h])
      rw [hfr7 reg (by simpa), hfr6 reg (by simpa), hfr5 reg (by simpa), hreg4, hreg3, hfr2 reg (by simpa), hfr1 reg (by simpa)]
    have hrun7 : RunsWithin regions Prog.image s s7 7 :=
      RunsWithin.mono ((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo hr7) (by decide)
    have hneq_m1m : BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * idx) ≠ BitVec.ofNat 64 (s0 + 32 * m + 8 * idx) :=
      bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
    have hmem7_eq1 : s7.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * idx)) = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨idx, hidx⟩) := by
      rw [getMem_of_mem_eq hm74, hm4_ne _ hneq_m1m]; exact hm3_eq
    have hmem7_eq2 : s7.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * idx)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ ⟨idx, hidx⟩) := by
      rw [getMem_of_mem_eq hm74]; exact hm4_eq
    have hmem7_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * idx) → a ≠ BitVec.ofNat 64 (s0 + 32 * m + 8 * idx) →
        s7.getMem a = s.getMem a := by
      intro a h1 h2; rw [getMem_of_mem_eq hm74, hm4_ne a h2, hm3_ne a h1, getMem_of_mem_eq hm20]
    cases rem' with
    | zero =>
      rcases step_bne_false (regions := regions) (Prog.f_271 s7 hpc7) hpc7 (by rw [ht2_7, getReg_x0])
        with ⟨s8, hr8, hpc8, hm8s, hreg8⟩
      refine ⟨s8, RunsWithin.mono (hrun7.thenDo hr8) (by decide), hpc8,
        fun reg hreg => (hreg8 reg).trans (hreg7 reg hreg), ?_, ?_, ?_⟩
      · intro row hrow; have hre : row = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega); rw [hre, getMem_of_mem_eq hm8s]; exact hmem7_eq1
      · intro row hrow; have hre : row = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega); rw [hre, getMem_of_mem_eq hm8s]; exact hmem7_eq2
      · intro a ha; rw [getMem_of_mem_eq hm8s]; exact hmem7_ne a (ha idx le_rfl hidx).1 (ha idx le_rfl hidx).2
    | succ rem'' =>
      have hne0 : s7.getReg .x7 ≠ s7.getReg .x0 := by rw [ht2_7, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 264) (Prog.f_271 s7 hpc7) hpc7 hne0 (by decide)
        with ⟨s8, hr8, hpc8, hm8s, hreg8⟩
      rcases ih (idx + 1) (by omega) (by omega) hpc8 (by rw [hreg8, ht0_7]) (by rw [hreg8, ht1_7]) (by rw [hreg8, ht2_7])
        (fun row hrow => by
          rw [getMem_of_mem_eq hm8s, hmem7_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)) (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]
          exact hBm1 row (by omega))
        (fun row hrow => by
          rw [getMem_of_mem_eq hm8s, hmem7_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)) (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]
          exact hBm row (by omega))
        with ⟨sf, hrf, hpcf, hregf, hw1f, hw2f, hnef⟩
      refine ⟨sf, RunsWithin.mono ((hrun7.thenDo hr8).thenDo hrf) (Nat.le_of_eq (by ring)),
        hpcf, fun reg hreg => (hregf reg hreg).trans ((hreg8 reg).trans (hreg7 reg hreg)), ?_, ?_, ?_⟩
      · intro row hrow
        by_cases hreq : row.val = idx
        · have hre : row = ⟨idx, hidx⟩ := Fin.ext hreq
          rw [hre, hnef _ (fun i hi1 hi2 => ⟨bv64_ne_of_nat_ne (by omega) (by omega) (by omega), bv64_ne_of_nat_ne (by omega) (by omega) (by omega)⟩),
              getMem_of_mem_eq hm8s]; exact hmem7_eq1
        · exact hw1f row (by omega)
      · intro row hrow
        by_cases hreq : row.val = idx
        · have hre : row = ⟨idx, hidx⟩ := Fin.ext hreq
          rw [hre, hnef _ (fun i hi1 hi2 => ⟨bv64_ne_of_nat_ne (by omega) (by omega) (by omega), bv64_ne_of_nat_ne (by omega) (by omega) (by omega)⟩),
              getMem_of_mem_eq hm8s]; exact hmem7_eq2
        · exact hw2f row (by omega)
      · intro a ha
        rw [hnef a (fun i hi1 hi2 => ha i (by omega) hi2), getMem_of_mem_eq hm8s]
        exact hmem7_ne a (ha idx le_rfl hidx).1 (ha idx le_rfl hidx).2

/-! ## Per-Level Weighted Potential & Full Outer Loop Proof (`19..243`) -/

private def iterCost : Nat → Nat | 1 => 835 | 2 => 2351 | _ => 5680

private def remSteps (k m s1 s2 s3 : Nat) : Nat :=
  (18 - s1) + 2 * (if 2 < k then 36 - s2 else 0) + 2 * (if 3 < k then 54 - s3 else 0) + (k - 1 - m)

private def remCost (k m s1 s2 s3 : Nat) : Nat :=
  (18 - s1) * 835 +
  (if 2 < k then 36 - s2 else 0) * (835 + 2351) +
  (if 3 < k then 54 - s3 else 0) * (2351 + 5680) +
  (if m ≤ 1 then 835 else 0) +
  (if m ≤ 2 ∧ 2 < k then 2351 else 0) +
  (if m ≤ 3 ∧ 3 < k then 5680 else 0)

private theorem remSteps_swap_lt {k m s1 s2 s3 : Nat}
    (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hs1' : (if m = 1 then s1 + 1 else s1) ≤ 18)
    (hs2' : (if m = 2 then s2 + 1 else s2) ≤ 36)
    (hs3' : (if m = 3 then s3 + 1 else s3) ≤ 54) :
    remSteps k (if m = 1 then 1 else m - 1)
      (if m = 1 then s1 + 1 else s1) (if m = 2 then s2 + 1 else s2) (if m = 3 then s3 + 1 else s3) <
    remSteps k m s1 s2 s3 := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl <;> (simp [remSteps] at hs1' hs2' hs3' ⊢; (try split_ifs) <;> omega)

private theorem remCost_swap_le {k m s1 s2 s3 : Nat}
    (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hs1' : (if m = 1 then s1 + 1 else s1) ≤ 18)
    (hs2' : (if m = 2 then s2 + 1 else s2) ≤ 36)
    (hs3' : (if m = 3 then s3 + 1 else s3) ≤ 54) :
    iterCost m + remCost k (if m = 1 then 1 else m - 1)
      (if m = 1 then s1 + 1 else s1) (if m = 2 then s2 + 1 else s2) (if m = 3 then s3 + 1 else s3) ≤
    remCost k m s1 s2 s3 := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl <;> (simp [iterCost, remCost] at hs1' hs2' hs3' ⊢; split_ifs <;> omega)

private theorem remCost_done_le {k m s1 s2 s3 : Nat}
    (hm1 : 1 ≤ m) (hmk : m < k) (hk4 : k ≤ 4) :
    iterCost m ≤ remCost k m s1 s2 s3 := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl <;> (simp [iterCost, remCost]; split_ifs <;> omega)

private theorem remCost_next_le {k m s1 s2 s3 : Nat}
    (hm1 : 1 ≤ m) (hmk : m + 1 < k) (hk4 : k ≤ 4) :
    iterCost m + remCost k (m + 1) s1 s2 s3 ≤ remCost k m s1 s2 s3 := by
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl <;> (simp [iterCost, remCost]; split_ifs <;> omega)

private theorem hbase1 : (65 : Int) ^ 19 * (2 : Int) ^ 36 ≤ (256 : Int) ^ 19 := by decide
private theorem hbase2 : (65 : Int) ^ 37 * (2 : Int) ^ 72 ≤ (256 : Int) ^ 37 := by decide
private theorem hbase3 : (65 : Int) ^ 55 * (2 : Int) ^ 108 ≤ (256 : Int) ^ 55 := by decide

private theorem swaps_le_of_pow_lt {s lim exp : Nat} {d : Int}
    (hd : 0 < d)
    (hbase : (65 : Int) ^ (lim + 1) * (2 : Int) ^ exp ≤ (256 : Int) ^ (lim + 1))
    (h : (256 : Int) ^ s * d < (65 : Int) ^ s * 2 ^ exp) : s ≤ lim := by
  by_contra hgt
  have h1 : lim + 1 ≤ s := by omega
  have hpow : ∀ t : Nat, (65 : Int) ^ (lim + 1 + t) * (2 : Int) ^ exp ≤ (256 : Int) ^ (lim + 1 + t) := by
    intro t; induction t with
    | zero => exact hbase
    | succ t ih =>
      rw [← Nat.add_assoc, pow_succ, pow_succ]
      have ha : (65 : Int) ^ (lim + 1 + t) * 65 * (2 : Int) ^ exp = 65 * ((65 : Int) ^ (lim + 1 + t) * (2 : Int) ^ exp) := by ring
      have hb : (256 : Int) ^ (lim + 1 + t) * 256 = 256 * (256 : Int) ^ (lim + 1 + t) := by ring
      have h2 : 65 * ((65 : Int) ^ (lim + 1 + t) * (2 : Int) ^ exp) ≤ 65 * (256 : Int) ^ (lim + 1 + t) :=
        mul_le_mul_of_nonneg_left ih (by decide)
      have h3 : 65 * (256 : Int) ^ (lim + 1 + t) ≤ 256 * (256 : Int) ^ (lim + 1 + t) :=
        mul_le_mul_of_nonneg_right (by decide) (by positivity)
      linarith
  have hge := hpow (s - (lim + 1))
  rw [show lim + 1 + (s - (lim + 1)) = s by omega] at hge
  have hmul : (256 : Int) ^ s ≤ (256 : Int) ^ s * d := by nlinarith [pow_pos (by decide : (0 : Int) < 256) s]
  linarith

structure LLLInv {k : Nat} (hk4 : k ≤ 4) (basis : Matrix (Fin k) (Fin k) Int) (s0 : Nat)
    (s : State) (B : Mat4) (m s1 s2 s3 : Nat) : Prop where
  hm1 : 1 ≤ m
  hmk : m < k
  hB : BasisInMem s s0 B
  hlat : ColumnsInLattice hk4 basis B
  hpad : RowPadded k B
  hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0
  hdet : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2
  hgso : GsoBounded k (2 ^ 36) B
  hlll : IsLLLPrefixAB 65 256 m B
  hnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37
  hs1 : s1 ≤ 18
  hs2 : s2 ≤ 36
  hs3 : s3 ≤ 54
  hd1 : (256 : Int) ^ s1 * barD B 1 < (65 : Int) ^ s1 * 2 ^ 36
  hd2 : 2 < k → (256 : Int) ^ s2 * barD B 2 < (65 : Int) ^ s2 * 2 ^ 72
  hd3 : 3 < k → (256 : Int) ^ s3 * barD B 3 < (65 : Int) ^ s3 * 2 ^ 108

/-- One iteration of `lll_loop` (`19 -> 19` or `19 -> 243`, `≤ iterCost m` cycles). -/
private theorem step_lll_iter {regions : MemoryRegions} {s : State}
    {s0 k outBase m s1 s2 s3 : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hbdet : basis.det ≠ 0)
    (hinv : LLLInv hk4 basis s0 s B m s1 s2 s3)
    (hpc : s.pc = pcOf 19)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m) :
    ∃ s' B', RunsWithin regions Prog.image s s' (iterCost m) ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      MemEqOutside s s' s0 (s0 + 512) ∧
      ((s'.pc = pcOf 279 ∧
        iterCost m ≤ remCost k m s1 s2 s3 ∧
        BasisInMem s' s0 B' ∧ ColumnsInLattice hk4 basis B' ∧
        RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
        (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
        IsLLLPrefixAB 65 256 k B' ∧
        (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37)) ∨
       (∃ m' s1' s2' s3', s'.pc = pcOf 19 ∧ s'.getReg .x19 = BitVec.ofNat 64 m' ∧
        LLLInv hk4 basis s0 s' B' m' s1' s2' s3' ∧
        remSteps k m' s1' s2' s3' < remSteps k m s1 s2 s3 ∧
        iterCost m + remCost k m' s1' s2' s3' ≤ remCost k m s1 s2 s3)) := by
  have hm1 := hinv.hm1
  have hmk := hinv.hmk
  have hm4 : m < 4 := by omega
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by intro h; have hd := hinv.hdet; rw [h] at hd; exact hbdet (by nlinarith)
  -- Stage 1: Unrolled Prefix Gram (19..51, ≤ gramBound m)
  rcases spec_gram hlay hk4 hm1 hmk hpc hs0 hs1 hs2 hs3 hinv.hB hinv.hnorm
    with ⟨st1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hB1, hM1, hmo1⟩
  -- Stage 2: Hoisted + 64x64 MUL/MULH Prefix Bareiss (51..111, ≤ bareissBound m)
  rcases spec_bareiss hlay hk2 hk4 hm1 hmk hinv.hpad hdet_ne hpc1 hs0_1 hs1_1 hs2_1 hs3_1 hB1 hM1 hinv.hnorm
    with ⟨st2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hB2, hTri2, hmo2⟩
  -- Stage 3: Unrolled B + Hoisted sr_m_loop Size-reduce (111..172, ≤ srBound m)
  rcases spec_size_reduce hlay hk4 hm1 hmk hinv.hlat hinv.hpad hinv.hzero hinv.hdet hbdet
    hinv.hgso hinv.hlll hinv.hnorm hpc2 hs0_2 hs1_2 hs2_2 hs3_2 hB2 hTri2
    with ⟨st3, B1, hr3, hpc3, hs0_3, hs1_3, hs2_3, hs3_3, hB3, hTri3, hsr3, hlat3, hpad3, hzero3, hdet3, hgso3, hlll3, hdeq3, hnorm3, hmo3⟩
  have hdet3_ne : (extractBasis hk4 B1).det ≠ 0 := by intro h; rw [h] at hdet3; exact hbdet (by nlinarith)
  have hsr_m1 : |2 * barNu B1 ⟨m, hm4⟩ ⟨m - 1, by omega⟩| ≤ barD B1 ⟨m, by omega⟩ := by
    have h := hsr3 ⟨m - 1, by omega⟩ (by dsimp; omega)
    rwa [show (⟨(⟨m - 1, by omega⟩ : Fin 4).val + 1, by omega⟩ : Fin 5) = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega)] at h
  -- Stage 4a: Lovasz cmp (172..221, ≤ if m = 1 then 301 else 382)
  rcases step_lovasz_cmp hlay hk4 hm1 hmk hpad3 hdet3_ne hgso3 hsr_m1 hpc3 hs0_3 hs3_3 hTri3
    with ⟨st4, hr4, hpc4, hp4, ha0_4, hmo4⟩
  have hmo4_0 : MemEqOutside s st4 s0 (s0 + 512) :=
    (memEqOutside_widen hmo1 (by omega) (by omega)).trans ((memEqOutside_widen hmo2 (by omega) le_rfl).trans
      (hmo3.trans (memEqOutside_widen hmo4 (by omega) le_rfl)))
  have hB4 : BasisInMem st4 s0 B1 := basisInMem_of_memEqOutside hlay hB3 hmo4 (by omega)
  have hrun4 : RunsWithin regions Prog.image s st4 (iterCost m - 44) := by
    refine RunsWithin.mono (((hr1.thenDo hr2).thenDo hr3).thenDo hr4) ?_
    have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  set lhs : Int := 256 * (barD B1 ⟨m - 1, by omega⟩ * barD B1 ⟨m + 1, by omega⟩ + barNu B1 ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2)
  set rhs : Int := 65 * barD B1 ⟨m, by omega⟩ ^ 2
  by_cases hfail : lhs < rhs
  · -- Lovász fails: swap columns m-1, m (221..240 -> 19, ≤ 44 cyc)
    have hne0 : st4.getReg .x10 ≠ st4.getReg .x0 := by rw [ha0_4, ite_eq_left hfail, getReg_x0]; decide
    rcases step_beq_false (regions := regions) (Prog.f_257 st4 hpc4) hpc4 hne0 with ⟨s5, hr5, hpc5, hm5s, hreg5⟩
    rcases step_addi (regions := regions) (Prog.f_258 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
    rcases step_slli (regions := regions) (Prog.f_259 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7s, hrd7, hfr7⟩
    rcases step_add (regions := regions) (Prog.f_260 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8s, hrd8, hfr8⟩
    rcases step_slli (regions := regions) (Prog.f_261 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9s, hrd9, hfr9⟩
    rcases step_add (regions := regions) (Prog.f_262 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10s, hrd10, hfr10⟩
    rcases step_addi (regions := regions) (Prog.f_263 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11s, hrd11, hfr11⟩
    have hm11_4 : s11.mem = st4.mem := hm11s.trans (hm10s.trans (hm9s.trans (hm8s.trans (hm7s.trans (hm6s.trans hm5s)))))
    have hp11 : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s11.getReg reg = st3.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl <;>
        rw [hfr11 _ (by decide), hfr10 _ (by decide), hfr9 _ (by decide), hfr8 _ (by decide), hfr7 _ (by decide), hfr6 _ (by decide), hreg5, hp4 _ (by decide)]
    have ht0_11 : s11.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * 0) := by
      rw [hfr11 .x5 (by decide), hfr10 .x5 (by decide), hfr9 .x5 (by decide), hrd8 (by decide),
          hfr7 .x8 (by decide), hfr6 .x8 (by decide), hreg5, hp4 .x8 (by decide), hs0_3,
          hrd7 (by decide), hrd6 (by decide), hreg5, hp4 .x19 (by decide), hs3_3]
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, bv64_add_neg1 (m - 1)]
      change BitVec.ofNat 64 s0 + BitVec.ofNat 64 (m - 1) <<< 5 = _
      rw [show BitVec.ofNat 64 (m - 1) <<< 5 = BitVec.ofNat 64 (32 * (m - 1)) by simpa [Nat.mul_comm] using bv64_shl_nat (m - 1) 5 (by omega),
          bv64_add_nat]; simp
    have ht1_11 : s11.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m + 8 * 0) := by
      rw [hfr11 .x6 (by decide), hrd10 (by decide), hfr9 .x8 (by decide), hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hreg5, hp4 .x8 (by decide), hs0_3,
          hrd9 (by decide), hfr8 .x19 (by decide), hfr7 .x19 (by decide), hfr6 .x19 (by decide), hreg5, hp4 .x19 (by decide), hs3_3]
      change BitVec.ofNat 64 s0 + BitVec.ofNat 64 m <<< 5 = _
      rw [show BitVec.ofNat 64 m <<< 5 = BitVec.ofNat 64 (32 * m) by simpa [Nat.mul_comm] using bv64_shl_nat m 5 (by omega),
          bv64_add_nat]; simp
    rcases step_swap_loop hlay hm1 hm4 4 0 (by omega) (by omega) hpc11 ht0_11 ht1_11 (by rw [hrd11 (by decide), getReg_x0]; rfl)
      (fun row _ => by rw [getMem_of_mem_eq hm11_4]; exact hB4 ⟨m - 1, by omega⟩ row)
      (fun row _ => by rw [getMem_of_mem_eq hm11_4]; exact hB4 ⟨m, hm4⟩ row)
      with ⟨s12, hr12, hpc12, hreg12, hw1_12, hw2_12, hne12⟩
    set B2 := colSwap B1 ⟨m - 1, by omega⟩ ⟨m, hm4⟩
    have hB12 : BasisInMem s12 s0 B2 := by
      intro c row; unfold B2 colSwap
      by_cases hc1 : c = ⟨m - 1, by omega⟩
      · subst hc1; simp only [↓reduceIte]; exact hw1_12 row (Nat.zero_le _)
      · by_cases hc2 : c = ⟨m, hm4⟩
        · subst hc2; simp only [hc1, ↓reduceIte]; exact hw2_12 row (Nat.zero_le _)
        · simp only [hc1, hc2, ↓reduceIte]
          have hlt_s0 := hlay.2.2.2
          have hne1 : c.val ≠ m - 1 := fun h => hc1 (Fin.ext h)
          have hne2 : c.val ≠ m := fun h => hc2 (Fin.ext h)
          rw [hne12 _ (fun i _ hi => ⟨bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega),
                                      bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)⟩),
              getMem_of_mem_eq hm11_4]
          exact hB4 c row
    have hmo12_4 : MemEqOutside st4 s12 s0 (s0 + 128) := by
      intro a ha
      have hlt_s0 := hlay.2.2.2
      rw [hne12 a (fun i _ hi => ⟨fun heq => by subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)] at ha; omega,
                                  fun heq => by subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)] at ha; omega⟩),
          getMem_of_mem_eq hm11_4]
    -- 236..240: s3 := max(1, m - 1), jump to 19 (≤ 5 cyc)
    rcases step_addi (regions := regions) (Prog.f_272 s12 hpc12) hpc12 with ⟨s13a, hr13a, hpc13a, hm13a, hrd13a, hfr13a⟩
    rcases step_addi (regions := regions) (Prog.f_273 s13a hpc13a) hpc13a with ⟨s13, hr13, hpc13, hm13s, hrd13, hfr13⟩
    have hm13_12 : s13.mem = s12.mem := hm13s.trans hm13a
    have ht0_13 : s13.getReg .x5 = BitVec.ofNat 64 1 := by rw [hrd13 (by decide), getReg_x0]; rfl
    have hs3_13 : s13.getReg .x19 = BitVec.ofNat 64 (m - 1) := by
      rw [hfr13 .x19 (by decide), hrd13a (by decide), hreg12 .x19 (by decide), hp11 .x19 (by decide), hs3_3, show m = (m - 1) + 1 by omega]
      exact bv64_add_neg1 (m - 1)
    have hto19 : ∃ s14, RunsWithin regions Prog.image s13 s14 3 ∧ s14.pc = pcOf 19 ∧ s14.mem = s13.mem ∧
        s14.getReg .x8 = BitVec.ofNat 64 s0 ∧ s14.getReg .x9 = BitVec.ofNat 64 k ∧
        s14.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s14.getReg .x19 = BitVec.ofNat 64 (if m = 1 then 1 else m - 1) := by
      by_cases hm_eq : m = 1
      · have hlt_bv : BitVec.slt (s13.getReg .x19) (s13.getReg .x5) = true := by
          rw [hs3_13, ht0_13, hm_eq]; decide
        rcases step_bge_false (regions := regions) (Prog.f_274 s13 hpc13) hpc13 hlt_bv with ⟨s14a, hr14a, hpc14a, hm14a, hreg14a⟩
        rcases step_addi (regions := regions) (Prog.f_275 s14a hpc14a) hpc14a with ⟨s14b, hr14b, hpc14b, hm14b, hrd14b, hfr14b⟩
        rcases step_jal (regions := regions) (target := 19) (Prog.f_276 s14b hpc14b) hpc14b (by decide) with ⟨s14, hr14c, hpc14, hm14c, _, hfr14c⟩
        exact ⟨s14, RunsWithin.mono ((hr14a.thenDo hr14b).thenDo hr14c) (by decide),
          hpc14, hm14c.trans (hm14b.trans hm14a),
          by rw [hfr14c .x8 (by decide), hfr14b .x8 (by decide), hreg14a, hfr13 .x8 (by decide), hfr13a .x8 (by decide), hreg12 .x8 (by decide), hp11 .x8 (by decide), hs0_3],
          by rw [hfr14c .x9 (by decide), hfr14b .x9 (by decide), hreg14a, hfr13 .x9 (by decide), hfr13a .x9 (by decide), hreg12 .x9 (by decide), hp11 .x9 (by decide), hs1_3],
          by rw [hfr14c .x18 (by decide), hfr14b .x18 (by decide), hreg14a, hfr13 .x18 (by decide), hfr13a .x18 (by decide), hreg12 .x18 (by decide), hp11 .x18 (by decide), hs2_3],
          by simp only [hm_eq, ↓reduceIte]; rw [hfr14c .x19 (by decide), hrd14b (by decide), getReg_x0]; rfl⟩
      · have hge_bv : BitVec.slt (s13.getReg .x19) (s13.getReg .x5) = false := by
          rw [hs3_13, ht0_13, bv64_slt_ofNat_iff (m - 1) 1 (by omega) (by decide)]; simp [show ¬(m - 1 < 1) by omega]
        rcases step_bge_true (regions := regions) (target := 19) (Prog.f_274 s13 hpc13) hpc13 hge_bv (by decide)
          with ⟨s14, hr14, hpc14, hm14s, hreg14⟩
        exact ⟨s14, RunsWithin.mono hr14 (by decide), hpc14, hm14s,
          by rw [hreg14, hfr13 .x8 (by decide), hfr13a .x8 (by decide), hreg12 .x8 (by decide), hp11 .x8 (by decide), hs0_3],
          by rw [hreg14, hfr13 .x9 (by decide), hfr13a .x9 (by decide), hreg12 .x9 (by decide), hp11 .x9 (by decide), hs1_3],
          by rw [hreg14, hfr13 .x18 (by decide), hfr13a .x18 (by decide), hreg12 .x18 (by decide), hp11 .x18 (by decide), hs2_3],
          by simp only [hm_eq, ↓reduceIte]; rw [hreg14, hs3_13]⟩
    rcases hto19 with ⟨s14, hr14, hpc14, hm14s, hs0_14, hs1_14, hs2_14, hs3_14⟩
    have hlat2 : ColumnsInLattice hk4 basis B2 :=
      columnsInLattice_colSwap hk4 basis B1 hlat3 ⟨m - 1, by omega⟩ ⟨m, hm4⟩ (by dsimp; omega) hmk
    have hpad2 : RowPadded k B2 := rowPadded_colSwap B1 hpad3 ⟨m - 1, by omega⟩ ⟨m, hm4⟩ (by dsimp; omega) hmk
    have hzero2 : ∀ c : Fin 4, k ≤ c.val → ∀ r, B2 c r = 0 := by
      intro c hc r; unfold B2 colSwap
      have hne1 : c ≠ ⟨m - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : c ≠ ⟨m, hm4⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne1, hne2, ↓reduceIte]; exact hzero3 c hc r
    have hdet2 : (extractBasis hk4 B2).det ^ 2 = basis.det ^ 2 := by
      rw [det_colSwap hk4 B1 ⟨m - 1, by omega⟩ ⟨m, hm4⟩ (by dsimp; omega) hmk
        (by intro h; have := congrArg Fin.val h; dsimp at this; omega), neg_sq]; exact hdet3
    have hdet2_ne : (extractBasis hk4 B2).det ≠ 0 := by intro h; rw [h] at hdet2; exact hbdet (by nlinarith)
    have hdm_half : 256 * barD B2 ⟨m, by omega⟩ < 65 * barD B1 ⟨m, by omega⟩ :=
      barD_colSwap_ab (by omega) hk4 65 256 B1 hpad3 hdet3_ne ⟨m, hm4⟩ hm1 hmk hfail
    have hdm_dec : barD B2 ⟨m, by omega⟩ < barD B1 ⟨m, by omega⟩ := by
      have hpos2 := barD_pos (by omega) hk4 B2 hpad2 hdet2_ne ⟨m, by omega⟩ (by dsimp; omega)
      omega
    have hgso2 : GsoBounded k (2 ^ 36) B2 :=
      gsoBounded_colSwap (by omega) hk4 (2 ^ 36) B1 hpad3 hdet3_ne hgso3 ⟨m, hm4⟩ hm1 hmk hdm_dec
    have hnorm2 : ∀ c : Fin 4, c.val < k → normSq4 (B2 c) ≤ 2 ^ 37 := by
      intro c hck; unfold B2 colSwap
      by_cases hc1 : c = ⟨m - 1, by omega⟩
      · simp only [hc1, ↓reduceIte]; exact hnorm3 ⟨m, hm4⟩ hmk
      · by_cases hc2 : c = ⟨m, hm4⟩
        · have hne : (⟨m, hm4⟩ : Fin 4) ≠ ⟨m - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          subst hc2; simp only [hne, ↓reduceIte]; exact hnorm3 ⟨m - 1, by omega⟩ (by dsimp; omega)
        · simp only [hc1, hc2, ↓reduceIte]; exact hnorm3 c hck
    have hrun_all : RunsWithin regions Prog.image s s14 (iterCost m) := by
      refine RunsWithin.mono (((((((((((hrun4.thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12).thenDo hr13a).thenDo hr13).thenDo hr14) ?_
      have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    let s1' := if m = 1 then s1 + 1 else s1
    let s2' := if m = 2 then s2 + 1 else s2
    let s3' := if m = 3 then s3 + 1 else s3
    have hd1_new : (256 : Int) ^ s1' * barD B2 1 < (65 : Int) ^ s1' * 2 ^ 36 := by
      by_cases hm_eq : m = 1
      · simp only [s1', hm_eq, ↓reduceIte]
        have hlt : 256 * barD B2 1 < 65 * barD B 1 := by rw [← hdeq3 1]; simpa [hm_eq] using hdm_half
        have hbp : (0 : Int) < 256 ^ s1 := by positivity
        have h1 : (256 : Int) ^ s1 * (256 * barD B2 1) < (256 : Int) ^ s1 * (65 * barD B 1) := mul_lt_mul_of_pos_left hlt hbp
        have h2 : 65 * ((256 : Int) ^ s1 * barD B 1) < 65 * ((65 : Int) ^ s1 * 2 ^ 36) :=
          mul_lt_mul_of_pos_left hinv.hd1 (by decide)
        have hre1 : (256 : Int) ^ (s1 + 1) * barD B2 1 = (256 : Int) ^ s1 * (256 * barD B2 1) := by rw [pow_succ]; ring
        have hre2 : (256 : Int) ^ s1 * (65 * barD B 1) = 65 * ((256 : Int) ^ s1 * barD B 1) := by ring
        have hre3 : (65 : Int) ^ (s1 + 1) * 2 ^ 36 = 65 * ((65 : Int) ^ s1 * 2 ^ 36) := by rw [pow_succ]; ring
        linarith
      · simp only [s1', hm_eq, ↓reduceIte]
        rw [barD_colSwap_ne B1 ⟨m, hm4⟩ hm1 1 (by dsimp; omega), hdeq3 1]; exact hinv.hd1
    have hd2_new : 2 < k → (256 : Int) ^ s2' * barD B2 2 < (65 : Int) ^ s2' * 2 ^ 72 := by
      intro hk3
      by_cases hm_eq : m = 2
      · simp only [s2', hm_eq, ↓reduceIte]
        have hlt : 256 * barD B2 2 < 65 * barD B 2 := by rw [← hdeq3 2]; simpa [hm_eq] using hdm_half
        have hbp : (0 : Int) < 256 ^ s2 := by positivity
        have h1 : (256 : Int) ^ s2 * (256 * barD B2 2) < (256 : Int) ^ s2 * (65 * barD B 2) := mul_lt_mul_of_pos_left hlt hbp
        have h2 : 65 * ((256 : Int) ^ s2 * barD B 2) < 65 * ((65 : Int) ^ s2 * 2 ^ 72) :=
          mul_lt_mul_of_pos_left (hinv.hd2 hk3) (by decide)
        have hre1 : (256 : Int) ^ (s2 + 1) * barD B2 2 = (256 : Int) ^ s2 * (256 * barD B2 2) := by rw [pow_succ]; ring
        have hre2 : (256 : Int) ^ s2 * (65 * barD B 2) = 65 * ((256 : Int) ^ s2 * barD B 2) := by ring
        have hre3 : (65 : Int) ^ (s2 + 1) * 2 ^ 72 = 65 * ((65 : Int) ^ s2 * 2 ^ 72) := by rw [pow_succ]; ring
        linarith
      · simp only [s2', hm_eq, ↓reduceIte]
        rw [barD_colSwap_ne B1 ⟨m, hm4⟩ hm1 2 (by dsimp; omega), hdeq3 2]; exact hinv.hd2 hk3
    have hd3_new : 3 < k → (256 : Int) ^ s3' * barD B2 3 < (65 : Int) ^ s3' * 2 ^ 108 := by
      intro hk4e
      by_cases hm_eq : m = 3
      · simp only [s3', hm_eq, ↓reduceIte]
        have hlt : 256 * barD B2 3 < 65 * barD B 3 := by rw [← hdeq3 3]; simpa [hm_eq] using hdm_half
        have hbp : (0 : Int) < 256 ^ s3 := by positivity
        have h1 : (256 : Int) ^ s3 * (256 * barD B2 3) < (256 : Int) ^ s3 * (65 * barD B 3) := mul_lt_mul_of_pos_left hlt hbp
        have h2 : 65 * ((256 : Int) ^ s3 * barD B 3) < 65 * ((65 : Int) ^ s3 * 2 ^ 108) :=
          mul_lt_mul_of_pos_left (hinv.hd3 hk4e) (by decide)
        have hre1 : (256 : Int) ^ (s3 + 1) * barD B2 3 = (256 : Int) ^ s3 * (256 * barD B2 3) := by rw [pow_succ]; ring
        have hre2 : (256 : Int) ^ s3 * (65 * barD B 3) = 65 * ((256 : Int) ^ s3 * barD B 3) := by ring
        have hre3 : (65 : Int) ^ (s3 + 1) * 2 ^ 108 = 65 * ((65 : Int) ^ s3 * 2 ^ 108) := by rw [pow_succ]; ring
        linarith
      · simp only [s3', hm_eq, ↓reduceIte]
        rw [barD_colSwap_ne B1 ⟨m, hm4⟩ hm1 3 (by dsimp; omega), hdeq3 3]; exact hinv.hd3 hk4e
    have hs1'_le : s1' ≤ 18 := swaps_le_of_pow_lt (barD_pos (by omega) hk4 B2 hpad2 hdet2_ne 1 (by omega)) hbase1 hd1_new
    have hs2'_le : s2' ≤ 36 := by
      by_cases hm_eq : m = 2
      · exact swaps_le_of_pow_lt (barD_pos (by omega) hk4 B2 hpad2 hdet2_ne 2 (by omega)) hbase2 (hd2_new (by omega))
      · simp only [s2', hm_eq, ↓reduceIte]; exact hinv.hs2
    have hs3'_le : s3' ≤ 54 := by
      by_cases hm_eq : m = 3
      · exact swaps_le_of_pow_lt (barD_pos (by omega) hk4 B2 hpad2 hdet2_ne 3 (by omega)) hbase3 (hd3_new (by omega))
      · simp only [s3', hm_eq, ↓reduceIte]; exact hinv.hs3
    have hstep_dec : remSteps k (if m = 1 then 1 else m - 1) s1' s2' s3' < remSteps k m s1 s2 s3 :=
      remSteps_swap_lt hk4 hm1 hmk hs1'_le hs2'_le hs3'_le
    have hcost_dec : iterCost m + remCost k (if m = 1 then 1 else m - 1) s1' s2' s3' ≤ remCost k m s1 s2 s3 :=
      remCost_swap_le hk4 hm1 hmk hs1'_le hs2'_le hs3'_le
    refine ⟨s14, B2, hrun_all, hs0_14, hs1_14, hs2_14,
      hmo4_0.trans ((memEqOutside_widen hmo12_4 le_rfl (by omega)).trans (memEqOutside_of_mem_eq (hm14s.trans hm13_12))),
      Or.inr ⟨if m = 1 then 1 else m - 1, s1', s2', s3', hpc14, hs3_14,
        ⟨by split_ifs <;> omega, by split_ifs <;> omega,
         fun c row => by rw [getMem_of_mem_eq (hm14s.trans hm13_12)]; exact hB12 c row,
         hlat2, hpad2, hzero2, hdet2, hgso2, isLLLPrefixHalf_colSwap_down B1 ⟨m, hm4⟩ hm1 hlll3, hnorm2,
         hs1'_le, hs2'_le, hs3'_le, hd1_new, hd2_new, hd3_new⟩,
        hstep_dec, hcost_dec⟩⟩
  · -- Lovász passes: s3 := m + 1; if m + 1 < k goto 19 else exit at 243!
    have hpass : rhs ≤ lhs := by omega
    rcases step_beq_true (regions := regions) (target := 277) (Prog.f_257 st4 hpc4) hpc4
      (by rw [ha0_4, ite_eq_right hfail, getReg_x0]) (by decide) with ⟨s5, hr5, hpc5, hm5s, hreg5⟩
    rcases step_addi (regions := regions) (Prog.f_277 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
    have hs3_6 : s6.getReg .x19 = BitVec.ofNat 64 (m + 1) := by rw [hrd6 (by decide), hreg5, hp4 .x19 (by decide), hs3_3, bv64_add_one]
    have hs1_6 : s6.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr6 .x9 (by decide), hreg5, hp4 .x9 (by decide), hs1_3]
    have hlll_next : IsLLLPrefixAB 65 256 (m + 1) B1 := by
      constructor
      · intro i l hli him1
        by_cases him : i.val < m
        · exact hlll3.1 i l hli him
        · have hieq : i = ⟨m, hm4⟩ := Fin.ext (by dsimp; omega); rw [hieq]; exact hsr3 l (by omega)
      · intro i hi1 him1
        by_cases him : i.val < m
        · exact hlll3.2 i hi1 him
        · have hieq : i = ⟨m, hm4⟩ := Fin.ext (by dsimp; omega); rw [hieq]; exact hpass
    by_cases hdone : m + 1 = k
    · have hge_bv : BitVec.slt (s6.getReg .x19) (s6.getReg .x9) = false := by
        rw [hs3_6, hs1_6, bv64_slt_ofNat_iff (m + 1) k (by omega) (by omega)]; simp [hdone]
      rcases step_blt_false (regions := regions) (Prog.f_278 s6 hpc6) hpc6 hge_bv with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf4 : sf.mem = st4.mem := hmf.trans (hm6s.trans hm5s)
      have hrun_done : RunsWithin regions Prog.image s sf (iterCost m) := by
        refine RunsWithin.mono (((hrun4.thenDo hr5).thenDo hr6).thenDo hrf) ?_
        have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      have hcost_done : iterCost m ≤ remCost k m s1 s2 s3 := remCost_done_le hm1 hmk hk4
      exact ⟨sf, B1, hrun_done,
        by rw [hregf, hfr6 .x8 (by decide), hreg5, hp4 .x8 (by decide), hs0_3],
        by rw [hregf, hs1_6],
        by rw [hregf, hfr6 .x18 (by decide), hreg5, hp4 .x18 (by decide), hs2_3],
        hmo4_0.trans (memEqOutside_of_mem_eq hmf4),
        Or.inl ⟨hpcf, hcost_done, fun c row => by rw [getMem_of_mem_eq hmf4]; exact hB4 c row,
          hlat3, hpad3, hzero3, hdet3, hdone ▸ hlll_next, hnorm3⟩⟩
    · have hlt_mk : m + 1 < k := by omega
      have hlt_bv : BitVec.slt (s6.getReg .x19) (s6.getReg .x9) = true := by
        rw [hs3_6, hs1_6, bv64_slt_ofNat_iff (m + 1) k (by omega) (by omega)]; simp [hlt_mk]
      rcases step_blt_true (regions := regions) (target := 19) (Prog.f_278 s6 hpc6) hpc6 hlt_bv (by decide) with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf4 : sf.mem = st4.mem := hmf.trans (hm6s.trans hm5s)
      have hrun_next : RunsWithin regions Prog.image s sf (iterCost m) := by
        refine RunsWithin.mono (((hrun4.thenDo hr5).thenDo hr6).thenDo hrf) ?_
        have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      have hstep_dec : remSteps k (m + 1) s1 s2 s3 < remSteps k m s1 s2 s3 := by dsimp [remSteps]; omega
      have hcost_dec : iterCost m + remCost k (m + 1) s1 s2 s3 ≤ remCost k m s1 s2 s3 := remCost_next_le hm1 hlt_mk hk4
      exact ⟨sf, B1, hrun_next,
        by rw [hregf, hfr6 .x8 (by decide), hreg5, hp4 .x8 (by decide), hs0_3],
        by rw [hregf, hs1_6],
        by rw [hregf, hfr6 .x18 (by decide), hreg5, hp4 .x18 (by decide), hs2_3],
        hmo4_0.trans (memEqOutside_of_mem_eq hmf4),
        Or.inr ⟨m + 1, s1, s2, s3, hpcf, by rw [hregf, hs3_6],
          ⟨by omega, hlt_mk, fun c row => by rw [getMem_of_mem_eq hmf4]; exact hB4 c row,
           hlat3, hpad3, hzero3, hdet3, hgso3, hlll_next, hnorm3,
           hinv.hs1, hinv.hs2, hinv.hs3,
           by rw [hdeq3 1]; exact hinv.hd1,
           fun h => by rw [hdeq3 2]; exact hinv.hd2 h,
           fun h => by rw [hdeq3 3]; exact hinv.hd3 h⟩,
          hstep_dec, hcost_dec⟩⟩

/-- Weighted-potential fuel induction for `lll_loop` (`19 -> 243`, `≤ remCost k m s1 s2 s3` cycles). -/
private theorem lll_loop_fuel {regions : MemoryRegions}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hbdet : basis.det ≠ 0) (fuel : Nat) :
    ∀ {s : State} {B : Mat4} {m s1 s2 s3 : Nat},
      remSteps k m s1 s2 s3 ≤ fuel →
      LLLInv hk4 basis s0 s B m s1 s2 s3 →
      s.pc = pcOf 19 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase → s.getReg .x19 = BitVec.ofNat 64 m →
      ∃ s' B', RunsWithin regions Prog.image s s' (remCost k m s1 s2 s3) ∧
        s'.pc = pcOf 279 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        BasisInMem s' s0 B' ∧
        ColumnsInLattice hk4 basis B' ∧
        RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
        (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
        IsLLLPrefixAB 65 256 k B' ∧
        (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37) ∧
        MemEqOutside s s' s0 (s0 + 512) := by
  induction fuel with
  | zero =>
    intro s B m s1 s2 s3 hfuel hinv hpc hs0 hs1 hs2 hs3
    rcases step_lll_iter hlay hk2 hk4 hbdet hinv hpc hs0 hs1 hs2 hs3
      with ⟨st1, B1, hr1, hs0_1, hs1_1, hs2_1, hmo1, hres⟩
    rcases hres with ⟨hpc1, hcost1, hB1, hlat1, hpad1, hzero1, hdet1, hlll1, hnorm1⟩ | ⟨m', s1', s2', s3', _, _, _, hdec, _⟩
    · exact ⟨st1, B1, RunsWithin.mono hr1 hcost1, hpc1, hs0_1, hs1_1, hs2_1, hB1, hlat1, hpad1, hzero1, hdet1, hlll1, hnorm1, hmo1⟩
    · omega
  | succ f ih =>
    intro s B m s1 s2 s3 hfuel hinv hpc hs0 hs1 hs2 hs3
    rcases step_lll_iter hlay hk2 hk4 hbdet hinv hpc hs0 hs1 hs2 hs3
      with ⟨st1, B1, hr1, hs0_1, hs1_1, hs2_1, hmo1, hres⟩
    rcases hres with ⟨hpc1, hcost1, hB1, hlat1, hpad1, hzero1, hdet1, hlll1, hnorm1⟩ | ⟨m', s1', s2', s3', hpc1, hs3_1, hinv1, hdec, hcost_dec⟩
    · exact ⟨st1, B1, RunsWithin.mono hr1 hcost1, hpc1, hs0_1, hs1_1, hs2_1, hB1, hlat1, hpad1, hzero1, hdet1, hlll1, hnorm1, hmo1⟩
    · rcases ih (by omega) hinv1 hpc1 hs0_1 hs1_1 hs2_1 hs3_1
        with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmof⟩
      exact ⟨sf, Bf, RunsWithin.mono (hr1.thenDo hrf) hcost_dec,
        hpcf, hs0f, hs1f, hs2f, hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmo1.trans hmof⟩

/-- Full v3 LLL stage (`19 -> 243`, `≤ 1,109,430` cycles) from freshly loaded `embedBasis hk4 basis`. -/
theorem spec_lll_full {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hbdet : basis.det ≠ 0)
    (hbd : ∀ r c : Fin k, |basis r c| < 2 ^ 17)
    (hpc : s.pc = pcOf 19)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 1)
    (hB : BasisInMem s s0 (embedBasis hk4 basis)) :
    ∃ s' B', RunsWithin regions Prog.image s s' 572266 ∧
      s'.pc = pcOf 279 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      BasisInMem s' s0 B' ∧
      ColumnsInLattice hk4 basis B' ∧
      RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
      (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
      IsLLLPrefixAB 65 256 k B' ∧
      (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37) ∧
      MemEqOutside s s' s0 (s0 + 512) := by
  let B0 := embedBasis hk4 basis
  have hpad0 : RowPadded k B0 := embed_rowPadded hk4 basis
  have hzero0 : ∀ c : Fin 4, k ≤ c.val → ∀ r, B0 c r = 0 := by
    intro c hc r; unfold B0 embedBasis; simp [show ¬(c.val < k) by omega]
  have hext0 : extractBasis hk4 B0 = basis := extract_embed hk4 basis
  have hdet0 : (extractBasis hk4 B0).det ^ 2 = basis.det ^ 2 := by rw [hext0]
  have hdet0_ne : (extractBasis hk4 B0).det ≠ 0 := by rw [hext0]; exact hbdet
  have hnorm36_strict : ∀ c : Fin 4, c.val < k → normSq4 (B0 c) ≤ 2 ^ 36 - 1 := by
    intro c hc
    have hterm : ∀ r : Fin 4, B0 c r ^ 2 ≤ (2 ^ 17 - 1) ^ 2 := by
      intro r; unfold B0 embedBasis
      by_cases hr : r.val < k
      · simp only [hr, hc, ↓reduceDIte]
        have h1 := hbd ⟨r.val, hr⟩ ⟨c.val, hc⟩
        have h2 : |basis ⟨r.val, hr⟩ ⟨c.val, hc⟩| ≤ 2 ^ 17 - 1 := by omega
        rw [abs_le] at h2; nlinarith
      · simp only [hr, hc, ↓reduceDIte]; norm_num
    unfold normSq4 dot4
    have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2; have h3 := hterm 3
    have h36 : 4 * ((2 ^ 17 - 1 : Int) ^ 2) ≤ 2 ^ 36 - 1 := by decide
    linarith [show B0 c 0 * B0 c 0 = B0 c 0 ^ 2 by ring, show B0 c 1 * B0 c 1 = B0 c 1 ^ 2 by ring,
              show B0 c 2 * B0 c 2 = B0 c 2 ^ 2 by ring, show B0 c 3 * B0 c 3 = B0 c 3 ^ 2 by ring]
  have hnorm36 : ∀ c : Fin 4, c.val < k → normSq4 (B0 c) ≤ 2 ^ 36 := fun c hc => by have := hnorm36_strict c hc; omega
  have hgso0_strict : GsoBounded k (2 ^ 36 - 1) B0 := gsoBounded_init (by omega) hk4 B0 hpad0 hdet0_ne (2 ^ 36 - 1) hnorm36_strict
  have hgso0 : GsoBounded k (2 ^ 36) B0 := gsoBounded_init (by omega) hk4 B0 hpad0 hdet0_ne (2 ^ 36) hnorm36
  have hd1_0 : (256 : Int) ^ 0 * barD B0 1 < (65 : Int) ^ 0 * 2 ^ 36 := by
    have h := barD_le_pow (by omega) hk4 (2 ^ 36 - 1) (by decide) B0 hpad0 hdet0_ne hgso0_strict 1 (by omega)
    have h1 : ((2 ^ 36 - 1 : Int)) ^ 1 < 2 ^ 36 := by decide
    simpa using lt_of_le_of_lt h h1
  have hd2_0 : 2 < k → (256 : Int) ^ 0 * barD B0 2 < (65 : Int) ^ 0 * 2 ^ 72 := by
    intro hk3
    have h := barD_le_pow (by omega) hk4 (2 ^ 36 - 1) (by decide) B0 hpad0 hdet0_ne hgso0_strict 2 (by omega)
    have h2 : ((2 ^ 36 - 1 : Int)) ^ 2 < 2 ^ 72 := by decide
    simpa using lt_of_le_of_lt h h2
  have hd3_0 : 3 < k → (256 : Int) ^ 0 * barD B0 3 < (65 : Int) ^ 0 * 2 ^ 108 := by
    intro hk4e
    have h := barD_le_pow (by omega) hk4 (2 ^ 36 - 1) (by decide) B0 hpad0 hdet0_ne hgso0_strict 3 (by omega)
    have h3 : ((2 ^ 36 - 1 : Int)) ^ 3 < 2 ^ 108 := by decide
    simpa using lt_of_le_of_lt h h3
  have hlll0 : IsLLLPrefixAB 65 256 1 B0 := ⟨fun i l hli hi1 => by omega, fun i hi1 hi1' => by omega⟩
  have hinv0 : LLLInv hk4 basis s0 s B0 1 0 0 0 :=
    ⟨le_rfl, by omega, hB, columnsInLattice_embed hk4 basis, hpad0, hzero0, hdet0, hgso0, hlll0,
     fun c hc => by have := hnorm36 c hc; omega, by decide, by decide, by decide, hd1_0, hd2_0, hd3_0⟩
  rcases lll_loop_fuel hlay hk2 hk4 hbdet (remSteps k 1 0 0 0) le_rfl hinv0 hpc hs0 hs1 hs2 hs3
    with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmof⟩
  have hcost_bound : remCost k 1 0 0 0 ≤ 572266 := by
    have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  exact ⟨sf, Bf, RunsWithin.mono hrf hcost_bound, hpcf, hs0f, hs1f, hs2f,
    hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmof⟩

end HermiteSVP.Dim4
