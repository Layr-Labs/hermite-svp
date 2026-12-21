import Submission.LLLStages

/-!
# v2 Dedicated 4D LLL (`δ = 1/2`): Size-Reduction, Lovász Swap, and Outer Loop Proof

Opaque-state RV64IM verification of v2 `Submission.Program`:
- Stage 3: Size reduction (`96..143`, `≤ 3,890` cycles)
- Stage 4: Lovász test (`δ = 1/2`) & column swap (`144..211`, `≤ 1,007` cycles)
- Full `lll_loop` (`19..212`, `≤ 6,368,835` cycles) establishing `IsLLLPrefixAB 3 4 k B`
-/

namespace HermiteSVP.Dim4

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.Starter

/-! ## Arithmetic, BitVec, and `IsLLLPrefixAB 3 4` Helpers -/

/-- Prefix Bareiss invariant preserved across size-reduction of column `m`:
diagonal `d[1..m+1]` and subdiagonal `nu[r][c]` for `c < r ≤ m`. -/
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

theorem isLLLPrefixHalf_colSub (B : Mat4) (m j : Fin 4) (hjm : j.val < m.val) (q : Int)
    (hlll : IsLLLPrefixAB 3 4 m.val B) :
    IsLLLPrefixAB 3 4 m.val (colSub B m j q) := by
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
    (hlll : IsLLLPrefixAB 3 4 m.val B) :
    IsLLLPrefixAB 3 4 (if m.val = 1 then 1 else m.val - 1) (colSwap B ⟨m.val - 1, by omega⟩ m) := by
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

/-! ## Stage 3: Size-Reduction (`96..143`) -/

/-- Rolled 4-row column subtraction `B[m][r] -= q * B[j][r]` (`115..123`, `10 * rem` cycles). -/
private theorem step_sr_b_loop {regions : MemoryRegions} {s0 m j : Nat} {B : Mat4} {q : Int}
    (hlay : ValidScratch regions s0) (hm : m < 4) (hj : j < 4) (hjm : j < m)
    (rem : Nat) :
    ∀ {s : State} (idx : Nat),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 114 →
      s.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m + 8 * idx) →
      s.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j + 8 * idx) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x21 = BitVec.ofInt 64 q →
      (∀ row : Fin 4, idx ≤ row.val → s.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row)) →
      (∀ row : Fin 4, s.getMem (BitVec.ofNat 64 (s0 + 32 * j + 8 * row.val)) = BitVec.ofInt 64 (B ⟨j, hj⟩ row)) →
      ∃ s', RunsWithin regions Prog.image s s' (10 * rem) ∧
        s'.pc = pcOf 123 ∧
        RegsEqExcept s s' [.x5, .x6, .x7, .x28, .x29] ∧
        (∀ row : Fin 4, idx ≤ row.val →
          s'.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row - q * B ⟨j, hj⟩ row)) ∧
        MemEqOutside s s' (s0 + 32 * m + 8 * idx) (s0 + 32 * m + 32) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s idx hsum _ hpc ht0 ht1 ht2 hs5 hBm hBj
    have hidx : idx < 4 := by omega
    have hsm := bSlot hlay hm
    have hsj := bSlot hlay hj
    have hlt_m := hsm.hlt
    have hlt_j := hsj.hlt
    have haccm := hsm.acc_limb idx hidx
    have haccj := hsj.acc_limb idx hidx
    rcases step_ld (Prog.f_114 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact haccm.1)
      (by rw [ht0, bv64_add_zero]; exact haccm.2 false) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases step_ld (Prog.f_115 s1 hpc1) hpc1 (by rw [hfr1 .x6 (by decide), ht1, bv64_add_zero]; exact haccj.1)
      (by rw [hfr1 .x6 (by decide), ht1, bv64_add_zero]; exact haccj.2 false) with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_mul (regions := regions) (Prog.f_116 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_sub (regions := regions) (Prog.f_117 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have ht0_4 : s4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m + 8 * idx) := by
      rw [hfr4 .x5 (by decide), hfr3 .x5 (by decide), hfr2 .x5 (by decide), hfr1 .x5 (by decide), ht0]
    have ht3_4 : s4.getReg .x28 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨idx, hidx⟩ - q * B ⟨j, hj⟩ ⟨idx, hidx⟩) := by
      rw [hrd4 (by decide), hfr3 .x28 (by decide), hfr2 .x28 (by decide), hrd1 (by decide), ht0, bv64_add_zero,
          hBm ⟨idx, hidx⟩ le_rfl, hrd3 (by decide), hfr2 .x21 (by decide), hfr1 .x21 (by decide), hs5,
          hrd2 (by decide), hfr1 .x6 (by decide), ht1, bv64_add_zero, getMem_of_mem_eq hm1, hBj ⟨idx, hidx⟩,
          bitvec64_ofInt_sub_mul]
    rcases step_sd (Prog.f_118 s4 hpc4) hpc4 (by rw [ht0_4, bv64_add_zero]; exact haccm.1)
      (by rw [ht0_4, bv64_add_zero]; exact haccm.2 true) with ⟨s5, hr5, hpc5, hm5_eq, hm5_ne, hreg5⟩
    rw [ht0_4, bv64_add_zero, ht3_4] at hm5_eq; rw [ht0_4, bv64_add_zero] at hm5_ne
    rcases step_addi (regions := regions) (Prog.f_119 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    rcases step_addi (regions := regions) (Prog.f_120 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    rcases step_addi (regions := regions) (Prog.f_121 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    have hm85 : s8.mem = s5.mem := hm8.trans (hm7.trans hm6)
    have ht0_8 : s8.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m + 8 * (idx + 1)) := by
      rw [hfr8 .x5 (by decide), hfr7 .x5 (by decide), hrd6 (by decide), hreg5, ht0_4, bv64_add_off _ 8 _ rfl]; congr 1
    have ht1_8 : s8.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j + 8 * (idx + 1)) := by
      rw [hfr8 .x6 (by decide), hrd7 (by decide), hfr6 .x6 (by decide), hreg5,
          hfr4 .x6 (by decide), hfr3 .x6 (by decide), hfr2 .x6 (by decide), hfr1 .x6 (by decide), ht1, bv64_add_off _ 8 _ rfl]; congr 1
    have ht2_8 : s8.getReg .x7 = BitVec.ofNat 64 rem' := by
      rw [hrd8 (by decide), hfr7 .x7 (by decide), hfr6 .x7 (by decide), hreg5,
          hfr4 .x7 (by decide), hfr3 .x7 (by decide), hfr2 .x7 (by decide), hfr1 .x7 (by decide), ht2, bv64_add_neg1]
    have hreg8 : RegsEqExcept s s8 [.x5, .x6, .x7, .x28, .x29] := by
      intro reg hreg
      have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
      have hn6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have hn7 : reg ≠ .x7 := fun h => hreg (by simp [h])
      have hn28 : reg ≠ .x28 := fun h => hreg (by simp [h])
      have hn29 : reg ≠ .x29 := fun h => hreg (by simp [h])
      rw [hfr8 reg (by simpa), hfr7 reg (by simpa), hfr6 reg (by simpa), hreg5,
          hfr4 reg (by simpa), hfr3 reg (by simpa), hfr2 reg (by simpa), hfr1 reg (by simpa)]
    have hrun8 : RunsWithin regions Prog.image s s8 9 :=
      RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) (by decide)
    have hmo8 : MemEqOutside s s8 (s0 + 32 * m + 8 * idx) (s0 + 32 * m + 8 * idx + 8) :=
      (memEqOutside_of_mem_eq hm40).trans ((memEqOutside_of_store hm5_ne le_rfl (by omega) (by omega)).trans (memEqOutside_of_mem_eq hm85))
    cases rem' with
    | zero =>
      have hidx3 : idx = 3 := by omega
      rcases step_bne_false (regions := regions) (Prog.f_122 s8 hpc8) hpc8 (by rw [ht2_8, getReg_x0])
        with ⟨s9, hr9, hpc9, hm9, hreg9⟩
      refine ⟨s9, RunsWithin.mono (RunsWithin.thenDo hrun8 hr9) (by decide), hpc9,
        fun reg hreg => (hreg9 reg).trans (hreg8 reg hreg), ?_,
        memEqOutside_widen (hmo8.trans (memEqOutside_of_mem_eq hm9)) le_rfl (by omega)⟩
      intro row hrow
      have hre : row = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega)
      rw [hre, getMem_of_mem_eq (hm9.trans hm85)]; exact hm5_eq
    | succ rem'' =>
      have hne0 : s8.getReg .x7 ≠ s8.getReg .x0 := by
        rw [ht2_8, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 114) (Prog.f_122 s8 hpc8) hpc8 hne0 (by decide)
        with ⟨s9, hr9, hpc9, hm9, hreg9⟩
      have hmo9 : MemEqOutside s s9 (s0 + 32 * m + 8 * idx) (s0 + 32 * m + 8 * idx + 8) :=
        hmo8.trans (memEqOutside_of_mem_eq hm9)
      rcases ih (idx + 1) (by omega) (by omega) hpc9
        (by rw [hreg9, ht0_8]) (by rw [hreg9, ht1_8]) (by rw [hreg9, ht2_8])
        (by rw [hreg9, hreg8 .x21 (by decide), hs5])
        (fun row hrow => by
          rw [hmo9 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
          exact hBm row (by omega))
        (fun row => by
          rw [hmo9 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
          exact hBj row)
        with ⟨sf, hrf, hpcf, hregf, hwf, hmof⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun8 hr9) hrf) (Nat.le_of_eq (by ring)),
        hpcf, fun reg hreg => (hregf reg hreg).trans ((hreg9 reg).trans (hreg8 reg hreg)), ?_,
        (memEqOutside_widen hmo9 le_rfl (by omega)).trans (memEqOutside_widen hmof (by omega) le_rfl)⟩
      intro row hrow
      by_cases hreq : row.val = idx
      · have hre : row = ⟨idx, hidx⟩ := Fin.ext hreq
        rw [hre, hmof _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
            getMem_of_mem_eq (hm9.trans hm85)]
        exact hm5_eq
      · exact hwf row (by omega)

/-- Lower-triangle `nu` update loop `sr_nu_loop` (`125..141`, `r = r0..j`, `345 * rem` cycles). -/
private theorem step_sr_nu_loop {regions : MemoryRegions} {s0 m j : Nat} {B : Mat4} {q : Int}
    (hlay : ValidScratch regions s0) (hm : m < 4) (hjm : j < m)
    (hbd : ∀ r' : Fin 4, r'.val ≤ j →
      let y := if r'.val = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, by omega⟩ r';
      -(2 ^ 254) < q * y ∧ q * y < 2 ^ 254 ∧
      -(2 ^ 254) < barNu B ⟨m, hm⟩ r' ∧ barNu B ⟨m, hm⟩ r' < 2 ^ 254)
    (rem : Nat) :
    ∀ {s : State} (r : Nat),
      r + rem = j + 1 → 1 ≤ rem →
      s.pc = pcOf 124 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 j →
      s.getReg .x22 = BitVec.ofNat 64 r →
      read256Int s (s0 + Prog.OFF_TMP0) = q →
      (∀ r' : Fin 4, r ≤ r'.val → r'.val ≤ j →
        read256Int s (triAddr s0 m r'.val) = barNu B ⟨m, hm⟩ r') →
      (∀ r' : Fin 4, r ≤ r'.val → r'.val ≤ j →
        read256Int s (triAddr s0 j r'.val) = if r'.val = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, by omega⟩ r') →
      ∃ s', RunsWithin regions Prog.image s s' (345 * rem) ∧
        s'.pc = pcOf 141 ∧
        (∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s'.getReg reg = s.getReg reg) ∧
        (∀ r' : Fin 4, r ≤ r'.val → r'.val ≤ j →
          read256Int s' (triAddr s0 m r'.val) = barNu (colSub B ⟨m, hm⟩ ⟨j, by omega⟩ q) ⟨m, hm⟩ r') ∧
        MemEqOutside s s' (s0 + 128) (s0 + 512) ∧
        (∀ a b : Nat, a < 4 → b ≤ a → (a ≠ m ∨ b < r ∨ j < b) →
          read256Int s' (triAddr s0 a b) = read256Int s (triAddr s0 a b)) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s r hrj _ hpc hs0 hs3 hs4 hs6 htmp0 hm_all hj_all
    have hrj_le : r ≤ j := by omega
    have hj4 : j < 4 := by omega
    have hr4 : r < 4 := by omega
    have hsl_mr := ScratchSlot.tri (r := m) (c := r) hlay hm (by omega)
    have hsl_jr := ScratchSlot.tri (r := j) (c := r) hlay hj4 hrj_le
    have hsl_t0 := ScratchSlot.tmp0 hlay
    have hsl_t1 := ScratchSlot.tmp1 hlay
    rcases step_addi (regions := regions) (Prog.f_124 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases step_addi (regions := regions) (Prog.f_125 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_jal (regions := regions) (target := 236) (Prog.f_126 s2 hpc2) hpc2 (by decide) with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases spec_tri_ptr regions s3 s0 m r 127 hpc3
      (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
      (by rw [hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs3, bv64_add_zero])
      (by rw [hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x22 (by decide), hs6, bv64_add_zero])
      (hrd3 (by decide)) (by decide) hm (by omega) with ⟨s4, hr4s, hpc4, hm4, ha0_4, hreg4⟩
    rcases step_addi (regions := regions) (Prog.f_127 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have hm50 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hs7_5 : s5.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m r) := by rw [hrd5 (by decide), ha0_4, bv64_add_zero]
    have hp5 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x22] : List Reg), s5.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfr5 _ (by decide), hreg4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
    rcases step_addi (regions := regions) (Prog.f_128 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    rcases step_addi (regions := regions) (Prog.f_129 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    rcases step_jal (regions := regions) (target := 236) (Prog.f_130 s7 hpc7) hpc7 (by decide) with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    rcases spec_tri_ptr regions s8 s0 j r 131 hpc8
      (by rw [hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hp5 .x8 (by decide), hs0])
      (by rw [hfr8 .x10 (by decide), hfr7 .x10 (by decide), hrd6 (by decide), hp5 .x20 (by decide), hs4, bv64_add_zero])
      (by rw [hfr8 .x11 (by decide), hrd7 (by decide), hfr6 .x22 (by decide), hp5 .x22 (by decide), hs6, bv64_add_zero])
      (hrd8 (by decide)) (by decide) hj4 hrj_le with ⟨s9, hr9, hpc9, hm9, ha0_9, hreg9⟩
    rcases step_addi (regions := regions) (Prog.f_131 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
    rcases step_addi (regions := regions) (Prog.f_132 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
    rcases step_addi (regions := regions) (Prog.f_133 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
    rcases step_jal (regions := regions) (target := 264) (Prog.f_134 s12 hpc12) hpc12 (by decide) with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
    have hm13_0 : s13.mem = s.mem :=
      hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm50)))))))
    have hp13 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x22] : List Reg), s13.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfr13 _ (by decide), hfr12 _ (by decide), hfr11 _ (by decide), hfr10 _ (by decide),
            hreg9 _ (by decide), hfr8 _ (by decide), hfr7 _ (by decide), hfr6 _ (by decide), hp5 _ (by decide)]
    have hs7_13 : s13.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m r) := by
      rw [hfr13 .x23 (by decide), hfr12 .x23 (by decide), hfr11 .x23 (by decide), hfr10 .x23 (by decide),
          hreg9 .x23 (by decide), hfr8 .x23 (by decide), hfr7 .x23 (by decide), hfr6 .x23 (by decide), hs7_5]
    rcases spec_i256_mul regions s13 (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_TMP0) (triAddr s0 j r) 135 hpc13
      (by rw [hfr13 .x10 (by decide), hfr12 .x10 (by decide), hrd11 (by decide), hfr10 .x8 (by decide), hreg9 .x8 (by decide), hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hp5 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
      (by rw [hfr13 .x11 (by decide), hrd12 (by decide), hfr11 .x8 (by decide), hfr10 .x8 (by decide), hreg9 .x8 (by decide), hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hp5 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfr13 .x12 (by decide), hfr12 .x12 (by decide), hfr11 .x12 (by decide), hrd10 (by decide), ha0_9, bv64_add_zero])
      (hrd13 (by decide)) (by decide) hsl_t1 hsl_t0 hsl_jr
      (Or.inr (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)) (Or.inr (triAddr_lt_tmp1 (r := j) (c := r) hj4 hrj_le))
      with ⟨s14, hr14, hpc14, hmul_bv, hmo14, hcs14⟩
    have hbd_r := hbd ⟨r, hr4⟩ hrj_le
    dsimp only at hbd_r
    set y_r : Int := if r = j then barD B ⟨j + 1, by omega⟩ else barNu B ⟨j, hj4⟩ ⟨r, hr4⟩
    have htmp1_14 : read256Int s14 (s0 + Prog.OFF_TMP1) = q * y_r :=
      read256Int_mul (by rw [read256Int_of_mem_eq hm13_0]; exact htmp0)
        (by rw [read256Int_of_mem_eq hm13_0]; exact hj_all ⟨r, hr4⟩ le_rfl hrj_le)
        hmul_bv (by omega) (by omega)
    have hmo14_0 : MemEqOutside s s14 (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_TMP1 + 32) :=
      (memEqOutside_of_mem_eq hm13_0).trans hmo14
    rcases step_addi (regions := regions) (Prog.f_135 s14 hpc14) hpc14 with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
    rcases step_addi (regions := regions) (Prog.f_136 s15 hpc15) hpc15 with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
    rcases step_addi (regions := regions) (Prog.f_137 s16 hpc16) hpc16 with ⟨s17, hr17, hpc17, hm17, hrd17, hfr17⟩
    rcases step_jal (regions := regions) (target := 246) (Prog.f_138 s17 hpc17) hpc17 (by decide) with ⟨s18, hr18, hpc18, hm18, hrd18, hfr18⟩
    have hm18_14 : s18.mem = s14.mem := hm18.trans (hm17.trans (hm16.trans hm15))
    rcases spec_i256_sub regions s18 (triAddr s0 m r) (triAddr s0 m r) (s0 + Prog.OFF_TMP1) 139 hpc18
      (by rw [hfr18 .x10 (by decide), hfr17 .x10 (by decide), hfr16 .x10 (by decide), hrd15 (by decide), hcs14 .x23 (by decide), hs7_13, bv64_add_zero])
      (by rw [hfr18 .x11 (by decide), hfr17 .x11 (by decide), hrd16 (by decide), hfr15 .x23 (by decide), hcs14 .x23 (by decide), hs7_13, bv64_add_zero])
      (by rw [hfr18 .x12 (by decide), hrd17 (by decide), hfr16 .x8 (by decide), hfr15 .x8 (by decide), hcs14 .x8 (by decide), hp13 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
      (hrd18 (by decide)) (by decide) hsl_mr hsl_mr hsl_t1
      (Or.inl rfl) (Or.inr (Or.inl (triAddr_lt_tmp1 (r := m) (c := r) hm (by omega))))
      with ⟨s19, hr19, hpc19, hsub_bv, hmo19, hcs19⟩
    have hmr_19 : read256Int s19 (triAddr s0 m r) = barNu (colSub B ⟨m, hm⟩ ⟨j, hj4⟩ q) ⟨m, hm⟩ ⟨r, hr4⟩ := by
      have hmr_18 : read256Int s18 (triAddr s0 m r) = barNu B ⟨m, hm⟩ ⟨r, hr4⟩ := by
        rw [read256Int_of_mem_eq hm18_14,
            read256Int_of_memEqOutside hmo14_0 hsl_mr.hlt (Or.inl (by have := triAddr_lt_tmp1 (s0 := s0) (r := m) (c := r) hm (by omega); omega))]
        exact hm_all ⟨r, hr4⟩ le_rfl hrj_le
      have hsub_val : read256Int s19 (triAddr s0 m r) = barNu B ⟨m, hm⟩ ⟨r, hr4⟩ - q * y_r :=
        read256Int_sub hmr_18 (by rw [read256Int_of_mem_eq hm18_14]; exact htmp1_14) hsub_bv (by omega) (by omega)
      rw [hsub_val]; dsimp only [y_r]
      split_ifs with hreq
      · subst hreq; exact (barNu_colSub_eq B ⟨m, hm⟩ ⟨r, hr4⟩ hjm q).symm
      · exact (barNu_colSub_lt B ⟨m, hm⟩ ⟨j, hj4⟩ ⟨r, hr4⟩ (by dsimp; omega) hjm q).symm
    have hmo19_14 : MemEqOutside s14 s19 (triAddr s0 m r) (triAddr s0 m r + 32) :=
      (memEqOutside_of_mem_eq hm18_14).trans hmo19
    rcases step_addi (regions := regions) (Prog.f_139 s19 hpc19) hpc19 with ⟨s20, hr20, hpc20, hm20, hrd20, hfr20⟩
    have hp19 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x22] : List Reg), s19.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hcs19 _ (by decide), hfr18 _ (by decide), hfr17 _ (by decide), hfr16 _ (by decide), hfr15 _ (by decide), hcs14 _ (by decide), hp13 _ (by decide)]
    have hs6_20 : s20.getReg .x22 = BitVec.ofNat 64 (r + 1) := by rw [hrd20 (by decide), hp19 .x22 (by decide), hs6, bv64_add_one]
    have hs4_20 : s20.getReg .x20 = BitVec.ofNat 64 j := by rw [hfr20 .x20 (by decide), hp19 .x20 (by decide), hs4]
    have hp20 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s20.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hfr20 _ (by decide), hp19 _ (by decide)]
    have hrun20 : RunsWithin regions Prog.image s s20 344 :=
      RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4s) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14) hr15) hr16) hr17) hr18) hr19) hr20) (by decide)
    have hmo20_all : MemEqOutside s s20 (s0 + 128) (s0 + 512) :=
      (memEqOutside_widen hmo14_0 (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)).trans
        ((memEqOutside_widen hmo19_14 triAddr_ge_offM (by have := triAddr_lt_tmp0 (s0 := s0) (r := m) (c := r) hm (by omega); unfold Prog.OFF_TMP0 at this; omega)).trans
          (memEqOutside_of_mem_eq hm20))
    have hkeep20 : ∀ a b : Nat, a < 4 → b ≤ a → (a ≠ m ∨ b ≠ r) →
        read256Int s20 (triAddr s0 a b) = read256Int s (triAddr s0 a b) := by
      intro a b ha hb hne
      have hsl' := ScratchSlot.tri (r := a) (c := b) hlay ha hb
      rw [read256Int_of_mem_eq hm20,
          read256Int_of_memEqOutside hmo19_14 hsl'.hlt (triAddr_disj ha hb hm (by omega) hne),
          read256Int_of_memEqOutside hmo14_0 hsl'.hlt (Or.inl (by have := triAddr_lt_tmp1 (s0 := s0) (r := a) (c := b) ha hb; omega))]
    cases rem' with
    | zero =>
      have hrj_eq : r = j := by omega
      have hlt_bv : BitVec.slt (s20.getReg .x20) (s20.getReg .x22) = true := by
        rw [hs4_20, hs6_20, bv64_slt_ofNat_iff j (r + 1) (by omega) (by omega)]; simp [hrj_eq]
      rcases step_bge_false (regions := regions) (Prog.f_140 s20 hpc20) hpc20 hlt_bv with ⟨s21, hr21, hpc21, hm21, hreg21⟩
      refine ⟨s21, RunsWithin.mono (RunsWithin.thenDo hrun20 hr21) (by decide), hpc21,
        fun reg hreg => (hreg21 reg).trans (hp20 reg hreg), ?_,
        hmo20_all.trans (memEqOutside_of_mem_eq hm21), ?_⟩
      · intro r' h1 h2
        have hre : r' = ⟨r, hr4⟩ := Fin.ext (by dsimp; omega)
        rw [hre, read256Int_of_mem_eq (hm21.trans hm20)]; exact hmr_19
      · intro a b ha hb hne
        rw [read256Int_of_mem_eq hm21]
        exact hkeep20 a b ha hb (by rcases hne with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (by omega); exact Or.inr (by omega))
    | succ rem'' =>
      have hge_bv : BitVec.slt (s20.getReg .x20) (s20.getReg .x22) = false := by
        rw [hs4_20, hs6_20, bv64_slt_ofNat_iff j (r + 1) (by omega) (by omega)]; simp [show ¬(j < r + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 124) (Prog.f_140 s20 hpc20) hpc20 hge_bv (by decide)
        with ⟨s21, hr21, hpc21, hm21, hreg21⟩
      have htmp0_21 : read256Int s21 (s0 + Prog.OFF_TMP0) = q := by
        rw [read256Int_of_mem_eq (hm21.trans hm20),
            read256Int_of_memEqOutside hmo19_14 hsl_t0.hlt (Or.inr (triAddr_lt_tmp0 (s0 := s0) (r := m) (c := r) hm (by omega))),
            read256Int_of_memEqOutside hmo14_0 hsl_t0.hlt (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega))]
        exact htmp0
      rcases ih (r + 1) (by omega) (by omega) hpc21
        (by rw [hreg21, hp20 .x8 (by decide), hs0]) (by rw [hreg21, hp20 .x19 (by decide), hs3])
        (by rw [hreg21, hs4_20]) (by rw [hreg21, hs6_20]) htmp0_21
        (fun r' h1 h2 => by rw [read256Int_of_mem_eq hm21, hkeep20 m r'.val hm (by omega) (Or.inr (by omega))]; exact hm_all r' (by omega) h2)
        (fun r' h1 h2 => by rw [read256Int_of_mem_eq hm21, hkeep20 j r'.val hj4 h2 (Or.inl (by omega))]; exact hj_all r' (by omega) h2)
        with ⟨sf, hrf, hpcf, hpf, hwf, hmof, hkeepf⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun20 hr21) hrf) (Nat.le_of_eq (by ring)),
        hpcf, fun reg hreg => (hpf reg hreg).trans ((hreg21 reg).trans (hp20 reg hreg)), ?_,
        hmo20_all.trans ((memEqOutside_of_mem_eq hm21).trans hmof), ?_⟩
      · intro r' h1 h2
        by_cases hreq : r'.val = r
        · have hre : r' = ⟨r, hr4⟩ := Fin.ext hreq
          rw [hre, hkeepf m r hm (by omega) (Or.inr (Or.inl (by omega))), read256Int_of_mem_eq (hm21.trans hm20)]
          exact hmr_19
        · exact hwf r' (by omega) h2
      · intro a b ha hb hne
        rw [hkeepf a b ha hb (by rcases hne with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl (by omega)); exact Or.inr (Or.inr h3)),
            read256Int_of_mem_eq hm21,
            hkeep20 a b ha hb (by rcases hne with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (by omega); exact Or.inr (by omega))]

/-- One step `j` of size-reduction (`97..143`), updating `B` → `colSub B m j q`. -/
private theorem step_sr_step {regions : MemoryRegions} {s : State}
    {s0 k outBase m j : Nat} {B : Mat4} {R : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hjm : j < m) (hmk : m < k)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B) (hlll : IsLLLPrefixAB 3 4 m B)
    (hR1 : 1 ≤ R) (hR_hi : R ≤ 2 ^ 57)
    (hratio : ∀ l : Fin 4, l.val ≤ j → |barNu B ⟨m, by omega⟩ l| ≤ R * barD B ⟨l.val + 1, by omega⟩)
    (hsr_hi : ∀ l : Fin 4, j < l.val → l.val < m → |2 * barNu B ⟨m, by omega⟩ l| ≤ barD B ⟨l.val + 1, by omega⟩)
    (hsmall_j2 : j = 2 → |barNu B ⟨m, by omega⟩ ⟨2, by decide⟩| < 2 ^ 109)
    (hsmall_m2j1 : m = 2 → j = 1 → |barNu B ⟨m, by omega⟩ ⟨1, by decide⟩| < 2 ^ 73)
    (hpc : s.pc = pcOf 96)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 j)
    (hB : BasisInMem s s0 B)
    (hTri : TriBareissPrefix s s0 m B) :
    let q := roundDivSym (barNu B ⟨m, by omega⟩ ⟨j, by omega⟩) (barD B ⟨j + 1, by omega⟩)
    let B' := colSub B ⟨m, by omega⟩ ⟨j, by omega⟩ q
    ∃ s', RunsWithin regions Prog.image s s' (7743 + 79 + 345 * (j + 1)) ∧
      s'.pc = (if j = 0 then pcOf 143 else pcOf 96) ∧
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
  have hN_bound : 2 * (barNu B ⟨m, hm4⟩ ⟨j, hj4⟩).natAbs + (barD B ⟨j + 1, by omega⟩).toNat < 2 ^ 248 := by
    rw [abs_le] at hnumj_165; omega
  have hN_small : ¬(m = 3 ∧ j = 1) → 2 * (barNu B ⟨m, hm4⟩ ⟨j, hj4⟩).natAbs + (barD B ⟨j + 1, by omega⟩).toNat < 2 ^ 124 := by
    intro hne31
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · have hd1 : barD B 1 ≤ 2 ^ 36 := by simpa using hd_le 1 (by omega)
      have hnu0_abs : |barNu B ⟨m, hm4⟩ 0| ≤ R * barD B 1 := hnumj_abs
      have hnu0 : |barNu B ⟨m, hm4⟩ 0| ≤ 2 ^ 93 := by
        have h1 : R * barD B 1 ≤ 2 ^ 57 * 2 ^ 36 := mul_le_mul hR_hi hd1 (le_of_lt hdj1_pos) (by decide)
        have h2 : (2 ^ 57 : Int) * 2 ^ 36 = 2 ^ 93 := by decide
        linarith
      rw [abs_le] at hnu0; change 2 * (barNu B ⟨m, hm4⟩ 0).natAbs + (barD B 1).toNat < 2 ^ 124; omega
    · have hm2 : m = 2 := by omega
      have h1 : |barNu B ⟨m, hm4⟩ ⟨1, hj4⟩| < 2 ^ 73 := hsmall_m2j1 hm2 rfl
      have hd2 : barD B ⟨1 + 1, by omega⟩ ≤ (2 ^ 36) ^ 2 := by simpa using hd_le 2 (by omega)
      have h72 : ((2 ^ 36 : Int)) ^ 2 = 2 ^ 72 := by decide
      rw [abs_lt] at h1; rw [h72] at hd2; omega
    · have h2 := hsmall_j2 rfl
      rw [abs_lt] at h2; omega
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
  rcases step_addi (regions := regions) (Prog.f_96 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_97 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_jal (regions := regions) (target := 236) (Prog.f_98 s2 hpc2) hpc2 (by decide) with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases spec_tri_ptr regions s3 s0 m j 99 hpc3
    (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs3, bv64_add_zero])
    (by rw [hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x20 (by decide), hs4, bv64_add_zero])
    (hrd3 (by decide)) (by decide) hm4 (by omega) with ⟨s4, hr4s, hpc4, hm4s, ha0_4, hreg4⟩
  rcases step_addi (regions := regions) (Prog.f_99 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have hs7_5 : s5.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m j) := by rw [hrd5 (by decide), ha0_4, bv64_add_zero]
  have hp5 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s5.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hfr5 _ (by decide), hreg4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
  rcases step_addi (regions := regions) (Prog.f_100 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  rcases step_addi (regions := regions) (Prog.f_101 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  rcases step_jal (regions := regions) (target := 236) (Prog.f_102 s7 hpc7) hpc7 (by decide) with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  rcases spec_tri_ptr regions s8 s0 j j 103 hpc8
    (by rw [hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hp5 .x8 (by decide), hs0])
    (by rw [hfr8 .x10 (by decide), hfr7 .x10 (by decide), hrd6 (by decide), hp5 .x20 (by decide), hs4, bv64_add_zero])
    (by rw [hfr8 .x11 (by decide), hrd7 (by decide), hfr6 .x20 (by decide), hp5 .x20 (by decide), hs4, bv64_add_zero])
    (hrd8 (by decide)) (by decide) hj4 le_rfl with ⟨s9, hr9, hpc9, hm9, ha0_9, hreg9⟩
  rcases step_addi (regions := regions) (Prog.f_103 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
  rcases step_addi (regions := regions) (Prog.f_104 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
  rcases step_addi (regions := regions) (Prog.f_105 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
  rcases step_jal (regions := regions) (target := 347) (Prog.f_106 s12 hpc12) hpc12 (by decide) with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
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
  rcases spec_i256_round_div regions s13 (s0 + Prog.OFF_TMP0) (triAddr s0 m j) (triAddr s0 j j) 107 hpc13
    (by rw [hfr13 .x10 (by decide), hfr12 .x10 (by decide), hrd11 (by decide), hfr10 .x8 (by decide), hreg9 .x8 (by decide), hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hp5 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfr13 .x11 (by decide), hrd12 (by decide), hfr11 .x23 (by decide), hfr10 .x23 (by decide), hreg9 .x23 (by decide), hfr8 .x23 (by decide), hfr7 .x23 (by decide), hfr6 .x23 (by decide), hs7_5, bv64_add_zero])
    (by rw [hfr13 .x12 (by decide), hfr12 .x12 (by decide), hfr11 .x12 (by decide), hrd10 (by decide), ha0_9, bv64_add_zero])
    (hrd13 (by decide)) (by decide) hsl_t0 hsl_mj hsl_jj
    (by rw [hjj_13]; omega) (by rw [hjj_13]; omega) (by rw [hmj_13, hjj_13]; exact hN_bound)
    with ⟨s14, hr14, hpc14, htmp0_14, ha0_14, hmo14, hps14⟩
  rw [hmj_13, hjj_13] at htmp0_14 ha0_14
  have hr14' : RunsWithin regions Prog.image s13 s14 7743 := hr14
  have hrun14 : RunsWithin regions Prog.image s s14 (7743 + 29) :=
    RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4s) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14') (by omega)
  have hmo14_0 : MemEqOutside s s14 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0 + 32) :=
    (memEqOutside_of_mem_eq hm13_0).trans hmo14
  have hp14 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s14.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hps14 _ (by decide), hp13 _ (by decide)]
  change s14.getReg .x10 = BitVec.ofInt 64 q at ha0_14
  have hto142 : ∃ s142, RunsWithin regions Prog.image s14 s142 (48 + 345 * (j + 1)) ∧
      s142.pc = pcOf 141 ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s142.getReg reg = s.getReg reg) ∧
      BasisInMem s142 s0 B' ∧
      TriBareissPrefix s142 s0 m B' ∧
      MemEqOutside s s142 s0 (s0 + 512) := by
    by_cases hq0 : q = 0
    · have hB'eq : B' = B := by change colSub B ⟨m, hm4⟩ ⟨j, hj4⟩ q = B; rw [hq0]; exact colSub_zero _ _ _
      rcases step_beq_true (regions := regions) (target := 141) (Prog.f_107 s14 hpc14) hpc14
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
      rcases step_beq_false (regions := regions) (Prog.f_107 s14 hpc14) hpc14 hne0 with ⟨s15, hr15, hpc15, hm15, hreg15⟩
      rcases step_addi (regions := regions) (Prog.f_108 s15 hpc15) hpc15 with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
      rcases step_slli (regions := regions) (Prog.f_109 s16 hpc16) hpc16 with ⟨s17, hr17, hpc17, hm17, hrd17, hfr17⟩
      rcases step_add (regions := regions) (Prog.f_110 s17 hpc17) hpc17 with ⟨s18, hr18, hpc18, hm18, hrd18, hfr18⟩
      rcases step_slli (regions := regions) (Prog.f_111 s18 hpc18) hpc18 with ⟨s19, hr19, hpc19, hm19, hrd19, hfr19⟩
      rcases step_add (regions := regions) (Prog.f_112 s19 hpc19) hpc19 with ⟨s20, hr20, hpc20, hm20, hrd20, hfr20⟩
      rcases step_addi (regions := regions) (Prog.f_113 s20 hpc20) hpc20 with ⟨s21, hr21, hpc21, hm21, hrd21, hfr21⟩
      have hm21_14 : s21.mem = s14.mem := hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15)))))
      have hp21 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s21.getReg reg = s.getReg reg := by
        intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
        rcases hreg with rfl|rfl|rfl|rfl|rfl <;>
          rw [hfr21 _ (by decide), hfr20 _ (by decide), hfr19 _ (by decide), hfr18 _ (by decide),
              hfr17 _ (by decide), hfr16 _ (by decide), hreg15, hp14 _ (by decide)]
      have hs5_21 : s21.getReg .x21 = BitVec.ofInt 64 q := by
        rw [hfr21 .x21 (by decide), hfr20 .x21 (by decide), hfr19 .x21 (by decide), hfr18 .x21 (by decide),
            hfr17 .x21 (by decide), hrd16 (by decide), hreg15, ha0_14, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have ht0_21 : s21.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * m + 8 * 0) := by
        rw [hfr21 .x5 (by decide), hfr20 .x5 (by decide), hfr19 .x5 (by decide), hrd18 (by decide),
            hfr17 .x8 (by decide), hfr16 .x8 (by decide), hreg15, hp14 .x8 (by decide), hs0,
            hrd17 (by decide), hfr16 .x19 (by decide), hreg15, hp14 .x19 (by decide), hs3]
        change BitVec.ofNat 64 s0 + BitVec.ofNat 64 m <<< 5 = _
        rw [show BitVec.ofNat 64 m <<< 5 = BitVec.ofNat 64 (32 * m) by simpa [Nat.mul_comm] using bv64_shl_nat m 5 (by omega),
            bv64_add_nat]; simp
      have ht1_21 : s21.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * j + 8 * 0) := by
        rw [hfr21 .x6 (by decide), hrd20 (by decide), hfr19 .x8 (by decide), hfr18 .x8 (by decide),
            hfr17 .x8 (by decide), hfr16 .x8 (by decide), hreg15, hp14 .x8 (by decide), hs0,
            hrd19 (by decide), hfr18 .x20 (by decide), hfr17 .x20 (by decide), hfr16 .x20 (by decide), hreg15, hp14 .x20 (by decide), hs4]
        change BitVec.ofNat 64 s0 + BitVec.ofNat 64 j <<< 5 = _
        rw [show BitVec.ofNat 64 j <<< 5 = BitVec.ofNat 64 (32 * j) by simpa [Nat.mul_comm] using bv64_shl_nat j 5 (by omega),
            bv64_add_nat]; simp
      have ht2_21 : s21.getReg .x7 = BitVec.ofNat 64 4 := by rw [hrd21 (by decide), getReg_x0]; rfl
      have hB21 : BasisInMem s21 s0 B :=
        basisInMem_of_memEqOutside hlay hB (hmo14_0.trans (memEqOutside_of_mem_eq hm21_14)) (by unfold Prog.OFF_TMP0; omega)
      rcases step_sr_b_loop hlay hm4 hj4 hjm 4 0 (by omega) (by omega) hpc21 ht0_21 ht1_21 ht2_21 hs5_21
        (fun row _ => hB21 ⟨m, hm4⟩ row) (fun row => hB21 ⟨j, hj4⟩ row)
        with ⟨s22, hr22, hpc22, hreg22, hBm22, hmo22⟩
      have hB22 : BasisInMem s22 s0 B' := by
        intro c row; unfold B' colSub
        by_cases hcm : c = ⟨m, hm4⟩
        · subst hcm; simp only [↓reduceIte]; exact hBm22 row (Nat.zero_le _)
        · simp only [hcm, ↓reduceIte]
          have hlt_a : s0 + 32 * c.val + 8 * row.val < 2 ^ 64 := by have := hlay.2.2.2; unfold Prog.SCRATCH_BYTES at this; omega
          have hcne : c.val ≠ m := fun h => hcm (Fin.ext h)
          rw [hmo22 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_a]; by_cases hlt : c.val < m <;> omega)]
          exact hB21 c row
      rcases step_addi (regions := regions) (Prog.f_123 s22 hpc22) hpc22 with ⟨s23, hr23, hpc23, hm23, hrd23, hfr23⟩
      have hmo23_14 : MemEqOutside s14 s23 s0 (s0 + 128) :=
        (memEqOutside_of_mem_eq hm21_14).trans ((memEqOutside_widen hmo22 (by omega) (by omega)).trans (memEqOutside_of_mem_eq hm23))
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
      have hread23_tri : ∀ a b : Nat, a < 4 → b ≤ a → read256Int s23 (triAddr s0 a b) = read256Int s (triAddr s0 a b) := by
        intro a b ha hb
        have hsl := ScratchSlot.tri (r := a) (c := b) hlay ha hb
        rw [read256Int_of_memEqOutside hmo23_14 hsl.hlt (Or.inr triAddr_ge_offM),
            read256Int_of_memEqOutside hmo14_0 hsl.hlt (Or.inl (by have := triAddr_lt_tmp0 (s0 := s0) (r := a) (c := b) ha hb; omega))]
      rcases step_sr_nu_loop hlay hm4 hjm hbd_nu (j + 1) 0 (by omega) (by omega) hpc23
        (by rw [hfr23 .x8 (by decide), hreg22 .x8 (by decide), hp21 .x8 (by decide), hs0])
        (by rw [hfr23 .x19 (by decide), hreg22 .x19 (by decide), hp21 .x19 (by decide), hs3])
        (by rw [hfr23 .x20 (by decide), hreg22 .x20 (by decide), hp21 .x20 (by decide), hs4])
        (by rw [hrd23 (by decide), getReg_x0]; rfl)
        (by rw [read256Int_of_memEqOutside hmo23_14 hsl_t0.hlt (Or.inr (by unfold Prog.OFF_TMP0; omega))]; exact htmp0_14)
        (fun r' _ hr' => by rw [hread23_tri m r'.val hm4 (by omega)]; exact hTri.2 ⟨m, hm4⟩ r' (by dsimp; omega) le_rfl)
        (fun r' _ hr' => by
          rw [hread23_tri j r'.val hj4 hr']
          split_ifs with hreq
          · rw [hreq]; exact hTri.1 ⟨j, hj4⟩ (by dsimp; omega)
          · exact hTri.2 ⟨j, hj4⟩ r' (by dsimp; omega) (by dsimp; omega))
        with ⟨s24, hr24, hpc24, hp24, hnu24, hmo24, hkeep24⟩
      have hrun_nz : RunsWithin regions Prog.image s14 s24 (48 + 345 * (j + 1)) :=
        RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr15 hr16) hr17) hr18) hr19) hr20) hr21) hr22) hr23) hr24) (by omega)
      refine ⟨s24, hrun_nz, hpc24,
        fun reg hreg => by
          rw [hp24 reg hreg]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hfr23 _ (by decide), hreg22 _ (by decide), hp21 _ (by decide)],
        basisInMem_of_memEqOutside hlay (fun c row => by rw [getMem_of_mem_eq hm23]; exact hB22 c row) hmo24 le_rfl,
        ⟨fun r hr => by
           rw [barD_colSub B ⟨m, hm4⟩ ⟨j, hj4⟩ hjm q ⟨r.val + 1, by omega⟩,
               hkeep24 r.val r.val r.isLt le_rfl (by by_cases hrm : r.val = m; exact Or.inr (Or.inr (by omega)); exact Or.inl hrm),
               hread23_tri r.val r.val r.isLt le_rfl]
           exact hTri.1 r hr,
         fun r c hcr hrm => by
           by_cases hrm_eq : r.val = m
           · have hre : r = ⟨m, hm4⟩ := Fin.ext hrm_eq; subst hre
             by_cases hcj : c.val ≤ j
             · exact hnu24 c (Nat.zero_le _) hcj
             · rw [barNu_colSub_gt B ⟨m, hm4⟩ ⟨j, hj4⟩ c (by dsimp; omega) hcr q,
                   hkeep24 m c.val hm4 (by omega) (Or.inr (Or.inr (by omega))),
                   hread23_tri m c.val hm4 (by omega)]
               exact hTri.2 ⟨m, hm4⟩ c hcr le_rfl
           · rw [barNu_colSub_prefix B ⟨m, hm4⟩ ⟨j, hj4⟩ r c (by dsimp; omega) hcr q,
                 hkeep24 r.val c.val r.isLt (by omega) (Or.inl hrm_eq),
                 hread23_tri r.val c.val r.isLt (by omega)]
             exact hTri.2 r c hcr hrm⟩,
        (memEqOutside_widen hmo14_0 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)).trans
          ((memEqOutside_widen hmo23_14 le_rfl (by omega)).trans (memEqOutside_widen hmo24 (by omega) le_rfl))⟩
  rcases hto142 with ⟨s142, hr142, hpc142, hp142, hB142, hTri142, hmo142⟩
  rcases step_addi (regions := regions) (Prog.f_141 s142 hpc142) hpc142 with ⟨s143, hr143, hpc143, hm143, hrd143, hfr143⟩
  by_cases hj0 : j = 0
  · subst hj0
    have hs4_neg : s143.getReg .x20 = -1#64 := by rw [hrd143 (by decide), hp142 .x20 (by decide), hs4]; decide
    rcases step_bge_false (regions := regions) (Prog.f_142 s143 hpc143) hpc143
      (by rw [hs4_neg, getReg_x0]; decide) with ⟨sf, hrf, hpcf, hmf, hregf⟩
    refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun14 hr142) hr143) hrf) (by simp),
      by simpa using hpcf,
      by rw [hregf, hfr143 .x8 (by decide), hp142 .x8 (by decide), hs0],
      by rw [hregf, hfr143 .x9 (by decide), hp142 .x9 (by decide), hs1],
      by rw [hregf, hfr143 .x18 (by decide), hp142 .x18 (by decide), hs2],
      by rw [hregf, hfr143 .x19 (by decide), hp142 .x19 (by decide), hs3],
      fun h => by omega,
      fun c row => by rw [getMem_of_mem_eq (hmf.trans hm143)]; exact hB142 c row,
      ⟨fun r hr => by rw [read256Int_of_mem_eq (hmf.trans hm143)]; exact hTri142.1 r hr,
       fun r c hcr hrm => by rw [read256Int_of_mem_eq (hmf.trans hm143)]; exact hTri142.2 r c hcr hrm⟩,
      hratio', hsr_hi', hmo142.trans (memEqOutside_of_mem_eq (hmf.trans hm143))⟩
  · have hj1 : 1 ≤ j := by omega
    have hs4_dec : s143.getReg .x20 = BitVec.ofNat 64 (j - 1) := by
      rw [hrd143 (by decide), hp142 .x20 (by decide), hs4, show j = (j - 1) + 1 by omega]; exact bv64_add_neg1 (j - 1)
    rcases step_bge_true (regions := regions) (target := 96) (Prog.f_142 s143 hpc143) hpc143
      (by rw [hs4_dec, getReg_x0, show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv64_slt_ofNat_iff (j - 1) 0 (by omega) (by decide)]; simp)
      (by decide) with ⟨sf, hrf, hpcf, hmf, hregf⟩
    refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun14 hr142) hr143) hrf) (by omega),
      by rw [if_neg hj0]; exact hpcf,
      by rw [hregf, hfr143 .x8 (by decide), hp142 .x8 (by decide), hs0],
      by rw [hregf, hfr143 .x9 (by decide), hp142 .x9 (by decide), hs1],
      by rw [hregf, hfr143 .x18 (by decide), hp142 .x18 (by decide), hs2],
      by rw [hregf, hfr143 .x19 (by decide), hp142 .x19 (by decide), hs3],
      fun _ => by rw [hregf, hs4_dec],
      fun c row => by rw [getMem_of_mem_eq (hmf.trans hm143)]; exact hB142 c row,
      ⟨fun r hr => by rw [read256Int_of_mem_eq (hmf.trans hm143)]; exact hTri142.1 r hr,
       fun r c hcr hrm => by rw [read256Int_of_mem_eq (hmf.trans hm143)]; exact hTri142.2 r c hcr hrm⟩,
      hratio', hsr_hi', hmo142.trans (memEqOutside_of_mem_eq (hmf.trans hm143))⟩

private def srRemBound (_m : Nat) : Nat → Nat
  | 0 => 8167
  | 1 => 16679
  | _ => 25536

def srBound : Nat → Nat | 1 => 8168 | 2 => 16680 | _ => 25537

/-- Stage 3: Full size reduction of column `m` (`95..142`, `≤ srBound m` cycles). -/
theorem spec_size_reduce {regions : MemoryRegions} {s : State}
    {s0 k outBase m : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hlat : ColumnsInLattice hk4 basis B)
    (hpad : RowPadded k B) (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2) (hbdet : basis.det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B) (hlll : IsLLLPrefixAB 3 4 m B)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 95)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B)
    (hTri : TriBareissInMem s s0 (m + 1) B) :
    ∃ s' B', RunsWithin regions Prog.image s s' (srBound m) ∧
      s'.pc = pcOf 143 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      BasisInMem s' s0 B' ∧
      TriBareissPrefix s' s0 m B' ∧
      (∀ l : Fin 4, l.val < m → |2 * barNu B' ⟨m, by omega⟩ l| ≤ barD B' ⟨l.val + 1, by omega⟩) ∧
      ColumnsInLattice hk4 basis B' ∧
      RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
      (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
      GsoBounded k (2 ^ 36) B' ∧
      IsLLLPrefixAB 3 4 m B' ∧
      (∀ p : Fin 5, barD B' p = barD B p) ∧
      (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37) ∧
      MemEqOutside s s' s0 (s0 + 512) := by
  have hm4 : m < 4 := by omega
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by intro h; rw [h] at hdet; exact hbdet (by nlinarith)
  have hloop : ∀ (j : Nat), ∀ {st : State} {Bc : Mat4} (R : Int),
      j < m → 1 ≤ R → R * 2 ^ (j + 1) ≤ 2 ^ 58 →
      (j = 2 → |barNu Bc ⟨m, hm4⟩ ⟨2, by decide⟩| < 2 ^ 109) →
      (m = 2 → j = 1 → |barNu Bc ⟨m, hm4⟩ ⟨1, by decide⟩| < 2 ^ 73) →
      st.pc = pcOf 96 →
      st.getReg .x8 = BitVec.ofNat 64 s0 → st.getReg .x9 = BitVec.ofNat 64 k →
      st.getReg .x18 = BitVec.ofNat 64 outBase → st.getReg .x19 = BitVec.ofNat 64 m →
      st.getReg .x20 = BitVec.ofNat 64 j →
      BasisInMem st s0 Bc →
      TriBareissPrefix st s0 m Bc →
      ColumnsInLattice hk4 basis Bc → RowPadded k Bc → (∀ c : Fin 4, k ≤ c.val → ∀ r, Bc c r = 0) →
      (extractBasis hk4 Bc).det ^ 2 = basis.det ^ 2 →
      GsoBounded k (2 ^ 36) Bc → IsLLLPrefixAB 3 4 m Bc → (∀ p : Fin 5, barD Bc p = barD B p) →
      (∀ c : Fin 4, c.val < k → c.val ≠ m → normSq4 (Bc c) ≤ 2 ^ 37) →
      (∀ l : Fin 4, l.val ≤ j → |barNu Bc ⟨m, hm4⟩ l| ≤ R * barD Bc ⟨l.val + 1, by omega⟩) →
      (∀ l : Fin 4, j < l.val → l.val < m → |2 * barNu Bc ⟨m, hm4⟩ l| ≤ barD Bc ⟨l.val + 1, by omega⟩) →
      ∃ sf Bf, RunsWithin regions Prog.image st sf (srRemBound m j) ∧
        sf.pc = pcOf 143 ∧
        sf.getReg .x8 = BitVec.ofNat 64 s0 ∧ sf.getReg .x9 = BitVec.ofNat 64 k ∧
        sf.getReg .x18 = BitVec.ofNat 64 outBase ∧ sf.getReg .x19 = BitVec.ofNat 64 m ∧
        BasisInMem sf s0 Bf ∧
        TriBareissPrefix sf s0 m Bf ∧
        (∀ l : Fin 4, l.val < m → |2 * barNu Bf ⟨m, hm4⟩ l| ≤ barD Bf ⟨l.val + 1, by omega⟩) ∧
        ColumnsInLattice hk4 basis Bf ∧ RowPadded k Bf ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, Bf c r = 0) ∧
        (extractBasis hk4 Bf).det ^ 2 = basis.det ^ 2 ∧
        GsoBounded k (2 ^ 36) Bf ∧ IsLLLPrefixAB 3 4 m Bf ∧ (∀ p : Fin 5, barD Bf p = barD B p) ∧
        (∀ c : Fin 4, c.val < k → c.val ≠ m → normSq4 (Bf c) ≤ 2 ^ 37) ∧
        MemEqOutside st sf s0 (s0 + 512) := by
    intro j; induction j with
    | zero =>
      intro st Bc R hjm hR1 hRpow hsm2 hsm21 hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hTrit hlat_t hpad_t hzero_t hdet_t hgso_t hlll_t hd_eq hnorm_t hrat_t hsr_t
      have hdet_tc : (extractBasis hk4 Bc).det ≠ 0 := by intro h; rw [h] at hdet_t; exact hbdet (by nlinarith)
      have hR_hi : R ≤ 2 ^ 57 := by omega
      rcases step_sr_step hlay hk4 hjm hmk hpad_t hdet_tc hgso_t hlll_t hR1 hR_hi hrat_t hsr_t hsm2 hsm21
        hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hTrit
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, _, hBf, hTrif, _, hsr_f, hmof⟩
      set q := roundDivSym (barNu Bc ⟨m, hm4⟩ 0) (barD Bc 1)
      set Bf := colSub Bc ⟨m, hm4⟩ 0 q
      refine ⟨sf, Bf, RunsWithin.mono hrf (by simp [srRemBound]), by simpa using hpcf, hs0f, hs1f, hs2f, hs3f, hBf, hTrif,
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
      intro st Bc R hjm hR1 hRpow hsm2 hsm21 hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hTrit hlat_t hpad_t hzero_t hdet_t hgso_t hlll_t hd_eq hnorm_t hrat_t hsr_t
      have hdet_tc : (extractBasis hk4 Bc).det ≠ 0 := by intro h; rw [h] at hdet_t; exact hbdet (by nlinarith)
      have hR_hi : R ≤ 2 ^ 57 := by
        have h2 : (2 : Int) ≤ 2 ^ (j' + 1 + 1) := by
          have : 1 ≤ j' + 1 + 1 := by omega
          calc (2 : Int) = 2 ^ 1 := by decide
            _ ≤ 2 ^ (j' + 1 + 1) := pow_le_pow_right₀ (by decide) this
        nlinarith
      rcases step_sr_step hlay hk4 hjm hmk hpad_t hdet_tc hgso_t hlll_t hR1 hR_hi hrat_t hsr_t hsm2 hsm21
        hpc_t hs0_t hs1_t hs2_t hs3_t hs4_t hBt hTrit
        with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hB1, hTri1, hrat1, hsr1, hmo1⟩
      set q := roundDivSym (barNu Bc ⟨m, hm4⟩ ⟨j' + 1, by omega⟩) (barD Bc ⟨j' + 2, by omega⟩)
      set B1 := colSub Bc ⟨m, hm4⟩ ⟨j' + 1, by omega⟩ q
      have hpc1' : s1.pc = pcOf 96 := by simpa using hpc1
      have hs4_1' : s1.getReg .x20 = BitVec.ofNat 64 j' := by simpa using hs4_1 (by omega)
      have hRpow' : (2 * R) * 2 ^ (j' + 1) ≤ 2 ^ 58 := by
        have heq : (2 * R) * 2 ^ (j' + 1) = R * 2 ^ (j' + 1 + 1) := by rw [pow_succ]; ring
        linarith
      rcases ih (2 * R) (by omega) (by omega) hRpow' (fun h => by omega) (fun _ h => by omega) hpc1' hs0_1 hs1_1 hs2_1 hs3_1 hs4_1'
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
      have hcyc : (7743 + 79 + 345 * (j' + 1 + 1)) + srRemBound m j' ≤ srRemBound m (j' + 1) := by
        have hm_cases : m = 2 ∨ m = 3 := by omega
        have hj'_cases : j' = 0 ∨ j' = 1 := by omega
        rcases hm_cases with rfl | rfl <;> rcases hj'_cases with rfl | rfl <;> decide
      exact ⟨sf, Bf, RunsWithin.mono (RunsWithin.thenDo hr1 hrf) hcyc, hpcf, hs0f, hs1f, hs2f, hs3f,
        hBf, hTrif, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hdeqf, hnormf, hmo1.trans hmof⟩
  -- 95: addi s4, s3, -1
  rcases step_addi (regions := regions) (Prog.f_95 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  have hs4_1 : s1.getReg .x20 = BitVec.ofNat 64 (m - 1) := by
    rw [hrd1 (by decide), hs3, show m = (m - 1) + 1 by omega]; exact bv64_add_neg1 (m - 1)
  have hsmall_init : m - 1 = 2 → |barNu B ⟨m, hm4⟩ ⟨2, by decide⟩| < 2 ^ 109 := by
    intro hm2
    have hm3 : m = 3 := by omega
    have hsq := barNu_sq_le (by omega) hk4 B hpad hdet_ne ⟨m, hm4⟩ ⟨2, by decide⟩ (by dsimp; omega) hmk
    have hd2 : barD B 2 ≤ (2 ^ 36) ^ 2 := barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet_ne hgso 2 (by omega)
    have hd3 : barD B 3 ≤ (2 ^ 36) ^ 3 := barD_le_pow (by omega) hk4 (2 ^ 36) (by decide) B hpad hdet_ne hgso 3 (by omega)
    have hd2p : 0 < barD B 2 := barD_pos (by omega) hk4 B hpad hdet_ne 2 (by omega)
    have hd3p : 0 < barD B 3 := barD_pos (by omega) hk4 B hpad hdet_ne 3 (by omega)
    have hnm : normSq4 (B ⟨m, hm4⟩) ≤ 2 ^ 37 := hBnorm ⟨m, hm4⟩ hmk
    have hnn := normSq4_nonneg (B ⟨m, hm4⟩)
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
  rcases hloop (m - 1) (2 ^ 55) (by omega) (by decide) hRpow0 hsmall_init hsmall_m2j1_init hpc1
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
  exact ⟨sf, Bf, RunsWithin.mono (RunsWithin.thenDo hr1 hrf) hcyc, hpcf, hs0f, hs1f, hs2f, hs3f,
    hBf, hTrif, hsrf, hlatf, hpadf, hzerof, hdetf, hgsof, hlllf, hdeqf, hnorm_all,
    (memEqOutside_of_mem_eq hm1s).trans hmof⟩

/-! ## Stage 4: Lovász Test (`δ = 1/2`) & Column Swap (`144..211`) -/

/-- Rolled 4-limb copy `TMP0 := M[1][1]` (`152..157`, `6 * rem` cycles). -/
private theorem lov_copy_d2_loop {regions : MemoryRegions} {s0 src : Nat}
    (hlay : ValidScratch regions s0) (hsrc : ScratchSlot regions src) (hdisj : src + 32 ≤ s0 + Prog.OFF_TMP0)
    (rem : Nat) :
    ∀ {s : State} (idx : Nat),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 151 →
      s.getReg .x23 = BitVec.ofNat 64 (src + 8 * idx) →
      s.getReg .x5 = BitVec.ofNat 64 (s0 + Prog.OFF_TMP0 + 8 * idx) →
      s.getReg .x6 = BitVec.ofNat 64 rem →
      ∃ s', RunsWithin regions Prog.image s s' (6 * rem) ∧
        s'.pc = pcOf 157 ∧
        RegsEqExcept s s' [.x5, .x6, .x7, .x23] ∧
        (∀ i : Nat, idx ≤ i → i < 4 →
          s'.getMem (BitVec.ofNat 64 (s0 + Prog.OFF_TMP0 + 8 * i)) = s.getMem (BitVec.ofNat 64 (src + 8 * i))) ∧
        MemEqOutside s s' (s0 + Prog.OFF_TMP0 + 8 * idx) (s0 + Prog.OFF_TMP0 + 32) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s idx hsum _ hpc hs7 ht0 ht1
    have hidx : idx < 4 := by omega
    have hsl_t0 := ScratchSlot.tmp0 hlay
    have hlt_s := hsrc.hlt
    have hlt_t := hsl_t0.hlt
    have haccs := hsrc.acc_limb idx hidx
    have hacct := hsl_t0.acc_limb idx hidx
    rcases step_ld (Prog.f_151 s hpc) hpc (by rw [hs7, bv64_add_zero]; exact haccs.1)
      (by rw [hs7, bv64_add_zero]; exact haccs.2 false) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht0_1 : s1.getReg .x5 = BitVec.ofNat 64 (s0 + Prog.OFF_TMP0 + 8 * idx) := by rw [hfr1 .x5 (by decide), ht0]
    rcases step_sd (Prog.f_152 s1 hpc1) hpc1 (by rw [ht0_1, bv64_add_zero]; exact hacct.1)
      (by rw [ht0_1, bv64_add_zero]; exact hacct.2 true) with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
    rw [ht0_1, bv64_add_zero, hrd1 (by decide), hs7, bv64_add_zero] at hm2_eq
    rw [ht0_1, bv64_add_zero] at hm2_ne
    rcases step_addi (regions := regions) (Prog.f_153 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_addi (regions := regions) (Prog.f_154 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    rcases step_addi (regions := regions) (Prog.f_155 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have hm52 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
    have hs7_5 : s5.getReg .x23 = BitVec.ofNat 64 (src + 8 * (idx + 1)) := by
      rw [hfr5 .x23 (by decide), hfr4 .x23 (by decide), hrd3 (by decide), hreg2, hfr1 .x23 (by decide), hs7, bv64_add_off _ 8 _ rfl]; congr 1
    have ht0_5 : s5.getReg .x5 = BitVec.ofNat 64 (s0 + Prog.OFF_TMP0 + 8 * (idx + 1)) := by
      rw [hfr5 .x5 (by decide), hrd4 (by decide), hfr3 .x5 (by decide), hreg2, ht0_1, bv64_add_off _ 8 _ rfl]; congr 1
    have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 rem' := by
      rw [hrd5 (by decide), hfr4 .x6 (by decide), hfr3 .x6 (by decide), hreg2, hfr1 .x6 (by decide), ht1, bv64_add_neg1]
    have hreg5 : RegsEqExcept s s5 [.x5, .x6, .x7, .x23] := by
      intro reg hreg
      have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
      have hn6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have hn7 : reg ≠ .x7 := fun h => hreg (by simp [h])
      have hn23 : reg ≠ .x23 := fun h => hreg (by simp [h])
      rw [hfr5 reg (by simpa), hfr4 reg (by simpa), hfr3 reg (by simpa), hreg2, hfr1 reg (by simpa)]
    have hrun5 : RunsWithin regions Prog.image s s5 5 :=
      RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) (by decide)
    have hmo5 : MemEqOutside s s5 (s0 + Prog.OFF_TMP0 + 8 * idx) (s0 + Prog.OFF_TMP0 + 8 * idx + 8) :=
      (memEqOutside_of_mem_eq hm1).trans ((memEqOutside_of_store hm2_ne le_rfl (by omega) (by omega)).trans (memEqOutside_of_mem_eq hm52))
    cases rem' with
    | zero =>
      rcases step_bne_false (regions := regions) (Prog.f_156 s5 hpc5) hpc5 (by rw [ht1_5, getReg_x0])
        with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      refine ⟨s6, RunsWithin.mono (RunsWithin.thenDo hrun5 hr6) (by decide), hpc6,
        fun reg hreg => (hreg6 reg).trans (hreg5 reg hreg), ?_,
        memEqOutside_widen (hmo5.trans (memEqOutside_of_mem_eq hm6)) le_rfl (by omega)⟩
      intro i hi1 hi2
      have hie : i = idx := by omega
      subst hie; rw [getMem_of_mem_eq (hm6.trans hm52)]; exact hm2_eq
    | succ rem'' =>
      have hne0 : s5.getReg .x6 ≠ s5.getReg .x0 := by
        rw [ht1_5, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 151) (Prog.f_156 s5 hpc5) hpc5 hne0 (by decide)
        with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      have hmo6 : MemEqOutside s s6 (s0 + Prog.OFF_TMP0 + 8 * idx) (s0 + Prog.OFF_TMP0 + 8 * idx + 8) :=
        hmo5.trans (memEqOutside_of_mem_eq hm6)
      rcases ih (idx + 1) (by omega) (by omega) hpc6
        (by rw [hreg6, hs7_5]) (by rw [hreg6, ht0_5]) (by rw [hreg6, ht1_5])
        with ⟨sf, hrf, hpcf, hregf, hwf, hmof⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun5 hr6) hrf) (Nat.le_of_eq (by ring)),
        hpcf, fun reg hreg => (hregf reg hreg).trans ((hreg6 reg).trans (hreg5 reg hreg)), ?_,
        (memEqOutside_widen hmo6 le_rfl (by omega)).trans (memEqOutside_widen hmof (by omega) le_rfl)⟩
      intro i hi1 hi2
      by_cases hieq : i = idx
      · subst hieq
        rw [hmof _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)),
            getMem_of_mem_eq (hm6.trans hm52)]
        exact hm2_eq
      · rw [hwf i (by omega) hi2, hmo6 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]


private theorem read256Int_high_limb_slt (s : State) (addr : Nat) :
    BitVec.slt (s.getMem (BitVec.ofNat 64 (addr + 24))) 0#64 = decide (read256Int s addr < 0) := by
  rw [BitVec.slt_eq_decide]; unfold read256Int read256Bv read256Nat
  set x0 := s.getMem (BitVec.ofNat 64 addr)
  set x1 := s.getMem (BitVec.ofNat 64 (addr + 8))
  set x2 := s.getMem (BitVec.ofNat 64 (addr + 16))
  set x3 := s.getMem (BitVec.ofNat 64 (addr + 24))
  have h0 := x0.isLt; have h1 := x1.isLt; have h2 := x2.isLt; have h3 := x3.isLt
  have hbv : (BitVec.ofNat 256 (x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * x2.toNat + 2 ^ 192 * x3.toNat)).toInt < 0 ↔
      2 ^ 63 ≤ x3.toNat := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega
  have hx3s : x3.toInt < 0 ↔ 2 ^ 63 ≤ x3.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
  have hz0 : (0#64 : Word).toInt = 0 := rfl
  rw [hz0]; exact decide_eq_decide.mpr (hx3s.trans hbv.symm)

/-- Stage 4a: Lovász (`δ = 1/2`) comparison (`144..190`, `≤ 964` cycles):
computes `a0 = if 2*(d_{m-1}*d_{m+1} + nu[m][m-1]^2) < d_m^2 then 1 else 0`. -/
private theorem step_lovasz_cmp {regions : MemoryRegions} {s : State}
    {s0 k m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hgso : GsoBounded k (2 ^ 36) B)
    (hsr_m1 : |2 * barNu B ⟨m, by omega⟩ ⟨m - 1, by omega⟩| ≤ barD B ⟨m, by omega⟩)
    (hpc : s.pc = pcOf 143)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hTri : TriBareissPrefix s s0 m B) :
    let lhs : Int := 4 * (barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ + barNu B ⟨m, by omega⟩ ⟨m - 1, by omega⟩ ^ 2)
    let rhs : Int := 3 * barD B ⟨m, by omega⟩ ^ 2
    ∃ s', RunsWithin regions Prog.image s s' (if m = 1 then 966 else 1203) ∧
      s'.pc = pcOf 204 ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s'.getReg reg = s.getReg reg) ∧
      BitVec.slt (s'.getReg .x5) 0#64 = decide (lhs < rhs) ∧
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
  -- 144..147: s7 = triAddr s0 m m (holds d_{m+1})
  rcases step_addi (regions := regions) (Prog.f_143 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_144 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2s, hrd2, hfr2⟩
  rcases step_jal (regions := regions) (target := 236) (Prog.f_145 s2 hpc2) hpc2 (by decide) with ⟨s3, hr3, hpc3, hm3s, hrd3, hfr3⟩
  rcases spec_tri_ptr regions s3 s0 m m 146 hpc3
    (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs3, bv64_add_zero])
    (by rw [hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x19 (by decide), hs3, bv64_add_zero])
    (hrd3 (by decide)) (by decide) hm4 le_rfl with ⟨s4, hr4s, hpc4, hm4s, ha0_4, hreg4⟩
  rcases step_addi (regions := regions) (Prog.f_146 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5s, hrd5, hfr5⟩
  rcases step_addi (regions := regions) (Prog.f_147 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
  have hm60 : s6.mem = s.mem := hm6s.trans (hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s))))
  have hs7_6 : s6.getReg .x23 = BitVec.ofNat 64 (triAddr s0 m m) := by rw [hfr6 .x23 (by decide), hrd5 (by decide), ha0_4, bv64_add_zero]
  have ht0_6 : s6.getReg .x5 = BitVec.ofNat 64 1 := by rw [hrd6 (by decide), getReg_x0]; rfl
  have hp6 : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s6.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;>
      rw [hfr6 _ (by decide), hfr5 _ (by decide), hreg4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
  have hrun6 : RunsWithin regions Prog.image s s6 14 :=
    RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4s) hr5) hr6) (by decide)
  -- 148..165: TMP0 = d_{m-1} * d_{m+1} (≤ 30 cycles for m=1, ≤ 267 for m≥2)
  have hto166 : ∃ s166, RunsWithin regions Prog.image s6 s166 (if m = 1 then 30 else 267) ∧
      s166.pc = pcOf 165 ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s166.getReg reg = s.getReg reg) ∧
      read256Int s166 (s0 + Prog.OFF_TMP0) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ ∧
      MemEqOutside s s166 (s0 + 448) (s0 + 512) := by
    by_cases hm_eq : m = 1
    · rcases step_bne_false (regions := regions) (Prog.f_148 s6 hpc6) hpc6
        (by rw [hp6 .x19 (by decide), hs3, ht0_6, hm_eq]) with ⟨s7, hr7, hpc7, hm7s, hreg7⟩
      rcases step_addi (regions := regions) (Prog.f_149 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8s, hrd8, hfr8⟩
      rcases step_addi (regions := regions) (Prog.f_150 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9s, hrd9, hfr9⟩
      have hm90 : s9.mem = s.mem := hm9s.trans (hm8s.trans (hm7s.trans hm60))
      rcases lov_copy_d2_loop hlay hsl_mm (triAddr_lt_tmp0 (s0 := s0) (r := m) (c := m) hm4 le_rfl) 4 0 (by omega) (by omega) hpc9
        (by rw [hfr9 .x23 (by decide), hfr8 .x23 (by decide), hreg7, hs7_6]; simp)
        (by rw [hfr9 .x5 (by decide), hrd8 (by decide), hreg7, hp6 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
        (by rw [hrd9 (by decide), getReg_x0]; rfl)
        with ⟨s10, hr10, hpc10, hreg10, hcp10, hmo10⟩
      rcases step_jal (regions := regions) (target := 165) (Prog.f_157 s10 hpc10) hpc10 (by decide) with ⟨s11, hr11, hpc11, hm11s, _, hfr11⟩
      have htmp0_11 : read256Int s11 (s0 + Prog.OFF_TMP0) = barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ := by
        have hcp : read256Int s11 (s0 + Prog.OFF_TMP0) = read256Int s (triAddr s0 m m) := by
          rw [read256Int_of_mem_eq hm11s]
          unfold read256Int read256Bv read256Nat
          rw [show BitVec.ofNat 64 (s0 + Prog.OFF_TMP0) = BitVec.ofNat 64 (s0 + Prog.OFF_TMP0 + 8 * 0) by rfl,
              show BitVec.ofNat 64 (triAddr s0 m m) = BitVec.ofNat 64 (triAddr s0 m m + 8 * 0) by rfl,
              hcp10 0 (by omega) (by omega), hcp10 1 (by omega) (by omega), hcp10 2 (by omega) (by omega), hcp10 3 (by omega) (by omega),
              getMem_of_mem_eq hm90, getMem_of_mem_eq hm90, getMem_of_mem_eq hm90, getMem_of_mem_eq hm90]
        rw [hcp, hTri.1 ⟨m, hm4⟩ le_rfl]
        subst hm_eq; change barD B 2 = 1 * barD B 2; ring
      refine ⟨s11, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr7 hr8) hr9) hr10) hr11) (by rw [ite_eq_left hm_eq]; decide),
        hpc11,
        fun reg hreg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl|rfl|rfl|rfl <;>
            rw [hfr11 _ (by decide), hreg10 _ (by decide), hfr9 _ (by decide), hfr8 _ (by decide), hreg7, hp6 _ (by decide)],
        htmp0_11,
        (memEqOutside_of_mem_eq hm90).trans ((memEqOutside_widen hmo10 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)).trans (memEqOutside_of_mem_eq hm11s))⟩
    · have hm2 : 2 ≤ m := by omega
      have hne1 : s6.getReg .x19 ≠ s6.getReg .x5 := by
        rw [hp6 .x19 (by decide), hs3, ht0_6]; exact bv64_ne_of_nat_ne (by omega) (by omega) hm_eq
      rcases step_bne_true (regions := regions) (target := 158) (Prog.f_148 s6 hpc6) hpc6 hne1 (by decide) with ⟨s7, hr7, hpc7, hm7s, hreg7⟩
      rcases step_addi (regions := regions) (Prog.f_158 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8s, hrd8, hfr8⟩
      rcases step_addi (regions := regions) (Prog.f_159 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9s, hrd9, hfr9⟩
      rcases step_jal (regions := regions) (target := 236) (Prog.f_160 s9 hpc9) hpc9 (by decide) with ⟨s10, hr10, hpc10, hm10s, hrd10, hfr10⟩
      have ha0_10 : s10.getReg .x10 = BitVec.ofNat 64 (m - 2) := by
        rw [hfr10 .x10 (by decide), hfr9 .x10 (by decide), hrd8 (by decide), hreg7, hp6 .x19 (by decide), hs3, show m = (m - 2) + 2 by omega]
        exact bv64_add_neg2 (m - 2)
      have ha1_10 : s10.getReg .x11 = BitVec.ofNat 64 (m - 2) := by
        rw [hfr10 .x11 (by decide), hrd9 (by decide), hfr8 .x19 (by decide), hreg7, hp6 .x19 (by decide), hs3, show m = (m - 2) + 2 by omega]
        exact bv64_add_neg2 (m - 2)
      rcases spec_tri_ptr regions s10 s0 (m - 2) (m - 2) 161 hpc10
        (by rw [hfr10 .x8 (by decide), hfr9 .x8 (by decide), hfr8 .x8 (by decide), hreg7, hp6 .x8 (by decide), hs0])
        ha0_10 ha1_10 (hrd10 (by decide)) (by decide) (by omega) le_rfl
        with ⟨s11, hr11, hpc11, hm11s, ha0_11, hreg11⟩
      rcases step_addi (regions := regions) (Prog.f_161 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12s, hrd12, hfr12⟩
      rcases step_addi (regions := regions) (Prog.f_162 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13s, hrd13, hfr13⟩
      rcases step_addi (regions := regions) (Prog.f_163 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14s, hrd14, hfr14⟩
      rcases step_jal (regions := regions) (target := 264) (Prog.f_164 s14 hpc14) hpc14 (by decide) with ⟨s15, hr15, hpc15, hm15s, hrd15, hfr15⟩
      have hm15_0 : s15.mem = s.mem :=
        hm15s.trans (hm14s.trans (hm13s.trans (hm12s.trans (hm11s.trans (hm10s.trans (hm9s.trans (hm8s.trans (hm7s.trans hm60))))))))
      have hsl_m2 := ScratchSlot.tri (r := m - 2) (c := m - 2) hlay (by omega) le_rfl
      rcases spec_i256_mul regions s15 (s0 + Prog.OFF_TMP0) (triAddr s0 m m) (triAddr s0 (m - 2) (m - 2)) 165 hpc15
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
      refine ⟨s16, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr7 hr8) hr9) hr10) hr11) hr12) hr13) hr14) hr15) hr16) (by simp only [hm_eq, ↓reduceIte]; decide),
        hpc16,
        fun reg hreg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl|rfl|rfl|rfl <;>
            rw [hcs16 _ (by decide), hfr15 _ (by decide), hfr14 _ (by decide), hfr13 _ (by decide), hfr12 _ (by decide),
                hreg11 _ (by decide), hfr10 _ (by decide), hfr9 _ (by decide), hfr8 _ (by decide), hreg7, hp6 _ (by decide)],
        htmp0_16,
        (memEqOutside_of_mem_eq hm15_0).trans (memEqOutside_widen hmo16 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega))⟩
  rcases hto166 with ⟨s7, hr_to166, hpc7, hp7, htmp0_7, hmo7⟩
  -- 166..172: TMP1 = M[m][m-1]^2 (266 cyc)
  rcases step_addi (regions := regions) (Prog.f_165 s7 hpc7) hpc7 with ⟨a1, hra1, hpca1, hma1, hrda1, hfra1⟩
  rcases step_addi (regions := regions) (Prog.f_166 a1 hpca1) hpca1 with ⟨a2, hra2, hpca2, hma2, hrda2, hfra2⟩
  rcases step_jal (regions := regions) (target := 236) (Prog.f_167 a2 hpca2) hpca2 (by decide) with ⟨a3, hra3, hpca3, hma3, hrda3, hfra3⟩
  have ha1_a3 : a3.getReg .x11 = BitVec.ofNat 64 (m - 1) := by
    rw [hfra3 .x11 (by decide), hrda2 (by decide), hfra1 .x19 (by decide), hp7 .x19 (by decide), hs3, show m = (m - 1) + 1 by omega]
    exact bv64_add_neg1 (m - 1)
  rcases spec_tri_ptr regions a3 s0 m (m - 1) 168 hpca3
    (by rw [hfra3 .x8 (by decide), hfra2 .x8 (by decide), hfra1 .x8 (by decide), hp7 .x8 (by decide), hs0])
    (by rw [hfra3 .x10 (by decide), hfra2 .x10 (by decide), hrda1 (by decide), hp7 .x19 (by decide), hs3, bv64_add_zero])
    ha1_a3 (hrda3 (by decide)) (by decide) hm4 (by omega) with ⟨a4, hra4, hpca4, hma4, ha0_a4, hrega4⟩
  rcases step_addi (regions := regions) (Prog.f_168 a4 hpca4) hpca4 with ⟨a5, hra5, hpca5, hma5, hrda5, hfra5⟩
  rcases step_addi (regions := regions) (Prog.f_169 a5 hpca5) hpca5 with ⟨a6, hra6, hpca6, hma6, hrda6, hfra6⟩
  rcases step_addi (regions := regions) (Prog.f_170 a6 hpca6) hpca6 with ⟨a7, hra7, hpca7, hma7, hrda7, hfra7⟩
  rcases step_jal (regions := regions) (target := 264) (Prog.f_171 a7 hpca7) hpca7 (by decide) with ⟨a8, hra8, hpca8, hma8, hrda8, hfra8⟩
  have hma8_7 : a8.mem = s7.mem := hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1))))))
  rcases spec_i256_mul regions a8 (s0 + Prog.OFF_TMP1) (triAddr s0 m (m - 1)) (triAddr s0 m (m - 1)) 172 hpca8
    (by rw [hfra8 .x10 (by decide), hrda7 (by decide), hfra6 .x8 (by decide), hfra5 .x8 (by decide), hrega4 .x8 (by decide), hfra3 .x8 (by decide), hfra2 .x8 (by decide), hfra1 .x8 (by decide), hp7 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfra8 .x11 (by decide), hfra7 .x11 (by decide), hfra6 .x11 (by decide), hrda5 (by decide), ha0_a4, bv64_add_zero])
    (by rw [hfra8 .x12 (by decide), hfra7 .x12 (by decide), hrda6 (by decide), hrda5 (by decide), ha0_a4, bv64_add_zero, bv64_add_zero])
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
      rw [hcs8 _ (by decide), hfra8 _ (by decide), hfra7 _ (by decide), hfra6 _ (by decide), hfra5 _ (by decide),
          hrega4 _ (by decide), hfra3 _ (by decide), hfra2 _ (by decide), hfra1 _ (by decide), hp7 _ (by decide)]
  have hmo8_0 : MemEqOutside s s8 (s0 + 448) (s0 + 512) :=
    hmo7.trans ((memEqOutside_of_mem_eq hma8_7).trans (memEqOutside_widen hmo8 (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)))
  -- 173..176: TMP0 = TMP0 + TMP1 (59 cyc)
  rcases step_addi (regions := regions) (Prog.f_172 s8 hpc8) hpc8 with ⟨b1, hrb1, hpcb1, hmb1, hrdb1, hfrb1⟩
  rcases step_addi (regions := regions) (Prog.f_173 b1 hpcb1) hpcb1 with ⟨b2, hrb2, hpcb2, hmb2, hrdb2, hfrb2⟩
  rcases step_addi (regions := regions) (Prog.f_174 b2 hpcb2) hpcb2 with ⟨b3, hrb3, hpcb3, hmb3, hrdb3, hfrb3⟩
  rcases step_jal (regions := regions) (target := 244) (Prog.f_175 b3 hpcb3) hpcb3 (by decide) with ⟨b4, hrb4, hpcb4, hmb4, hrdb4, hfrb4⟩
  have hmb4_8 : b4.mem = s8.mem := hmb4.trans (hmb3.trans (hmb2.trans hmb1))
  rcases spec_i256_add regions b4 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP1) 176 hpcb4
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
  -- 176..179: TMP0 = TMP0 + TMP0 = 2*X (65 cyc)
  rcases step_addi (regions := regions) (Prog.f_176 s9 hpc9) hpc9 with ⟨c1, hrc1, hpcc1, hmc1, hrdc1, hfrc1⟩
  rcases step_addi (regions := regions) (Prog.f_177 c1 hpcc1) hpcc1 with ⟨c2, hrc2, hpcc2, hmc2, hrdc2, hfrc2⟩
  rcases step_addi (regions := regions) (Prog.f_178 c2 hpcc2) hpcc2 with ⟨c3, hrc3, hpcc3, hmc3, hrdc3, hfrc3⟩
  rcases step_jal (regions := regions) (target := 244) (Prog.f_179 c3 hpcc3) hpcc3 (by decide) with ⟨c4, hrc4, hpcc4, hmc4, hrdc4, hfrc4⟩
  have hmc4_9 : c4.mem = s9.mem := hmc4.trans (hmc3.trans (hmc2.trans hmc1))
  rcases spec_i256_add regions c4 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) 180 hpcc4
    (by rw [hfrc4 .x10 (by decide), hfrc3 .x10 (by decide), hfrc2 .x10 (by decide), hrdc1 (by decide), hp9 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfrc4 .x11 (by decide), hfrc3 .x11 (by decide), hrdc2 (by decide), hfrc1 .x8 (by decide), hp9 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfrc4 .x12 (by decide), hrdc3 (by decide), hfrc2 .x8 (by decide), hfrc1 .x8 (by decide), hp9 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (hrdc4 (by decide)) (by decide) hsl_t0 hsl_t0 hsl_t0 (Or.inl rfl) (Or.inl rfl)
    with ⟨s10a, hr_add2a, hpc10a, hadd2a_bv, hmo10a, hcs10a⟩
  have htmp0_10a : read256Int s10a (s0 + Prog.OFF_TMP0) = 2 * (barD B ⟨m - 1, by omega⟩ * barD B ⟨m + 1, by omega⟩ + barNu B ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2) := by
    have h := read256Int_add (by rw [read256Int_of_mem_eq hmc4_9, htmp0_9]) (by rw [read256Int_of_mem_eq hmc4_9, htmp0_9]) hadd2a_bv (by omega) (by omega)
    linarith
  have hp10a : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s10a.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;> rw [hcs10a _ (by decide), hfrc4 _ (by decide), hfrc3 _ (by decide), hfrc2 _ (by decide), hfrc1 _ (by decide), hp9 _ (by decide)]
  -- 180..183: TMP0 = TMP0 + TMP0 = 4*X = lhs (65 cyc)
  rcases step_addi (regions := regions) (Prog.f_180 s10a hpc10a) hpc10a with ⟨c5, hrc5, hpcc5, hmc5, hrdc5, hfrc5⟩
  rcases step_addi (regions := regions) (Prog.f_181 c5 hpcc5) hpcc5 with ⟨c6, hrc6, hpcc6, hmc6, hrdc6, hfrc6⟩
  rcases step_addi (regions := regions) (Prog.f_182 c6 hpcc6) hpcc6 with ⟨c7, hrc7, hpcc7, hmc7, hrdc7, hfrc7⟩
  rcases step_jal (regions := regions) (target := 244) (Prog.f_183 c7 hpcc7) hpcc7 (by decide) with ⟨c8, hrc8, hpcc8, hmc8, hrdc8, hfrc8⟩
  have hmc8_10a : c8.mem = s10a.mem := hmc8.trans (hmc7.trans (hmc6.trans hmc5))
  rcases spec_i256_add regions c8 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) 184 hpcc8
    (by rw [hfrc8 .x10 (by decide), hfrc7 .x10 (by decide), hfrc6 .x10 (by decide), hrdc5 (by decide), hp10a .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfrc8 .x11 (by decide), hfrc7 .x11 (by decide), hrdc6 (by decide), hfrc5 .x8 (by decide), hp10a .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfrc8 .x12 (by decide), hrdc7 (by decide), hfrc6 .x8 (by decide), hfrc5 .x8 (by decide), hp10a .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (hrdc8 (by decide)) (by decide) hsl_t0 hsl_t0 hsl_t0 (Or.inl rfl) (Or.inl rfl)
    with ⟨s10, hr_add2, hpc10, hadd2_bv, hmo10, hcs10⟩
  have htmp0_10 : read256Int s10 (s0 + Prog.OFF_TMP0) = lhs := by
    have h := read256Int_add (by rw [read256Int_of_mem_eq hmc8_10a, htmp0_10a]) (by rw [read256Int_of_mem_eq hmc8_10a, htmp0_10a]) hadd2_bv (by omega) (by omega)
    dsimp [lhs]; linarith
  have hp10 : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s10.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;> rw [hcs10 _ (by decide), hfrc8 _ (by decide), hfrc7 _ (by decide), hfrc6 _ (by decide), hfrc5 _ (by decide), hp10a _ (by decide)]
  have hmo10_0 : MemEqOutside s s10 (s0 + 448) (s0 + 512) :=
    hmo8_0.trans ((memEqOutside_of_mem_eq hmb4_8).trans ((memEqOutside_widen hmo9 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)).trans
      ((memEqOutside_of_mem_eq hmc4_9).trans ((memEqOutside_widen hmo10a (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)).trans
      ((memEqOutside_of_mem_eq hmc8_10a).trans (memEqOutside_widen hmo10 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)))))))
  -- 184..190: TMP1 = M[m-1][m-1]^2 (266 cyc)
  rcases step_addi (regions := regions) (Prog.f_184 s10 hpc10) hpc10 with ⟨d1, hrd1', hpcd1, hmd1, hrdd1, hfrd1⟩
  rcases step_addi (regions := regions) (Prog.f_185 d1 hpcd1) hpcd1 with ⟨d2, hrd2', hpcd2, hmd2, hrdd2, hfrd2⟩
  rcases step_jal (regions := regions) (target := 236) (Prog.f_186 d2 hpcd2) hpcd2 (by decide) with ⟨d3, hrd3', hpcd3, hmd3, hrdd3, hfrd3⟩
  have ha0_d3 : d3.getReg .x10 = BitVec.ofNat 64 (m - 1) := by
    rw [hfrd3 .x10 (by decide), hfrd2 .x10 (by decide), hrdd1 (by decide), hp10 .x19 (by decide), hs3, show m = (m - 1) + 1 by omega]
    exact bv64_add_neg1 (m - 1)
  have ha1_d3 : d3.getReg .x11 = BitVec.ofNat 64 (m - 1) := by
    rw [hfrd3 .x11 (by decide), hrdd2 (by decide), hfrd1 .x19 (by decide), hp10 .x19 (by decide), hs3, show m = (m - 1) + 1 by omega]
    exact bv64_add_neg1 (m - 1)
  rcases spec_tri_ptr regions d3 s0 (m - 1) (m - 1) 187 hpcd3
    (by rw [hfrd3 .x8 (by decide), hfrd2 .x8 (by decide), hfrd1 .x8 (by decide), hp10 .x8 (by decide), hs0])
    ha0_d3 ha1_d3 (hrdd3 (by decide)) (by decide) (by omega) le_rfl with ⟨d4, hrd4', hpcd4, hmd4, ha0_d4, hregd4⟩
  rcases step_addi (regions := regions) (Prog.f_187 d4 hpcd4) hpcd4 with ⟨d5, hrd5', hpcd5, hmd5, hrdd5, hfrd5⟩
  rcases step_addi (regions := regions) (Prog.f_188 d5 hpcd5) hpcd5 with ⟨d6, hrd6', hpcd6, hmd6, hrdd6, hfrd6⟩
  rcases step_addi (regions := regions) (Prog.f_189 d6 hpcd6) hpcd6 with ⟨d7, hrd7', hpcd7, hmd7, hrdd7, hfrd7⟩
  rcases step_jal (regions := regions) (target := 264) (Prog.f_190 d7 hpcd7) hpcd7 (by decide) with ⟨d8, hrd8', hpcd8, hmd8, hrdd8, hfrd8⟩
  have hmd8_10 : d8.mem = s10.mem := hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))
  rcases spec_i256_mul regions d8 (s0 + Prog.OFF_TMP1) (triAddr s0 (m - 1) (m - 1)) (triAddr s0 (m - 1) (m - 1)) 191 hpcd8
    (by rw [hfrd8 .x10 (by decide), hrdd7 (by decide), hfrd6 .x8 (by decide), hfrd5 .x8 (by decide), hregd4 .x8 (by decide), hfrd3 .x8 (by decide), hfrd2 .x8 (by decide), hfrd1 .x8 (by decide), hp10 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfrd8 .x11 (by decide), hfrd7 .x11 (by decide), hfrd6 .x11 (by decide), hrdd5 (by decide), ha0_d4, bv64_add_zero])
    (by rw [hfrd8 .x12 (by decide), hfrd7 .x12 (by decide), hrdd6 (by decide), hrdd5 (by decide), ha0_d4, bv64_add_zero, bv64_add_zero])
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
      rw [hcs11a _ (by decide), hfrd8 _ (by decide), hfrd7 _ (by decide), hfrd6 _ (by decide), hfrd5 _ (by decide),
          hregd4 _ (by decide), hfrd3 _ (by decide), hfrd2 _ (by decide), hfrd1 _ (by decide), hp10 _ (by decide)]
  -- 191..194: M[0][0] (s0 + 128) := TMP1 + TMP1 = 2 * d_m^2 (65 cyc)
  have hsl_m00 : ScratchSlot regions (s0 + 128) := by
    simpa [triAddr, triIdx, Prog.OFF_M] using ScratchSlot.tri (r := 0) (c := 0) hlay (by decide) le_rfl
  rcases step_addi (regions := regions) (Prog.f_191 s11a hpc11a) hpc11a with ⟨f1, hrf1, hpcf1, hmf1, hrdf1, hfrf1⟩
  rcases step_addi (regions := regions) (Prog.f_192 f1 hpcf1) hpcf1 with ⟨f2, hrf2, hpcf2, hmf2, hrdf2, hfrf2⟩
  rcases step_addi (regions := regions) (Prog.f_193 f2 hpcf2) hpcf2 with ⟨f3, hrf3, hpcf3, hmf3, hrdf3, hfrf3⟩
  rcases step_jal (regions := regions) (target := 244) (Prog.f_194 f3 hpcf3) hpcf3 (by decide) with ⟨f4, hrf4, hpcf4, hmf4, hrdf4, hfrf4⟩
  have hmf4_11a : f4.mem = s11a.mem := hmf4.trans (hmf3.trans (hmf2.trans hmf1))
  rcases spec_i256_add regions f4 (s0 + 128) (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_TMP1) 195 hpcf4
    (by rw [hfrf4 .x10 (by decide), hfrf3 .x10 (by decide), hfrf2 .x10 (by decide), hrdf1 (by decide), hp11a .x8 (by decide), hs0, bv64_add_off _ 128 _ rfl])
    (by rw [hfrf4 .x11 (by decide), hfrf3 .x11 (by decide), hrdf2 (by decide), hfrf1 .x8 (by decide), hp11a .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfrf4 .x12 (by decide), hrdf3 (by decide), hfrf2 .x8 (by decide), hfrf1 .x8 (by decide), hp11a .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (hrdf4 (by decide)) (by decide) hsl_m00 hsl_t1 hsl_t1
    (Or.inr (Or.inl (by unfold Prog.OFF_TMP1; omega))) (Or.inr (Or.inl (by unfold Prog.OFF_TMP1; omega)))
    with ⟨s11b, hr_add3a, hpc11b, hadd3a_bv, hmo11b, hcs11b⟩
  have hm00_11b : read256Int s11b (s0 + 128) = 2 * barD B ⟨m, by omega⟩ ^ 2 := by
    have hsq_nn : 0 ≤ barD B ⟨m, by omega⟩ ^ 2 := sq_nonneg _
    have h := read256Int_add (by rw [read256Int_of_mem_eq hmf4_11a, htmp1_11a]) (by rw [read256Int_of_mem_eq hmf4_11a, htmp1_11a]) hadd3a_bv (by omega) (by omega)
    linarith
  have htmp1_11b : read256Int s11b (s0 + Prog.OFF_TMP1) = barD B ⟨m, by omega⟩ ^ 2 := by
    rw [read256Int_of_memEqOutside hmo11b hsl_t1.hlt (Or.inr (by unfold Prog.OFF_TMP1; omega)), read256Int_of_mem_eq hmf4_11a, htmp1_11a]
  have htmp0_11b : read256Int s11b (s0 + Prog.OFF_TMP0) = lhs := by
    rw [read256Int_of_memEqOutside hmo11b hsl_t0.hlt (Or.inr (by unfold Prog.OFF_TMP0; omega)), read256Int_of_mem_eq hmf4_11a, htmp0_11a]
  have hp11b : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s11b.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;> rw [hcs11b _ (by decide), hfrf4 _ (by decide), hfrf3 _ (by decide), hfrf2 _ (by decide), hfrf1 _ (by decide), hp11a _ (by decide)]
  -- 195..198: TMP1 := TMP1 + M[0][0] = 3 * d_m^2 = rhs (65 cyc)
  rcases step_addi (regions := regions) (Prog.f_195 s11b hpc11b) hpc11b with ⟨g1, hrg1, hpcg1, hmg1, hrdg1, hfrg1⟩
  rcases step_addi (regions := regions) (Prog.f_196 g1 hpcg1) hpcg1 with ⟨g2, hrg2, hpcg2, hmg2, hrdg2, hfrg2⟩
  rcases step_addi (regions := regions) (Prog.f_197 g2 hpcg2) hpcg2 with ⟨g3, hrg3, hpcg3, hmg3, hrdg3, hfrg3⟩
  rcases step_jal (regions := regions) (target := 244) (Prog.f_198 g3 hpcg3) hpcg3 (by decide) with ⟨g4, hrg4, hpcg4, hmg4, hrdg4, hfrg4⟩
  have hmg4_11b : g4.mem = s11b.mem := hmg4.trans (hmg3.trans (hmg2.trans hmg1))
  rcases spec_i256_add regions g4 (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_TMP1) (s0 + 128) 199 hpcg4
    (by rw [hfrg4 .x10 (by decide), hfrg3 .x10 (by decide), hfrg2 .x10 (by decide), hrdg1 (by decide), hp11b .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfrg4 .x11 (by decide), hfrg3 .x11 (by decide), hrdg2 (by decide), hfrg1 .x8 (by decide), hp11b .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfrg4 .x12 (by decide), hrdg3 (by decide), hfrg2 .x8 (by decide), hfrg1 .x8 (by decide), hp11b .x8 (by decide), hs0, bv64_add_off _ 128 _ rfl])
    (hrdg4 (by decide)) (by decide) hsl_t1 hsl_t1 hsl_m00
    (Or.inl rfl) (Or.inr (Or.inr (by unfold Prog.OFF_TMP1; omega)))
    with ⟨s11, hr_add3b, hpc11, hadd3b_bv, hmo11, hcs11⟩
  have htmp1_11 : read256Int s11 (s0 + Prog.OFF_TMP1) = rhs := by
    have hsq_nn : 0 ≤ barD B ⟨m, by omega⟩ ^ 2 := sq_nonneg _
    have h := read256Int_add (by rw [read256Int_of_mem_eq hmg4_11b, htmp1_11b]) (by rw [read256Int_of_mem_eq hmg4_11b, hm00_11b]) hadd3b_bv (by omega) (by omega)
    dsimp [rhs]; linarith
  have htmp0_11 : read256Int s11 (s0 + Prog.OFF_TMP0) = lhs := by
    rw [read256Int_of_memEqOutside hmo11 hsl_t0.hlt (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)), read256Int_of_mem_eq hmg4_11b, htmp0_11b]
  have hp11 : ∀ reg ∈ ([.x8, .x9, .x18, .x19] : List Reg), s11.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl <;> rw [hcs11 _ (by decide), hfrg4 _ (by decide), hfrg3 _ (by decide), hfrg2 _ (by decide), hfrg1 _ (by decide), hp11b _ (by decide)]
  -- 199..203: TMP0 = TMP0 - TMP1; ld t0, s0, 472 (65 cyc)
  rcases step_addi (regions := regions) (Prog.f_199 s11 hpc11) hpc11 with ⟨e1, hre1, hpce1, hme1, hrde1, hfre1⟩
  rcases step_addi (regions := regions) (Prog.f_200 e1 hpce1) hpce1 with ⟨e2, hre2, hpce2, hme2, hrde2, hfre2⟩
  rcases step_addi (regions := regions) (Prog.f_201 e2 hpce2) hpce2 with ⟨e3, hre3, hpce3, hme3, hrde3, hfre3⟩
  rcases step_jal (regions := regions) (target := 246) (Prog.f_202 e3 hpce3) hpce3 (by decide) with ⟨e4, hre4, hpce4, hme4, hrde4, hfre4⟩
  have hme4_11 : e4.mem = s11.mem := hme4.trans (hme3.trans (hme2.trans hme1))
  rcases spec_i256_sub regions e4 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP1) 203 hpce4
    (by rw [hfre4 .x10 (by decide), hfre3 .x10 (by decide), hfre2 .x10 (by decide), hrde1 (by decide), hp11 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfre4 .x11 (by decide), hfre3 .x11 (by decide), hrde2 (by decide), hfre1 .x8 (by decide), hp11 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfre4 .x12 (by decide), hrde3 (by decide), hfre2 .x8 (by decide), hfre1 .x8 (by decide), hp11 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (hrde4 (by decide)) (by decide) hsl_t0 hsl_t0 hsl_t1 (Or.inl rfl) (Or.inr (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)))
    with ⟨e5, hr_sub, hpce5, hsub_bv, hmoe5, hcse5⟩
  have hs0_e5 : e5.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hcse5 .x8 (by decide), hfre4 .x8 (by decide), hfre3 .x8 (by decide), hfre2 .x8 (by decide), hfre1 .x8 (by decide), hp11 .x8 (by decide), hs0]
  have hacc472 : accessValid (BitVec.ofNat 64 (s0 + Prog.OFF_TMP0 + 24)) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 (s0 + Prog.OFF_TMP0 + 24)).toNat 8 store = true := hsl_t0.acc24
  have h472_eq : BitVec.ofNat 64 s0 + signExtend12 472#12 = BitVec.ofNat 64 (s0 + Prog.OFF_TMP0 + 24) := by
    rw [bv64_add_off s0 472 472#12 rfl]; unfold Prog.OFF_TMP0; congr 1
  rcases step_ld (Prog.f_203 e5 hpce5) hpce5 (by rw [hs0_e5, h472_eq]; exact hacc472.1)
    (by rw [hs0_e5, h472_eq]; exact hacc472.2 false) with ⟨sf, hr_ld, hpcf, hmf, hrdf, hfrf⟩
  have hdiff_e5 : read256Int e5 (s0 + Prog.OFF_TMP0) = lhs - rhs := by
    have hsq_nn : 0 ≤ barD B ⟨m, by omega⟩ ^ 2 := sq_nonneg _
    have h := read256Int_sub (by rw [read256Int_of_mem_eq hme4_11, htmp0_11]) (by rw [read256Int_of_mem_eq hme4_11, htmp1_11]) hsub_bv
      (by dsimp [lhs, rhs]; omega) (by dsimp [lhs, rhs]; omega)
    exact h
  have ht0_slt : BitVec.slt (sf.getReg .x5) 0#64 = decide (lhs < rhs) := by
    rw [hrdf (by decide), hs0_e5, h472_eq, read256Int_high_limb_slt, hdiff_e5]
    exact decide_eq_decide.mpr (by omega)
  have hrun_a := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun6 hr_to166) hra1) hra2) hra3) hra4) hra5) hra6) hra7) hra8) hr_mul_nu
  have hrun_b := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_a hrb1) hrb2) hrb3) hrb4) hr_add1) hrc1) hrc2) hrc3) hrc4) hr_add2a) hrc5) hrc6) hrc7) hrc8) hr_add2
  have hrun_c := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_b hrd1') hrd2') hrd3') hrd4') hrd5') hrd6') hrd7') hrd8') hr_mul_dm
  have hrun_d := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_c hrf1) hrf2) hrf3) hrf4) hr_add3a) hrg1) hrg2) hrg3) hrg4) hr_add3b
  have hrun_e := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_d hre1) hre2) hre3) hre4) hr_sub) hr_ld
  have hmo_f : MemEqOutside s sf (s0 + 128) (s0 + 512) :=
    (memEqOutside_widen hmo10_0 (by omega) le_rfl).trans
      ((memEqOutside_of_mem_eq hmd8_10).trans
      ((memEqOutside_widen hmo11a (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)).trans
      ((memEqOutside_of_mem_eq hmf4_11a).trans
      ((memEqOutside_widen hmo11b le_rfl (by omega)).trans
      ((memEqOutside_of_mem_eq hmg4_11b).trans
      ((memEqOutside_widen hmo11 (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)).trans
      ((memEqOutside_of_mem_eq hme4_11).trans
      ((memEqOutside_widen hmoe5 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)).trans
      (memEqOutside_of_mem_eq hmf)))))))))
  refine ⟨sf, RunsWithin.mono hrun_e (by split_ifs <;> decide), hpcf,
    fun reg hreg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl <;> rw [hfrf _ (by decide), hcse5 _ (by decide), hfre4 _ (by decide), hfre3 _ (by decide), hfre2 _ (by decide), hfre1 _ (by decide), hp11 _ (by decide)],
    ht0_slt, hmo_f⟩

/-- Rolled 4-row column swap `B[m-1] ↔ B[m]` (`198..205`, `8 * rem` cycles). -/
private theorem step_swap_loop {regions : MemoryRegions} {s0 m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hm1 : 1 ≤ m) (hm : m < 4)
    (rem : Nat) :
    ∀ {s : State} (idx : Nat),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 211 →
      s.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * idx) →
      s.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m + 8 * idx) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      (∀ row : Fin 4, idx ≤ row.val → s.getMem (BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ row)) →
      (∀ row : Fin 4, idx ≤ row.val → s.getMem (BitVec.ofNat 64 (s0 + 32 * m + 8 * row.val)) = BitVec.ofInt 64 (B ⟨m, hm⟩ row)) →
      ∃ s', RunsWithin regions Prog.image s s' (8 * rem) ∧
        s'.pc = pcOf 219 ∧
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
    rcases step_ld (Prog.f_211 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact haccm1.1)
      (by rw [ht0, bv64_add_zero]; exact haccm1.2 false) with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
    rcases step_ld (Prog.f_212 s1 hpc1) hpc1 (by rw [hfr1 .x6 (by decide), ht1, bv64_add_zero]; exact haccm.1)
      (by rw [hfr1 .x6 (by decide), ht1, bv64_add_zero]; exact haccm.2 false) with ⟨s2, hr2, hpc2, hm2s, hrd2, hfr2⟩
    have ht0_2 : s2.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * (m - 1) + 8 * idx) := by rw [hfr2 .x5 (by decide), hfr1 .x5 (by decide), ht0]
    have ht1_2 : s2.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * m + 8 * idx) := by rw [hfr2 .x6 (by decide), hfr1 .x6 (by decide), ht1]
    have ht3_2 : s2.getReg .x28 = BitVec.ofInt 64 (B ⟨m - 1, by omega⟩ ⟨idx, hidx⟩) := by
      rw [hfr2 .x28 (by decide), hrd1 (by decide), ht0, bv64_add_zero]; exact hBm1 ⟨idx, hidx⟩ le_rfl
    have ht4_2 : s2.getReg .x29 = BitVec.ofInt 64 (B ⟨m, hm⟩ ⟨idx, hidx⟩) := by
      rw [hrd2 (by decide), hfr1 .x6 (by decide), ht1, bv64_add_zero, getMem_of_mem_eq hm1s]; exact hBm ⟨idx, hidx⟩ le_rfl
    rcases step_sd (Prog.f_213 s2 hpc2) hpc2 (by rw [ht0_2, bv64_add_zero]; exact haccm1.1)
      (by rw [ht0_2, bv64_add_zero]; exact haccm1.2 true) with ⟨s3, hr3, hpc3, hm3_eq, hm3_ne, hreg3⟩
    rw [ht0_2, bv64_add_zero, ht4_2] at hm3_eq; rw [ht0_2, bv64_add_zero] at hm3_ne
    rcases step_sd (Prog.f_214 s3 hpc3) hpc3 (by rw [hreg3, ht1_2, bv64_add_zero]; exact haccm.1)
      (by rw [hreg3, ht1_2, bv64_add_zero]; exact haccm.2 true) with ⟨s4, hr4, hpc4, hm4_eq, hm4_ne, hreg4⟩
    rw [hreg3, ht1_2, bv64_add_zero, hreg3, ht3_2] at hm4_eq; rw [hreg3, ht1_2, bv64_add_zero] at hm4_ne
    rcases step_addi (regions := regions) (Prog.f_215 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5s, hrd5, hfr5⟩
    rcases step_addi (regions := regions) (Prog.f_216 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
    rcases step_addi (regions := regions) (Prog.f_217 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7s, hrd7, hfr7⟩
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
      RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) (by decide)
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
      rcases step_bne_false (regions := regions) (Prog.f_218 s7 hpc7) hpc7 (by rw [ht2_7, getReg_x0])
        with ⟨s8, hr8, hpc8, hm8s, hreg8⟩
      refine ⟨s8, RunsWithin.mono (RunsWithin.thenDo hrun7 hr8) (by decide), hpc8,
        fun reg hreg => (hreg8 reg).trans (hreg7 reg hreg), ?_, ?_, ?_⟩
      · intro row hrow; have hre : row = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega); rw [hre, getMem_of_mem_eq hm8s]; exact hmem7_eq1
      · intro row hrow; have hre : row = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega); rw [hre, getMem_of_mem_eq hm8s]; exact hmem7_eq2
      · intro a ha; rw [getMem_of_mem_eq hm8s]; exact hmem7_ne a (ha idx le_rfl hidx).1 (ha idx le_rfl hidx).2
    | succ rem'' =>
      have hne0 : s7.getReg .x7 ≠ s7.getReg .x0 := by rw [ht2_7, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 211) (Prog.f_218 s7 hpc7) hpc7 hne0 (by decide)
        with ⟨s8, hr8, hpc8, hm8s, hreg8⟩
      rcases ih (idx + 1) (by omega) (by omega) hpc8 (by rw [hreg8, ht0_7]) (by rw [hreg8, ht1_7]) (by rw [hreg8, ht2_7])
        (fun row hrow => by
          rw [getMem_of_mem_eq hm8s, hmem7_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)) (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]
          exact hBm1 row (by omega))
        (fun row hrow => by
          rw [getMem_of_mem_eq hm8s, hmem7_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)) (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]
          exact hBm row (by omega))
        with ⟨sf, hrf, hpcf, hregf, hw1f, hw2f, hnef⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun7 hr8) hrf) (Nat.le_of_eq (by ring)),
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

/-! ## Per-Level Weighted Potential & Full Outer Loop Proof (`19..211`) -/

private def iterCost : Nat → Nat | 1 => 9973 | 2 => 28510 | _ => 64582

private def remSteps (k m s1 s2 s3 : Nat) : Nat :=
  (86 - s1) + 2 * (if 2 < k then 173 - s2 else 0) + 2 * (if 3 < k then 260 - s3 else 0) + (k - 1 - m)

private def remCost (k m s1 s2 s3 : Nat) : Nat :=
  (86 - s1) * 9973 +
  (if 2 < k then 173 - s2 else 0) * (9973 + 28510) +
  (if 3 < k then 260 - s3 else 0) * (28510 + 64582) +
  (if m ≤ 1 then 9973 else 0) +
  (if m ≤ 2 ∧ 2 < k then 28510 else 0) +
  (if m ≤ 3 ∧ 3 < k then 64582 else 0)

private theorem remSteps_swap_lt {k m s1 s2 s3 : Nat}
    (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hs1' : (if m = 1 then s1 + 1 else s1) ≤ 86)
    (hs2' : (if m = 2 then s2 + 1 else s2) ≤ 173)
    (hs3' : (if m = 3 then s3 + 1 else s3) ≤ 260) :
    remSteps k (if m = 1 then 1 else m - 1)
      (if m = 1 then s1 + 1 else s1) (if m = 2 then s2 + 1 else s2) (if m = 3 then s3 + 1 else s3) <
    remSteps k m s1 s2 s3 := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl <;> (simp [remSteps] at hs1' hs2' hs3' ⊢; (try split_ifs) <;> omega)

private theorem remCost_swap_le {k m s1 s2 s3 : Nat}
    (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hs1' : (if m = 1 then s1 + 1 else s1) ≤ 86)
    (hs2' : (if m = 2 then s2 + 1 else s2) ≤ 173)
    (hs3' : (if m = 3 then s3 + 1 else s3) ≤ 260) :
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

private theorem swaps_le_of_ab_lt {s lim bits : Nat} {d : Int}
    (hd : 0 < d) (h : (4 : Int) ^ s * d < (3 : Int) ^ s * 2 ^ bits)
    (hpow : (3 : Int) ^ (lim + 1) * 2 ^ bits ≤ (4 : Int) ^ (lim + 1)) : s ≤ lim := by
  by_contra hgt
  have h1 : lim + 1 ≤ s := by omega
  have h2 : (4 : Int) ^ (lim + 1) * (3 : Int) ^ (s - (lim + 1)) ≤ (4 : Int) ^ s := by
    have hsub : (4 : Int) ^ s = (4 : Int) ^ (lim + 1) * (4 : Int) ^ (s - (lim + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le h1]
    rw [hsub]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by decide) (by decide) _) (by positivity)
  have h3 : (3 : Int) ^ s * 2 ^ bits = ((3 : Int) ^ (lim + 1) * 2 ^ bits) * (3 : Int) ^ (s - (lim + 1)) := by
    have : (3 : Int) ^ s = (3 : Int) ^ (lim + 1) * (3 : Int) ^ (s - (lim + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le h1]
    rw [this]; ring
  have h4 : (3 : Int) ^ s * 2 ^ bits ≤ (4 : Int) ^ s := by
    rw [h3]
    exact le_trans (mul_le_mul_of_nonneg_right hpow (by positivity)) h2
  have h5 : (4 : Int) ^ s ≤ (4 : Int) ^ s * d := by nlinarith [pow_pos (by decide : (0 : Int) < 4) s]
  linarith

/-- Full v2.5 LLL loop invariant at `pcOf 19` (`lll_loop`), `δ = 1/2`, with per-level swap tracking. -/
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
  hlll : IsLLLPrefixAB 3 4 m B
  hnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37
  hs1 : s1 ≤ 86
  hs2 : s2 ≤ 173
  hs3 : s3 ≤ 260
  hd1 : (4 : Int) ^ s1 * barD B 1 < (3 : Int) ^ s1 * 2 ^ 36
  hd2 : 2 < k → (4 : Int) ^ s2 * barD B 2 < (3 : Int) ^ s2 * 2 ^ 72
  hd3 : 3 < k → (4 : Int) ^ s3 * barD B 3 < (3 : Int) ^ s3 * 2 ^ 108

/-- One iteration of `lll_loop` (`19 -> 19` or `19 -> 211`, `≤ iterCost m` cycles). -/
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
      ((s'.pc = pcOf 225 ∧
        iterCost m ≤ remCost k m s1 s2 s3 ∧
        BasisInMem s' s0 B' ∧ ColumnsInLattice hk4 basis B' ∧
        RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
        (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
        IsLLLPrefixAB 3 4 k B' ∧
        (∀ c : Fin 4, c.val < k → normSq4 (B' c) ≤ 2 ^ 37)) ∨
       (∃ m' s1' s2' s3', s'.pc = pcOf 19 ∧ s'.getReg .x19 = BitVec.ofNat 64 m' ∧
        LLLInv hk4 basis s0 s' B' m' s1' s2' s3' ∧
        remSteps k m' s1' s2' s3' < remSteps k m s1 s2 s3 ∧
        iterCost m + remCost k m' s1' s2' s3' ≤ remCost k m s1 s2 s3)) := by
  have hm1 := hinv.hm1
  have hmk := hinv.hmk
  have hm4 : m < 4 := by omega
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by intro h; have hd := hinv.hdet; rw [h] at hd; exact hbdet (by nlinarith)
  -- Stage 1: Prefix Gram (19..46, ≤ gramBound m)
  rcases spec_gram hlay hk4 hm1 hmk hpc hs0 hs1 hs2 hs3 hinv.hB hinv.hnorm
    with ⟨st1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hB1, hM1, hmo1⟩
  -- Stage 2: Prefix Bareiss (46..95, ≤ bareissBound m)
  rcases spec_bareiss hlay hk2 hk4 hm1 hmk hinv.hpad hdet_ne hpc1 hs0_1 hs1_1 hs2_1 hs3_1 hB1 hM1 hinv.hnorm
    with ⟨st2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hB2, hTri2, hmo2⟩
  -- Stage 3: Size-reduce (95..143, ≤ srBound m)
  rcases spec_size_reduce hlay hk4 hm1 hmk hinv.hlat hinv.hpad hinv.hzero hinv.hdet hbdet
    hinv.hgso hinv.hlll hinv.hnorm hpc2 hs0_2 hs1_2 hs2_2 hs3_2 hB2 hTri2
    with ⟨st3, B1, hr3, hpc3, hs0_3, hs1_3, hs2_3, hs3_3, hB3, hTri3, hsr3, hlat3, hpad3, hzero3, hdet3, hgso3, hlll3, hdeq3, hnorm3, hmo3⟩
  have hdet3_ne : (extractBasis hk4 B1).det ≠ 0 := by intro h; rw [h] at hdet3; exact hbdet (by nlinarith)
  have hsr_m1 : |2 * barNu B1 ⟨m, hm4⟩ ⟨m - 1, by omega⟩| ≤ barD B1 ⟨m, by omega⟩ := by
    have h := hsr3 ⟨m - 1, by omega⟩ (by dsimp; omega)
    rwa [show (⟨(⟨m - 1, by omega⟩ : Fin 4).val + 1, by omega⟩ : Fin 5) = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega)] at h
  -- Stage 4a: Lovasz cmp (143..190, ≤ if m = 1 then 727 else 964)
  rcases step_lovasz_cmp hlay hk4 hm1 hmk hpad3 hdet3_ne hgso3 hsr_m1 hpc3 hs0_3 hs3_3 hTri3
    with ⟨st4, hr4, hpc4, hp4, ha0_4, hmo4⟩
  have hmo4_0 : MemEqOutside s st4 s0 (s0 + 512) :=
    (memEqOutside_widen hmo1 (by omega) (by omega)).trans ((memEqOutside_widen hmo2 (by omega) le_rfl).trans
      (hmo3.trans (memEqOutside_widen hmo4 (by omega) le_rfl)))
  have hB4 : BasisInMem st4 s0 B1 := basisInMem_of_memEqOutside hlay hB3 hmo4 le_rfl
  have hrun4 : RunsWithin regions Prog.image s st4 (iterCost m - 43) := by
    refine RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) ?_
    have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  set lhs : Int := 4 * (barD B1 ⟨m - 1, by omega⟩ * barD B1 ⟨m + 1, by omega⟩ + barNu B1 ⟨m, hm4⟩ ⟨m - 1, by omega⟩ ^ 2)
  set rhs : Int := 3 * barD B1 ⟨m, by omega⟩ ^ 2
  by_cases hfail : lhs < rhs
  · -- Lovász fails: swap columns m-1, m (190..208 -> 19, ≤ 43 cyc)
    have hlt_bv : BitVec.slt (st4.getReg .x5) (st4.getReg .x0) = true := by rw [getReg_x0, ha0_4]; simp [hfail]
    rcases step_bge_false (regions := regions) (Prog.f_204 st4 hpc4) hpc4 hlt_bv with ⟨s5, hr5, hpc5, hm5s, hreg5⟩
    rcases step_addi (regions := regions) (Prog.f_205 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
    rcases step_slli (regions := regions) (Prog.f_206 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7s, hrd7, hfr7⟩
    rcases step_add (regions := regions) (Prog.f_207 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8s, hrd8, hfr8⟩
    rcases step_slli (regions := regions) (Prog.f_208 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9s, hrd9, hfr9⟩
    rcases step_add (regions := regions) (Prog.f_209 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10s, hrd10, hfr10⟩
    rcases step_addi (regions := regions) (Prog.f_210 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11s, hrd11, hfr11⟩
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
    -- 205..208: m' = if m = 1 then 1 else m - 1, jump to 19
    rcases step_addi (regions := regions) (Prog.f_219 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13s, hrd13, hfr13⟩
    have ht0_13 : s13.getReg .x5 = BitVec.ofNat 64 1 := by rw [hrd13 (by decide), getReg_x0]; rfl
    have hs3_13 : s13.getReg .x19 = BitVec.ofNat 64 m := by rw [hfr13 .x19 (by decide), hreg12 .x19 (by decide), hp11 .x19 (by decide), hs3_3]
    have hto19 : ∃ s14, RunsWithin regions Prog.image s13 s14 3 ∧ s14.pc = pcOf 19 ∧ s14.mem = s13.mem ∧
        s14.getReg .x8 = BitVec.ofNat 64 s0 ∧ s14.getReg .x9 = BitVec.ofNat 64 k ∧
        s14.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s14.getReg .x19 = BitVec.ofNat 64 (if m = 1 then 1 else m - 1) := by
      by_cases hm_eq : m = 1
      · rcases step_beq_true (regions := regions) (target := 19) (Prog.f_220 s13 hpc13) hpc13
          (by rw [hs3_13, ht0_13, hm_eq]) (by decide) with ⟨s14, hr14, hpc14, hm14s, hreg14⟩
        exact ⟨s14, RunsWithin.mono hr14 (by decide), hpc14, hm14s,
          by rw [hreg14, hfr13 .x8 (by decide), hreg12 .x8 (by decide), hp11 .x8 (by decide), hs0_3],
          by rw [hreg14, hfr13 .x9 (by decide), hreg12 .x9 (by decide), hp11 .x9 (by decide), hs1_3],
          by rw [hreg14, hfr13 .x18 (by decide), hreg12 .x18 (by decide), hp11 .x18 (by decide), hs2_3],
          by rw [hreg14, hs3_13, hm_eq]; simp⟩
      · have hne1 : s13.getReg .x19 ≠ s13.getReg .x5 := by rw [hs3_13, ht0_13]; exact bv64_ne_of_nat_ne (by omega) (by omega) hm_eq
        rcases step_beq_false (regions := regions) (Prog.f_220 s13 hpc13) hpc13 hne1 with ⟨s14a, hr14a, hpc14a, hm14a, hreg14a⟩
        rcases step_addi (regions := regions) (Prog.f_221 s14a hpc14a) hpc14a with ⟨s14b, hr14b, hpc14b, hm14b, hrd14b, hfr14b⟩
        rcases step_jal (regions := regions) (target := 19) (Prog.f_222 s14b hpc14b) hpc14b (by decide) with ⟨s14, hr14c, hpc14, hm14c, _, hfr14c⟩
        have hs3_14 : s14.getReg .x19 = BitVec.ofNat 64 (if m = 1 then 1 else m - 1) := by
          simp only [hm_eq, ↓reduceIte]
          rw [hfr14c .x19 (by decide), hrd14b (by decide), hreg14a, hs3_13, show m = (m - 1) + 1 by omega]
          exact bv64_add_neg1 (m - 1)
        exact ⟨s14, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hr14a hr14b) hr14c) (by decide),
          hpc14, hm14c.trans (hm14b.trans hm14a),
          by rw [hfr14c .x8 (by decide), hfr14b .x8 (by decide), hreg14a, hfr13 .x8 (by decide), hreg12 .x8 (by decide), hp11 .x8 (by decide), hs0_3],
          by rw [hfr14c .x9 (by decide), hfr14b .x9 (by decide), hreg14a, hfr13 .x9 (by decide), hreg12 .x9 (by decide), hp11 .x9 (by decide), hs1_3],
          by rw [hfr14c .x18 (by decide), hfr14b .x18 (by decide), hreg14a, hfr13 .x18 (by decide), hreg12 .x18 (by decide), hp11 .x18 (by decide), hs2_3],
          hs3_14⟩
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
    have hdm_half : 4 * barD B2 ⟨m, by omega⟩ < 3 * barD B1 ⟨m, by omega⟩ := by
      have hsw := barD_colSwap_at B1 ⟨m, hm4⟩ hm1
      have hdm_pos := barD_pos (by omega) hk4 B1 hpad3 hdet3_ne ⟨m, by omega⟩ (by dsimp; omega)
      change barD B1 ⟨m, by omega⟩ * barD B2 ⟨m, by omega⟩ = _ at hsw
      nlinarith [hsw, hfail, hdm_pos]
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
      refine RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun4 hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14) ?_
      have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    let s1' := if m = 1 then s1 + 1 else s1
    let s2' := if m = 2 then s2 + 1 else s2
    let s3' := if m = 3 then s3 + 1 else s3
    have hd1_new : (4 : Int) ^ s1' * barD B2 1 < (3 : Int) ^ s1' * 2 ^ 36 := by
      by_cases hm_eq : m = 1
      · simp only [s1', hm_eq, ↓reduceIte]
        have hlt : 4 * barD B2 1 < 3 * barD B 1 := by rw [← hdeq3 1]; simpa [hm_eq] using hdm_half
        have h4p : (0 : Int) < 4 ^ s1 := by positivity
        have h1 : (4 : Int) ^ s1 * (4 * barD B2 1) < (4 : Int) ^ s1 * (3 * barD B 1) := mul_lt_mul_of_pos_left hlt h4p
        have h2 := hinv.hd1
        rw [pow_succ, pow_succ]; nlinarith
      · simp only [s1', hm_eq, ↓reduceIte]
        rw [barD_colSwap_ne B1 ⟨m, hm4⟩ hm1 1 (by dsimp; omega), hdeq3 1]; exact hinv.hd1
    have hd2_new : 2 < k → (4 : Int) ^ s2' * barD B2 2 < (3 : Int) ^ s2' * 2 ^ 72 := by
      intro hk3
      by_cases hm_eq : m = 2
      · simp only [s2', hm_eq, ↓reduceIte]
        have hlt : 4 * barD B2 2 < 3 * barD B 2 := by rw [← hdeq3 2]; simpa [hm_eq] using hdm_half
        have h4p : (0 : Int) < 4 ^ s2 := by positivity
        have h1 : (4 : Int) ^ s2 * (4 * barD B2 2) < (4 : Int) ^ s2 * (3 * barD B 2) := mul_lt_mul_of_pos_left hlt h4p
        have h2 := hinv.hd2 hk3
        rw [pow_succ, pow_succ]; nlinarith
      · simp only [s2', hm_eq, ↓reduceIte]
        rw [barD_colSwap_ne B1 ⟨m, hm4⟩ hm1 2 (by dsimp; omega), hdeq3 2]; exact hinv.hd2 hk3
    have hd3_new : 3 < k → (4 : Int) ^ s3' * barD B2 3 < (3 : Int) ^ s3' * 2 ^ 108 := by
      intro hk4e
      by_cases hm_eq : m = 3
      · simp only [s3', hm_eq, ↓reduceIte]
        have hlt : 4 * barD B2 3 < 3 * barD B 3 := by rw [← hdeq3 3]; simpa [hm_eq] using hdm_half
        have h4p : (0 : Int) < 4 ^ s3 := by positivity
        have h1 : (4 : Int) ^ s3 * (4 * barD B2 3) < (4 : Int) ^ s3 * (3 * barD B 3) := mul_lt_mul_of_pos_left hlt h4p
        have h2 := hinv.hd3 hk4e
        rw [pow_succ, pow_succ]; nlinarith
      · simp only [s3', hm_eq, ↓reduceIte]
        rw [barD_colSwap_ne B1 ⟨m, hm4⟩ hm1 3 (by dsimp; omega), hdeq3 3]; exact hinv.hd3 hk4e
    have hs1'_le : s1' ≤ 86 := swaps_le_of_ab_lt (barD_pos (by omega) hk4 B2 hpad2 hdet2_ne 1 (by omega)) hd1_new (by decide)
    have hs2'_le : s2' ≤ 173 := by
      by_cases hm_eq : m = 2
      · exact swaps_le_of_ab_lt (barD_pos (by omega) hk4 B2 hpad2 hdet2_ne 2 (by omega)) (hd2_new (by omega)) (by decide)
      · simp only [s2', hm_eq, ↓reduceIte]; exact hinv.hs2
    have hs3'_le : s3' ≤ 260 := by
      by_cases hm_eq : m = 3
      · exact swaps_le_of_ab_lt (barD_pos (by omega) hk4 B2 hpad2 hdet2_ne 3 (by omega)) (hd3_new (by omega)) (by
          have h87 : (3 : Int) ^ 87 * 2 ^ 36 ≤ 4 ^ 87 := by decide
          have h3 := pow_le_pow_left₀ (by positivity) h87 3
          simpa only [mul_pow, ← pow_mul] using h3)
      · simp only [s3', hm_eq, ↓reduceIte]; exact hinv.hs3
    have hstep_dec : remSteps k (if m = 1 then 1 else m - 1) s1' s2' s3' < remSteps k m s1 s2 s3 :=
      remSteps_swap_lt hk4 hm1 hmk hs1'_le hs2'_le hs3'_le
    have hcost_dec : iterCost m + remCost k (if m = 1 then 1 else m - 1) s1' s2' s3' ≤ remCost k m s1 s2 s3 :=
      remCost_swap_le hk4 hm1 hmk hs1'_le hs2'_le hs3'_le
    refine ⟨s14, B2, hrun_all, hs0_14, hs1_14, hs2_14,
      hmo4_0.trans ((memEqOutside_widen hmo12_4 le_rfl (by omega)).trans (memEqOutside_of_mem_eq (hm14s.trans hm13s))),
      Or.inr ⟨if m = 1 then 1 else m - 1, s1', s2', s3', hpc14, hs3_14,
        ⟨by split_ifs <;> omega, by split_ifs <;> omega,
         fun c row => by rw [getMem_of_mem_eq (hm14s.trans hm13s)]; exact hB12 c row,
         hlat2, hpad2, hzero2, hdet2, hgso2, isLLLPrefixHalf_colSwap_down B1 ⟨m, hm4⟩ hm1 hlll3, hnorm2,
         hs1'_le, hs2'_le, hs3'_le, hd1_new, hd2_new, hd3_new⟩,
        hstep_dec, hcost_dec⟩⟩
  · -- Lovász passes: s3 := m + 1; if m + 1 < k goto 19 else exit at 211!
    have hpass : rhs ≤ lhs := by omega
    rcases step_bge_true (regions := regions) (target := 223) (Prog.f_204 st4 hpc4) hpc4
      (by rw [getReg_x0, ha0_4]; simp [hfail]) (by decide) with ⟨s5, hr5, hpc5, hm5s, hreg5⟩
    rcases step_addi (regions := regions) (Prog.f_223 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
    have hs3_6 : s6.getReg .x19 = BitVec.ofNat 64 (m + 1) := by rw [hrd6 (by decide), hreg5, hp4 .x19 (by decide), hs3_3, bv64_add_one]
    have hs1_6 : s6.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr6 .x9 (by decide), hreg5, hp4 .x9 (by decide), hs1_3]
    have hlll_next : IsLLLPrefixAB 3 4 (m + 1) B1 := by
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
      rcases step_blt_false (regions := regions) (Prog.f_224 s6 hpc6) hpc6 hge_bv with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf4 : sf.mem = st4.mem := hmf.trans (hm6s.trans hm5s)
      have hrun_done : RunsWithin regions Prog.image s sf (iterCost m) := by
        refine RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun4 hr5) hr6) hrf) ?_
        have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      have hcost_done : iterCost m ≤ remCost k m s1 s2 s3 :=
        remCost_done_le hm1 hmk hk4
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
      rcases step_blt_true (regions := regions) (target := 19) (Prog.f_224 s6 hpc6) hpc6 hlt_bv (by decide) with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf4 : sf.mem = st4.mem := hmf.trans (hm6s.trans hm5s)
      have hrun_next : RunsWithin regions Prog.image s sf (iterCost m) := by
        refine RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun4 hr5) hr6) hrf) ?_
        have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      have hstep_dec : remSteps k (m + 1) s1 s2 s3 < remSteps k m s1 s2 s3 := by
        dsimp [remSteps]; omega
      have hcost_dec : iterCost m + remCost k (m + 1) s1 s2 s3 ≤ remCost k m s1 s2 s3 :=
        remCost_next_le hm1 hlt_mk hk4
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

/-- Weighted-potential fuel induction for `lll_loop` (`19 -> 211`, `≤ remCost k m s1 s2 s3` cycles). -/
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
        s'.pc = pcOf 225 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        BasisInMem s' s0 B' ∧
        ColumnsInLattice hk4 basis B' ∧
        RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
        (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
        IsLLLPrefixAB 3 4 k B' ∧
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
      exact ⟨sf, Bf, RunsWithin.mono (RunsWithin.thenDo hr1 hrf) hcost_dec,
        hpcf, hs0f, hs1f, hs2f, hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmo1.trans hmof⟩

/-- Full v2.5 LLL stage (`19 -> 211`, `≤ 3,022,791` cycles) from freshly loaded `embedBasis hk4 basis`. -/
theorem spec_lll_full {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hbdet : basis.det ≠ 0)
    (hbd : ∀ r c : Fin k, |basis r c| < 2 ^ 17)
    (hpc : s.pc = pcOf 19)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 1)
    (hB : BasisInMem s s0 (embedBasis hk4 basis)) :
    ∃ s' B', RunsWithin regions Prog.image s s' 31822222 ∧
      s'.pc = pcOf 225 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      BasisInMem s' s0 B' ∧
      ColumnsInLattice hk4 basis B' ∧
      RowPadded k B' ∧ (∀ c : Fin 4, k ≤ c.val → ∀ r, B' c r = 0) ∧
      (extractBasis hk4 B').det ^ 2 = basis.det ^ 2 ∧
      IsLLLPrefixAB 3 4 k B' ∧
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
  have hd1_0 : (4 : Int) ^ 0 * barD B0 1 < (3 : Int) ^ 0 * 2 ^ 36 := by
    have h := barD_le_pow (by omega) hk4 (2 ^ 36 - 1) (by decide) B0 hpad0 hdet0_ne hgso0_strict 1 (by omega)
    have h1 : ((2 ^ 36 - 1 : Int)) ^ 1 < 2 ^ 36 := by decide
    simpa using lt_of_le_of_lt h h1
  have hd2_0 : 2 < k → (4 : Int) ^ 0 * barD B0 2 < (3 : Int) ^ 0 * 2 ^ 72 := by
    intro hk3
    have h := barD_le_pow (by omega) hk4 (2 ^ 36 - 1) (by decide) B0 hpad0 hdet0_ne hgso0_strict 2 (by omega)
    have h2 : ((2 ^ 36 - 1 : Int)) ^ 2 < 2 ^ 72 := by decide
    simpa using lt_of_le_of_lt h h2
  have hd3_0 : 3 < k → (4 : Int) ^ 0 * barD B0 3 < (3 : Int) ^ 0 * 2 ^ 108 := by
    intro hk4e
    have h := barD_le_pow (by omega) hk4 (2 ^ 36 - 1) (by decide) B0 hpad0 hdet0_ne hgso0_strict 3 (by omega)
    have h3 : ((2 ^ 36 - 1 : Int)) ^ 3 < 2 ^ 108 := by decide
    simpa using lt_of_le_of_lt h h3
  have hlll0 : IsLLLPrefixAB 3 4 1 B0 := ⟨fun i l hli hi1 => by omega, fun i hi1 hi1' => by omega⟩
  have hinv0 : LLLInv hk4 basis s0 s B0 1 0 0 0 :=
    ⟨le_rfl, by omega, hB, columnsInLattice_embed hk4 basis, hpad0, hzero0, hdet0, hgso0, hlll0,
     fun c hc => by have := hnorm36 c hc; omega, by decide, by decide, by decide, hd1_0, hd2_0, hd3_0⟩
  rcases lll_loop_fuel hlay hk2 hk4 hbdet (remSteps k 1 0 0 0) le_rfl hinv0 hpc hs0 hs1 hs2 hs3
    with ⟨sf, Bf, hrf, hpcf, hs0f, hs1f, hs2f, hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmof⟩
  have hcost_bound : remCost k 1 0 0 0 ≤ 31822222 := by
    have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  exact ⟨sf, Bf, RunsWithin.mono hrf hcost_bound, hpcf, hs0f, hs1f, hs2f,
    hBf, hlatf, hpadf, hzerof, hdetf, hlllf, hnormf, hmof⟩

end HermiteSVP.Dim4
