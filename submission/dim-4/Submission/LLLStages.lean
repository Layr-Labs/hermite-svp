import Submission.Int256Proof
import Submission.LLLSpec

namespace HermiteSVP.Dim4

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.Starter

/-!
# v2 LLL Stages 0–2: Prologue/Load, Lower-Triangle Gram, and In-Place Bareiss

Opaque-state verification of instructions `0..95` of v2 `Submission.Program`:
- `spec_prologue_load` (`0..18`): loads `k × k` basis into scratch `B[0..3][0..3]` (`≤ 130` cyc)
- `spec_gram` (`19..45`): computes 10-slot lower-triangle Gram matrix (`≤ 514` cyc)
- `spec_bareiss` (`46..95`): computes in-place lower-triangle Bareiss factorization (`≤ 9230` cyc)
-/

/-! ## Layout Predicates and Basic Helpers -/

/-- Basis columns `B 0..3` stored as 64-bit two's-complement words at `s0 + 32*j + 8*r`. -/
def BasisInMem (s : State) (s0 : Nat) (B : Mat4) : Prop :=
  ∀ j r : Fin 4,
    s.getMem (BitVec.ofNat 64 (s0 + 32 * j.val + 8 * r.val)) = BitVec.ofInt 64 (B j r)

/-- Lower-triangle `M[r][c]` (`0 ≤ c ≤ r < k`) matches `f r c`. -/
def TriInMem (s : State) (s0 k : Nat) (f : Fin 4 → Fin 4 → Int) : Prop :=
  ∀ r c : Fin 4, c.val ≤ r.val → r.val < k →
    read256Int s (triAddr s0 r.val c.val) = f r c

/-- Post-Bareiss lower-triangle state: diagonal holds `barD B (r+1)` and subdiagonal holds `barNu B r c`. -/
def TriBareissInMem (s : State) (s0 k : Nat) (B : Mat4) : Prop :=
  (∀ r : Fin 4, r.val < k → read256Int s (triAddr s0 r.val r.val) = barD B ⟨r.val + 1, by omega⟩) ∧
  (∀ r c : Fin 4, c.val < r.val → r.val < k → read256Int s (triAddr s0 r.val c.val) = barNu B r c)

theorem bSlot {regions : MemoryRegions} {s0 j : Nat}
    (hlay : ValidScratch regions s0) (hj : j < 4) :
    ScratchSlot regions (s0 + 32 * j) :=
  ⟨s0, 32 * j, hlay, rfl, by omega, by unfold Prog.SCRATCH_BYTES; omega⟩

theorem basisInMem_of_memEqOutside {regions : MemoryRegions} {s1 s2 : State} {s0 lo hi : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hB : BasisInMem s1 s0 B)
    (hmo : MemEqOutside s1 s2 lo hi) (hlo : s0 + 128 ≤ lo) :
    BasisInMem s2 s0 B := by
  intro j r
  have hlt : s0 + 32 * j.val + 8 * r.val < 2 ^ 64 := by
    have := hlay.2.2.2; unfold Prog.SCRATCH_BYTES at this; omega
  have hto : (BitVec.ofNat 64 (s0 + 32 * j.val + 8 * r.val)).toNat = s0 + 32 * j.val + 8 * r.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlt
  rw [hmo _ (Or.inl (by rw [hto]; omega)), hB j r]

theorem bv64_add_one (n : Nat) :
    BitVec.ofNat 64 n + signExtend12 1#12 = BitVec.ofNat 64 (n + 1) :=
  bv64_add_off n 1 1#12 rfl

theorem bv64_add_nat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_shl_nat (n sh : Nat) (h : n * 2 ^ sh < 2 ^ 64) :
    BitVec.ofNat 64 n <<< sh = BitVec.ofNat 64 (n * 2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  have hn : n < 2 ^ 64 := by
    have : 1 ≤ 2 ^ sh := Nat.one_le_pow sh 2 (by decide)
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right n this) h
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt h]

theorem bv64_slt_ofNat_iff (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega)]
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left (by omega)]
  cases h : BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)
  · have hge : ¬((BitVec.ofNat 64 a).toInt < (BitVec.ofNat 64 b).toInt) := by
      intro hlt; have := BitVec.slt_iff_toInt_lt.mpr hlt; rw [h] at this; exact Bool.false_ne_true this
    rw [ha', hb'] at hge
    have : ¬(a < b) := by omega
    simp [this]
  · have hlt := BitVec.slt_iff_toInt_lt.mp h
    rw [ha', hb'] at hlt
    have : a < b := by omega
    simp [this]

theorem bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) a b).symm

theorem bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) a b).symm

theorem read256Int_of_memEqOutside {s1 s2 : State} {lo hi addr : Nat}
    (h : MemEqOutside s1 s2 lo hi) (hlt : addr + 32 < 2 ^ 64) (hdisj : addr + 24 < lo ∨ hi ≤ addr) :
    read256Int s2 addr = read256Int s1 addr := by
  unfold read256Int read256Bv; rw [read256Nat_of_memEqOutside h hlt hdisj]

theorem read256Int_add {s1 s2 : State} {dst src1 src2 : Nat} {x y : Int}
    (hx : read256Int s1 src1 = x) (hy : read256Int s1 src2 = y)
    (hadd : read256Bv s2 dst = read256Bv s1 src1 + read256Bv s1 src2)
    (hlo : -(2 ^ 255) ≤ x + y) (hhi : x + y < 2 ^ 255) :
    read256Int s2 dst = x + y := by
  have h1 : read256Bv s1 src1 = BitVec.ofInt 256 x := by
    rw [← hx]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src1)).symm
  have h2 : read256Bv s1 src2 = BitVec.ofInt 256 y := by
    rw [← hy]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src2)).symm
  rw [h1, h2, ← BitVec.ofInt_add] at hadd
  exact read256Int_eq_of_ofInt hadd hlo hhi

theorem read256Int_sub {s1 s2 : State} {dst src1 src2 : Nat} {x y : Int}
    (hx : read256Int s1 src1 = x) (hy : read256Int s1 src2 = y)
    (hsub : read256Bv s2 dst = read256Bv s1 src1 - read256Bv s1 src2)
    (hlo : -(2 ^ 255) ≤ x - y) (hhi : x - y < 2 ^ 255) :
    read256Int s2 dst = x - y := by
  have h1 : read256Bv s1 src1 = BitVec.ofInt 256 x := by
    rw [← hx]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src1)).symm
  have h2 : read256Bv s1 src2 = BitVec.ofInt 256 y := by
    rw [← hy]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src2)).symm
  rw [h1, h2, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg] at hsub
  exact read256Int_eq_of_ofInt hsub hlo hhi

theorem read256Int_mul {s1 s2 : State} {dst src1 src2 : Nat} {x y : Int}
    (hx : read256Int s1 src1 = x) (hy : read256Int s1 src2 = y)
    (hmul : read256Bv s2 dst = read256Bv s1 src1 * read256Bv s1 src2)
    (hlo : -(2 ^ 255) ≤ x * y) (hhi : x * y < 2 ^ 255) :
    read256Int s2 dst = x * y := by
  have h1 : read256Bv s1 src1 = BitVec.ofInt 256 x := by
    rw [← hx]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src1)).symm
  have h2 : read256Bv s1 src2 = BitVec.ofInt 256 y := by
    rw [← hy]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s1 src2)).symm
  rw [h1, h2, ← BitVec.ofInt_mul] at hmul
  exact read256Int_eq_of_ofInt hmul hlo hhi

theorem triIdx_succ_row (r : Nat) (hr : r < 4) : triIdx r r + 1 = triIdx (r + 1) 0 := by
  unfold triIdx; interval_cases r <;> decide

theorem triAddr_disj {s0 r1 c1 r2 c2 : Nat} (hr1 : r1 < 4) (hc1 : c1 ≤ r1)
    (hr2 : r2 < 4) (hc2 : c2 ≤ r2) (hne : r1 ≠ r2 ∨ c1 ≠ c2) :
    triAddr s0 r1 c1 + 24 < triAddr s0 r2 c2 ∨ triAddr s0 r2 c2 + 32 ≤ triAddr s0 r1 c1 := by
  have hne' : triIdx r1 c1 ≠ triIdx r2 c2 := fun h => by
    have ⟨e1, e2⟩ := triIdx_inj hr1 hc1 hr2 hc2 h; rcases hne with h1 | h2 <;> contradiction
  unfold triAddr; omega

theorem triAddr_lt_tmp0 {s0 r c : Nat} (hr : r < 4) (hc : c ≤ r) :
    triAddr s0 r c + 32 ≤ s0 + Prog.OFF_TMP0 := by
  have := triIdx_lt r c hr hc; unfold triAddr Prog.OFF_M Prog.OFF_TMP0; omega

theorem triAddr_lt_tmp1 {s0 r c : Nat} (hr : r < 4) (hc : c ≤ r) :
    triAddr s0 r c + 32 ≤ s0 + Prog.OFF_TMP1 := by
  have := triIdx_lt r c hr hc; unfold triAddr Prog.OFF_M Prog.OFF_TMP1; omega

theorem triAddr_ge_offM {s0 r c : Nat} : s0 + 128 ≤ triAddr s0 r c := by
  unfold triAddr Prog.OFF_M; omega

theorem memEqOutside_widen {s1 s2 : State} {lo1 hi1 lo2 hi2 : Nat}
    (h : MemEqOutside s1 s2 lo1 hi1) (hlo : lo2 ≤ lo1) (hhi : hi1 ≤ hi2) :
    MemEqOutside s1 s2 lo2 hi2 :=
  fun a ha => h a (by rcases ha with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)])

/-! ## Stage 0: Prologue and Input Matrix Load (indices `0..18`) -/

private theorem load_c_loop {regions : MemoryRegions} {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {basis : Matrix (Fin k) (Fin k) Int} {inBase outBase s0 r : Nat}
    (hlay : ValidScratch regions s0)
    (hin_base : regions.input.1 = inBase)
    (hin_sz : 8 * (1 + k * k) ≤ regions.input.2)
    (hin_al : inBase % 8 = 0)
    (hin_lt : inBase + 8 * (1 + k * k) ≤ s0)
    (hr_lt : r < k)
    (rem : Nat) :
    ∀ {s : State} (c : Nat),
      c + rem = k → 1 ≤ rem →
      s.pc = pcOf 8 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x5 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r + c)) →
      s.getReg .x6 = BitVec.ofNat 64 r →
      s.getReg .x7 = BitVec.ofNat 64 c →
      s.getReg .x28 = BitVec.ofNat 64 (s0 + 32 * c + 8 * r) →
      (∀ r' : Fin k, ∀ c' : Fin k,
        s.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c')) →
      ∃ s', RunsWithin regions Prog.image s s' (6 * rem) ∧
        s'.pc = pcOf 14 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x5 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r + k)) ∧
        s'.getReg .x6 = BitVec.ofNat 64 r ∧
        (∀ c' : Fin k, c ≤ c'.val →
          s'.getMem (BitVec.ofNat 64 (s0 + 32 * c'.val + 8 * r)) = BitVec.ofInt 64 (basis ⟨r, hr_lt⟩ c')) ∧
        (∀ a : Word, (∀ c' : Fin k, c ≤ c'.val → a ≠ BitVec.ofNat 64 (s0 + 32 * c'.val + 8 * r)) →
          s'.getMem a = s.getMem a) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro s c hcr _ hpc hs0 hs1 hs2 ht0 ht1 ht2 ht3 hin_mem
    have hc_lt : c < k := by omega
    have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
    have hidx_lt : 1 + k * r + c < 1 + k * k := by
      have : k * r + k ≤ k * k := by
        have := Nat.mul_le_mul_left k (show r + 1 ≤ k by omega)
        rwa [Nat.mul_succ] at this
      omega
    have hin_acc : accessValid (BitVec.ofNat 64 (inBase + 8 * (1 + k * r + c))) 8 = true ∧
        regions.permits Prog.image (BitVec.ofNat 64 (inBase + 8 * (1 + k * r + c))).toNat 8 false = true := by
      have hsum : inBase + 8 * (1 + k * r + c) < 2 ^ 64 := by unfold Prog.SCRATCH_BYTES at hs0_lt; omega
      have hto : (BitVec.ofNat 64 (inBase + 8 * (1 + k * r + c))).toNat = inBase + 8 * (1 + k * r + c) := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsum
      refine ⟨?_, ?_⟩
      · simp only [accessValid, rangeValid, MEMORY_BYTES, hto, Bool.and_eq_true, decide_eq_true_eq]
        unfold Prog.SCRATCH_BYTES at hs0_lt; omega
      · simp only [MemoryRegions.permits, regionContains, hin_base, hto, Bool.or_eq_true, decide_eq_true_eq]
        left; left; left; omega
    -- 8: ld t4, 0(t0)
    rcases step_ld (Prog.f_8 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact hin_acc.1)
      (by rw [ht0, bv64_add_zero]; exact hin_acc.2)
      with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht4_1 : s1.getReg .x29 = BitVec.ofInt 64 (basis ⟨r, hr_lt⟩ ⟨c, hc_lt⟩) := by
      rw [hrd1 (by decide), ht0, bv64_add_zero]; exact hin_mem ⟨r, hr_lt⟩ ⟨c, hc_lt⟩
    -- 9: sd t4, 0(t3)
    have hscr_acc := scratch_access_ok (image := Prog.image) hlay (off := 32 * c + 8 * r) (by omega)
      (by unfold Prog.SCRATCH_BYTES; omega)
    rw [show s0 + (32 * c + 8 * r) = s0 + 32 * c + 8 * r by omega] at hscr_acc
    have ht3_1 : s1.getReg .x28 = BitVec.ofNat 64 (s0 + 32 * c + 8 * r) := by rw [hfr1 .x28 (by decide), ht3]
    rcases step_sd (Prog.f_9 s1 hpc1) hpc1
      (by rw [ht3_1, bv64_add_zero]; exact hscr_acc.1)
      (by rw [ht3_1, bv64_add_zero]; exact hscr_acc.2 true)
      with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
    rw [ht3_1, bv64_add_zero, ht4_1] at hm2_eq
    rw [ht3_1, bv64_add_zero] at hm2_ne
    -- 10: addi t0, t0, 8
    rcases step_addi (regions := regions) (Prog.f_10 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht0_3 : s3.getReg .x5 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r + (c + 1))) := by
      rw [hrd3 (by decide), hreg2, hfr1 .x5 (by decide), ht0, bv64_add_off _ 8 _ rfl]; congr 1
    -- 11: addi t3, t3, 32
    rcases step_addi (regions := regions) (Prog.f_11 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have ht3_4 : s4.getReg .x28 = BitVec.ofNat 64 (s0 + 32 * (c + 1) + 8 * r) := by
      rw [hrd4 (by decide), hfr3 .x28 (by decide), hreg2, ht3_1, bv64_add_off _ 32 _ rfl]; congr 1; omega
    -- 12: addi t2, t2, 1
    rcases step_addi (regions := regions) (Prog.f_12 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have ht2_5 : s5.getReg .x7 = BitVec.ofNat 64 (c + 1) := by
      rw [hrd5 (by decide), hfr4 .x7 (by decide), hfr3 .x7 (by decide), hreg2, hfr1 .x7 (by decide), ht2, bv64_add_one]
    have hs0_5 : s5.getReg .x8 = BitVec.ofNat 64 s0 := by
      rw [hfr5 .x8 (by decide), hfr4 .x8 (by decide), hfr3 .x8 (by decide), hreg2, hfr1 .x8 (by decide), hs0]
    have hs1_5 : s5.getReg .x9 = BitVec.ofNat 64 k := by
      rw [hfr5 .x9 (by decide), hfr4 .x9 (by decide), hfr3 .x9 (by decide), hreg2, hfr1 .x9 (by decide), hs1]
    have hs2_5 : s5.getReg .x18 = BitVec.ofNat 64 outBase := by
      rw [hfr5 .x18 (by decide), hfr4 .x18 (by decide), hfr3 .x18 (by decide), hreg2, hfr1 .x18 (by decide), hs2]
    have ht0_5 : s5.getReg .x5 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r + (c + 1))) := by
      rw [hfr5 .x5 (by decide), hfr4 .x5 (by decide), ht0_3]
    have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 r := by
      rw [hfr5 .x6 (by decide), hfr4 .x6 (by decide), hfr3 .x6 (by decide), hreg2, hfr1 .x6 (by decide), ht1]
    have ht3_5 : s5.getReg .x28 = BitVec.ofNat 64 (s0 + 32 * (c + 1) + 8 * r) := by
      rw [hfr5 .x28 (by decide), ht3_4]
    have hrun5 : RunsWithin regions Prog.image s s5 5 :=
      RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) (by decide)
    -- 13: blt t2, s1, 8
    cases m with
    | zero =>
      have hck : c + 1 = k := by omega
      have hge : BitVec.slt (s5.getReg .x7) (s5.getReg .x9) = false := by
        rw [ht2_5, hs1_5, bv64_slt_ofNat_iff (c + 1) k (by omega) (by omega)]; simp [hck]
      rcases step_blt_false (regions := regions) (Prog.f_13 s5 hpc5) hpc5 hge with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      refine ⟨s6, RunsWithin.mono (RunsWithin.thenDo hrun5 hr6) (by decide), hpc6,
        by rw [hreg6, hs0_5], by rw [hreg6, hs1_5], by rw [hreg6, hs2_5],
        by rw [hreg6, ht0_5, hck], by rw [hreg6, ht1_5], ?_, ?_⟩
      · intro c' hc'
        have hc'lt := c'.isLt
        have hc'eq : c' = ⟨c, hc_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hc'eq]; simp only [MachineState.getMem, hm6, hm5, hm4, hm3]; exact hm2_eq
      · intro a ha
        simp only [MachineState.getMem, hm6, hm5, hm4, hm3]; change s2.getMem a = _
        rw [hm2_ne a (ha ⟨c, hc_lt⟩ le_rfl)]; simp only [MachineState.getMem, hm1]
    | succ m' =>
      have hlt_c : c + 1 < k := by omega
      have hlt_bv : BitVec.slt (s5.getReg .x7) (s5.getReg .x9) = true := by
        rw [ht2_5, hs1_5, bv64_slt_ofNat_iff (c + 1) k (by omega) (by omega)]; simp [hlt_c]
      rcases step_blt_true (regions := regions) (target := 8) (Prog.f_13 s5 hpc5) hpc5 hlt_bv (by decide)
        with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      have hin6 : ∀ r' : Fin k, ∀ c' : Fin k,
          s6.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c') := by
        intro r' c'
        have hne : BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val)) ≠ BitVec.ofNat 64 (s0 + 32 * c + 8 * r) := by
          have hi' : 1 + k * r'.val + c'.val < 1 + k * k := by
            have := Nat.mul_le_mul_left k (show r'.val + 1 ≤ k by omega)
            rw [Nat.mul_succ] at this; omega
          exact bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega) (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega) (by omega)
        simp only [MachineState.getMem, hm6, hm5, hm4, hm3]; change s2.getMem _ = _
        rw [hm2_ne _ hne]; simp only [MachineState.getMem, hm1]; exact hin_mem r' c'
      rcases ih (c + 1) (by omega) (by omega) hpc6
        (by rw [hreg6, hs0_5]) (by rw [hreg6, hs1_5]) (by rw [hreg6, hs2_5])
        (by rw [hreg6, ht0_5]) (by rw [hreg6, ht1_5]) (by rw [hreg6, ht2_5]) (by rw [hreg6, ht3_5]) hin6
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, ht0f, ht1f, hwf, hpresf⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun5 hr6) hrf) (Nat.le_of_eq (by ring)),
        hpcf, hs0f, hs1f, hs2f, ht0f, ht1f, ?_, ?_⟩
      · intro c' hc'
        by_cases hceq : c'.val = c
        · have hc'eq : c' = ⟨c, hc_lt⟩ := Fin.ext hceq
          subst hc'eq
          rw [hpresf _ (fun c'' hc'' => bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)
            (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega) (by omega))]
          simp only [MachineState.getMem, hm6, hm5, hm4, hm3]; exact hm2_eq
        · exact hwf c' (by omega)
      · intro a ha
        rw [hpresf a (fun c' hc' => ha c' (by omega))]
        simp only [MachineState.getMem, hm6, hm5, hm4, hm3]; change s2.getMem a = _
        rw [hm2_ne a (ha ⟨c, hc_lt⟩ le_rfl)]; simp only [MachineState.getMem, hm1]

private theorem load_r_loop {regions : MemoryRegions} {k : Nat} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {basis : Matrix (Fin k) (Fin k) Int} {inBase outBase s0 : Nat}
    (hlay : ValidScratch regions s0)
    (hin_base : regions.input.1 = inBase)
    (hin_sz : 8 * (1 + k * k) ≤ regions.input.2)
    (hin_al : inBase % 8 = 0)
    (hin_lt : inBase + 8 * (1 + k * k) ≤ s0)
    (rem : Nat) :
    ∀ {s : State} (r : Nat),
      r + rem = k → 1 ≤ rem →
      s.pc = pcOf 5 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x5 = BitVec.ofNat 64 (inBase + 8 * (1 + k * r)) →
      s.getReg .x6 = BitVec.ofNat 64 r →
      (∀ r' : Fin k, ∀ c' : Fin k,
        s.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c')) →
      ∃ s', RunsWithin regions Prog.image s s' ((6 * k + 5) * rem) ∧
        s'.pc = pcOf 16 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        (∀ r' : Fin k, ∀ c' : Fin k, r ≤ r'.val →
          s'.getMem (BitVec.ofNat 64 (s0 + 32 * c'.val + 8 * r'.val)) = BitVec.ofInt 64 (basis r' c')) ∧
        (∀ a : Word, (∀ r' : Fin k, ∀ c' : Fin k, r ≤ r'.val → a ≠ BitVec.ofNat 64 (s0 + 32 * c'.val + 8 * r'.val)) →
          s'.getMem a = s.getMem a) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ m ih =>
    intro s r hrr _ hpc hs0 hs1 hs2 ht0 ht1 hin_mem
    have hr_lt : r < k := by omega
    have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
    -- 5: addi t2, zero, 0; 6: slli t3, t1, 3; 7: add t3, s0, t3
    rcases step_addi (regions := regions) (Prog.f_5 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases step_slli (regions := regions) (Prog.f_6 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_add (regions := regions) (Prog.f_7 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have hm30 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have ht2_3 : s3.getReg .x7 = BitVec.ofNat 64 0 := by
      rw [hfr3 .x7 (by decide), hfr2 .x7 (by decide), hrd1 (by decide), getReg_x0]; rfl
    have ht3_2 : s2.getReg .x28 = BitVec.ofNat 64 (8 * r) := by
      rw [hrd2 (by decide), hfr1 .x6 (by decide), ht1]
      simpa [Nat.mul_comm] using bv64_shl_nat r 3 (by omega)
    have ht3_3 : s3.getReg .x28 = BitVec.ofNat 64 (s0 + 32 * 0 + 8 * r) := by
      rw [hrd3 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0, ht3_2, bv64_add_nat]; congr 1
    rcases load_c_loop hk1 hk4 hlay hin_base hin_sz hin_al hin_lt hr_lt k 0 (by omega) hk1 hpc3
      (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
      (by rw [hfr3 .x9 (by decide), hfr2 .x9 (by decide), hfr1 .x9 (by decide), hs1])
      (by rw [hfr3 .x18 (by decide), hfr2 .x18 (by decide), hfr1 .x18 (by decide), hs2])
      (by rw [hfr3 .x5 (by decide), hfr2 .x5 (by decide), hfr1 .x5 (by decide), ht0]; congr 1)
      (by rw [hfr3 .x6 (by decide), hfr2 .x6 (by decide), hfr1 .x6 (by decide), ht1])
      ht2_3 ht3_3 (fun r' c' => by simp only [MachineState.getMem, hm30]; exact hin_mem r' c')
      with ⟨s4, hr4, hpc4, hs0_4, hs1_4, hs2_4, ht0_4, ht1_4, hw4, hpres4⟩
    -- 14: addi t1, t1, 1
    rcases step_addi (regions := regions) (Prog.f_14 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 (r + 1) := by rw [hrd5 (by decide), ht1_4, bv64_add_one]
    have hs0_5 : s5.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr5 .x8 (by decide), hs0_4]
    have hs1_5 : s5.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr5 .x9 (by decide), hs1_4]
    have hs2_5 : s5.getReg .x18 = BitVec.ofNat 64 outBase := by rw [hfr5 .x18 (by decide), hs2_4]
    have ht0_5 : s5.getReg .x5 = BitVec.ofNat 64 (inBase + 8 * (1 + k * (r + 1))) := by
      rw [hfr5 .x5 (by decide), ht0_4]; congr 1; rw [Nat.mul_succ]; omega
    have hrun_body := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5
    -- 15: blt t1, s1, 5
    cases m with
    | zero =>
      have hrk : r + 1 = k := by omega
      have hge : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = false := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (r + 1) k (by omega) (by omega)]; simp [hrk]
      rcases step_blt_false (regions := regions) (Prog.f_15 s5 hpc5) hpc5 hge with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      refine ⟨s6, RunsWithin.mono (RunsWithin.thenDo hrun_body hr6) (Nat.le_of_eq (by ring)), hpc6,
        by rw [hreg6, hs0_5], by rw [hreg6, hs1_5], by rw [hreg6, hs2_5], ?_, ?_⟩
      · intro r' c' hr'
        have hr'lt := r'.isLt
        have hr'eq : r' = ⟨r, hr_lt⟩ := Fin.ext (by dsimp; omega)
        rw [hr'eq]; simp only [MachineState.getMem, hm6, hm5]; exact hw4 c' (Nat.zero_le _)
      · intro a ha
        simp only [MachineState.getMem, hm6, hm5]; change s4.getMem a = _
        rw [hpres4 a (fun c' _ => ha ⟨r, hr_lt⟩ c' le_rfl)]; simp only [MachineState.getMem, hm30]
    | succ m' =>
      have hlt_r : r + 1 < k := by omega
      have hlt_bv : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = true := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (r + 1) k (by omega) (by omega)]; simp [hlt_r]
      rcases step_blt_true (regions := regions) (target := 5) (Prog.f_15 s5 hpc5) hpc5 hlt_bv (by decide)
        with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      have hin6 : ∀ r' : Fin k, ∀ c' : Fin k,
          s6.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c') := by
        intro r' c'
        simp only [MachineState.getMem, hm6, hm5]; change s4.getMem _ = _
        rw [hpres4 _ (fun c'' _ => by
          have hi' : 1 + k * r'.val + c'.val < 1 + k * k := by
            have := Nat.mul_le_mul_left k (show r'.val + 1 ≤ k by omega)
            rw [Nat.mul_succ] at this; omega
          exact bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)
            (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega) (by omega))]
        simp only [MachineState.getMem, hm30]; exact hin_mem r' c'
      rcases ih (r + 1) (by omega) (by omega) hpc6
        (by rw [hreg6, hs0_5]) (by rw [hreg6, hs1_5]) (by rw [hreg6, hs2_5])
        (by rw [hreg6, ht0_5]) (by rw [hreg6, ht1_5]) hin6
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hwf, hpresf⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun_body hr6) hrf) (Nat.le_of_eq (by ring)),
        hpcf, hs0f, hs1f, hs2f, ?_, ?_⟩
      · intro r' c' hr'
        by_cases hreq : r'.val = r
        · have hr'eq : r' = ⟨r, hr_lt⟩ := Fin.ext hreq
          subst hr'eq
          rw [hpresf _ (fun r'' c'' hr'' => bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)
            (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega) (by omega))]
          simp only [MachineState.getMem, hm6, hm5]; exact hw4 c' (Nat.zero_le _)
        · exact hwf r' c' (by omega)
      · intro a ha
        rw [hpresf a (fun r' c' hr' => ha r' c' (by omega))]
        simp only [MachineState.getMem, hm6, hm5]; change s4.getMem a = _
        rw [hpres4 a (fun c' _ => ha ⟨r, hr_lt⟩ c' le_rfl)]; simp only [MachineState.getMem, hm30]

/-- Stage 0: Prologue + input load (`0..18`), branching to `k1_out` if `k = 1` or `19` if `2 ≤ k`. -/
theorem spec_prologue_load {regions : MemoryRegions} {s : State} {k : Nat}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) {basis : Matrix (Fin k) (Fin k) Int}
    {inBase outBase s0 : Nat}
    (hlay : ValidScratch regions s0)
    (hin_base : regions.input.1 = inBase)
    (hin_sz : 8 * (1 + k * k) ≤ regions.input.2)
    (hin_al : inBase % 8 = 0)
    (hin_lt : inBase + 8 * (1 + k * k) ≤ s0)
    (hpc : s.pc = pcOf 0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 inBase)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 outBase)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 k)
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 s0)
    (hin_mem : ∀ r' : Fin k, ∀ c' : Fin k,
      s.getMem (BitVec.ofNat 64 (inBase + 8 * (1 + k * r'.val + c'.val))) = BitVec.ofInt 64 (basis r' c'))
    (hscr_zero : ∀ off : Nat, off < Prog.SCRATCH_BYTES → s.getMem (BitVec.ofNat 64 (s0 + off)) = 0#64) :
    (k = 1 → ∃ s', RunsWithin regions Prog.image s s' 130 ∧ s'.pc = pcOf 212 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      BasisInMem s' s0 (embedBasis hk4 basis) ∧
      MemEqOutside s s' s0 (s0 + Prog.SCRATCH_BYTES)) ∧
    (2 ≤ k → ∃ s', RunsWithin regions Prog.image s s' 130 ∧ s'.pc = pcOf 19 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 1 ∧
      BasisInMem s' s0 (embedBasis hk4 basis) ∧
      MemEqOutside s s' s0 (s0 + Prog.SCRATCH_BYTES)) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  rcases step_addi (regions := regions) (Prog.f_0 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_1 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_addi (regions := regions) (Prog.f_2 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases step_addi (regions := regions) (Prog.f_3 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  rcases step_addi (regions := regions) (Prog.f_4 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have hm50 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hs0_5 : s5.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr5 .x8 (by decide), hfr4 .x8 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hrd1 (by decide), ha5, bv64_add_zero]
  have hs1_5 : s5.getReg .x9 = BitVec.ofNat 64 k := by
    rw [hfr5 .x9 (by decide), hfr4 .x9 (by decide), hfr3 .x9 (by decide), hrd2 (by decide), hfr1 .x12 (by decide), ha2, bv64_add_zero]
  have hs2_5 : s5.getReg .x18 = BitVec.ofNat 64 outBase := by
    rw [hfr5 .x18 (by decide), hfr4 .x18 (by decide), hrd3 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_zero]
  have ht0_5 : s5.getReg .x5 = BitVec.ofNat 64 (inBase + 8 * (1 + k * 0)) := by
    rw [hfr5 .x5 (by decide), hrd4 (by decide), hfr3 .x10 (by decide), hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0, bv64_add_off _ 8 _ rfl]
    simp
  have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 0 := by
    rw [hrd5 (by decide), getReg_x0]; rfl
  rcases load_r_loop hk1 hk4 hlay hin_base hin_sz hin_al hin_lt k 0 (by omega) hk1 hpc5
    hs0_5 hs1_5 hs2_5 ht0_5 ht1_5 (fun r' c' => by simp only [MachineState.getMem, hm50]; exact hin_mem r' c')
    with ⟨s6, hr6, hpc6, hs0_6, hs1_6, hs2_6, hw6, hpres6⟩
  have hB6 : BasisInMem s6 s0 (embedBasis hk4 basis) := by
    intro c r
    unfold embedBasis
    by_cases hc : c.val < k
    · by_cases hr : r.val < k
      · simp only [hc, hr, ↓reduceDIte]
        exact hw6 ⟨r.val, hr⟩ ⟨c.val, hc⟩ (Nat.zero_le _)
      · simp only [hc, hr, ↓reduceDIte]
        rw [hpres6 _ (fun r' c' _ => bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)
          (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega) (by omega))]
        simp only [MachineState.getMem, hm50]
        rw [show s0 + 32 * c.val + 8 * r.val = s0 + (32 * c.val + 8 * r.val) by omega]
        exact hscr_zero _ (by unfold Prog.SCRATCH_BYTES; omega)
    · simp only [hc, ↓reduceDIte]
      rw [hpres6 _ (fun r' c' _ => bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)
        (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega) (by omega))]
      simp only [MachineState.getMem, hm50]
      rw [show s0 + 32 * c.val + 8 * r.val = s0 + (32 * c.val + 8 * r.val) by omega]
      exact hscr_zero _ (by unfold Prog.SCRATCH_BYTES; omega)
  have hmo6 : MemEqOutside s s6 s0 (s0 + Prog.SCRATCH_BYTES) := by
    intro a ha
    rw [hpres6 a (fun r' c' _ heq => by
      subst heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha
      unfold Prog.SCRATCH_BYTES at ha; omega)]
    simp only [MachineState.getMem, hm50]
  -- 16: addi t0, zero, 1
  rcases step_addi (regions := regions) (Prog.f_16 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  have ht0_7 : s7.getReg .x5 = BitVec.ofNat 64 1 := by rw [hrd7 (by decide), getReg_x0]; rfl
  have hs1_7 : s7.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr7 .x9 (by decide), hs1_6]
  have hs0_7 : s7.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr7 .x8 (by decide), hs0_6]
  have hs2_7 : s7.getReg .x18 = BitVec.ofNat 64 outBase := by rw [hfr7 .x18 (by decide), hs2_6]
  have hrun7 : RunsWithin regions Prog.image s s7 (6 + (6 * k + 5) * k) :=
    RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) (by omega)
  constructor
  · intro hk_eq
    rcases step_beq_true (regions := regions) (target := 212) (Prog.f_17 s7 hpc7) hpc7
      (by rw [hs1_7, ht0_7, hk_eq]) (by decide) with ⟨s8, hr8, hpc8, hm8, hreg8⟩
    refine ⟨s8, RunsWithin.mono (RunsWithin.thenDo hrun7 hr8) (by subst hk_eq; decide), hpc8,
      by rw [hreg8, hs0_7], by rw [hreg8, hs1_7], by rw [hreg8, hs2_7],
      fun j r => by simp only [MachineState.getMem, hm8, hm7]; exact hB6 j r,
      fun a ha => by simp only [MachineState.getMem, hm8, hm7]; exact hmo6 a ha⟩
  · intro hk2
    have hne : s7.getReg .x9 ≠ s7.getReg .x5 := by
      rw [hs1_7, ht0_7]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
    rcases step_beq_false (regions := regions) (Prog.f_17 s7 hpc7) hpc7 hne with ⟨s8, hr8, hpc8, hm8, hreg8⟩
    rcases step_addi (regions := regions) (Prog.f_18 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
    have hcyc : 6 + (6 * k + 5) * k + 2 ≤ 130 := by
      have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    refine ⟨s9, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun7 hr8) hr9) (by omega), hpc9,
      by rw [hfr9 .x8 (by decide), hreg8, hs0_7],
      by rw [hfr9 .x9 (by decide), hreg8, hs1_7],
      by rw [hfr9 .x18 (by decide), hreg8, hs2_7],
      by rw [hrd9 (by decide), getReg_x0]; rfl,
      fun j r => by simp only [MachineState.getMem, hm9, hm8, hm7]; exact hB6 j r,
      fun a ha => by simp only [MachineState.getMem, hm9, hm8, hm7]; exact hmo6 a ha⟩

/-! ## Stage 1: Lower-Triangle Gram Matrix (indices `19..45`) -/

private theorem gram_dot_loop {regions : MemoryRegions} {s0 r c : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hr : r < 4) (hc : c < 4)
    (rem : Nat) :
    ∀ {s : State} (idx : Nat) (acc : Int),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 28 →
      s.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * r + 8 * idx) →
      s.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * c + 8 * idx) →
      s.getReg .x7 = BitVec.ofInt 64 acc →
      s.getReg .x31 = BitVec.ofNat 64 rem →
      BasisInMem s s0 B →
      ∃ s', RunsWithin regions Prog.image s s' (9 * rem) ∧
        s'.pc = pcOf 36 ∧ s'.mem = s.mem ∧
        s'.getReg .x7 = BitVec.ofInt 64 (acc +
          (if idx ≤ 0 then B ⟨r, hr⟩ 0 * B ⟨c, hc⟩ 0 else 0) +
          (if idx ≤ 1 then B ⟨r, hr⟩ 1 * B ⟨c, hc⟩ 1 else 0) +
          (if idx ≤ 2 then B ⟨r, hr⟩ 2 * B ⟨c, hc⟩ 2 else 0) +
          (if idx ≤ 3 then B ⟨r, hr⟩ 3 * B ⟨c, hc⟩ 3 else 0)) ∧
        RegsEqExcept s s' [.x5, .x6, .x7, .x28, .x29, .x31] := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ m ih =>
    intro s idx acc hsum _ hpc ht0 ht1 ht2 ht6 hB
    have hidx : idx < 4 := by omega
    have hacc_r := (bSlot hlay hr).acc_limb idx hidx
    have hacc_c := (bSlot hlay hc).acc_limb idx hidx
    -- 28: ld t3, 0(t0); 29: ld t4, 0(t1); 30: mul t3, t3, t4; 31: add t2, t2, t3
    -- 32: addi t0, t0, 8; 33: addi t1, t1, 8; 34: addi t6, t6, -1; 35: bne t6, zero, 28
    rcases step_ld (Prog.f_28 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact hacc_r.1)
      (by rw [ht0, bv64_add_zero]; exact hacc_r.2 false) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases step_ld (Prog.f_29 s1 hpc1) hpc1 (by rw [hfr1 .x6 (by decide), ht1, bv64_add_zero]; exact hacc_c.1)
      (by rw [hfr1 .x6 (by decide), ht1, bv64_add_zero]; exact hacc_c.2 false) with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_mul (regions := regions) (Prog.f_30 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_add (regions := regions) (Prog.f_31 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    rcases step_addi (regions := regions) (Prog.f_32 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    rcases step_addi (regions := regions) (Prog.f_33 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    rcases step_addi (regions := regions) (Prog.f_34 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    have hm70 : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
    have ht3_1 : s1.getReg .x28 = BitVec.ofInt 64 (B ⟨r, hr⟩ ⟨idx, hidx⟩) := by
      rw [hrd1 (by decide), ht0, bv64_add_zero]; exact hB ⟨r, hr⟩ ⟨idx, hidx⟩
    have ht4_2 : s2.getReg .x29 = BitVec.ofInt 64 (B ⟨c, hc⟩ ⟨idx, hidx⟩) := by
      rw [hrd2 (by decide), hfr1 .x6 (by decide), ht1, bv64_add_zero, getMem_of_mem_eq hm1]; exact hB ⟨c, hc⟩ ⟨idx, hidx⟩
    have ht2_7 : s7.getReg .x7 = BitVec.ofInt 64 (acc + B ⟨r, hr⟩ ⟨idx, hidx⟩ * B ⟨c, hc⟩ ⟨idx, hidx⟩) := by
      rw [hfr7 .x7 (by decide), hfr6 .x7 (by decide), hfr5 .x7 (by decide), hrd4 (by decide),
          hfr3 .x7 (by decide), hfr2 .x7 (by decide), hfr1 .x7 (by decide), ht2,
          hrd3 (by decide), hfr2 .x28 (by decide), ht3_1, ht4_2, bv64_ofInt_mul, bv64_ofInt_add]
    have ht0_7 : s7.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * r + 8 * (idx + 1)) := by
      rw [hfr7 .x5 (by decide), hfr6 .x5 (by decide), hrd5 (by decide),
          hfr4 .x5 (by decide), hfr3 .x5 (by decide), hfr2 .x5 (by decide), hfr1 .x5 (by decide), ht0, bv64_add_off _ 8 _ rfl]
      congr 1
    have ht1_7 : s7.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * c + 8 * (idx + 1)) := by
      rw [hfr7 .x6 (by decide), hrd6 (by decide), hfr5 .x6 (by decide),
          hfr4 .x6 (by decide), hfr3 .x6 (by decide), hfr2 .x6 (by decide), hfr1 .x6 (by decide), ht1, bv64_add_off _ 8 _ rfl]
      congr 1
    have ht6_7 : s7.getReg .x31 = BitVec.ofNat 64 m := by
      rw [hrd7 (by decide), hfr6 .x31 (by decide), hfr5 .x31 (by decide), hfr4 .x31 (by decide),
          hfr3 .x31 (by decide), hfr2 .x31 (by decide), hfr1 .x31 (by decide), ht6, bv64_add_neg1]
    have hreg7 : RegsEqExcept s s7 [.x5, .x6, .x7, .x28, .x29, .x31] := by
      intro reg hreg
      have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
      have hn6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have hn7 : reg ≠ .x7 := fun h => hreg (by simp [h])
      have hn28 : reg ≠ .x28 := fun h => hreg (by simp [h])
      have hn29 : reg ≠ .x29 := fun h => hreg (by simp [h])
      have hn31 : reg ≠ .x31 := fun h => hreg (by simp [h])
      rw [hfr7 reg (by simpa), hfr6 reg (by simpa), hfr5 reg (by simpa), hfr4 reg (by simpa),
          hfr3 reg (by simpa), hfr2 reg (by simpa), hfr1 reg (by simpa)]
    have hrun7 : RunsWithin regions Prog.image s s7 8 :=
      RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) (by decide)
    cases m with
    | zero =>
      have hidx3 : idx = 3 := by omega
      subst hidx3
      rcases step_bne_false (regions := regions) (Prog.f_35 s7 hpc7) hpc7 (by rw [ht6_7, getReg_x0])
        with ⟨s8, hr8, hpc8, hm8, hreg8⟩
      refine ⟨s8, RunsWithin.mono (RunsWithin.thenDo hrun7 hr8) (by decide), hpc8, hm8.trans hm70, ?_,
        fun reg hreg => (hreg8 reg).trans (hreg7 reg hreg)⟩
      rw [hreg8, ht2_7]; simp
    | succ m' =>
      have hne0 : s7.getReg .x31 ≠ s7.getReg .x0 := by
        rw [ht6_7, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 28) (Prog.f_35 s7 hpc7) hpc7 hne0 (by decide)
        with ⟨s8, hr8, hpc8, hm8, hreg8⟩
      rcases ih (idx + 1) (acc + B ⟨r, hr⟩ ⟨idx, hidx⟩ * B ⟨c, hc⟩ ⟨idx, hidx⟩) (by omega) (by omega) hpc8
        (by rw [hreg8, ht0_7]) (by rw [hreg8, ht1_7]) (by rw [hreg8, ht2_7]) (by rw [hreg8, ht6_7])
        (fun j row => by rw [getMem_of_mem_eq (hm8.trans hm70)]; exact hB j row)
        with ⟨sf, hrf, hpcf, hmf, ht2f, hregf⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun7 hr8) hrf) (Nat.le_of_eq (by ring)),
        hpcf, hmf.trans (hm8.trans hm70), ?_,
        fun reg hreg => (hregf reg hreg).trans ((hreg8 reg).trans (hreg7 reg hreg))⟩
      rw [ht2f]; congr 1
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp <;> ring

private theorem gram_cell_step {regions : MemoryRegions} {s : State} {s0 k outBase m r c : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hr : r < k) (hcr : c ≤ r)
    (hpc : s.pc = pcOf 22)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 r)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 c)
    (ht5 : s.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r c))
    (hB : BasisInMem s s0 B)
    (hBr : normSq4 (B ⟨r, by omega⟩) ≤ 2 ^ 37) (hBc : normSq4 (B ⟨c, by omega⟩) ≤ 2 ^ 37) :
    ∃ s', RunsWithin regions Prog.image s s' 49 ∧
      s'.pc = pcOf 43 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 r ∧
      s'.getReg .x21 = BitVec.ofNat 64 (c + 1) ∧
      s'.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r c + 32) ∧
      read256Int s' (triAddr s0 r c) = gram B ⟨r, by omega⟩ ⟨c, by omega⟩ ∧
      MemEqOutside s s' (triAddr s0 r c) (triAddr s0 r c + 32) := by
  have hr_lt4 : r < 4 := by omega
  have hc4 : c < 4 := by omega
  have hslot : ScratchSlot regions (triAddr s0 r c) := ScratchSlot.tri hlay hr_lt4 hcr
  have hlt := hslot.hlt
  -- 22..27: setup t0, t1, t2, t6
  rcases step_slli (regions := regions) (Prog.f_22 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_add (regions := regions) (Prog.f_23 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_slli (regions := regions) (Prog.f_24 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases step_add (regions := regions) (Prog.f_25 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  rcases step_addi (regions := regions) (Prog.f_26 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  rcases step_addi (regions := regions) (Prog.f_27 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have hm60 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have ht0_6 : s6.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * r + 8 * 0) := by
    rw [hfr6 .x5 (by decide), hfr5 .x5 (by decide), hfr4 .x5 (by decide), hfr3 .x5 (by decide),
        hrd2 (by decide), hfr1 .x8 (by decide), hs0, hrd1 (by decide), hs4]
    change BitVec.ofNat 64 s0 + BitVec.ofNat 64 r <<< 5 = _
    rw [show BitVec.ofNat 64 r <<< 5 = BitVec.ofNat 64 (32 * r) by simpa [Nat.mul_comm] using bv64_shl_nat r 5 (by omega),
        bv64_add_nat]; simp
  have ht1_6 : s6.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * c + 8 * 0) := by
    rw [hfr6 .x6 (by decide), hfr5 .x6 (by decide), hrd4 (by decide),
        hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0,
        hrd3 (by decide), hfr2 .x21 (by decide), hfr1 .x21 (by decide), hs5]
    change BitVec.ofNat 64 s0 + BitVec.ofNat 64 c <<< 5 = _
    rw [show BitVec.ofNat 64 c <<< 5 = BitVec.ofNat 64 (32 * c) by simpa [Nat.mul_comm] using bv64_shl_nat c 5 (by omega),
        bv64_add_nat]; simp
  have ht2_6 : s6.getReg .x7 = BitVec.ofInt 64 0 := by rw [hfr6 .x7 (by decide), hrd5 (by decide), getReg_x0]; rfl
  have ht6_6 : s6.getReg .x31 = BitVec.ofNat 64 4 := by rw [hrd6 (by decide), getReg_x0]; rfl
  have hkeep6 : RegsEqExcept s s6 [.x5, .x6, .x7, .x31] := by
    intro reg hreg
    have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
    have hn6 : reg ≠ .x6 := fun h => hreg (by simp [h])
    have hn7 : reg ≠ .x7 := fun h => hreg (by simp [h])
    have hn31 : reg ≠ .x31 := fun h => hreg (by simp [h])
    rw [hfr6 reg (by simpa), hfr5 reg (by simpa), hfr4 reg (by simpa), hfr3 reg (by simpa),
        hfr2 reg (by simpa), hfr1 reg (by simpa)]
  -- 28..35: 4-iteration dot product
  rcases gram_dot_loop hlay hr_lt4 hc4 4 0 0 (by omega) (by omega) hpc6 ht0_6 ht1_6 ht2_6 ht6_6
    (fun j row => by rw [getMem_of_mem_eq hm60]; exact hB j row)
    with ⟨s7, hr7, hpc7, hm7, ht2_7, hreg7⟩
  set w : Word := BitVec.ofInt 64 (gram B ⟨r, hr_lt4⟩ ⟨c, hc4⟩)
  have ht2_7' : s7.getReg .x7 = w := by
    rw [ht2_7]; congr 1; simp [gram, dot4]
  have ht5_7 : s7.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r c) := by
    rw [hreg7 .x30 (by decide), hkeep6 .x30 (by decide), ht5]
  -- 36..42: store sign-extended 256-bit word, advance t5 & s5
  rcases step_sd (Prog.f_36 s7 hpc7) hpc7 (by rw [ht5_7, bv64_add_zero]; exact hslot.acc0.1)
    (by rw [ht5_7, bv64_add_zero]; exact hslot.acc0.2 true) with ⟨s8, hr8, hpc8, hm8_eq, hm8_ne, hreg8⟩
  rw [ht5_7, bv64_add_zero, ht2_7'] at hm8_eq; rw [ht5_7, bv64_add_zero] at hm8_ne
  rcases step_srai (regions := regions) (Prog.f_37 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
  have ht3_9 : s9.getReg .x28 = BitVec.sshiftRight w 63 := by rw [hrd9 (by decide), hreg8, ht2_7']; rfl
  have ht5_9 : s9.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r c) := by rw [hfr9 .x30 (by decide), hreg8, ht5_7]
  rcases step_sd (Prog.f_38 s9 hpc9) hpc9 (by rw [ht5_9, bv64_add_off _ 8 _ rfl]; exact hslot.acc8.1)
    (by rw [ht5_9, bv64_add_off _ 8 _ rfl]; exact hslot.acc8.2 true) with ⟨s10, hr10, hpc10, hm10_eq, hm10_ne, hreg10⟩
  rw [ht5_9, bv64_add_off _ 8 _ rfl, ht3_9] at hm10_eq; rw [ht5_9, bv64_add_off _ 8 _ rfl] at hm10_ne
  rcases step_sd (Prog.f_39 s10 hpc10) hpc10 (by rw [hreg10, ht5_9, bv64_add_off _ 16 _ rfl]; exact hslot.acc16.1)
    (by rw [hreg10, ht5_9, bv64_add_off _ 16 _ rfl]; exact hslot.acc16.2 true) with ⟨s11, hr11, hpc11, hm11_eq, hm11_ne, hreg11⟩
  rw [hreg10, ht5_9, bv64_add_off _ 16 _ rfl, hreg10, ht3_9] at hm11_eq; rw [hreg10, ht5_9, bv64_add_off _ 16 _ rfl] at hm11_ne
  rcases step_sd (Prog.f_40 s11 hpc11) hpc11 (by rw [hreg11, hreg10, ht5_9, bv64_add_off _ 24 _ rfl]; exact hslot.acc24.1)
    (by rw [hreg11, hreg10, ht5_9, bv64_add_off _ 24 _ rfl]; exact hslot.acc24.2 true) with ⟨s12, hr12, hpc12, hm12_eq, hm12_ne, hreg12⟩
  rw [hreg11, hreg10, ht5_9, bv64_add_off _ 24 _ rfl, hreg11, hreg10, ht3_9] at hm12_eq
  rw [hreg11, hreg10, ht5_9, bv64_add_off _ 24 _ rfl] at hm12_ne
  rcases step_addi (regions := regions) (Prog.f_41 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
  rcases step_addi (regions := regions) (Prog.f_42 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
  have hrun : RunsWithin regions Prog.image s s14 49 :=
    RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14) (by decide)
  have hpres_s : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s14.getReg reg = s.getReg reg := by
    intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl <;>
      rw [hfr14 _ (by decide), hfr13 _ (by decide), hreg12, hreg11, hreg10, hfr9 _ (by decide), hreg8, hreg7 _ (by decide), hkeep6 _ (by decide)]
  refine ⟨s14, hrun, hpc14,
    (hpres_s .x8 (by decide)).trans hs0, (hpres_s .x9 (by decide)).trans hs1,
    (hpres_s .x18 (by decide)).trans hs2, (hpres_s .x19 (by decide)).trans hs3,
    (hpres_s .x20 (by decide)).trans hs4,
    by rw [hrd14 (by decide), hfr13 .x21 (by decide), hreg12, hreg11, hreg10, hfr9 .x21 (by decide), hreg8, hreg7 .x21 (by decide), hkeep6 .x21 (by decide), hs5, bv64_add_one],
    by rw [hfr14 .x30 (by decide), hrd13 (by decide), hreg12, hreg11, hreg10, ht5_9, bv64_add_off _ 32 _ rfl],
    ?_, ?_⟩
  · have hbv : read256Bv s14 (triAddr s0 r c) = BitVec.ofInt 256 w.toInt := by
      apply read256Bv_signExtend64
      · simp only [MachineState.getMem, hm14, hm13]; change s12.getMem _ = _
        rw [hm12_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
            hm11_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
            hm10_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]
        simp only [MachineState.getMem, hm9]; exact hm8_eq
      · simp only [MachineState.getMem, hm14, hm13]; change s12.getMem _ = _
        rw [hm12_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
            hm11_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hm10_eq]
      · simp only [MachineState.getMem, hm14, hm13]; change s12.getMem _ = _
        rw [hm12_ne _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hm11_eq]
      · simp only [MachineState.getMem, hm14, hm13]; exact hm12_eq
    have habs : |gram B ⟨r, hr_lt4⟩ ⟨c, hc4⟩| ≤ 2 ^ 37 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) hBr hBc
    have hw_int : w.toInt = gram B ⟨r, hr_lt4⟩ ⟨c, hc4⟩ :=
      bitvec64_ofInt_toInt_eq (by rw [abs_le] at habs; omega) (by rw [abs_le] at habs; omega)
    rw [hw_int] at hbv
    exact read256Int_eq_of_ofInt hbv (by rw [abs_le] at habs; omega) (by rw [abs_le] at habs; omega)
  · exact (memEqOutside_of_mem_eq (hm7.trans hm60)).trans
      ((memEqOutside_of_store hm8_ne (by omega) (by omega) hlt).trans
      ((memEqOutside_of_mem_eq hm9).trans
      ((memEqOutside_of_store hm10_ne (by omega) (by omega) hlt).trans
      ((memEqOutside_of_store hm11_ne (by omega) (by omega) hlt).trans
      ((memEqOutside_of_store hm12_ne (by omega) (by omega) hlt).trans
      ((memEqOutside_of_mem_eq hm13).trans (memEqOutside_of_mem_eq hm14)))))))

private theorem gram_c_loop {regions : MemoryRegions} {s0 k outBase m r : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hr : r < k)
    (hBnorm : ∀ i : Fin 4, i.val < k → normSq4 (B i) ≤ 2 ^ 37)
    (rem : Nat) :
    ∀ {s : State} (c : Nat),
      c + rem = r + 1 → 1 ≤ rem →
      s.pc = pcOf 22 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 r →
      s.getReg .x21 = BitVec.ofNat 64 c →
      s.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r c) →
      BasisInMem s s0 B →
      ∃ s', RunsWithin regions Prog.image s s' (50 * rem) ∧
        s'.pc = pcOf 44 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x19 = BitVec.ofNat 64 m ∧
        s'.getReg .x20 = BitVec.ofNat 64 r ∧
        s'.getReg .x30 = BitVec.ofNat 64 (triAddr s0 (r + 1) 0) ∧
        (∀ c' : Fin 4, c ≤ c'.val → c'.val ≤ r → read256Int s' (triAddr s0 r c'.val) = gram B ⟨r, by omega⟩ c') ∧
        MemEqOutside s s' (triAddr s0 r c) (triAddr s0 r r + 32) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s c hcr _ hpc hs0 hs1 hs2 hs3 hs4 hs5 ht5 hB
    have hc_le : c ≤ r := by omega
    have hslot := ScratchSlot.tri hlay (show r < 4 by omega) hc_le
    rcases gram_cell_step hlay hk4 hr hc_le hpc hs0 hs1 hs2 hs3 hs4 hs5 ht5 hB
      (hBnorm ⟨r, by omega⟩ hr) (hBnorm ⟨c, by omega⟩ (by dsimp; omega))
      with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hs5_1, ht5_1, hval1, hmo1⟩
    -- 43: bge s4, s5, 22
    cases rem' with
    | zero =>
      have hceq : c = r := by omega
      subst hceq
      have hlt_bv : BitVec.slt (s1.getReg .x20) (s1.getReg .x21) = true := by
        rw [hs4_1, hs5_1, bv64_slt_ofNat_iff c (c + 1) (by omega) (by omega)]; simp
      rcases step_bge_false (regions := regions) (Prog.f_43 s1 hpc1) hpc1 hlt_bv with ⟨s2, hr2, hpc2, hm2, hreg2⟩
      have hnext_addr : triAddr s0 c c + 32 = triAddr s0 (c + 1) 0 := by
        unfold triAddr; have := triIdx_succ_row c (by omega); omega
      refine ⟨s2, RunsWithin.mono (RunsWithin.thenDo hr1 hr2) (by omega), hpc2,
        by rw [hreg2, hs0_1], by rw [hreg2, hs1_1], by rw [hreg2, hs2_1], by rw [hreg2, hs3_1], by rw [hreg2, hs4_1],
        by rw [hreg2, ht5_1, hnext_addr], ?_, ?_⟩
      · intro c' h1 h2
        have hce : c' = ⟨c, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hce, read256Int_of_mem_eq hm2]; exact hval1
      · exact hmo1.trans (memEqOutside_of_mem_eq hm2)
    | succ rem'' =>
      have hge_bv : BitVec.slt (s1.getReg .x20) (s1.getReg .x21) = false := by
        rw [hs4_1, hs5_1, bv64_slt_ofNat_iff r (c + 1) (by omega) (by omega)]; simp [show ¬(r < c + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 22) (Prog.f_43 s1 hpc1) hpc1 hge_bv (by decide)
        with ⟨s2, hr2, hpc2, hm2, hreg2⟩
      have hnext_addr : triAddr s0 r c + 32 = triAddr s0 r (c + 1) := by
        unfold triAddr triIdx; omega
      have hmo12 : MemEqOutside s s2 (triAddr s0 r c) (triAddr s0 r c + 32) :=
        hmo1.trans (memEqOutside_of_mem_eq hm2)
      have hB2 : BasisInMem s2 s0 B :=
        basisInMem_of_memEqOutside hlay hB hmo12 triAddr_ge_offM
      rcases ih (c + 1) (by omega) (by omega) hpc2
        (by rw [hreg2, hs0_1]) (by rw [hreg2, hs1_1]) (by rw [hreg2, hs2_1]) (by rw [hreg2, hs3_1])
        (by rw [hreg2, hs4_1]) (by rw [hreg2, hs5_1]) (by rw [hreg2, ht5_1, hnext_addr]) hB2
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, ht5f, hwf, hmof⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hrf) (Nat.le_of_eq (by ring)),
        hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, ht5f, ?_, ?_⟩
      · intro c' h1 h2
        by_cases hceq : c'.val = c
        · have hce : c' = ⟨c, by omega⟩ := Fin.ext hceq
          rw [hce, read256Int_of_memEqOutside hmof hslot.hlt (Or.inl (by unfold triAddr triIdx; omega)),
              read256Int_of_mem_eq hm2]
          exact hval1
        · exact hwf c' (by omega) h2
      · exact (memEqOutside_widen hmo12 le_rfl (by unfold triAddr triIdx; omega)).trans
          (memEqOutside_widen hmof (by unfold triAddr triIdx; omega) le_rfl)

private theorem gram_r_loop {regions : MemoryRegions} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4)
    (hBnorm : ∀ i : Fin 4, i.val < k → normSq4 (B i) ≤ 2 ^ 37)
    (rem : Nat) :
    ∀ {s : State} (r : Nat),
      r + rem = k → 1 ≤ rem →
      s.pc = pcOf 21 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 r →
      s.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r 0) →
      BasisInMem s s0 B →
      ∃ s', RunsWithin regions Prog.image s s' (50 * (k * (k + 1) / 2 - r * (r + 1) / 2) + 3 * rem) ∧
        s'.pc = pcOf 46 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x19 = BitVec.ofNat 64 m ∧
        (∀ r' c' : Fin 4, r ≤ r'.val → c'.val ≤ r'.val → r'.val < k →
          read256Int s' (triAddr s0 r'.val c'.val) = gram B r' c') ∧
        MemEqOutside s s' (triAddr s0 r 0) (s0 + 448) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s r hrr _ hpc hs0 hs1 hs2 hs3 hs4 ht5 hB
    have hr : r < k := by omega
    -- 21: addi s5, zero, 0
    rcases step_addi (regions := regions) (Prog.f_21 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases gram_c_loop hlay hk4 hr hBnorm (r + 1) 0 (by omega) (by omega) hpc1
      (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
      (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x19 (by decide), hs3])
      (by rw [hfr1 .x20 (by decide), hs4]) (by rw [hrd1 (by decide), getReg_x0]; rfl)
      (by rw [hfr1 .x30 (by decide), ht5])
      (fun j row => by rw [getMem_of_mem_eq hm1]; exact hB j row)
      with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, ht5_2, hwf2, hmo2⟩
    -- 44: addi s4, s4, 1
    rcases step_addi (regions := regions) (Prog.f_44 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have hs4_3 : s3.getReg .x20 = BitVec.ofNat 64 (r + 1) := by rw [hrd3 (by decide), hs4_2, bv64_add_one]
    have hs1_3 : s3.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr3 .x9 (by decide), hs1_2]
    have hmo_row : MemEqOutside s s3 (triAddr s0 r 0) (triAddr s0 r r + 32) :=
      (memEqOutside_of_mem_eq hm1).trans (hmo2.trans (memEqOutside_of_mem_eq hm3))
    have htri_le : triAddr s0 r r + 32 ≤ s0 + 448 := by
      have := triIdx_lt r r (by omega) le_rfl; unfold triAddr Prog.OFF_M; omega
    -- 45: blt s4, s1, 21
    cases rem' with
    | zero =>
      have hrk : r + 1 = k := by omega
      have hge : BitVec.slt (s3.getReg .x20) (s3.getReg .x9) = false := by
        rw [hs4_3, hs1_3, bv64_slt_ofNat_iff (r + 1) k (by omega) (by omega)]; simp [hrk]
      rcases step_blt_false (regions := regions) (Prog.f_45 s3 hpc3) hpc3 hge with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hcyc : 1 + 50 * (r + 1) + 1 + 1 ≤ 50 * (k * (k + 1) / 2 - r * (r + 1) / 2) + 3 * 1 := by
        have hr_lt4 : r < 4 := by omega
        subst hrk; interval_cases r <;> decide
      refine ⟨s4, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hcyc,
        hpc4, by rw [hreg4, hfr3 .x8 (by decide), hs0_2], by rw [hreg4, hs1_3],
        by rw [hreg4, hfr3 .x18 (by decide), hs2_2], by rw [hreg4, hfr3 .x19 (by decide), hs3_2], ?_, ?_⟩
      · intro r' c' h1 h2 h3
        have hre : r' = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hre, read256Int_of_mem_eq (hm4.trans hm3)]; exact hwf2 c' (Nat.zero_le _) (by rw [hre] at h2; exact h2)
      · exact memEqOutside_widen (hmo_row.trans (memEqOutside_of_mem_eq hm4)) le_rfl htri_le
    | succ rem'' =>
      have hlt_bv : BitVec.slt (s3.getReg .x20) (s3.getReg .x9) = true := by
        rw [hs4_3, hs1_3, bv64_slt_ofNat_iff (r + 1) k (by omega) (by omega)]; simp [show r + 1 < k by omega]
      rcases step_blt_true (regions := regions) (target := 21) (Prog.f_45 s3 hpc3) hpc3 hlt_bv (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hmo4 : MemEqOutside s s4 (triAddr s0 r 0) (triAddr s0 r r + 32) :=
        hmo_row.trans (memEqOutside_of_mem_eq hm4)
      have hB4 : BasisInMem s4 s0 B :=
        basisInMem_of_memEqOutside hlay hB hmo4 triAddr_ge_offM
      rcases ih (r + 1) (by omega) (by omega) hpc4
        (by rw [hreg4, hfr3 .x8 (by decide), hs0_2]) (by rw [hreg4, hs1_3])
        (by rw [hreg4, hfr3 .x18 (by decide), hs2_2]) (by rw [hreg4, hfr3 .x19 (by decide), hs3_2])
        (by rw [hreg4, hs4_3]) (by rw [hreg4, hfr3 .x30 (by decide), ht5_2]) hB4
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hwf, hmof⟩
      have hcyc : 1 + 50 * (r + 1) + 1 + 1 + (50 * (k * (k + 1) / 2 - (r + 1) * (r + 1 + 1) / 2) + 3 * (rem'' + 1)) ≤
          50 * (k * (k + 1) / 2 - r * (r + 1) / 2) + 3 * (rem'' + 2) := by
        have hr_lt4 : r < 4 := by omega
        have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl | rfl <;> interval_cases r <;> omega
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hrf) hcyc,
        hpcf, hs0f, hs1f, hs2f, hs3f, ?_, ?_⟩
      · intro r' c' h1 h2 h3
        by_cases hreq : r'.val = r
        · have hre : r' = ⟨r, by omega⟩ := Fin.ext hreq
          have hslot := ScratchSlot.tri hlay (show r < 4 by omega) (show c'.val ≤ r by omega)
          have hlt_addr : triAddr s0 r c'.val + 24 < triAddr s0 (r + 1) 0 := by
            have := triIdx_succ_row r (by omega); unfold triAddr triIdx at *; omega
          rw [hre, read256Int_of_memEqOutside hmof hslot.hlt (Or.inl hlt_addr),
              read256Int_of_mem_eq (hm4.trans hm3)]
          exact hwf2 c' (Nat.zero_le _) (by rw [hre] at h2; exact h2)
        · exact hwf r' c' (by omega) h2 h3
      · exact (memEqOutside_widen hmo4 le_rfl htri_le).trans
          (memEqOutside_widen hmof (by
            have hr_lt4 : r < 4 := by omega
            unfold triAddr triIdx; interval_cases r <;> omega) le_rfl)

/-- Stage 1: Lower-triangle Gram matrix (`19..45`), `≤ 514` cycles. -/
theorem spec_gram {regions : MemoryRegions} {s : State} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf 19)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B)
    (hBnorm : ∀ i : Fin 4, i.val < k → normSq4 (B i) ≤ 2 ^ 37) :
    ∃ s', RunsWithin regions Prog.image s s' 514 ∧
      s'.pc = pcOf 46 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x19 = BitVec.ofNat 64 m ∧
      BasisInMem s' s0 B ∧
      TriInMem s' s0 k (gram B) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 448) := by
  rcases step_addi (regions := regions) (Prog.f_19 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_20 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hm20 : s2.mem = s.mem := hm2.trans hm1
  have ht5_2 : s2.getReg .x30 = BitVec.ofNat 64 (triAddr s0 0 0) := by
    rw [hfr2 .x30 (by decide), hrd1 (by decide), hs0, bv64_add_off _ 128 _ rfl]
    unfold triAddr triIdx Prog.OFF_M; congr 1
  rcases gram_r_loop hlay hk4 hBnorm k 0 (by omega) hk1 hpc2
    (by rw [hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr2 .x9 (by decide), hfr1 .x9 (by decide), hs1])
    (by rw [hfr2 .x18 (by decide), hfr1 .x18 (by decide), hs2])
    (by rw [hfr2 .x19 (by decide), hfr1 .x19 (by decide), hs3])
    (by rw [hrd2 (by decide), getReg_x0]; rfl) ht5_2
    (fun j row => by rw [getMem_of_mem_eq hm20]; exact hB j row)
    with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hwf, hmof⟩
  have hcyc : 2 + (50 * (k * (k + 1) / 2 - 0 * (0 + 1) / 2) + 3 * k) ≤ 514 := by
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hmof' : MemEqOutside s sf (s0 + 128) (s0 + 448) := by
    have h128 : triAddr s0 0 0 = s0 + 128 := by unfold triAddr triIdx Prog.OFF_M; omega
    rw [h128] at hmof
    exact (memEqOutside_of_mem_eq hm20).trans hmof
  exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hrf) hcyc,
    hpcf, hs0f, hs1f, hs2f, hs3f,
    basisInMem_of_memEqOutside hlay hB hmof' le_rfl,
    fun r c hcr hrk => hwf r c (Nat.zero_le _) hcr hrk, hmof'⟩

/-! ## Stage 2: In-Place Lower-Triangle Bareiss (indices `46..95`) -/

private theorem step_bar_cell {regions : MemoryRegions} {s : State} {s0 k outBase m p r c : Nat}
    {xpp xrc xrp xcp xpm1 : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hp : p < 3) (hpr : p < r) (hpc_lt : p < c) (hcr : c ≤ r) (hrk : r < k)
    (hpc : s.pc = pcOf 49)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 p)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 r)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 c)
    (hxpp : read256Int s (triAddr s0 p p) = xpp)
    (hxrc : read256Int s (triAddr s0 r c) = xrc)
    (hxrp : read256Int s (triAddr s0 r p) = xrp)
    (hxcp : read256Int s (triAddr s0 c p) = xcp)
    (hxpm1 : 1 ≤ p → read256Int s (triAddr s0 (p - 1) (p - 1)) = xpm1)
    (hm1 : -(2 ^ 255) ≤ xpp * xrc ∧ xpp * xrc < 2 ^ 255)
    (hm2 : -(2 ^ 255) ≤ xrp * xcp ∧ xrp * xcp < 2 ^ 255)
    (hdif : -(2 ^ 255) ≤ xpp * xrc - xrp * xcp ∧ xpp * xrc - xrp * xcp < 2 ^ 255)
    (hdiv_ok : 1 ≤ p → 1 ≤ xpm1 ∧ xpm1 < 2 ^ 128 ∧ (xpp * xrc - xrp * xcp).natAbs < 2 ^ 248) :
    ∃ s', RunsWithin regions Prog.image s s' (if p = 0 then 620 else 1364) ∧
      s'.pc = pcOf 89 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 p ∧
      s'.getReg .x21 = BitVec.ofNat 64 r ∧
      s'.getReg .x22 = BitVec.ofNat 64 c ∧
      read256Int s' (triAddr s0 r c) = (if p = 0 then xpp * xrc - xrp * xcp else Int.tdiv (xpp * xrc - xrp * xcp) xpm1) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 512) ∧
      (∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' ≠ r ∨ c' ≠ c) →
        read256Int s' (triAddr s0 r' c') = read256Int s (triAddr s0 r' c')) := by
  have hr_lt4 : r < 4 := by omega
  have hc4 : c < 4 := by omega
  have hp4 : p < 4 := by omega
  have hsl_pp := ScratchSlot.tri (r := p) (c := p) hlay hp4 le_rfl
  have hsl_rc := ScratchSlot.tri (r := r) (c := c) hlay hr_lt4 hcr
  have hsl_rp := ScratchSlot.tri (r := r) (c := p) hlay hr_lt4 (by omega)
  have hsl_cp := ScratchSlot.tri (r := c) (c := p) hlay hc4 (by omega)
  have hsl_t0 := ScratchSlot.tmp0 hlay
  have hsl_t1 := ScratchSlot.tmp1 hlay
  have ht0_lt := hsl_t0.hlt
  have ht1_lt := hsl_t1.hlt
  -- 49..52: s7 = triAddr s0 p p
  rcases step_addi (regions := regions) (Prog.f_49 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_50 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2s, hrd2, hfr2⟩
  rcases step_jal (regions := regions) (target := 223) (Prog.f_51 s2 hpc2) hpc2 (by decide) with ⟨s3, hr3, hpc3, hm3s, hrd3, hfr3⟩
  rcases spec_tri_ptr regions s3 s0 p p 52 hpc3
    (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs4, bv64_add_zero])
    (by rw [hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x20 (by decide), hs4, bv64_add_zero])
    (hrd3 (by decide)) (by decide) hp4 le_rfl with ⟨s4, hr4, hpc4, hm4s, ha0_4, hreg4⟩
  rcases step_addi (regions := regions) (Prog.f_52 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5s, hrd5, hfr5⟩
  have hm50 : s5.mem = s.mem := hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s)))
  have hs7_5 : s5.getReg .x23 = BitVec.ofNat 64 (triAddr s0 p p) := by rw [hrd5 (by decide), ha0_4, bv64_add_zero]
  have hp5 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg), s5.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hfr5 _ (by decide), hreg4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
  -- 53..56: s8 = triAddr s0 r c
  rcases step_addi (regions := regions) (Prog.f_53 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6s, hrd6, hfr6⟩
  rcases step_addi (regions := regions) (Prog.f_54 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7s, hrd7, hfr7⟩
  rcases step_jal (regions := regions) (target := 223) (Prog.f_55 s7 hpc7) hpc7 (by decide) with ⟨s8, hr8, hpc8, hm8s, hrd8, hfr8⟩
  rcases spec_tri_ptr regions s8 s0 r c 56 hpc8
    (by rw [hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hp5 .x8 (by decide), hs0])
    (by rw [hfr8 .x10 (by decide), hfr7 .x10 (by decide), hrd6 (by decide), hp5 .x21 (by decide), hs5, bv64_add_zero])
    (by rw [hfr8 .x11 (by decide), hrd7 (by decide), hfr6 .x22 (by decide), hp5 .x22 (by decide), hs6, bv64_add_zero])
    (hrd8 (by decide)) (by decide) hr_lt4 hcr with ⟨s9, hr9, hpc9, hm9s, ha0_9, hreg9⟩
  rcases step_addi (regions := regions) (Prog.f_56 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10s, hrd10, hfr10⟩
  have hm10_0 : s10.mem = s.mem := hm10s.trans (hm9s.trans (hm8s.trans (hm7s.trans (hm6s.trans hm50))))
  have hs8_10 : s10.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r c) := by rw [hrd10 (by decide), ha0_9, bv64_add_zero]
  have hs7_10 : s10.getReg .x23 = BitVec.ofNat 64 (triAddr s0 p p) := by
    rw [hfr10 .x23 (by decide), hreg9 .x23 (by decide), hfr8 .x23 (by decide), hfr7 .x23 (by decide), hfr6 .x23 (by decide), hs7_5]
  have hp10 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg), s10.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hfr10 _ (by decide), hreg9 _ (by decide), hfr8 _ (by decide), hfr7 _ (by decide), hfr6 _ (by decide), hp5 _ (by decide)]
  -- 57..60: TMP0 = M[p][p] * M[r][c]
  rcases step_addi (regions := regions) (Prog.f_57 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11s, hrd11, hfr11⟩
  rcases step_addi (regions := regions) (Prog.f_58 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12s, hrd12, hfr12⟩
  rcases step_addi (regions := regions) (Prog.f_59 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13s, hrd13, hfr13⟩
  rcases step_jal (regions := regions) (target := 282) (Prog.f_60 s13 hpc13) hpc13 (by decide) with ⟨s14, hr14, hpc14, hm14s, hrd14, hfr14⟩
  have hm14_0 : s14.mem = s.mem := hm14s.trans (hm13s.trans (hm12s.trans (hm11s.trans hm10_0)))
  rcases spec_i256_mul regions s14 (s0 + Prog.OFF_TMP0) (triAddr s0 p p) (triAddr s0 r c) 61 hpc14
    (by rw [hfr14 .x10 (by decide), hfr13 .x10 (by decide), hfr12 .x10 (by decide), hrd11 (by decide), hp10 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
    (by rw [hfr14 .x11 (by decide), hfr13 .x11 (by decide), hrd12 (by decide), hfr11 .x23 (by decide), hs7_10, bv64_add_zero])
    (by rw [hfr14 .x12 (by decide), hrd13 (by decide), hfr12 .x24 (by decide), hfr11 .x24 (by decide), hs8_10, bv64_add_zero])
    (hrd14 (by decide)) (by decide) hsl_t0 hsl_pp hsl_rc
    (Or.inr (triAddr_lt_tmp0 (r := p) (c := p) hp4 le_rfl)) (Or.inr (triAddr_lt_tmp0 (r := r) (c := c) hr_lt4 hcr))
    with ⟨s15, hr15, hpc15, hmul1_bv, hmo15, hcs15⟩
  have htmp0_15 : read256Int s15 (s0 + Prog.OFF_TMP0) = xpp * xrc :=
    read256Int_mul (by rw [read256Int_of_mem_eq hm14_0]; exact hxpp) (by rw [read256Int_of_mem_eq hm14_0]; exact hxrc) hmul1_bv hm1.1 hm1.2
  have hmo15_0 : MemEqOutside s s15 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0 + 32) :=
    (memEqOutside_of_mem_eq hm14_0).trans hmo15
  have hs8_15 : s15.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r c) := by
    rw [hcs15 .x24 (by decide), hfr14 .x24 (by decide), hfr13 .x24 (by decide), hfr12 .x24 (by decide), hfr11 .x24 (by decide), hs8_10]
  have hp15 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg), s15.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hcs15 _ (by decide), hfr14 _ (by decide), hfr13 _ (by decide), hfr12 _ (by decide), hfr11 _ (by decide), hp10 _ (by decide)]
  -- 61..64: s9 = triAddr s0 r p
  rcases step_addi (regions := regions) (Prog.f_61 s15 hpc15) hpc15 with ⟨s16, hr16, hpc16, hm16s, hrd16, hfr16⟩
  rcases step_addi (regions := regions) (Prog.f_62 s16 hpc16) hpc16 with ⟨s17, hr17, hpc17, hm17s, hrd17, hfr17⟩
  rcases step_jal (regions := regions) (target := 223) (Prog.f_63 s17 hpc17) hpc17 (by decide) with ⟨s18, hr18, hpc18, hm18s, hrd18, hfr18⟩
  rcases spec_tri_ptr regions s18 s0 r p 64 hpc18
    (by rw [hfr18 .x8 (by decide), hfr17 .x8 (by decide), hfr16 .x8 (by decide), hp15 .x8 (by decide), hs0])
    (by rw [hfr18 .x10 (by decide), hfr17 .x10 (by decide), hrd16 (by decide), hp15 .x21 (by decide), hs5, bv64_add_zero])
    (by rw [hfr18 .x11 (by decide), hrd17 (by decide), hfr16 .x20 (by decide), hp15 .x20 (by decide), hs4, bv64_add_zero])
    (hrd18 (by decide)) (by decide) hr_lt4 (by omega) with ⟨s19, hr19, hpc19, hm19s, ha0_19, hreg19⟩
  rcases step_addi (regions := regions) (Prog.f_64 s19 hpc19) hpc19 with ⟨s20, hr20, hpc20, hm20s, hrd20, hfr20⟩
  have hm20_15 : s20.mem = s15.mem := hm20s.trans (hm19s.trans (hm18s.trans (hm17s.trans hm16s)))
  have hs9_20 : s20.getReg .x25 = BitVec.ofNat 64 (triAddr s0 r p) := by rw [hrd20 (by decide), ha0_19, bv64_add_zero]
  have hs8_20 : s20.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r c) := by
    rw [hfr20 .x24 (by decide), hreg19 .x24 (by decide), hfr18 .x24 (by decide), hfr17 .x24 (by decide), hfr16 .x24 (by decide), hs8_15]
  have hp20 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg), s20.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hfr20 _ (by decide), hreg19 _ (by decide), hfr18 _ (by decide), hfr17 _ (by decide), hfr16 _ (by decide), hp15 _ (by decide)]
  -- 65..68: a2 = triAddr s0 c p
  rcases step_addi (regions := regions) (Prog.f_65 s20 hpc20) hpc20 with ⟨s21, hr21, hpc21, hm21s, hrd21, hfr21⟩
  rcases step_addi (regions := regions) (Prog.f_66 s21 hpc21) hpc21 with ⟨s22, hr22, hpc22, hm22s, hrd22, hfr22⟩
  rcases step_jal (regions := regions) (target := 223) (Prog.f_67 s22 hpc22) hpc22 (by decide) with ⟨s23, hr23, hpc23, hm23s, hrd23, hfr23⟩
  rcases spec_tri_ptr regions s23 s0 c p 68 hpc23
    (by rw [hfr23 .x8 (by decide), hfr22 .x8 (by decide), hfr21 .x8 (by decide), hp20 .x8 (by decide), hs0])
    (by rw [hfr23 .x10 (by decide), hfr22 .x10 (by decide), hrd21 (by decide), hp20 .x22 (by decide), hs6, bv64_add_zero])
    (by rw [hfr23 .x11 (by decide), hrd22 (by decide), hfr21 .x20 (by decide), hp20 .x20 (by decide), hs4, bv64_add_zero])
    (hrd23 (by decide)) (by decide) hc4 (by omega) with ⟨s24, hr24, hpc24, hm24s, ha0_24, hreg24⟩
  rcases step_addi (regions := regions) (Prog.f_68 s24 hpc24) hpc24 with ⟨s25, hr25, hpc25, hm25s, hrd25, hfr25⟩
  -- 69..71: TMP1 = M[r][p] * M[c][p]
  rcases step_addi (regions := regions) (Prog.f_69 s25 hpc25) hpc25 with ⟨s26, hr26, hpc26, hm26s, hrd26, hfr26⟩
  rcases step_addi (regions := regions) (Prog.f_70 s26 hpc26) hpc26 with ⟨s27, hr27, hpc27, hm27s, hrd27, hfr27⟩
  rcases step_jal (regions := regions) (target := 282) (Prog.f_71 s27 hpc27) hpc27 (by decide) with ⟨s28, hr28, hpc28, hm28s, hrd28, hfr28⟩
  have hm28_15 : s28.mem = s15.mem :=
    hm28s.trans (hm27s.trans (hm26s.trans (hm25s.trans (hm24s.trans (hm23s.trans (hm22s.trans (hm21s.trans hm20_15)))))))
  rcases spec_i256_mul regions s28 (s0 + Prog.OFF_TMP1) (triAddr s0 r p) (triAddr s0 c p) 72 hpc28
    (by rw [hfr28 .x10 (by decide), hfr27 .x10 (by decide), hrd26 (by decide), hfr25 .x8 (by decide), hreg24 .x8 (by decide), hfr23 .x8 (by decide), hfr22 .x8 (by decide), hfr21 .x8 (by decide), hp20 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
    (by rw [hfr28 .x11 (by decide), hrd27 (by decide), hfr26 .x25 (by decide), hfr25 .x25 (by decide), hreg24 .x25 (by decide), hfr23 .x25 (by decide), hfr22 .x25 (by decide), hfr21 .x25 (by decide), hs9_20, bv64_add_zero])
    (by rw [hfr28 .x12 (by decide), hfr27 .x12 (by decide), hfr26 .x12 (by decide), hrd25 (by decide), ha0_24, bv64_add_zero])
    (hrd28 (by decide)) (by decide) hsl_t1 hsl_rp hsl_cp
    (Or.inr (triAddr_lt_tmp1 (r := r) (c := p) hr_lt4 (by omega))) (Or.inr (triAddr_lt_tmp1 (r := c) (c := p) hc4 (by omega)))
    with ⟨s29, hr29, hpc29, hmul2_bv, hmo29, hcs29⟩
  have hrp_28 : read256Int s28 (triAddr s0 r p) = xrp := by
    rw [read256Int_of_mem_eq hm28_15, read256Int_of_memEqOutside hmo15_0 hsl_rp.hlt (Or.inl (by
      have := triAddr_lt_tmp0 (s0 := s0) (r := r) (c := p) hr_lt4 (show p ≤ r by omega); omega))]
    exact hxrp
  have hcp_28 : read256Int s28 (triAddr s0 c p) = xcp := by
    rw [read256Int_of_mem_eq hm28_15, read256Int_of_memEqOutside hmo15_0 hsl_cp.hlt (Or.inl (by
      have := triAddr_lt_tmp0 (s0 := s0) (r := c) (c := p) hc4 (show p ≤ c by omega); omega))]
    exact hxcp
  have htmp1_29 : read256Int s29 (s0 + Prog.OFF_TMP1) = xrp * xcp :=
    read256Int_mul hrp_28 hcp_28 hmul2_bv hm2.1 hm2.2
  have htmp0_29 : read256Int s29 (s0 + Prog.OFF_TMP0) = xpp * xrc := by
    rw [read256Int_of_memEqOutside hmo29 ht0_lt (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)),
        read256Int_of_mem_eq hm28_15]
    exact htmp0_15
  have hmo29_0 : MemEqOutside s s29 (s0 + 448) (s0 + 512) := by
    have h1 : MemEqOutside s s28 (s0 + 448) (s0 + 512) :=
      memEqOutside_widen (hmo15_0.trans (memEqOutside_of_mem_eq hm28_15)) (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)
    exact h1.trans (memEqOutside_widen hmo29 (by unfold Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega))
  have hs8_29 : s29.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r c) := by
    rw [hcs29 .x24 (by decide), hfr28 .x24 (by decide), hfr27 .x24 (by decide), hfr26 .x24 (by decide),
        hfr25 .x24 (by decide), hreg24 .x24 (by decide), hfr23 .x24 (by decide), hfr22 .x24 (by decide), hfr21 .x24 (by decide), hs8_20]
  have hp29 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg), s29.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hcs29 _ (by decide), hfr28 _ (by decide), hfr27 _ (by decide), hfr26 _ (by decide),
          hfr25 _ (by decide), hreg24 _ (by decide), hfr23 _ (by decide), hfr22 _ (by decide), hfr21 _ (by decide), hp20 _ (by decide)]
  have hrun29 : RunsWithin regions Prog.image s s29 559 :=
    RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14) hr15) hr16) hr17) hr18) hr19) hr20) hr21) hr22) hr23) hr24) hr25) hr26) hr27) hr28) hr29) (by decide)
  -- 72: bne s4, zero, 78
  by_cases hp0 : p = 0
  · subst hp0
    rcases step_bne_false (regions := regions) (Prog.f_72 s29 hpc29) hpc29
      (by rw [hp29 .x20 (by decide), hs4, getReg_x0]) with ⟨s30, hr30, hpc30, hm30s, hreg30⟩
    rcases step_addi (regions := regions) (Prog.f_73 s30 hpc30) hpc30 with ⟨s31, hr31, hpc31, hm31s, hrd31, hfr31⟩
    rcases step_addi (regions := regions) (Prog.f_74 s31 hpc31) hpc31 with ⟨s32, hr32, hpc32, hm32s, hrd32, hfr32⟩
    rcases step_addi (regions := regions) (Prog.f_75 s32 hpc32) hpc32 with ⟨s33, hr33, hpc33, hm33s, hrd33, hfr33⟩
    rcases step_jal (regions := regions) (target := 247) (Prog.f_76 s33 hpc33) hpc33 (by decide) with ⟨s34, hr34, hpc34, hm34s, hrd34, hfr34⟩
    have hm34_29 : s34.mem = s29.mem := hm34s.trans (hm33s.trans (hm32s.trans (hm31s.trans hm30s)))
    rcases spec_i256_sub regions s34 (triAddr s0 r c) (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP1) 77 hpc34
      (by rw [hfr34 .x10 (by decide), hfr33 .x10 (by decide), hfr32 .x10 (by decide), hrd31 (by decide), hreg30, hs8_29, bv64_add_zero])
      (by rw [hfr34 .x11 (by decide), hfr33 .x11 (by decide), hrd32 (by decide), hfr31 .x8 (by decide), hreg30, hp29 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfr34 .x12 (by decide), hrd33 (by decide), hfr32 .x8 (by decide), hfr31 .x8 (by decide), hreg30, hp29 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
      (hrd34 (by decide)) (by decide) hsl_rc hsl_t0 hsl_t1
      (Or.inr (Or.inl (triAddr_lt_tmp0 (r := r) (c := c) hr_lt4 hcr))) (Or.inr (Or.inl (triAddr_lt_tmp1 (r := r) (c := c) hr_lt4 hcr)))
      with ⟨s35, hr35, hpc35, hsub_bv, hmo35, hcs35⟩
    rcases step_jal (regions := regions) (target := 89) (Prog.f_77 s35 hpc35) hpc35 (by decide) with ⟨sf, hrf, hpcf, hmf, _, hfrf⟩
    have hval_sf : read256Int sf (triAddr s0 r c) = xpp * xrc - xrp * xcp := by
      rw [read256Int_of_mem_eq hmf]
      exact read256Int_sub (by rw [read256Int_of_mem_eq hm34_29]; exact htmp0_29)
        (by rw [read256Int_of_mem_eq hm34_29]; exact htmp1_29) hsub_bv hdif.1 hdif.2
    have hmo35_f : MemEqOutside s29 sf (triAddr s0 r c) (triAddr s0 r c + 32) :=
      (memEqOutside_of_mem_eq hm34_29).trans (hmo35.trans (memEqOutside_of_mem_eq hmf))
    have hpf : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg), sf.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfrf _ (by decide), hcs35 _ (by decide), hfr34 _ (by decide), hfr33 _ (by decide),
            hfr32 _ (by decide), hfr31 _ (by decide), hreg30, hp29 _ (by decide)]
    refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun29 hr30) hr31) hr32) hr33) hr34) hr35) hrf) (by decide),
      hpcf, (hpf .x8 (by decide)).trans hs0, (hpf .x9 (by decide)).trans hs1, (hpf .x18 (by decide)).trans hs2,
      (hpf .x19 (by decide)).trans hs3, (hpf .x20 (by decide)).trans hs4, (hpf .x21 (by decide)).trans hs5,
      (hpf .x22 (by decide)).trans hs6, by simpa using hval_sf, ?_, ?_⟩
    · exact (memEqOutside_widen hmo29_0 (by omega) le_rfl).trans
        (memEqOutside_widen hmo35_f triAddr_ge_offM (by
          have := triAddr_lt_tmp0 (s0 := s0) (r := r) (c := c) hr_lt4 hcr; unfold Prog.OFF_TMP0 at this; omega))
    · intro r' c' hr' hc' hne
      have hsl' := ScratchSlot.tri (r := r') (c := c') hlay hr' hc'
      rw [read256Int_of_memEqOutside hmo35_f hsl'.hlt (triAddr_disj hr' hc' hr_lt4 hcr hne),
          read256Int_of_memEqOutside hmo29_0 hsl'.hlt (Or.inl (by
            have := triAddr_lt_tmp0 (s0 := s0) (r := r') (c := c') hr' hc'; unfold Prog.OFF_TMP0 at this; omega))]
  · have hp1 : 1 ≤ p := by omega
    have hne0 : s29.getReg .x20 ≠ s29.getReg .x0 := by
      rw [hp29 .x20 (by decide), hs4, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) hp0
    rcases step_bne_true (regions := regions) (target := 78) (Prog.f_72 s29 hpc29) hpc29 hne0 (by decide)
      with ⟨s30, hr30, hpc30, hm30s, hreg30⟩
    -- 78..81: TMP0 = TMP0 - TMP1
    rcases step_addi (regions := regions) (Prog.f_78 s30 hpc30) hpc30 with ⟨s31, hr31, hpc31, hm31s, hrd31, hfr31⟩
    rcases step_addi (regions := regions) (Prog.f_79 s31 hpc31) hpc31 with ⟨s32, hr32, hpc32, hm32s, hrd32, hfr32⟩
    rcases step_addi (regions := regions) (Prog.f_80 s32 hpc32) hpc32 with ⟨s33, hr33, hpc33, hm33s, hrd33, hfr33⟩
    rcases step_jal (regions := regions) (target := 247) (Prog.f_81 s33 hpc33) hpc33 (by decide) with ⟨s34, hr34, hpc34, hm34s, hrd34, hfr34⟩
    have hm34_29 : s34.mem = s29.mem := hm34s.trans (hm33s.trans (hm32s.trans (hm31s.trans hm30s)))
    rcases spec_i256_sub regions s34 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP1) 82 hpc34
      (by rw [hfr34 .x10 (by decide), hfr33 .x10 (by decide), hfr32 .x10 (by decide), hrd31 (by decide), hreg30, hp29 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfr34 .x11 (by decide), hfr33 .x11 (by decide), hrd32 (by decide), hfr31 .x8 (by decide), hreg30, hp29 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfr34 .x12 (by decide), hrd33 (by decide), hfr32 .x8 (by decide), hfr31 .x8 (by decide), hreg30, hp29 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
      (hrd34 (by decide)) (by decide) hsl_t0 hsl_t0 hsl_t1
      (Or.inl rfl) (Or.inr (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)))
      with ⟨s35, hr35, hpc35, hsub_bv, hmo35, hcs35⟩
    have htmp0_35 : read256Int s35 (s0 + Prog.OFF_TMP0) = xpp * xrc - xrp * xcp :=
      read256Int_sub (by rw [read256Int_of_mem_eq hm34_29]; exact htmp0_29)
        (by rw [read256Int_of_mem_eq hm34_29]; exact htmp1_29) hsub_bv hdif.1 hdif.2
    have hmo35_0 : MemEqOutside s s35 (s0 + 448) (s0 + 512) :=
      hmo29_0.trans ((memEqOutside_of_mem_eq hm34_29).trans
        (memEqOutside_widen hmo35 (by unfold Prog.OFF_TMP0; omega) (by unfold Prog.OFF_TMP0; omega)))
    have hp35 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] : List Reg), s35.getReg reg = s29.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hcs35 _ (by decide), hfr34 _ (by decide), hfr33 _ (by decide), hfr32 _ (by decide), hfr31 _ (by decide), hreg30]
    -- 82..88: a2 = triAddr s0 (p-1) (p-1), div_exact
    have hp_eq : p = (p - 1) + 1 := by omega
    rcases step_addi (regions := regions) (Prog.f_82 s35 hpc35) hpc35 with ⟨s36, hr36, hpc36, hm36s, hrd36, hfr36⟩
    rcases step_addi (regions := regions) (Prog.f_83 s36 hpc36) hpc36 with ⟨s37, hr37, hpc37, hm37s, hrd37, hfr37⟩
    rcases step_jal (regions := regions) (target := 223) (Prog.f_84 s37 hpc37) hpc37 (by decide) with ⟨s38, hr38, hpc38, hm38s, hrd38, hfr38⟩
    have ha0_38 : s38.getReg .x10 = BitVec.ofNat 64 (p - 1) := by
      rw [hfr38 .x10 (by decide), hfr37 .x10 (by decide), hrd36 (by decide), hp35 .x20 (by decide), hp29 .x20 (by decide), hs4]
      conv_lhs => rw [hp_eq]
      exact bv64_add_neg1 (p - 1)
    have ha1_38 : s38.getReg .x11 = BitVec.ofNat 64 (p - 1) := by
      rw [hfr38 .x11 (by decide), hrd37 (by decide), hfr36 .x20 (by decide), hp35 .x20 (by decide), hp29 .x20 (by decide), hs4]
      conv_lhs => rw [hp_eq]
      exact bv64_add_neg1 (p - 1)
    rcases spec_tri_ptr regions s38 s0 (p - 1) (p - 1) 85 hpc38
      (by rw [hfr38 .x8 (by decide), hfr37 .x8 (by decide), hfr36 .x8 (by decide), hp35 .x8 (by decide), hp29 .x8 (by decide), hs0])
      ha0_38 ha1_38 (hrd38 (by decide)) (by decide) (by omega) le_rfl
      with ⟨s39, hr39, hpc39, hm39s, ha0_39, hreg39⟩
    rcases step_addi (regions := regions) (Prog.f_85 s39 hpc39) hpc39 with ⟨s40, hr40, hpc40, hm40s, hrd40, hfr40⟩
    rcases step_addi (regions := regions) (Prog.f_86 s40 hpc40) hpc40 with ⟨s41, hr41, hpc41, hm41s, hrd41, hfr41⟩
    rcases step_addi (regions := regions) (Prog.f_87 s41 hpc41) hpc41 with ⟨s42, hr42, hpc42, hm42s, hrd42, hfr42⟩
    rcases step_jal (regions := regions) (target := 451) (Prog.f_88 s42 hpc42) hpc42 (by decide) with ⟨s43, hr43, hpc43, hm43s, hrd43, hfr43⟩
    have hm43_35 : s43.mem = s35.mem :=
      hm43s.trans (hm42s.trans (hm41s.trans (hm40s.trans (hm39s.trans (hm38s.trans (hm37s.trans hm36s))))))
    have hsl_pm1 := ScratchSlot.tri (r := p - 1) (c := p - 1) hlay (show p - 1 < 4 by omega) le_rfl
    have hpm1_43 : read256Int s43 (triAddr s0 (p - 1) (p - 1)) = xpm1 := by
      rw [read256Int_of_mem_eq hm43_35, read256Int_of_memEqOutside hmo35_0 hsl_pm1.hlt (Or.inl (by
        have := triAddr_lt_tmp0 (s0 := s0) (r := p - 1) (c := p - 1) (show p - 1 < 4 by omega) le_rfl
        unfold Prog.OFF_TMP0 at this; omega))]
      exact hxpm1 hp1
    have htmp0_43 : read256Int s43 (s0 + Prog.OFF_TMP0) = xpp * xrc - xrp * xcp := by
      rw [read256Int_of_mem_eq hm43_35]; exact htmp0_35
    have hdk := hdiv_ok hp1
    rcases spec_i256_div_exact regions s43 (triAddr s0 r c) (s0 + Prog.OFF_TMP0) (triAddr s0 (p - 1) (p - 1)) 89 hpc43
      (by rw [hfr43 .x10 (by decide), hfr42 .x10 (by decide), hrd41 (by decide), hfr40 .x24 (by decide), hreg39 .x24 (by decide), hfr38 .x24 (by decide), hfr37 .x24 (by decide), hfr36 .x24 (by decide), hp35 .x24 (by decide), hs8_29, bv64_add_zero])
      (by rw [hfr43 .x11 (by decide), hrd42 (by decide), hfr41 .x8 (by decide), hfr40 .x8 (by decide), hreg39 .x8 (by decide), hfr38 .x8 (by decide), hfr37 .x8 (by decide), hfr36 .x8 (by decide), hp35 .x8 (by decide), hp29 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfr43 .x12 (by decide), hfr42 .x12 (by decide), hfr41 .x12 (by decide), hrd40 (by decide), ha0_39, bv64_add_zero])
      (hrd43 (by decide)) (by decide) hsl_rc hsl_t0 hsl_pm1
      (by rw [hpm1_43]; exact hdk.1) (by rw [hpm1_43]; exact hdk.2.1) (by rw [htmp0_43]; exact hdk.2.2)
      with ⟨sf, hrf, hpcf, hdiv_val, hmo_f, hps09⟩
    rw [htmp0_43, hpm1_43] at hdiv_val
    have hrf' : RunsWithin regions Prog.image s43 sf 729 := by
      split_ifs at hrf <;> exact RunsWithin.mono hrf (by omega)
    have hrun_all : RunsWithin regions Prog.image s sf (if p = 0 then 620 else 1364) := by
      rw [if_neg hp0]
      exact RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun29 hr30) hr31) hr32) hr33) hr34) hr35) hr36) hr37) hr38) hr39) hr40) hr41) hr42) hr43) hrf') (by decide)
    have hpf : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22] : List Reg), sf.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hps09 _ (by decide), hfr43 _ (by decide), hfr42 _ (by decide), hfr41 _ (by decide),
            hfr40 _ (by decide), hreg39 _ (by decide), hfr38 _ (by decide), hfr37 _ (by decide),
            hfr36 _ (by decide), hp35 _ (by decide), hp29 _ (by decide)]
    have hmo35_f : MemEqOutside s35 sf (triAddr s0 r c) (triAddr s0 r c + 32) :=
      (memEqOutside_of_mem_eq hm43_35).trans hmo_f
    refine ⟨sf, hrun_all, hpcf,
      (hpf .x8 (by decide)).trans hs0, (hpf .x9 (by decide)).trans hs1, (hpf .x18 (by decide)).trans hs2,
      (hpf .x19 (by decide)).trans hs3, (hpf .x20 (by decide)).trans hs4, (hpf .x21 (by decide)).trans hs5,
      (hpf .x22 (by decide)).trans hs6, by rw [if_neg hp0]; exact hdiv_val, ?_, ?_⟩
    · exact (memEqOutside_widen hmo35_0 (by omega) le_rfl).trans
        (memEqOutside_widen hmo35_f triAddr_ge_offM (by
          have := triAddr_lt_tmp0 (s0 := s0) (r := r) (c := c) hr_lt4 hcr; unfold Prog.OFF_TMP0 at this; omega))
    · intro r' c' hr' hc' hne
      have hsl' := ScratchSlot.tri (r := r') (c := c') hlay hr' hc'
      rw [read256Int_of_memEqOutside hmo35_f hsl'.hlt (triAddr_disj hr' hc' hr_lt4 hcr hne),
          read256Int_of_memEqOutside hmo35_0 hsl'.hlt (Or.inl (by
            have := triAddr_lt_tmp0 (s0 := s0) (r := r') (c := c') hr' hc'; unfold Prog.OFF_TMP0 at this; omega))]

/-- Row loop `bar_c` (`49..90`): updates `M[r][c..r]` for fixed `(p, r)` using `src` → `dst`. -/
private theorem bar_c_loop {regions : MemoryRegions} {s0 k outBase m p r : Nat}
    {src dst : Fin 4 → Fin 4 → Int} {xpm1 : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hp : p < 3) (hpr : p < r) (hrk : r < k)
    (hstep_eq : ∀ c' : Fin 4, p < c'.val → c'.val ≤ r →
      (if p = 0 then src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩
       else Int.tdiv (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩) xpm1)
      = dst ⟨r, by omega⟩ c')
    (hstep_b : ∀ c' : Fin 4, p < c'.val → c'.val ≤ r →
      (-(2 ^ 255) ≤ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' ∧ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ ∧ src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ ∧
        src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ < 2 ^ 255) ∧
      (1 ≤ p → 1 ≤ xpm1 ∧ xpm1 < 2 ^ 128 ∧
        (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩).natAbs < 2 ^ 248))
    (rem : Nat) :
    ∀ {s : State} (c : Nat),
      p < c → c + rem = r + 1 → 1 ≤ rem →
      s.pc = pcOf 49 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 p →
      s.getReg .x21 = BitVec.ofNat 64 r →
      s.getReg .x22 = BitVec.ofNat 64 c →
      read256Int s (triAddr s0 p p) = src ⟨p, by omega⟩ ⟨p, by omega⟩ →
      read256Int s (triAddr s0 r p) = src ⟨r, by omega⟩ ⟨p, by omega⟩ →
      (1 ≤ p → read256Int s (triAddr s0 (p - 1) (p - 1)) = xpm1) →
      (∀ c' : Fin 4, c ≤ c'.val → c'.val ≤ r → read256Int s (triAddr s0 c'.val p) = src c' ⟨p, by omega⟩) →
      (∀ c' : Fin 4, c ≤ c'.val → c'.val ≤ r → read256Int s (triAddr s0 r c'.val) = src ⟨r, by omega⟩ c') →
      ∃ s', RunsWithin regions Prog.image s s' ((if p = 0 then 622 else 1366) * rem) ∧
        s'.pc = pcOf 91 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x19 = BitVec.ofNat 64 m ∧
        s'.getReg .x20 = BitVec.ofNat 64 p ∧
        s'.getReg .x21 = BitVec.ofNat 64 r ∧
        MemEqOutside s s' (s0 + 128) (s0 + 512) ∧
        (∀ c' : Fin 4, c ≤ c'.val → c'.val ≤ r → read256Int s' (triAddr s0 r c'.val) = dst ⟨r, by omega⟩ c') ∧
        (∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' ≠ r ∨ c' < c) →
          read256Int s' (triAddr s0 r' c') = read256Int s (triAddr s0 r' c')) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro s c hpc_gt hcr _ hpc hs0 hs1 hs2 hs3 hs4 hs5 hs6 hpp hrp hpm1 hcp_all hrc_all
    have hcr_le : c ≤ r := by omega
    have hbd := hstep_b ⟨c, by omega⟩ hpc_gt hcr_le
    rcases step_bar_cell hlay hk4 hp hpr hpc_gt hcr_le hrk hpc hs0 hs1 hs2 hs3 hs4 hs5 hs6
      hpp (hrc_all ⟨c, by omega⟩ le_rfl hcr_le) hrp (hcp_all ⟨c, by omega⟩ le_rfl hcr_le) hpm1
      hbd.1 hbd.2.1 hbd.2.2.1 hbd.2.2.2
      with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hs5_1, hs6_1, hval1, hmo1, hkeep1⟩
    rw [hstep_eq ⟨c, by omega⟩ hpc_gt hcr_le] at hval1
    -- 89: addi s6, s6, 1; 90: bge s5, s6, 49
    rcases step_addi (regions := regions) (Prog.f_89 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hs6_2 : s2.getReg .x22 = BitVec.ofNat 64 (c + 1) := by rw [hrd2 (by decide), hs6_1, bv64_add_one]
    have hs5_2 : s2.getReg .x21 = BitVec.ofNat 64 r := by rw [hfr2 .x21 (by decide), hs5_1]
    cases rem' with
    | zero =>
      have hceq : c = r := by omega
      have hlt_bv : BitVec.slt (s2.getReg .x21) (s2.getReg .x22) = true := by
        rw [hs5_2, hs6_2, bv64_slt_ofNat_iff r (c + 1) (by omega) (by omega)]; simp [hceq]
      rcases step_bge_false (regions := regions) (Prog.f_90 s2 hpc2) hpc2 hlt_bv with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hcyc : (if p = 0 then 620 else 1364) + 1 + 1 ≤ (if p = 0 then 622 else 1366) * 1 := by split_ifs <;> omega
      refine ⟨s3, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hcyc, hpc3,
        by rw [hreg3, hfr2 .x8 (by decide), hs0_1], by rw [hreg3, hfr2 .x9 (by decide), hs1_1],
        by rw [hreg3, hfr2 .x18 (by decide), hs2_1], by rw [hreg3, hfr2 .x19 (by decide), hs3_1],
        by rw [hreg3, hfr2 .x20 (by decide), hs4_1], by rw [hreg3, hs5_2],
        hmo1.trans (memEqOutside_of_mem_eq (hm3.trans hm2)), ?_, ?_⟩
      · intro c' h1 h2
        have hce : c' = ⟨c, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hce, read256Int_of_mem_eq (hm3.trans hm2)]; exact hval1
      · intro r' c' hr' hc' hne
        rw [read256Int_of_mem_eq (hm3.trans hm2)]
        exact hkeep1 r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
    | succ rem'' =>
      have hge_bv : BitVec.slt (s2.getReg .x21) (s2.getReg .x22) = false := by
        rw [hs5_2, hs6_2, bv64_slt_ofNat_iff r (c + 1) (by omega) (by omega)]; simp [show ¬(r < c + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 49) (Prog.f_90 s2 hpc2) hpc2 hge_bv (by decide)
        with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hkeep3 : ∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' ≠ r ∨ c' ≠ c) →
          read256Int s3 (triAddr s0 r' c') = read256Int s (triAddr s0 r' c') :=
        fun r' c' hr' hc' hne => (read256Int_of_mem_eq (hm3.trans hm2)).trans (hkeep1 r' c' hr' hc' hne)
      rcases ih (c + 1) (by omega) (by omega) (by omega) hpc3
        (by rw [hreg3, hfr2 .x8 (by decide), hs0_1]) (by rw [hreg3, hfr2 .x9 (by decide), hs1_1])
        (by rw [hreg3, hfr2 .x18 (by decide), hs2_1]) (by rw [hreg3, hfr2 .x19 (by decide), hs3_1])
        (by rw [hreg3, hfr2 .x20 (by decide), hs4_1]) (by rw [hreg3, hs5_2]) (by rw [hreg3, hs6_2])
        ((hkeep3 p p (by omega) le_rfl (Or.inl (by omega))).trans hpp)
        ((hkeep3 r p (by omega) (by omega) (Or.inr (by omega))).trans hrp)
        (fun hp1 => (hkeep3 (p - 1) (p - 1) (by omega) le_rfl (Or.inl (by omega))).trans (hpm1 hp1))
        (fun c' h1 h2 => (hkeep3 c'.val p c'.isLt (by omega) (Or.inr (by omega))).trans (hcp_all c' (by omega) h2))
        (fun c' h1 h2 => (hkeep3 r c'.val (by omega) h2 (Or.inr (by omega))).trans (hrc_all c' (by omega) h2))
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hs5f, hmof, hwf, hkeepf⟩
      have hcyc : (if p = 0 then 620 else 1364) + 1 + 1 + (if p = 0 then 622 else 1366) * (rem'' + 1) ≤
          (if p = 0 then 622 else 1366) * (rem'' + 2) := by
        split_ifs <;> omega
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hrf) hcyc,
        hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hs5f,
        hmo1.trans ((memEqOutside_of_mem_eq (hm3.trans hm2)).trans hmof), ?_, ?_⟩
      · intro c' h1 h2
        by_cases hceq : c'.val = c
        · have hce : c' = ⟨c, by omega⟩ := Fin.ext hceq
          rw [hce, hkeepf r c (by omega) hcr_le (Or.inr (by omega)), read256Int_of_mem_eq (hm3.trans hm2)]
          exact hval1
        · exact hwf c' (by omega) h2
      · intro r' c' hr' hc' hne
        rw [hkeepf r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))]
        exact hkeep3 r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))

/-- Outer row loop `bar_r` (`48..92`): updates all `(r', c')` with `r ≤ r' < k, p < c' ≤ r'`. -/
private theorem bar_r_loop {regions : MemoryRegions} {s0 k outBase m p : Nat}
    {src dst : Fin 4 → Fin 4 → Int} {xpm1 : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hp : p < 3)
    (hstep_eq : ∀ r' c' : Fin 4, p < c'.val → c'.val ≤ r'.val → r'.val < k →
      (if p = 0 then src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩
       else Int.tdiv (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩) xpm1)
      = dst r' c')
    (hstep_b : ∀ r' c' : Fin 4, p < c'.val → c'.val ≤ r'.val → r'.val < k →
      (-(2 ^ 255) ≤ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' ∧ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ ∧ src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ ∧
        src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ < 2 ^ 255) ∧
      (1 ≤ p → 1 ≤ xpm1 ∧ xpm1 < 2 ^ 128 ∧
        (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩).natAbs < 2 ^ 248))
    (rem : Nat) :
    ∀ {s : State} (r : Nat),
      p < r → r + rem = k → 1 ≤ rem →
      s.pc = pcOf 48 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 p →
      s.getReg .x21 = BitVec.ofNat 64 r →
      read256Int s (triAddr s0 p p) = src ⟨p, by omega⟩ ⟨p, by omega⟩ →
      (1 ≤ p → read256Int s (triAddr s0 (p - 1) (p - 1)) = xpm1) →
      (∀ r' : Fin 4, p < r'.val → r'.val < k → read256Int s (triAddr s0 r'.val p) = src r' ⟨p, by omega⟩) →
      (∀ r' c' : Fin 4, r ≤ r'.val → p < c'.val → c'.val ≤ r'.val → r'.val < k →
        read256Int s (triAddr s0 r'.val c'.val) = src r' c') →
      ∃ s', RunsWithin regions Prog.image s s' ((if p = 0 then 622 else 1366) * ((k - p - 1) * (k - p) / 2 - (r - p - 1) * (r - p) / 2) + 3 * rem) ∧
        s'.pc = pcOf 93 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x19 = BitVec.ofNat 64 m ∧
        s'.getReg .x20 = BitVec.ofNat 64 p ∧
        MemEqOutside s s' (s0 + 128) (s0 + 512) ∧
        (∀ r' c' : Fin 4, r ≤ r'.val → p < c'.val → c'.val ≤ r'.val → r'.val < k →
          read256Int s' (triAddr s0 r'.val c'.val) = dst r' c') ∧
        (∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' < r ∨ c' ≤ p) →
          read256Int s' (triAddr s0 r' c') = read256Int s (triAddr s0 r' c')) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro s r hpr hrr _ hpc hs0 hs1 hs2 hs3 hs4 hs5 hpp hpm1 hrp_all hrc_all
    have hrk : r < k := by omega
    -- 48: addi s6, s4, 1
    rcases step_addi (regions := regions) (Prog.f_48 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have hs6_1 : s1.getReg .x22 = BitVec.ofNat 64 (p + 1) := by rw [hrd1 (by decide), hs4, bv64_add_one]
    rcases bar_c_loop hlay hk4 hp hpr hrk
      (fun c' h1 h2 => hstep_eq ⟨r, by omega⟩ c' h1 h2 hrk)
      (fun c' h1 h2 => hstep_b ⟨r, by omega⟩ c' h1 h2 hrk)
      (r - p) (p + 1) (by omega) (by omega) (by omega) hpc1
      (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
      (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x19 (by decide), hs3])
      (by rw [hfr1 .x20 (by decide), hs4]) (by rw [hfr1 .x21 (by decide), hs5]) hs6_1
      (by rw [read256Int_of_mem_eq hm1]; exact hpp)
      (by rw [read256Int_of_mem_eq hm1]; exact hrp_all ⟨r, by omega⟩ hpr hrk)
      (fun hp1 => by rw [read256Int_of_mem_eq hm1]; exact hpm1 hp1)
      (fun c' h1 h2 => by rw [read256Int_of_mem_eq hm1]; exact hrp_all c' (by omega) (by omega))
      (fun c' h1 h2 => by rw [read256Int_of_mem_eq hm1]; exact hrc_all ⟨r, by omega⟩ c' le_rfl (by omega) h2 hrk)
      with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hmo2, hwf2, hkeep2⟩
    -- 91: addi s5, s5, 1; 92: blt s5, s1, 48
    rcases step_addi (regions := regions) (Prog.f_91 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have hs5_3 : s3.getReg .x21 = BitVec.ofNat 64 (r + 1) := by rw [hrd3 (by decide), hs5_2, bv64_add_one]
    have hs1_3 : s3.getReg .x9 = BitVec.ofNat 64 k := by rw [hfr3 .x9 (by decide), hs1_2]
    cases rem' with
    | zero =>
      have hrk_eq : r + 1 = k := by omega
      have hge_bv : BitVec.slt (s3.getReg .x21) (s3.getReg .x9) = false := by
        rw [hs5_3, hs1_3, bv64_slt_ofNat_iff (r + 1) k (by omega) (by omega)]; simp [hrk_eq]
      rcases step_blt_false (regions := regions) (Prog.f_92 s3 hpc3) hpc3 hge_bv with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hcyc : 1 + (if p = 0 then 622 else 1366) * (r - p) + 1 + 1 ≤
          (if p = 0 then 622 else 1366) * ((k - p - 1) * (k - p) / 2 - (r - p - 1) * (r - p) / 2) + 3 * 1 := by
        have hr_lt4 : r < 4 := by omega
        subst hrk_eq; interval_cases p <;> interval_cases r <;> decide
      refine ⟨s4, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hcyc, hpc4,
        by rw [hreg4, hfr3 .x8 (by decide), hs0_2], by rw [hreg4, hs1_3],
        by rw [hreg4, hfr3 .x18 (by decide), hs2_2], by rw [hreg4, hfr3 .x19 (by decide), hs3_2],
        by rw [hreg4, hfr3 .x20 (by decide), hs4_2],
        (memEqOutside_of_mem_eq hm1).trans (hmo2.trans (memEqOutside_of_mem_eq (hm4.trans hm3))), ?_, ?_⟩
      · intro r' c' h1 h2 h3 h4
        have hre : r' = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hre, read256Int_of_mem_eq (hm4.trans hm3)]; exact hwf2 c' (by omega) (by rw [hre] at h3; exact h3)
      · intro r' c' hr' hc' hne
        rw [read256Int_of_mem_eq (hm4.trans hm3), hkeep2 r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega)),
            read256Int_of_mem_eq hm1]
    | succ rem'' =>
      have hlt_bv : BitVec.slt (s3.getReg .x21) (s3.getReg .x9) = true := by
        rw [hs5_3, hs1_3, bv64_slt_ofNat_iff (r + 1) k (by omega) (by omega)]; simp [show r + 1 < k by omega]
      rcases step_blt_true (regions := regions) (target := 48) (Prog.f_92 s3 hpc3) hpc3 hlt_bv (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hkeep4 : ∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' ≠ r ∨ c' < p + 1) →
          read256Int s4 (triAddr s0 r' c') = read256Int s (triAddr s0 r' c') :=
        fun r' c' hr' hc' hne => (read256Int_of_mem_eq (hm4.trans hm3)).trans ((hkeep2 r' c' hr' hc' hne).trans (read256Int_of_mem_eq hm1))
      rcases ih (r + 1) (by omega) (by omega) (by omega) hpc4
        (by rw [hreg4, hfr3 .x8 (by decide), hs0_2]) (by rw [hreg4, hs1_3])
        (by rw [hreg4, hfr3 .x18 (by decide), hs2_2]) (by rw [hreg4, hfr3 .x19 (by decide), hs3_2])
        (by rw [hreg4, hfr3 .x20 (by decide), hs4_2]) (by rw [hreg4, hs5_3])
        ((hkeep4 p p (by omega) le_rfl (Or.inl (by omega))).trans hpp)
        (fun hp1 => (hkeep4 (p - 1) (p - 1) (by omega) le_rfl (Or.inl (by omega))).trans (hpm1 hp1))
        (fun r' h1 h2 => (hkeep4 r'.val p r'.isLt (by omega) (Or.inr (by omega))).trans (hrp_all r' h1 h2))
        (fun r' c' h1 h2 h3 h4 => (hkeep4 r'.val c'.val r'.isLt h3 (Or.inl (by omega))).trans (hrc_all r' c' (by omega) h2 h3 h4))
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hmof, hwf, hkeepf⟩
      have hcyc : 1 + (if p = 0 then 622 else 1366) * (r - p) + 1 + 1 +
          ((if p = 0 then 622 else 1366) * ((k - p - 1) * (k - p) / 2 - (r + 1 - p - 1) * (r + 1 - p) / 2) + 3 * (rem'' + 1)) ≤
          (if p = 0 then 622 else 1366) * ((k - p - 1) * (k - p) / 2 - (r - p - 1) * (r - p) / 2) + 3 * (rem'' + 2) := by
        have hr_lt4 : r < 4 := by omega
        have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl | rfl <;> interval_cases p <;> interval_cases r <;> omega
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hrf) hcyc,
        hpcf, hs0f, hs1f, hs2f, hs3f, hs4f,
        (memEqOutside_of_mem_eq hm1).trans (hmo2.trans ((memEqOutside_of_mem_eq (hm4.trans hm3)).trans hmof)), ?_, ?_⟩
      · intro r' c' h1 h2 h3 h4
        by_cases hreq : r'.val = r
        · have hre : r' = ⟨r, by omega⟩ := Fin.ext hreq
          rw [hre, hkeepf r c'.val (by omega) (by rw [hre] at h3; exact h3) (Or.inl (by omega)),
              read256Int_of_mem_eq (hm4.trans hm3)]
          exact hwf2 c' (by omega) (by rw [hre] at h3; exact h3)
        · exact hwf r' c' (by omega) h2 h3 h4
      · intro r' c' hr' hc' hne
        rw [hkeepf r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl (by omega); exact Or.inr h2)]
        exact hkeep4 r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))

/-- Stage 2: In-place lower-triangle Bareiss (`46..95`), `≤ 9230` cycles. -/
theorem spec_bareiss {regions : MemoryRegions} {s : State} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hpc : s.pc = pcOf 46)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B)
    (hM : TriInMem s s0 k (gram B))
    (hBnorm : ∀ i : Fin 4, i.val < k → normSq4 (B i) ≤ 2 ^ 37) :
    ∃ s', RunsWithin regions Prog.image s s' 9230 ∧
      s'.pc = pcOf 96 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x19 = BitVec.ofNat 64 m ∧
      BasisInMem s' s0 B ∧
      TriBareissInMem s' s0 k B ∧
      MemEqOutside s s' (s0 + 128) (s0 + 512) := by
  have hd_pos := barD_pos (by omega) hk4 B hpad hdet
  -- 46: addi s4, zero, 0; 47: addi s5, s4, 1
  rcases step_addi (regions := regions) (Prog.f_46 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_47 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hm20 : s2.mem = s.mem := hm2.trans hm1
  have hs4_2 : s2.getReg .x20 = BitVec.ofNat 64 0 := by rw [hfr2 .x20 (by decide), hrd1 (by decide), getReg_x0]; rfl
  have hs5_2 : s2.getReg .x21 = BitVec.ofNat 64 1 := by rw [hrd2 (by decide), hrd1 (by decide), getReg_x0]; rfl
  have h0b : ∀ r' c' : Fin 4, 0 < c'.val → c'.val ≤ r'.val → r'.val < k →
      (-(2 ^ 255) ≤ gram B 0 0 * gram B r' c' ∧ gram B 0 0 * gram B r' c' < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ gram B r' 0 * gram B c' 0 ∧ gram B r' 0 * gram B c' 0 < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ gram B 0 0 * gram B r' c' - gram B r' 0 * gram B c' 0 ∧
        gram B 0 0 * gram B r' c' - gram B r' 0 * gram B c' 0 < 2 ^ 255) ∧
      (1 ≤ 0 → 1 ≤ (1 : Int) ∧ (1 : Int) < 2 ^ 128 ∧ (gram B 0 0 * gram B r' c' - gram B r' 0 * gram B c' 0).natAbs < 2 ^ 248) := by
    intro r' c' _ hcr hrk
    have h00 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm 0 (by omega)) (hBnorm 0 (by omega))
    have hrc := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm r' hrk) (hBnorm c' (by omega))
    have hr0 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm r' hrk) (hBnorm 0 (by omega))
    have hc0 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm c' (by omega)) (hBnorm 0 (by omega))
    change |gram B 0 0| ≤ 2 ^ 37 at h00; change |gram B r' c'| ≤ 2 ^ 37 at hrc
    change |gram B r' 0| ≤ 2 ^ 37 at hr0; change |gram B c' 0| ≤ 2 ^ 37 at hc0
    rw [abs_le] at h00 hrc hr0 hc0
    have hm1 : -(2 ^ 74 : Int) ≤ gram B 0 0 * gram B r' c' ∧ gram B 0 0 * gram B r' c' ≤ 2 ^ 74 := by
      constructor <;> nlinarith
    have hm2 : -(2 ^ 74 : Int) ≤ gram B r' 0 * gram B c' 0 ∧ gram B r' 0 * gram B c' 0 ≤ 2 ^ 74 := by
      constructor <;> nlinarith
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun h => by omega⟩
  -- p = 0 pass
  rcases bar_r_loop (p := 0) (src := gram B) (dst := barU1 B) (xpm1 := 1) hlay hk4 (by decide)
    (fun r' c' _ _ _ => by simp [barU1]) h0b (k - 1) 1 (by omega) (by omega) (by omega) hpc2
    (by rw [hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr2 .x9 (by decide), hfr1 .x9 (by decide), hs1])
    (by rw [hfr2 .x18 (by decide), hfr1 .x18 (by decide), hs2])
    (by rw [hfr2 .x19 (by decide), hfr1 .x19 (by decide), hs3]) hs4_2 hs5_2
    (by rw [read256Int_of_mem_eq hm20]; exact hM 0 0 le_rfl (by omega))
    (fun h => by omega)
    (fun r' _ hrk => by rw [read256Int_of_mem_eq hm20]; exact hM r' 0 (Nat.zero_le _) hrk)
    (fun r' c' _ _ hcr hrk => by rw [read256Int_of_mem_eq hm20]; exact hM r' c' hcr hrk)
    with ⟨sp0, hrp0, hpcp0, hs0_p0, hs1_p0, hs2_p0, hs3_p0, hs4_p0, hmop0, hwp0, hkeepp0⟩
  -- 93: addi s4, s4, 1; 94: addi t0, s1, -1; 95: blt s4, t0, 47
  rcases step_addi (regions := regions) (Prog.f_93 sp0 hpcp0) hpcp0 with ⟨sp0a, hrp0a, hpcp0a, hmp0a, hrdp0a, hfrp0a⟩
  rcases step_addi (regions := regions) (Prog.f_94 sp0a hpcp0a) hpcp0a with ⟨sp0b, hrp0b, hpcp0b, hmp0b, hrdp0b, hfrp0b⟩
  have hs4_p0b : sp0b.getReg .x20 = BitVec.ofNat 64 1 := by rw [hfrp0b .x20 (by decide), hrdp0a (by decide), hs4_p0, bv64_add_one]
  have ht0_p0b : sp0b.getReg .x5 = BitVec.ofNat 64 (k - 1) := by
    rw [hrdp0b (by decide), hfrp0a .x9 (by decide), hs1_p0, show k = (k - 1) + 1 by omega]; exact bv64_add_neg1 (k - 1)
  have hmo_p0b : MemEqOutside s sp0b (s0 + 128) (s0 + 512) :=
    (memEqOutside_of_mem_eq hm20).trans (hmop0.trans (memEqOutside_of_mem_eq (hmp0b.trans hmp0a)))
  have hrun_p0b := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hrp0) hrp0a) hrp0b
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- k = 2: loop exits after p = 0!
    rcases step_blt_false (regions := regions) (Prog.f_95 sp0b hpcp0b) hpcp0b
      (by rw [hs4_p0b, ht0_p0b, bv64_slt_ofNat_iff 1 1 (by omega) (by omega)]; decide)
      with ⟨sf, hrf, hpcf, hmf, hregf⟩
    have hmof : MemEqOutside s sf (s0 + 128) (s0 + 512) := hmo_p0b.trans (memEqOutside_of_mem_eq hmf)
    refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo hrun_p0b hrf) (by decide), hpcf,
      by rw [hregf, hfrp0b .x8 (by decide), hfrp0a .x8 (by decide), hs0_p0],
      by rw [hregf, hfrp0b .x9 (by decide), hfrp0a .x9 (by decide), hs1_p0],
      by rw [hregf, hfrp0b .x18 (by decide), hfrp0a .x18 (by decide), hs2_p0],
      by rw [hregf, hfrp0b .x19 (by decide), hfrp0a .x19 (by decide), hs3_p0],
      basisInMem_of_memEqOutside hlay hB hmof le_rfl, ⟨?_, ?_⟩, hmof⟩
    · intro r hr; rw [read256Int_of_mem_eq (hmf.trans (hmp0b.trans hmp0a))]
      fin_cases r <;> dsimp at * <;> try omega
      · rw [hkeepp0 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm20]; exact hM 0 0 le_rfl (by decide)
      · exact hwp0 1 1 le_rfl (by decide) le_rfl (by decide)
    · intro r c hcr hr; rw [read256Int_of_mem_eq (hmf.trans (hmp0b.trans hmp0a))]
      fin_cases r <;> fin_cases c <;> dsimp at * <;> try omega
      rw [hkeepp0 1 0 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm20]; exact hM 1 0 (by decide) (by decide)
  · -- k = 3: p = 1 pass, then exit!
    rcases step_blt_true (regions := regions) (target := 47) (Prog.f_95 sp0b hpcp0b) hpcp0b
      (by rw [hs4_p0b, ht0_p0b, bv64_slt_ofNat_iff 1 2 (by omega) (by omega)]; decide) (by decide)
      with ⟨sp1_0, hrp1_0, hpcp1_0, hmp1_0, hregp1_0⟩
    rcases step_addi (regions := regions) (Prog.f_47 sp1_0 hpcp1_0) hpcp1_0 with ⟨sp1_1, hrp1_1, hpcp1_1, hmp1_1, hrdp1_1, hfrp1_1⟩
    have hm_p1_p0 : sp1_1.mem = sp0.mem := hmp1_1.trans (hmp1_0.trans (hmp0b.trans hmp0a))
    have hd1_pos : 0 < barD1 B := hd_pos 1 (by decide)
    have hd1_le : barD1 B ≤ 2 ^ 37 := hBnorm 0 (by decide)
    have h1b : ∀ r' c' : Fin 4, 1 < c'.val → c'.val ≤ r'.val → r'.val < 3 →
        (-(2 ^ 255) ≤ barU1 B 1 1 * barU1 B r' c' ∧ barU1 B 1 1 * barU1 B r' c' < 2 ^ 255) ∧
        (-(2 ^ 255) ≤ barU1 B r' 1 * barU1 B c' 1 ∧ barU1 B r' 1 * barU1 B c' 1 < 2 ^ 255) ∧
        (-(2 ^ 255) ≤ barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 ∧
          barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 < 2 ^ 255) ∧
        (1 ≤ 1 → 1 ≤ barD1 B ∧ barD1 B < 2 ^ 128 ∧
          (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1).natAbs < 2 ^ 248) := by
      intro r' c' _ hcr hrk
      have h11 := barU1_abs_le (B := B) (i := 1) (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm 1 (by decide))
      have hrc := barU1_abs_le (B := B) (i := r') (j := c') (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm r' hrk) (hBnorm c' (by omega))
      have hr1 := barU1_abs_le (B := B) (i := r') (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm r' hrk) (hBnorm 1 (by decide))
      have hc1 := barU1_abs_le (B := B) (i := c') (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm c' (by omega)) (hBnorm 1 (by decide))
      rw [abs_le] at h11 hrc hr1 hc1
      have h74 : (2 ^ 37 : Int) ^ 2 = 2 ^ 74 := by decide
      rw [h74] at h11 hrc hr1 hc1
      have ha : -(2 ^ 148 : Int) ≤ barU1 B 1 1 * barU1 B r' c' ∧ barU1 B 1 1 * barU1 B r' c' ≤ 2 ^ 148 := by constructor <;> nlinarith
      have hb : -(2 ^ 148 : Int) ≤ barU1 B r' 1 * barU1 B c' 1 ∧ barU1 B r' 1 * barU1 B c' 1 ≤ 2 ^ 148 := by constructor <;> nlinarith
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩
    have h1eq : ∀ r' c' : Fin 4, 1 < c'.val → c'.val ≤ r'.val → r'.val < 3 →
        (if (1 : Nat) = 0 then barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1
         else Int.tdiv (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1) (barD1 B)) = barU2 B r' c' := by
      intro r' c' _ _ _
      simp only [Nat.one_ne_zero, ↓reduceIte]
      have hid := bareiss_p1_id B r' c'
      change barD1 B * barU2 B r' c' = barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 at hid
      rw [← hid, Int.mul_tdiv_cancel_left _ (by omega)]
    rcases bar_r_loop (p := 1) (src := barU1 B) (dst := barU2 B) (xpm1 := barD1 B) hlay (by decide) (by decide)
      h1eq h1b 1 2 (by decide) (by decide) (by decide) hpcp1_1
      (by rw [hfrp1_1 .x8 (by decide), hregp1_0, hfrp0b .x8 (by decide), hfrp0a .x8 (by decide), hs0_p0])
      (by rw [hfrp1_1 .x9 (by decide), hregp1_0, hfrp0b .x9 (by decide), hfrp0a .x9 (by decide), hs1_p0])
      (by rw [hfrp1_1 .x18 (by decide), hregp1_0, hfrp0b .x18 (by decide), hfrp0a .x18 (by decide), hs2_p0])
      (by rw [hfrp1_1 .x19 (by decide), hregp1_0, hfrp0b .x19 (by decide), hfrp0a .x19 (by decide), hs3_p0])
      (by rw [hfrp1_1 .x20 (by decide), hregp1_0, hs4_p0b])
      (by rw [hrdp1_1 (by decide), hregp1_0, hs4_p0b, bv64_add_one])
      (by rw [read256Int_of_mem_eq hm_p1_p0]; exact hwp0 1 1 le_rfl (by decide) le_rfl (by decide))
      (fun _ => by rw [read256Int_of_mem_eq hm_p1_p0, hkeepp0 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm20]; exact hM 0 0 le_rfl (by decide))
      (fun r' h1 h2 => by rw [read256Int_of_mem_eq hm_p1_p0]; exact hwp0 r' 1 (by omega) (by decide) (by omega) h2)
      (fun r' c' h1 h2 h3 h4 => by rw [read256Int_of_mem_eq hm_p1_p0]; exact hwp0 r' c' (by omega) (by omega) h3 h4)
      with ⟨sp1, hrp1, hpcp1, hs0_p1, hs1_p1, hs2_p1, hs3_p1, hs4_p1, hmop1, hwp1, hkeepp1⟩
    rcases step_addi (regions := regions) (Prog.f_93 sp1 hpcp1) hpcp1 with ⟨sp1a, hrp1a, hpcp1a, hmp1a, hrdp1a, hfrp1a⟩
    rcases step_addi (regions := regions) (Prog.f_94 sp1a hpcp1a) hpcp1a with ⟨sp1b, hrp1b, hpcp1b, hmp1b, hrdp1b, hfrp1b⟩
    have hs4_p1b : sp1b.getReg .x20 = BitVec.ofNat 64 2 := by rw [hfrp1b .x20 (by decide), hrdp1a (by decide), hs4_p1, bv64_add_one]
    have ht0_p1b : sp1b.getReg .x5 = BitVec.ofNat 64 2 := by rw [hrdp1b (by decide), hfrp1a .x9 (by decide), hs1_p1]; exact bv64_add_neg1 2
    rcases step_blt_false (regions := regions) (Prog.f_95 sp1b hpcp1b) hpcp1b
      (by rw [hs4_p1b, ht0_p1b, bv64_slt_ofNat_iff 2 2 (by omega) (by omega)]; decide)
      with ⟨sf, hrf, hpcf, hmf, hregf⟩
    have hmof : MemEqOutside s sf (s0 + 128) (s0 + 512) :=
      hmo_p0b.trans ((memEqOutside_of_mem_eq (hmp1_1.trans hmp1_0)).trans (hmop1.trans (memEqOutside_of_mem_eq (hmf.trans (hmp1b.trans hmp1a)))))
    have hrun_all := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_p0b hrp1_0) hrp1_1) hrp1) hrp1a) hrp1b) hrf
    refine ⟨sf, RunsWithin.mono hrun_all (by decide), hpcf,
      by rw [hregf, hfrp1b .x8 (by decide), hfrp1a .x8 (by decide), hs0_p1],
      by rw [hregf, hfrp1b .x9 (by decide), hfrp1a .x9 (by decide), hs1_p1],
      by rw [hregf, hfrp1b .x18 (by decide), hfrp1a .x18 (by decide), hs2_p1],
      by rw [hregf, hfrp1b .x19 (by decide), hfrp1a .x19 (by decide), hs3_p1],
      basisInMem_of_memEqOutside hlay hB hmof le_rfl, ⟨?_, ?_⟩, hmof⟩
    · intro r hr; rw [read256Int_of_mem_eq (hmf.trans (hmp1b.trans hmp1a))]
      fin_cases r <;> dsimp at * <;> try omega
      · rw [hkeepp1 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm_p1_p0,
            hkeepp0 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm20]; exact hM 0 0 le_rfl (by decide)
      · rw [hkeepp1 1 1 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm_p1_p0]
        exact hwp0 1 1 le_rfl (by decide) le_rfl (by decide)
      · exact hwp1 2 2 le_rfl (by decide) le_rfl (by decide)
    · intro r c hcr hr; rw [read256Int_of_mem_eq (hmf.trans (hmp1b.trans hmp1a))]
      fin_cases r <;> fin_cases c <;> dsimp at * <;> try omega
      · rw [hkeepp1 1 0 (by decide) (by decide) (Or.inl (by decide)), read256Int_of_mem_eq hm_p1_p0,
            hkeepp0 1 0 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm20]; exact hM 1 0 (by decide) (by decide)
      · rw [hkeepp1 2 0 (by decide) (by decide) (Or.inr (by decide)), read256Int_of_mem_eq hm_p1_p0,
            hkeepp0 2 0 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm20]; exact hM 2 0 (by decide) (by decide)
      · rw [hkeepp1 2 1 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm_p1_p0]
        exact hwp0 2 1 (by decide) (by decide) (by decide) (by decide)
  · -- k = 4: p = 1 pass, then p = 2 pass, then exit!
    rcases step_blt_true (regions := regions) (target := 47) (Prog.f_95 sp0b hpcp0b) hpcp0b
      (by rw [hs4_p0b, ht0_p0b, bv64_slt_ofNat_iff 1 3 (by omega) (by omega)]; decide) (by decide)
      with ⟨sp1_0, hrp1_0, hpcp1_0, hmp1_0, hregp1_0⟩
    rcases step_addi (regions := regions) (Prog.f_47 sp1_0 hpcp1_0) hpcp1_0 with ⟨sp1_1, hrp1_1, hpcp1_1, hmp1_1, hrdp1_1, hfrp1_1⟩
    have hm_p1_p0 : sp1_1.mem = sp0.mem := hmp1_1.trans (hmp1_0.trans (hmp0b.trans hmp0a))
    have hd1_pos : 0 < barD1 B := hd_pos 1 (by decide)
    have hd1_le : barD1 B ≤ 2 ^ 37 := hBnorm 0 (by decide)
    have hd2_pos : 0 < barD2 B := hd_pos 2 (by decide)
    have hd2_le : barD2 B ≤ 2 ^ 74 := by
      have h := barU1_abs_le (B := B) (i := 1) (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm 1 (by decide))
      have h74 : (2 ^ 37 : Int) ^ 2 = 2 ^ 74 := by decide
      rw [abs_le, h74] at h; exact h.2
    have h1b : ∀ r' c' : Fin 4, 1 < c'.val → c'.val ≤ r'.val → r'.val < 4 →
        (-(2 ^ 255) ≤ barU1 B 1 1 * barU1 B r' c' ∧ barU1 B 1 1 * barU1 B r' c' < 2 ^ 255) ∧
        (-(2 ^ 255) ≤ barU1 B r' 1 * barU1 B c' 1 ∧ barU1 B r' 1 * barU1 B c' 1 < 2 ^ 255) ∧
        (-(2 ^ 255) ≤ barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 ∧
          barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 < 2 ^ 255) ∧
        (1 ≤ 1 → 1 ≤ barD1 B ∧ barD1 B < 2 ^ 128 ∧
          (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1).natAbs < 2 ^ 248) := by
      intro r' c' _ hcr hrk
      have h11 := barU1_abs_le (B := B) (i := 1) (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm 1 (by decide))
      have hrc := barU1_abs_le (B := B) (i := r') (j := c') (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm r' hrk) (hBnorm c' (by omega))
      have hr1 := barU1_abs_le (B := B) (i := r') (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm r' hrk) (hBnorm 1 (by decide))
      have hc1 := barU1_abs_le (B := B) (i := c') (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm c' (by omega)) (hBnorm 1 (by decide))
      rw [abs_le] at h11 hrc hr1 hc1
      have h74 : (2 ^ 37 : Int) ^ 2 = 2 ^ 74 := by decide
      rw [h74] at h11 hrc hr1 hc1
      have ha : -(2 ^ 148 : Int) ≤ barU1 B 1 1 * barU1 B r' c' ∧ barU1 B 1 1 * barU1 B r' c' ≤ 2 ^ 148 := by constructor <;> nlinarith
      have hb : -(2 ^ 148 : Int) ≤ barU1 B r' 1 * barU1 B c' 1 ∧ barU1 B r' 1 * barU1 B c' 1 ≤ 2 ^ 148 := by constructor <;> nlinarith
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩
    have h1eq : ∀ r' c' : Fin 4, 1 < c'.val → c'.val ≤ r'.val → r'.val < 4 →
        (if (1 : Nat) = 0 then barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1
         else Int.tdiv (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1) (barD1 B)) = barU2 B r' c' := by
      intro r' c' _ _ _
      simp only [Nat.one_ne_zero, ↓reduceIte]
      have hid := bareiss_p1_id B r' c'
      change barD1 B * barU2 B r' c' = barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 at hid
      rw [← hid, Int.mul_tdiv_cancel_left _ (by omega)]
    rcases bar_r_loop (p := 1) (src := barU1 B) (dst := barU2 B) (xpm1 := barD1 B) hlay (by decide) (by decide)
      h1eq h1b 2 2 (by decide) (by decide) (by decide) hpcp1_1
      (by rw [hfrp1_1 .x8 (by decide), hregp1_0, hfrp0b .x8 (by decide), hfrp0a .x8 (by decide), hs0_p0])
      (by rw [hfrp1_1 .x9 (by decide), hregp1_0, hfrp0b .x9 (by decide), hfrp0a .x9 (by decide), hs1_p0])
      (by rw [hfrp1_1 .x18 (by decide), hregp1_0, hfrp0b .x18 (by decide), hfrp0a .x18 (by decide), hs2_p0])
      (by rw [hfrp1_1 .x19 (by decide), hregp1_0, hfrp0b .x19 (by decide), hfrp0a .x19 (by decide), hs3_p0])
      (by rw [hfrp1_1 .x20 (by decide), hregp1_0, hs4_p0b])
      (by rw [hrdp1_1 (by decide), hregp1_0, hs4_p0b, bv64_add_one])
      (by rw [read256Int_of_mem_eq hm_p1_p0]; exact hwp0 1 1 le_rfl (by decide) le_rfl (by decide))
      (fun _ => by rw [read256Int_of_mem_eq hm_p1_p0, hkeepp0 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm20]; exact hM 0 0 le_rfl (by decide))
      (fun r' h1 h2 => by rw [read256Int_of_mem_eq hm_p1_p0]; exact hwp0 r' 1 (by omega) (by decide) (by omega) h2)
      (fun r' c' h1 h2 h3 h4 => by rw [read256Int_of_mem_eq hm_p1_p0]; exact hwp0 r' c' (by omega) (by omega) h3 h4)
      with ⟨sp1, hrp1, hpcp1, hs0_p1, hs1_p1, hs2_p1, hs3_p1, hs4_p1, hmop1, hwp1, hkeepp1⟩
    rcases step_addi (regions := regions) (Prog.f_93 sp1 hpcp1) hpcp1 with ⟨sp1a, hrp1a, hpcp1a, hmp1a, hrdp1a, hfrp1a⟩
    rcases step_addi (regions := regions) (Prog.f_94 sp1a hpcp1a) hpcp1a with ⟨sp1b, hrp1b, hpcp1b, hmp1b, hrdp1b, hfrp1b⟩
    have hs4_p1b : sp1b.getReg .x20 = BitVec.ofNat 64 2 := by rw [hfrp1b .x20 (by decide), hrdp1a (by decide), hs4_p1, bv64_add_one]
    have ht0_p1b : sp1b.getReg .x5 = BitVec.ofNat 64 3 := by rw [hrdp1b (by decide), hfrp1a .x9 (by decide), hs1_p1]; exact bv64_add_neg1 3
    rcases step_blt_true (regions := regions) (target := 47) (Prog.f_95 sp1b hpcp1b) hpcp1b
      (by rw [hs4_p1b, ht0_p1b, bv64_slt_ofNat_iff 2 3 (by omega) (by omega)]; decide) (by decide)
      with ⟨sp2_0, hrp2_0, hpcp2_0, hmp2_0, hregp2_0⟩
    rcases step_addi (regions := regions) (Prog.f_47 sp2_0 hpcp2_0) hpcp2_0 with ⟨sp2_1, hrp2_1, hpcp2_1, hmp2_1, hrdp2_1, hfrp2_1⟩
    have hm_p2_p1 : sp2_1.mem = sp1.mem := hmp2_1.trans (hmp2_0.trans (hmp1b.trans hmp1a))
    have h2b : ∀ r' c' : Fin 4, 2 < c'.val → c'.val ≤ r'.val → r'.val < 4 →
        (-(2 ^ 255) ≤ barU2 B 2 2 * barU2 B r' c' ∧ barU2 B 2 2 * barU2 B r' c' < 2 ^ 255) ∧
        (-(2 ^ 255) ≤ barU2 B r' 2 * barU2 B c' 2 ∧ barU2 B r' 2 * barU2 B c' 2 < 2 ^ 255) ∧
        (-(2 ^ 255) ≤ barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2 ∧
          barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2 < 2 ^ 255) ∧
        (1 ≤ 2 → 1 ≤ barD2 B ∧ barD2 B < 2 ^ 128 ∧
          (barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2).natAbs < 2 ^ 248) := by
      intro r' c' hc2 hcr hrk
      have h22 := barU2_abs_le (B := B) (i := 2) (j := 2) (M := 2 ^ 37) (by decide) hd1_pos hd2_pos (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm 2 (by decide)) (hBnorm 2 (by decide))
      have hrc := barU2_abs_le (B := B) (i := r') (j := c') (M := 2 ^ 37) (by decide) hd1_pos hd2_pos (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm r' hrk) (hBnorm c' (by omega))
      have hr2 := barU2_abs_le (B := B) (i := r') (j := 2) (M := 2 ^ 37) (by decide) hd1_pos hd2_pos (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm r' hrk) (hBnorm 2 (by decide))
      have hc2' := barU2_abs_le (B := B) (i := c') (j := 2) (M := 2 ^ 37) (by decide) hd1_pos hd2_pos (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm c' (by omega)) (hBnorm 2 (by decide))
      rw [abs_le] at h22 hrc hr2 hc2'
      have h111 : (2 ^ 37 : Int) ^ 3 = 2 ^ 111 := by decide
      rw [h111] at h22 hrc hr2 hc2'
      have ha : -(2 ^ 222 : Int) ≤ barU2 B 2 2 * barU2 B r' c' ∧ barU2 B 2 2 * barU2 B r' c' ≤ 2 ^ 222 := by constructor <;> nlinarith
      have hb : -(2 ^ 222 : Int) ≤ barU2 B r' 2 * barU2 B c' 2 ∧ barU2 B r' 2 * barU2 B c' 2 ≤ 2 ^ 222 := by constructor <;> nlinarith
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega, by omega⟩⟩
    have h2eq : ∀ r' c' : Fin 4, 2 < c'.val → c'.val ≤ r'.val → r'.val < 4 →
        (if (2 : Nat) = 0 then barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2
         else Int.tdiv (barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2) (barD2 B)) = gramDet4 B := by
      intro r' c' hc2 hcr hrk
      have hr3 : r' = 3 := Fin.ext (by omega)
      have hc3 : c' = 3 := Fin.ext (by omega)
      subst hr3; subst hc3
      simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceIte]
      have hid := bareiss_p2_id B
      change barD2 B * gramDet4 B = barU2 B 2 2 * barU2 B 3 3 - barU2 B 3 2 * barU2 B 3 2 at hid
      rw [← hid, Int.mul_tdiv_cancel_left _ (by omega)]
    rcases bar_r_loop (p := 2) (src := barU2 B) (dst := fun _ _ => gramDet4 B) (xpm1 := barD2 B) hlay (by decide) (by decide)
      h2eq h2b 1 3 (by decide) (by decide) (by decide) hpcp2_1
      (by rw [hfrp2_1 .x8 (by decide), hregp2_0, hfrp1b .x8 (by decide), hfrp1a .x8 (by decide), hs0_p1])
      (by rw [hfrp2_1 .x9 (by decide), hregp2_0, hfrp1b .x9 (by decide), hfrp1a .x9 (by decide), hs1_p1])
      (by rw [hfrp2_1 .x18 (by decide), hregp2_0, hfrp1b .x18 (by decide), hfrp1a .x18 (by decide), hs2_p1])
      (by rw [hfrp2_1 .x19 (by decide), hregp2_0, hfrp1b .x19 (by decide), hfrp1a .x19 (by decide), hs3_p1])
      (by rw [hfrp2_1 .x20 (by decide), hregp2_0, hs4_p1b])
      (by rw [hrdp2_1 (by decide), hregp2_0, hs4_p1b, bv64_add_one])
      (by rw [read256Int_of_mem_eq hm_p2_p1]; exact hwp1 2 2 le_rfl (by decide) le_rfl (by decide))
      (fun _ => by rw [read256Int_of_mem_eq hm_p2_p1, hkeepp1 1 1 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm_p1_p0]; exact hwp0 1 1 le_rfl (by decide) le_rfl (by decide))
      (fun r' h1 h2 => by rw [read256Int_of_mem_eq hm_p2_p1]; exact hwp1 r' 2 (by omega) (by decide) (by omega) h2)
      (fun r' c' h1 h2 h3 h4 => by rw [read256Int_of_mem_eq hm_p2_p1]; exact hwp1 r' c' (by omega) (by omega) h3 h4)
      with ⟨sp2, hrp2, hpcp2, hs0_p2, hs1_p2, hs2_p2, hs3_p2, hs4_p2, hmop2, hwp2, hkeepp2⟩
    rcases step_addi (regions := regions) (Prog.f_93 sp2 hpcp2) hpcp2 with ⟨sp2a, hrp2a, hpcp2a, hmp2a, hrdp2a, hfrp2a⟩
    rcases step_addi (regions := regions) (Prog.f_94 sp2a hpcp2a) hpcp2a with ⟨sp2b, hrp2b, hpcp2b, hmp2b, hrdp2b, hfrp2b⟩
    have hs4_p2b : sp2b.getReg .x20 = BitVec.ofNat 64 3 := by rw [hfrp2b .x20 (by decide), hrdp2a (by decide), hs4_p2, bv64_add_one]
    have ht0_p2b : sp2b.getReg .x5 = BitVec.ofNat 64 3 := by rw [hrdp2b (by decide), hfrp2a .x9 (by decide), hs1_p2]; exact bv64_add_neg1 3
    rcases step_blt_false (regions := regions) (Prog.f_95 sp2b hpcp2b) hpcp2b
      (by rw [hs4_p2b, ht0_p2b, bv64_slt_ofNat_iff 3 3 (by omega) (by omega)]; decide)
      with ⟨sf, hrf, hpcf, hmf, hregf⟩
    have hmof : MemEqOutside s sf (s0 + 128) (s0 + 512) :=
      hmo_p0b.trans ((memEqOutside_of_mem_eq (hmp1_1.trans hmp1_0)).trans
        (hmop1.trans ((memEqOutside_of_mem_eq (hmp2_1.trans (hmp2_0.trans (hmp1b.trans hmp1a)))).trans
          (hmop2.trans (memEqOutside_of_mem_eq (hmf.trans (hmp2b.trans hmp2a)))))))
    have hrun_all := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_p0b hrp1_0) hrp1_1) hrp1) hrp1a) hrp1b) hrp2_0) hrp2_1) hrp2) hrp2a) hrp2b) hrf
    refine ⟨sf, RunsWithin.mono hrun_all (by decide), hpcf,
      by rw [hregf, hfrp2b .x8 (by decide), hfrp2a .x8 (by decide), hs0_p2],
      by rw [hregf, hfrp2b .x9 (by decide), hfrp2a .x9 (by decide), hs1_p2],
      by rw [hregf, hfrp2b .x18 (by decide), hfrp2a .x18 (by decide), hs2_p2],
      by rw [hregf, hfrp2b .x19 (by decide), hfrp2a .x19 (by decide), hs3_p2],
      basisInMem_of_memEqOutside hlay hB hmof le_rfl, ⟨?_, ?_⟩, hmof⟩
    · intro r hr; rw [read256Int_of_mem_eq (hmf.trans (hmp2b.trans hmp2a))]
      fin_cases r <;> dsimp at *
      · rw [hkeepp2 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm_p2_p1,
            hkeepp1 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm_p1_p0,
            hkeepp0 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm20]; exact hM 0 0 le_rfl (by decide)
      · rw [hkeepp2 1 1 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm_p2_p1,
            hkeepp1 1 1 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm_p1_p0]
        exact hwp0 1 1 le_rfl (by decide) le_rfl (by decide)
      · rw [hkeepp2 2 2 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm_p2_p1]
        exact hwp1 2 2 le_rfl (by decide) le_rfl (by decide)
      · exact hwp2 3 3 le_rfl (by decide) le_rfl (by decide)
    · intro r c hcr hr; rw [read256Int_of_mem_eq (hmf.trans (hmp2b.trans hmp2a))]
      fin_cases r <;> fin_cases c <;> dsimp at * <;> try omega
      · rw [hkeepp2 1 0 (by decide) (by decide) (Or.inl (by decide)), read256Int_of_mem_eq hm_p2_p1,
            hkeepp1 1 0 (by decide) (by decide) (Or.inl (by decide)), read256Int_of_mem_eq hm_p1_p0,
            hkeepp0 1 0 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm20]; exact hM 1 0 (by decide) (by decide)
      · rw [hkeepp2 2 0 (by decide) (by decide) (Or.inl (by decide)), read256Int_of_mem_eq hm_p2_p1,
            hkeepp1 2 0 (by decide) (by decide) (Or.inr (by decide)), read256Int_of_mem_eq hm_p1_p0,
            hkeepp0 2 0 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm20]; exact hM 2 0 (by decide) (by decide)
      · rw [hkeepp2 2 1 (by decide) (by decide) (Or.inl (by decide)), read256Int_of_mem_eq hm_p2_p1,
            hkeepp1 2 1 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm_p1_p0]
        exact hwp0 2 1 (by decide) (by decide) (by decide) (by decide)
      · rw [hkeepp2 3 0 (by decide) (by decide) (Or.inr (by decide)), read256Int_of_mem_eq hm_p2_p1,
            hkeepp1 3 0 (by decide) (by decide) (Or.inr (by decide)), read256Int_of_mem_eq hm_p1_p0,
            hkeepp0 3 0 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm20]; exact hM 3 0 (by decide) (by decide)
      · rw [hkeepp2 3 1 (by decide) (by decide) (Or.inr (by decide)), read256Int_of_mem_eq hm_p2_p1,
            hkeepp1 3 1 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm_p1_p0]
        exact hwp0 3 1 (by decide) (by decide) (by decide) (by decide)
      · rw [hkeepp2 3 2 (by decide) (by decide) (Or.inr le_rfl), read256Int_of_mem_eq hm_p2_p1]
        exact hwp1 3 2 (by decide) (by decide) (by decide) (by decide)

end HermiteSVP.Dim4
