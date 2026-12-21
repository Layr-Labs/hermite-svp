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
    (k = 1 → ∃ s', RunsWithin regions Prog.image s s' 130 ∧ s'.pc = pcOf 247 ∧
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
    rcases step_beq_true (regions := regions) (target := 247) (Prog.f_17 s7 hpc7) hpc7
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

/-! ## Stage 1 (v3): Unrolled 4-Row Prefix Gram Matrix (`19..51`) -/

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
    ∃ s', RunsWithin regions Prog.image s s' 30 ∧
      s'.pc = pcOf 48 ∧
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
  have hsr := bSlot hlay hr_lt4
  have hsc := bSlot hlay hc4
  have hlt := hslot.hlt
  -- 22..25: t0 = s0 + 32*r, t1 = s0 + 32*c
  rcases step_slli (regions := regions) (Prog.f_22 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_add (regions := regions) (Prog.f_23 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_slli (regions := regions) (Prog.f_24 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases step_add (regions := regions) (Prog.f_25 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have ht0_4 : s4.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * r) := by
    rw [hfr4 .x5 (by decide), hfr3 .x5 (by decide), hrd2 (by decide), hfr1 .x8 (by decide), hs0, hrd1 (by decide), hs4]
    change BitVec.ofNat 64 s0 + BitVec.ofNat 64 r <<< 5 = _
    rw [show BitVec.ofNat 64 r <<< 5 = BitVec.ofNat 64 (32 * r) by simpa [Nat.mul_comm] using bv64_shl_nat r 5 (by omega), bv64_add_nat]
  have ht1_4 : s4.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * c) := by
    rw [hrd4 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0,
        hrd3 (by decide), hfr2 .x21 (by decide), hfr1 .x21 (by decide), hs5]
    change BitVec.ofNat 64 s0 + BitVec.ofNat 64 c <<< 5 = _
    rw [show BitVec.ofNat 64 c <<< 5 = BitVec.ofNat 64 (32 * c) by simpa [Nat.mul_comm] using bv64_shl_nat c 5 (by omega), bv64_add_nat]
  -- Row 0 (26..28)
  rcases step_ld (Prog.f_26 s4 hpc4) hpc4 (by rw [ht0_4, bv64_add_zero]; exact hsr.acc0.1) (by rw [ht0_4, bv64_add_zero]; exact hsr.acc0.2 false) with ⟨d1, hrd_1, hpcd1, hmd1, hv1, hfd1⟩
  rcases step_ld (Prog.f_27 d1 hpcd1) hpcd1 (by rw [hfd1 .x6 (by decide), ht1_4, bv64_add_zero]; exact hsc.acc0.1) (by rw [hfd1 .x6 (by decide), ht1_4, bv64_add_zero]; exact hsc.acc0.2 false) with ⟨d2, hrd_2, hpcd2, hmd2, hv2, hfd2⟩
  rcases step_mul (regions := regions) (Prog.f_28 d2 hpcd2) hpcd2 with ⟨d3, hrd_3, hpcd3, hmd3, hv3, hfd3⟩
  have hmd3_0 : d3.mem = s.mem := hmd3.trans (hmd2.trans (hmd1.trans hm40))
  have ht2_d3 : d3.getReg .x7 = BitVec.ofInt 64 (B ⟨r, hr_lt4⟩ 0 * B ⟨c, hc4⟩ 0) := by
    rw [hv3 (by decide), hfd2 .x28 (by decide), hv1 (by decide), ht0_4, bv64_add_zero, getMem_of_mem_eq hm40,
        hv2 (by decide), hfd1 .x6 (by decide), ht1_4, bv64_add_zero, getMem_of_mem_eq (hmd1.trans hm40)]
    simpa using (bv64_ofInt_mul (B ⟨r, hr_lt4⟩ 0) (B ⟨c, hc4⟩ 0)).symm ▸ congrArg₂ (· * ·) (hB ⟨r, hr_lt4⟩ 0) (hB ⟨c, hc4⟩ 0)
  have ht0_d3 : d3.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * r) := by rw [hfd3 .x5 (by decide), hfd2 .x5 (by decide), hfd1 .x5 (by decide), ht0_4]
  have ht1_d3 : d3.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * c) := by rw [hfd3 .x6 (by decide), hfd2 .x6 (by decide), hfd1 .x6 (by decide), ht1_4]
  -- Row 1 (29..32)
  rcases step_ld (Prog.f_29 d3 hpcd3) hpcd3 (by rw [ht0_d3, bv64_add_off _ 8 _ rfl]; exact hsr.acc8.1) (by rw [ht0_d3, bv64_add_off _ 8 _ rfl]; exact hsr.acc8.2 false) with ⟨d4, hrd_4, hpcd4, hmd4, hv4, hfd4⟩
  rcases step_ld (Prog.f_30 d4 hpcd4) hpcd4 (by rw [hfd4 .x6 (by decide), ht1_d3, bv64_add_off _ 8 _ rfl]; exact hsc.acc8.1) (by rw [hfd4 .x6 (by decide), ht1_d3, bv64_add_off _ 8 _ rfl]; exact hsc.acc8.2 false) with ⟨d5, hrd_5, hpcd5, hmd5, hv5, hfd5⟩
  rcases step_mul (regions := regions) (Prog.f_31 d5 hpcd5) hpcd5 with ⟨d6, hrd_6, hpcd6, hmd6, hv6, hfd6⟩
  rcases step_add (regions := regions) (Prog.f_32 d6 hpcd6) hpcd6 with ⟨d7, hrd_7, hpcd7, hmd7, hv7, hfd7⟩
  have hmd7_0 : d7.mem = s.mem := hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans hmd3_0)))
  have ht2_d7 : d7.getReg .x7 = BitVec.ofInt 64 (B ⟨r, hr_lt4⟩ 0 * B ⟨c, hc4⟩ 0 + B ⟨r, hr_lt4⟩ 1 * B ⟨c, hc4⟩ 1) := by
    rw [hv7 (by decide), hfd6 .x7 (by decide), hfd5 .x7 (by decide), hfd4 .x7 (by decide), ht2_d3,
        hv6 (by decide), hfd5 .x28 (by decide), hv4 (by decide), ht0_d3, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq hmd3_0,
        hv5 (by decide), hfd4 .x6 (by decide), ht1_d3, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq (hmd4.trans hmd3_0)]
    have h1 := hB ⟨r, hr_lt4⟩ 1; have h2 := hB ⟨c, hc4⟩ 1; simp only [Fin.val_one, Nat.mul_one] at h1 h2
    rw [h1, h2, bv64_ofInt_mul, bv64_ofInt_add]
  have ht0_d7 : d7.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * r) := by rw [hfd7 .x5 (by decide), hfd6 .x5 (by decide), hfd5 .x5 (by decide), hfd4 .x5 (by decide), ht0_d3]
  have ht1_d7 : d7.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * c) := by rw [hfd7 .x6 (by decide), hfd6 .x6 (by decide), hfd5 .x6 (by decide), hfd4 .x6 (by decide), ht1_d3]
  -- Row 2 (33..36)
  rcases step_ld (Prog.f_33 d7 hpcd7) hpcd7 (by rw [ht0_d7, bv64_add_off _ 16 _ rfl]; exact hsr.acc16.1) (by rw [ht0_d7, bv64_add_off _ 16 _ rfl]; exact hsr.acc16.2 false) with ⟨d8, hrd_8, hpcd8, hmd8, hv8, hfd8⟩
  rcases step_ld (Prog.f_34 d8 hpcd8) hpcd8 (by rw [hfd8 .x6 (by decide), ht1_d7, bv64_add_off _ 16 _ rfl]; exact hsc.acc16.1) (by rw [hfd8 .x6 (by decide), ht1_d7, bv64_add_off _ 16 _ rfl]; exact hsc.acc16.2 false) with ⟨d9, hrd_9, hpcd9, hmd9, hv9, hfd9⟩
  rcases step_mul (regions := regions) (Prog.f_35 d9 hpcd9) hpcd9 with ⟨d10, hrd_10, hpcd10, hmd10, hv10, hfd10⟩
  rcases step_add (regions := regions) (Prog.f_36 d10 hpcd10) hpcd10 with ⟨d11, hrd_11, hpcd11, hmd11, hv11, hfd11⟩
  have hmd11_0 : d11.mem = s.mem := hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans hmd7_0)))
  have ht2_d11 : d11.getReg .x7 = BitVec.ofInt 64 (B ⟨r, hr_lt4⟩ 0 * B ⟨c, hc4⟩ 0 + B ⟨r, hr_lt4⟩ 1 * B ⟨c, hc4⟩ 1 + B ⟨r, hr_lt4⟩ 2 * B ⟨c, hc4⟩ 2) := by
    rw [hv11 (by decide), hfd10 .x7 (by decide), hfd9 .x7 (by decide), hfd8 .x7 (by decide), ht2_d7,
        hv10 (by decide), hfd9 .x28 (by decide), hv8 (by decide), ht0_d7, bv64_add_off _ 16 _ rfl, getMem_of_mem_eq hmd7_0,
        hv9 (by decide), hfd8 .x6 (by decide), ht1_d7, bv64_add_off _ 16 _ rfl, getMem_of_mem_eq (hmd8.trans hmd7_0)]
    have h1 := hB ⟨r, hr_lt4⟩ 2; have h2 := hB ⟨c, hc4⟩ 2; simp only [Fin.val_two] at h1 h2
    rw [h1, h2, bv64_ofInt_mul, bv64_ofInt_add]
  have ht0_d11 : d11.getReg .x5 = BitVec.ofNat 64 (s0 + 32 * r) := by rw [hfd11 .x5 (by decide), hfd10 .x5 (by decide), hfd9 .x5 (by decide), hfd8 .x5 (by decide), ht0_d7]
  have ht1_d11 : d11.getReg .x6 = BitVec.ofNat 64 (s0 + 32 * c) := by rw [hfd11 .x6 (by decide), hfd10 .x6 (by decide), hfd9 .x6 (by decide), hfd8 .x6 (by decide), ht1_d7]
  -- Row 3 (37..40)
  rcases step_ld (Prog.f_37 d11 hpcd11) hpcd11 (by rw [ht0_d11, bv64_add_off _ 24 _ rfl]; exact hsr.acc24.1) (by rw [ht0_d11, bv64_add_off _ 24 _ rfl]; exact hsr.acc24.2 false) with ⟨d12, hrd_12, hpcd12, hmd12, hv12, hfd12⟩
  rcases step_ld (Prog.f_38 d12 hpcd12) hpcd12 (by rw [hfd12 .x6 (by decide), ht1_d11, bv64_add_off _ 24 _ rfl]; exact hsc.acc24.1) (by rw [hfd12 .x6 (by decide), ht1_d11, bv64_add_off _ 24 _ rfl]; exact hsc.acc24.2 false) with ⟨d13, hrd_13, hpcd13, hmd13, hv13, hfd13⟩
  rcases step_mul (regions := regions) (Prog.f_39 d13 hpcd13) hpcd13 with ⟨d14, hrd_14, hpcd14, hmd14, hv14, hfd14⟩
  rcases step_add (regions := regions) (Prog.f_40 d14 hpcd14) hpcd14 with ⟨s7, hrd_15, hpc7, hmd15, hv15, hfd15⟩
  have hm70 : s7.mem = s.mem := hmd15.trans (hmd14.trans (hmd13.trans (hmd12.trans hmd11_0)))
  set w : Word := BitVec.ofInt 64 (gram B ⟨r, hr_lt4⟩ ⟨c, hc4⟩)
  have ht2_7' : s7.getReg .x7 = w := by
    rw [hv15 (by decide), hfd14 .x7 (by decide), hfd13 .x7 (by decide), hfd12 .x7 (by decide), ht2_d11,
        hv14 (by decide), hfd13 .x28 (by decide), hv12 (by decide), ht0_d11, bv64_add_off _ 24 _ rfl, getMem_of_mem_eq hmd11_0,
        hv13 (by decide), hfd12 .x6 (by decide), ht1_d11, bv64_add_off _ 24 _ rfl, getMem_of_mem_eq (hmd12.trans hmd11_0)]
    have h1 := hB ⟨r, hr_lt4⟩ 3; have h2 := hB ⟨c, hc4⟩ 3
    rw [show (3 : Fin 4).val = 3 from rfl] at h1 h2
    rw [h1, h2, bv64_ofInt_mul, bv64_ofInt_add]; congr 1
  have hpres_dot : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x30] : List Reg), s7.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hfd15 _ (by decide), hfd14 _ (by decide), hfd13 _ (by decide), hfd12 _ (by decide),
          hfd11 _ (by decide), hfd10 _ (by decide), hfd9 _ (by decide), hfd8 _ (by decide),
          hfd7 _ (by decide), hfd6 _ (by decide), hfd5 _ (by decide), hfd4 _ (by decide),
          hfd3 _ (by decide), hfd2 _ (by decide), hfd1 _ (by decide),
          hfr4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
  have ht5_7 : s7.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r c) := (hpres_dot .x30 (by decide)).trans ht5
  -- 41..47: store sign-extended 256-bit word, advance t5 & s5
  rcases step_sd (Prog.f_41 s7 hpc7) hpc7 (by rw [ht5_7, bv64_add_zero]; exact hslot.acc0.1)
    (by rw [ht5_7, bv64_add_zero]; exact hslot.acc0.2 true) with ⟨s8, hr8, hpc8, hm8_eq, hm8_ne, hreg8⟩
  rw [ht5_7, bv64_add_zero, ht2_7'] at hm8_eq; rw [ht5_7, bv64_add_zero] at hm8_ne
  rcases step_srai (regions := regions) (Prog.f_42 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
  have ht3_9 : s9.getReg .x28 = BitVec.sshiftRight w 63 := by rw [hrd9 (by decide), hreg8, ht2_7']; rfl
  have ht5_9 : s9.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r c) := by rw [hfr9 .x30 (by decide), hreg8, ht5_7]
  rcases step_sd (Prog.f_43 s9 hpc9) hpc9 (by rw [ht5_9, bv64_add_off _ 8 _ rfl]; exact hslot.acc8.1)
    (by rw [ht5_9, bv64_add_off _ 8 _ rfl]; exact hslot.acc8.2 true) with ⟨s10, hr10, hpc10, hm10_eq, hm10_ne, hreg10⟩
  rw [ht5_9, bv64_add_off _ 8 _ rfl, ht3_9] at hm10_eq; rw [ht5_9, bv64_add_off _ 8 _ rfl] at hm10_ne
  rcases step_sd (Prog.f_44 s10 hpc10) hpc10 (by rw [hreg10, ht5_9, bv64_add_off _ 16 _ rfl]; exact hslot.acc16.1)
    (by rw [hreg10, ht5_9, bv64_add_off _ 16 _ rfl]; exact hslot.acc16.2 true) with ⟨s11, hr11, hpc11, hm11_eq, hm11_ne, hreg11⟩
  rw [hreg10, ht5_9, bv64_add_off _ 16 _ rfl, hreg10, ht3_9] at hm11_eq; rw [hreg10, ht5_9, bv64_add_off _ 16 _ rfl] at hm11_ne
  rcases step_sd (Prog.f_45 s11 hpc11) hpc11 (by rw [hreg11, hreg10, ht5_9, bv64_add_off _ 24 _ rfl]; exact hslot.acc24.1)
    (by rw [hreg11, hreg10, ht5_9, bv64_add_off _ 24 _ rfl]; exact hslot.acc24.2 true) with ⟨s12, hr12, hpc12, hm12_eq, hm12_ne, hreg12⟩
  rw [hreg11, hreg10, ht5_9, bv64_add_off _ 24 _ rfl, hreg11, hreg10, ht3_9] at hm12_eq
  rw [hreg11, hreg10, ht5_9, bv64_add_off _ 24 _ rfl] at hm12_ne
  rcases step_addi (regions := regions) (Prog.f_46 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
  rcases step_addi (regions := regions) (Prog.f_47 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
  have hrun_dot : RunsWithin regions Prog.image s s7 23 :=
    RunsWithin.mono ((((((((((((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrd_1).thenDo hrd_2).thenDo hrd_3).thenDo hrd_4).thenDo hrd_5).thenDo hrd_6).thenDo hrd_7).thenDo hrd_8).thenDo hrd_9).thenDo hrd_10).thenDo hrd_11).thenDo hrd_12).thenDo hrd_13).thenDo hrd_14).thenDo hrd_15) (by decide)
  have hrun : RunsWithin regions Prog.image s s14 30 :=
    RunsWithin.mono (((((((hrun_dot.thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12).thenDo hr13).thenDo hr14) (by decide)
  have hpres_s : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s14.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl <;>
      rw [hfr14 _ (by decide), hfr13 _ (by decide), hreg12, hreg11, hreg10, hfr9 _ (by decide), hreg8, hpres_dot _ (by decide)]
  refine ⟨s14, hrun, hpc14,
    (hpres_s .x8 (by decide)).trans hs0, (hpres_s .x9 (by decide)).trans hs1,
    (hpres_s .x18 (by decide)).trans hs2, (hpres_s .x19 (by decide)).trans hs3,
    (hpres_s .x20 (by decide)).trans hs4,
    by rw [hrd14 (by decide), hfr13 .x21 (by decide), hreg12, hreg11, hreg10, hfr9 .x21 (by decide), hreg8, hpres_dot .x21 (by decide), hs5, bv64_add_one],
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
  · exact (memEqOutside_of_mem_eq hm70).trans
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
      ∃ s', RunsWithin regions Prog.image s s' (31 * rem) ∧
        s'.pc = pcOf 49 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x19 = BitVec.ofNat 64 m ∧
        s'.getReg .x20 = BitVec.ofNat 64 r ∧
        s'.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r r + 32) ∧
        (∀ c' : Fin 4, c ≤ c'.val → c'.val ≤ r → read256Int s' (triAddr s0 r c'.val) = gram B ⟨r, by omega⟩ c') ∧
        MemEqOutside s s' (triAddr s0 r c) (triAddr s0 r r + 32) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s c hcr _ hpc hs0 hs1 hs2 hs3 hs4 hs5 ht5 hB
    have hcr_le : c ≤ r := by omega
    have hr_lt4 : r < 4 := by omega
    rcases gram_cell_step hlay hk4 hr hcr_le hpc hs0 hs1 hs2 hs3 hs4 hs5 ht5 hB
      (hBnorm ⟨r, hr_lt4⟩ hr) (hBnorm ⟨c, by omega⟩ (by dsimp; omega))
      with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hs5_1, ht5_1, hval1, hmo1⟩
    cases rem' with
    | zero =>
      have hceq : c = r := by omega
      have hlt_bv : BitVec.slt (s1.getReg .x20) (s1.getReg .x21) = true := by
        rw [hs4_1, hs5_1, bv64_slt_ofNat_iff r (c + 1) (by omega) (by omega)]; simp [hceq]
      rcases step_bge_false (regions := regions) (Prog.f_48 s1 hpc1) hpc1 hlt_bv with ⟨s2, hr2, hpc2, hm2, hreg2⟩
      refine ⟨s2, RunsWithin.mono (RunsWithin.thenDo hr1 hr2) (by decide), hpc2,
        by rw [hreg2, hs0_1], by rw [hreg2, hs1_1], by rw [hreg2, hs2_1], by rw [hreg2, hs3_1], by rw [hreg2, hs4_1],
        by rw [hreg2, ht5_1, hceq], ?_, ?_⟩
      · intro c' h1 h2
        have hce : c' = ⟨c, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hce, read256Int_of_mem_eq hm2]; exact hval1
      · rw [hceq] at hmo1 ⊢; exact hmo1.trans (memEqOutside_of_mem_eq hm2)
    | succ rem'' =>
      have hge_bv : BitVec.slt (s1.getReg .x20) (s1.getReg .x21) = false := by
        rw [hs4_1, hs5_1, bv64_slt_ofNat_iff r (c + 1) (by omega) (by omega)]; simp [show ¬(r < c + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 22) (Prog.f_48 s1 hpc1) hpc1 hge_bv (by decide)
        with ⟨s2, hr2, hpc2, hm2, hreg2⟩
      have hmo2 : MemEqOutside s s2 (triAddr s0 r c) (triAddr s0 r c + 32) := hmo1.trans (memEqOutside_of_mem_eq hm2)
      have ht5_next : s2.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r (c + 1)) := by
        rw [hreg2, ht5_1]; unfold triAddr triIdx; congr 1
      rcases ih (c + 1) (by omega) (by omega) hpc2
        (by rw [hreg2, hs0_1]) (by rw [hreg2, hs1_1]) (by rw [hreg2, hs2_1]) (by rw [hreg2, hs3_1])
        (by rw [hreg2, hs4_1]) (by rw [hreg2, hs5_1]) ht5_next
        (basisInMem_of_memEqOutside hlay hB hmo2 (triAddr_ge_offM (s0 := s0) (r := r) (c := c)))
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, ht5f, hgf, hmof⟩
      have hcyc : 30 + 1 + 31 * (rem'' + 1) ≤ 31 * (rem'' + 2) := by omega
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hrf) hcyc,
        hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, ht5f, ?_, ?_⟩
      · intro c' h1 h2
        by_cases hceq : c'.val = c
        · have hce : c' = ⟨c, by omega⟩ := Fin.ext hceq
          have hsl := ScratchSlot.tri hlay hr_lt4 hcr_le
          rw [hce, read256Int_of_memEqOutside hmof hsl.hlt (Or.inl (by unfold triAddr triIdx; omega)), read256Int_of_mem_eq hm2]
          exact hval1
        · exact hgf c' (by omega) h2
      · exact (memEqOutside_widen hmo2 le_rfl (by unfold triAddr triIdx; omega)).trans
          (memEqOutside_widen hmof (by unfold triAddr triIdx; omega) le_rfl)

def gramBound : Nat → Nat | 1 => 101 | 2 => 197 | _ => 324

private theorem gram_r_loop {regions : MemoryRegions} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hBnorm : ∀ i : Fin 4, i.val < k → normSq4 (B i) ≤ 2 ^ 37)
    (rem : Nat) :
    ∀ {s : State} (r : Nat),
      r + rem = m + 1 → 1 ≤ rem →
      s.pc = pcOf 21 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 r →
      s.getReg .x30 = BitVec.ofNat 64 (triAddr s0 r 0) →
      BasisInMem s s0 B →
      ∃ s', RunsWithin regions Prog.image s s' (31 * ((m + 1) * (m + 2) / 2 - r * (r + 1) / 2) + 3 * rem) ∧
        s'.pc = pcOf 51 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x19 = BitVec.ofNat 64 m ∧
        (∀ r' c' : Fin 4, r ≤ r'.val → c'.val ≤ r'.val → r'.val < m + 1 → read256Int s' (triAddr s0 r'.val c'.val) = gram B r' c') ∧
        MemEqOutside s s' (triAddr s0 r 0) (s0 + 448) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro s r hrm _ hpc hs0 hs1 hs2 hs3 hs4 ht5 hB
    have hrk : r < k := by omega
    have hr_lt4 : r < 4 := by omega
    rcases step_addi (regions := regions) (Prog.f_21 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
    have hs5_1 : s1.getReg .x21 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
    rcases gram_c_loop hlay hk4 hrk hBnorm (r + 1) 0 (by omega) (by omega) hpc1
      (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
      (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x19 (by decide), hs3])
      (by rw [hfr1 .x20 (by decide), hs4]) hs5_1 (by rw [hfr1 .x30 (by decide), ht5])
      (fun j row => by rw [getMem_of_mem_eq hm1s]; exact hB j row)
      with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, ht5_2, hg2, hmo2⟩
    rcases step_addi (regions := regions) (Prog.f_49 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have hs4_3 : s3.getReg .x20 = BitVec.ofNat 64 (r + 1) := by rw [hrd3 (by decide), hs4_2, bv64_add_one]
    have hs3_3 : s3.getReg .x19 = BitVec.ofNat 64 m := by rw [hfr3 .x19 (by decide), hs3_2]
    cases rem' with
    | zero =>
      have hrm_eq : r = m := by omega
      have hlt_bv : BitVec.slt (s3.getReg .x19) (s3.getReg .x20) = true := by
        rw [hs3_3, hs4_3, bv64_slt_ofNat_iff m (r + 1) (by omega) (by omega)]; simp [show m < r + 1 by omega]
      rcases step_bge_false (regions := regions) (Prog.f_50 s3 hpc3) hpc3 hlt_bv with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hcyc : 1 + 31 * (r + 1) + 1 + 1 ≤ 31 * ((m + 1) * (m + 2) / 2 - r * (r + 1) / 2) + 3 * 1 := by
        subst hrm_eq; interval_cases r <;> decide
      refine ⟨s4, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hcyc,
        hpc4, by rw [hreg4, hfr3 .x8 (by decide), hs0_2], by rw [hreg4, hfr3 .x9 (by decide), hs1_2],
        by rw [hreg4, hfr3 .x18 (by decide), hs2_2], by rw [hreg4, hs3_3], ?_, ?_⟩
      · intro r' c' h1 h2 h3
        have hre : r' = ⟨r, hr_lt4⟩ := Fin.ext (by dsimp; omega)
        rw [hre, read256Int_of_mem_eq (hm4.trans hm3)]; exact hg2 c' (Nat.zero_le _) (by rw [hre] at h2; exact h2)
      · exact (memEqOutside_of_mem_eq hm1s).trans
          ((memEqOutside_widen hmo2 le_rfl (by have := triAddr_lt_tmp0 (s0 := s0) (r := r) (c := r) hr_lt4 le_rfl; unfold Prog.OFF_TMP0 at this; omega)).trans
            (memEqOutside_of_mem_eq (hm4.trans hm3)))
    | succ rem'' =>
      have hge_bv : BitVec.slt (s3.getReg .x19) (s3.getReg .x20) = false := by
        rw [hs3_3, hs4_3, bv64_slt_ofNat_iff m (r + 1) (by omega) (by omega)]; simp [show ¬(m < r + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 21) (Prog.f_50 s3 hpc3) hpc3 hge_bv (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hmo4 : MemEqOutside s s4 (triAddr s0 r 0) (triAddr s0 r r + 32) :=
        (memEqOutside_of_mem_eq hm1s).trans (hmo2.trans (memEqOutside_of_mem_eq (hm4.trans hm3)))
      have ht5_next : s4.getReg .x30 = BitVec.ofNat 64 (triAddr s0 (r + 1) 0) := by
        rw [hreg4, hfr3 .x30 (by decide), ht5_2]; unfold triAddr; rw [← triIdx_succ_row r hr_lt4]; congr 1
      rcases ih (r + 1) (by omega) (by omega) hpc4
        (by rw [hreg4, hfr3 .x8 (by decide), hs0_2]) (by rw [hreg4, hfr3 .x9 (by decide), hs1_2])
        (by rw [hreg4, hfr3 .x18 (by decide), hs2_2]) (by rw [hreg4, hs3_3]) (by rw [hreg4, hs4_3]) ht5_next
        (basisInMem_of_memEqOutside hlay hB hmo4 (triAddr_ge_offM (s0 := s0) (r := r) (c := 0)))
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hgf, hmof⟩
      have hcyc : 1 + 31 * (r + 1) + 1 + 1 +
          (31 * ((m + 1) * (m + 2) / 2 - (r + 1) * (r + 2) / 2) + 3 * (rem'' + 1)) ≤
          31 * ((m + 1) * (m + 2) / 2 - r * (r + 1) / 2) + 3 * (rem'' + 2) := by
        have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases this with rfl | rfl | rfl <;> interval_cases r <;> omega
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hrf) hcyc,
        hpcf, hs0f, hs1f, hs2f, hs3f, ?_, ?_⟩
      · intro r' c' h1 h2 h3
        by_cases hreq : r'.val = r
        · have hre : r' = ⟨r, hr_lt4⟩ := Fin.ext hreq
          have hc'r : c'.val ≤ r := by omega
          have hsl := ScratchSlot.tri (r := r) (c := c'.val) hlay hr_lt4 hc'r
          rw [hre]; dsimp only
          rw [read256Int_of_memEqOutside hmof hsl.hlt (Or.inl (by
            unfold triAddr; rw [← triIdx_succ_row r hr_lt4]; unfold triIdx; omega)),
            read256Int_of_mem_eq (hm4.trans hm3)]
          exact hg2 c' (Nat.zero_le _) hc'r
        · exact hgf r' c' (by omega) h2 h3
      · exact (memEqOutside_widen hmo4 le_rfl (by have := triAddr_lt_tmp0 (s0 := s0) (r := r) (c := r) hr_lt4 le_rfl; unfold Prog.OFF_TMP0 at this; omega)).trans
          (memEqOutside_widen hmof (by unfold triAddr; rw [← triIdx_succ_row r hr_lt4]; unfold triIdx; omega) le_rfl)

theorem spec_gram {regions : MemoryRegions} {s : State} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hpc : s.pc = pcOf 19)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B)
    (hBnorm : ∀ i : Fin 4, i.val < k → normSq4 (B i) ≤ 2 ^ 37) :
    ∃ s', RunsWithin regions Prog.image s s' (gramBound m) ∧
      s'.pc = pcOf 51 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x19 = BitVec.ofNat 64 m ∧
      BasisInMem s' s0 B ∧
      TriInMem s' s0 (m + 1) (gram B) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 448) := by
  rcases step_addi (regions := regions) (Prog.f_19 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_20 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hm20 : s2.mem = s.mem := hm2.trans hm1s
  have ht5_2 : s2.getReg .x30 = BitVec.ofNat 64 (triAddr s0 0 0) := by
    rw [hfr2 .x30 (by decide), hrd1 (by decide), hs0, bv64_add_off _ 128 _ rfl]; rfl
  have hs4_2 : s2.getReg .x20 = BitVec.ofNat 64 0 := by rw [hrd2 (by decide), getReg_x0]; rfl
  rcases gram_r_loop hlay hk4 hm1 hmk hBnorm (m + 1) 0 (by omega) (by omega) hpc2
    (by rw [hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr2 .x9 (by decide), hfr1 .x9 (by decide), hs1])
    (by rw [hfr2 .x18 (by decide), hfr1 .x18 (by decide), hs2])
    (by rw [hfr2 .x19 (by decide), hfr1 .x19 (by decide), hs3])
    hs4_2 ht5_2 (fun j row => by rw [getMem_of_mem_eq hm20]; exact hB j row)
    with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hgf, hmof⟩
  have hmof' : MemEqOutside s sf (s0 + 128) (s0 + 448) :=
    (memEqOutside_of_mem_eq hm20).trans (by simpa [triAddr, triIdx, Prog.OFF_M] using hmof)
  have hcyc : 1 + 1 + (31 * ((m + 1) * (m + 2) / 2 - 0 * (0 + 1) / 2) + 3 * (m + 1)) ≤ gramBound m := by
    have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hrf) hcyc,
    hpcf, hs0f, hs1f, hs2f, hs3f,
    basisInMem_of_memEqOutside hlay hB hmof' le_rfl,
    fun r c hcr hrm => hgf r c (Nat.zero_le _) hcr hrm, hmof'⟩

/-! ## Stage 2 (v3): Hoisted Prefix Bareiss + 64×64→128 Signed `p = 0` (`51..111`) -/

private theorem read256Int_low64 {s : State} {addr : Nat} {v : Int}
    (hr : read256Int s addr = v) (hv1 : -(2 ^ 63) ≤ v) (hv2 : v < 2 ^ 63) :
    s.getMem (BitVec.ofNat 64 addr) = BitVec.ofInt 64 v := by
  have hbv : read256Bv s addr = BitVec.ofInt 256 v := by
    rw [← hr]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s addr)).symm
  have hnat : (s.getMem (BitVec.ofNat 64 addr)).toNat = (read256Bv s addr).toNat % 2 ^ 64 := by
    rw [read256Bv_toNat]; unfold read256Nat
    have h0 := (s.getMem (BitVec.ofNat 64 addr)).isLt
    have hrew : (s.getMem (BitVec.ofNat 64 addr)).toNat + 2 ^ 64 * (s.getMem (BitVec.ofNat 64 (addr + 8))).toNat +
        2 ^ 128 * (s.getMem (BitVec.ofNat 64 (addr + 16))).toNat + 2 ^ 192 * (s.getMem (BitVec.ofNat 64 (addr + 24))).toNat =
        (s.getMem (BitVec.ofNat 64 addr)).toNat + 2 ^ 64 * ((s.getMem (BitVec.ofNat 64 (addr + 8))).toNat +
        2 ^ 64 * (s.getMem (BitVec.ofNat 64 (addr + 16))).toNat + 2 ^ 128 * (s.getMem (BitVec.ofNat 64 (addr + 24))).toNat) := by ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  apply BitVec.eq_of_toNat_eq
  rw [hnat, hbv, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hdiv : (2 ^ 64 : Int) ∣ (2 ^ 256 : Int) := ⟨2 ^ 192, by decide⟩
  have hmod : (v % (2 ^ 256 : Int)) % (2 ^ 64 : Int) = v % (2 ^ 64 : Int) := Int.emod_emod_of_dvd v hdiv
  have hnn1 : 0 ≤ v % (2 ^ 256 : Int) := Int.emod_nonneg _ (by decide)
  have hnn2 : 0 ≤ v % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
  omega

private theorem mul_mulh_128_exact (x y : Int)
    (hx1 : -(2 ^ 63) ≤ x) (hx2 : x < 2 ^ 63) (hy1 : -(2 ^ 63) ≤ y) (hy2 : y < 2 ^ 63) :
    let a := BitVec.ofInt 64 x
    let b := BitVec.ofInt 64 y
    (a * b).toNat + 2 ^ 64 * (rv64_mulh a b).toNat = (BitVec.ofInt 128 (x * y)).toNat := by
  intro a b
  have ha128 : a.signExtend 128 = BitVec.ofInt 128 x := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, show min 128 64 = 64 by rfl, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    have h64 : x.bmod (2 ^ 64) = x := Int.bmod_eq_of_le (by omega) (by omega)
    have h128 : x.bmod (2 ^ 128) = x := Int.bmod_eq_of_le (by omega) (by omega)
    rw [h64, h64, h128]
  have hb128 : b.signExtend 128 = BitVec.ofInt 128 y := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend, show min 128 64 = 64 by rfl, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
    have h64 : y.bmod (2 ^ 64) = y := Int.bmod_eq_of_le (by omega) (by omega)
    have h128 : y.bmod (2 ^ 128) = y := Int.bmod_eq_of_le (by omega) (by omega)
    rw [h64, h64, h128]
  have hprod : a.signExtend 128 * b.signExtend 128 = BitVec.ofInt 128 (x * y) := by
    rw [ha128, hb128, ← BitVec.ofInt_mul]
  have hlo : (a * b).toNat = (BitVec.ofInt 128 (x * y)).toNat % 2 ^ 64 := by
    rw [← BitVec.ofInt_mul, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hdiv : (2 ^ 64 : Int) ∣ (2 ^ 128 : Int) := ⟨2 ^ 64, by decide⟩
    have hmod : (x * y % (2 ^ 128 : Int)) % (2 ^ 64 : Int) = x * y % (2 ^ 64 : Int) := Int.emod_emod_of_dvd _ hdiv
    have hnn1 : 0 ≤ x * y % (2 ^ 128 : Int) := Int.emod_nonneg _ (by decide)
    have hnn2 : 0 ≤ x * y % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    omega
  have hhi : (rv64_mulh a b).toNat = (BitVec.ofInt 128 (x * y)).toNat / 2 ^ 64 := by
    unfold rv64_mulh; dsimp only; rw [hprod, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    have hlt : (BitVec.ofInt 128 (x * y)).toNat / 2 ^ 64 < 2 ^ 64 := by
      have := (BitVec.ofInt 128 (x * y)).isLt; omega
    rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]
  rw [hlo, hhi, Nat.mod_add_div]

private theorem pack4Bv_sub128_signExt (x y z w : Int)
    (hx : |x| ≤ 2 ^ 37) (hy : |y| ≤ 2 ^ 37) (hz : |z| ≤ 2 ^ 37) (hw : |w| ≤ 2 ^ 37) :
    let a := BitVec.ofInt 64 x; let b := BitVec.ofInt 64 y
    let c := BitVec.ofInt 64 z; let d := BitVec.ofInt 64 w
    let p0_lo := a * b; let p0_hi := rv64_mulh a b
    let p1_lo := c * d; let p1_hi := rv64_mulh c d
    let brw : Word := if BitVec.ult p0_lo p1_lo then 1#64 else 0#64
    let r_lo := p0_lo - p1_lo
    let r_hi := (p0_hi - p1_hi) - brw
    let ext := BitVec.sshiftRight r_hi 63
    pack4Bv r_lo r_hi ext ext = BitVec.ofInt 256 (x * y - z * w) := by
  intro a b c d p0_lo p0_hi p1_lo p1_hi brw r_lo r_hi ext
  rw [abs_le] at hx hy hz hw
  have h0 := mul_mulh_128_exact x y (by omega) (by omega) (by omega) (by omega)
  have h1 := mul_mulh_128_exact z w (by omega) (by omega) (by omega) (by omega)
  have hdif_abs : -(2 ^ 75 : Int) ≤ x * y - z * w ∧ x * y - z * w ≤ 2 ^ 75 := by
    have hxy : -(2 ^ 74 : Int) ≤ x * y ∧ x * y ≤ 2 ^ 74 := ⟨by nlinarith, by nlinarith⟩
    have hzw : -(2 ^ 74 : Int) ≤ z * w ∧ z * w ≤ 2 ^ 74 := ⟨by nlinarith, by nlinarith⟩
    omega
  have hb0 : brw.toNat = if BitVec.ult p0_lo p1_lo then 1 else 0 := by dsimp [brw]; split_ifs <;> rfl
  have hsb_lo := sub_borrow_nat p0_lo p1_lo
  have hsb_hi1 := sub_borrow_nat p0_hi p1_hi
  have hsb_hi2 := sub_borrow_nat (p0_hi - p1_hi) brw
  set b_top : Nat := (if BitVec.ult p0_hi p1_hi then 1 else 0) + (if BitVec.ult (p0_hi - p1_hi) brw then 1 else 0)
  have h128_nat : r_lo.toNat + 2 ^ 64 * r_hi.toNat = (BitVec.ofInt 128 (x * y - z * w)).toNat := by
    have hsum : (r_lo.toNat + 2 ^ 64 * r_hi.toNat) + (p1_lo.toNat + 2 ^ 64 * p1_hi.toNat) =
        (p0_lo.toNat + 2 ^ 64 * p0_hi.toNat) + 2 ^ 128 * b_top := by
      dsimp only [r_lo, r_hi, b_top]; rw [← hb0] at hsb_lo; linarith
    have hdiff_bv : BitVec.ofInt 128 (x * y - z * w) = BitVec.ofInt 128 (x * y) - BitVec.ofInt 128 (z * w) := by
      rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_sub]
      have h1 := (BitVec.ofInt 128 (x * y)).isLt; have h2 := (BitVec.ofInt 128 (z * w)).isLt
      by_cases hz0 : (BitVec.ofInt 128 (z * w)).toNat = 0
      · rw [hz0]; simp [Nat.mod_eq_of_lt h1]
      · have hmod : (2 ^ 128 - (BitVec.ofInt 128 (z * w)).toNat) % 2 ^ 128 = 2 ^ 128 - (BitVec.ofInt 128 (z * w)).toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod, Nat.add_comm]
    conv_rhs => rw [hdiff_bv, BitVec.toNat_sub]
    have hlt_r : r_lo.toNat + 2 ^ 64 * r_hi.toNat < 2 ^ 128 := by have := r_lo.isLt; have := r_hi.isLt; omega
    have hlt_0 := (BitVec.ofInt 128 (x * y)).isLt
    have hlt_1 := (BitVec.ofInt 128 (z * w)).isLt
    change p0_lo.toNat + 2 ^ 64 * p0_hi.toNat = _ at h0
    change p1_lo.toNat + 2 ^ 64 * p1_hi.toNat = _ at h1
    rw [h0, h1] at hsum
    have hb_le : b_top ≤ 1 := by
      dsimp only [b_top]
      by_cases h1b : BitVec.ult p0_hi p1_hi
      · by_cases h2b : BitVec.ult (p0_hi - p1_hi) brw
        · exfalso
          have hlt1 : p0_hi.toNat < p1_hi.toNat := by simpa [BitVec.ult] using h1b
          have hlt2 : (p0_hi - p1_hi).toNat < brw.toNat := by simpa [BitVec.ult] using h2b
          have hbrw1 : brw.toNat ≤ 1 := by rw [hb0]; split_ifs <;> omega
          have hsub0 : (p0_hi - p1_hi).toNat = 0 := by omega
          have h0lt := p0_hi.isLt; have h1lt := p1_hi.isLt
          rw [BitVec.toNat_sub] at hsub0; omega
        · simp [h1b, h2b]
      · simp [h1b]; split_ifs <;> omega
    by_cases hbt : b_top = 0
    · rw [hbt] at hsum
      have hrew : 2 ^ 128 - (BitVec.ofInt 128 (z * w)).toNat + (BitVec.ofInt 128 (x * y)).toNat =
          (r_lo.toNat + 2 ^ 64 * r_hi.toNat) + 2 ^ 128 := by omega
      rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_r]
    · have hbt1 : b_top = 1 := by omega
      rw [hbt1] at hsum
      have hrew : 2 ^ 128 - (BitVec.ofInt 128 (z * w)).toNat + (BitVec.ofInt 128 (x * y)).toNat =
          r_lo.toNat + 2 ^ 64 * r_hi.toNat := by omega
      rw [hrew, Nat.mod_eq_of_lt hlt_r]
  set V : Int := x * y - z * w
  have h128_eq : (BitVec.ofInt 128 V).toNat = if 0 ≤ V then V.toNat else 2 ^ 128 - (-V).toNat := by
    rw [BitVec.toNat_ofInt]
    have hpow : ((2 ^ 128 : Nat) : Int) = 2 ^ 128 := by norm_cast
    rw [hpow]
    split_ifs with hnn
    · rw [Int.emod_eq_of_lt hnn (by omega)]
    · have hmod : V % (2 ^ 128 : Int) = V + 2 ^ 128 := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]; omega
  have h256_eq : (BitVec.ofInt 256 V).toNat = if 0 ≤ V then V.toNat else 2 ^ 256 - (-V).toNat := by
    rw [BitVec.toNat_ofInt]
    have hpow : ((2 ^ 256 : Nat) : Int) = 2 ^ 256 := by norm_cast
    rw [hpow]
    split_ifs with hnn
    · have hlt256 : (2 ^ 75 : Int) < 2 ^ 256 := by decide
      rw [Int.emod_eq_of_lt hnn (lt_of_le_of_lt hdif_abs.2 hlt256)]
    · have hlt256 : (2 ^ 75 : Int) < 2 ^ 256 := by decide
      have hge0 : (0 : Int) ≤ V + 2 ^ 256 := by linarith [hdif_abs.1, hlt256]
      have hlt' : V + 2 ^ 256 < 2 ^ 256 := by linarith
      have hmod : V % (2 ^ 256 : Int) = V + 2 ^ 256 := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt hge0 hlt']
      rw [hmod]
      have hle : (-V).toNat ≤ 2 ^ 256 := le_trans (by omega : (-V).toNat ≤ 2 ^ 75) (by decide)
      have hcast : ((2 ^ 256 - (-V).toNat : Nat) : Int) = V + 2 ^ 256 := by
        rw [Nat.cast_sub hle, Int.toNat_of_nonneg (by omega)]; push_cast; ring
      exact Int.ofNat.inj (by change ((V + 2 ^ 256).toNat : Int) = ((2 ^ 256 - (-V).toNat : Nat) : Int); rw [Int.toNat_of_nonneg hge0, hcast])
  have hext_val : ext.toNat = if 0 ≤ V then 0 else 2 ^ 64 - 1 := by
    have hmsb : r_hi.msb = decide (¬(0 ≤ V)) := by
      rw [BitVec.msb_eq_decide]
      have hlt_lo := r_lo.isLt; have hlt_hi := r_hi.isLt
      by_cases hnn : 0 ≤ V
      · simp only [hnn, ↓reduceIte] at h128_eq ⊢; simp only [not_true_eq_false, decide_false]
        have : r_hi.toNat < 2 ^ 63 := by omega
        exact decide_eq_false (by omega)
      · simp only [hnn, ↓reduceIte] at h128_eq ⊢; simp only [not_false_eq_true, decide_true]
        have : 2 ^ 63 ≤ r_hi.toNat := by omega
        exact decide_eq_true (by omega)
    dsimp only [ext]
    have hssr : (BitVec.sshiftRight r_hi 63).toNat = if r_hi.msb then 2 ^ 64 - 1 else 0 := by
      cases hm : r_hi.msb
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt_hi : r_hi.toNat < 2 ^ 63 := by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not] at hm; omega
        have hint : (BitVec.sshiftRight r_hi 63).toInt = 0 := by
          rw [BitVec.toInt_sshiftRight, BitVec.toInt_eq_toNat_cond, if_pos (by omega)]
          change (r_hi.toNat : Int) >>> 63 = 0
          rw [Int.shiftRight_eq_div_pow]; omega
        have h2 := BitVec.toInt_eq_toNat_cond (BitVec.sshiftRight r_hi 63)
        have h3 := (BitVec.sshiftRight r_hi 63).isLt
        rw [hint] at h2; split_ifs at h2 <;> omega
      · simp only [↓reduceIte]
        have hmsb' : 2 ^ 63 ≤ r_hi.toNat := by rw [BitVec.msb_eq_decide, decide_eq_true_eq] at hm; exact hm
        have hlt_hi := r_hi.isLt
        have hr_int : r_hi.toInt = (r_hi.toNat : Int) - 2 ^ 64 := by
          rw [BitVec.toInt_eq_toNat_cond, if_neg (by omega)]; norm_cast
        have h1 : (BitVec.sshiftRight r_hi 63).toInt = -1 := by
          rw [BitVec.toInt_sshiftRight, hr_int, Int.shiftRight_eq_div_pow]; omega
        have h2 := BitVec.toInt_eq_toNat_cond (BitVec.sshiftRight r_hi 63)
        have h3 := (BitVec.sshiftRight r_hi 63).isLt
        rw [h1] at h2; split_ifs at h2 <;> omega
    rw [hssr, hmsb]; split_ifs <;> simp_all
  apply BitVec.eq_of_toNat_eq
  rw [pack4Bv_toNat]; unfold pack4
  rw [h256_eq, hext_val]
  by_cases hnn : 0 ≤ V
  · simp only [hnn, ↓reduceIte] at h128_eq ⊢
    rw [show r_lo.toNat + 2 ^ 64 * r_hi.toNat + 2 ^ 128 * 0 + 2 ^ 192 * 0 = r_lo.toNat + 2 ^ 64 * r_hi.toNat by ring,
        h128_nat, h128_eq]
  · simp only [hnn, ↓reduceIte] at h128_eq ⊢
    have hle128 : (-V).toNat ≤ 2 ^ 128 := by omega
    have hsum_ext : 2 ^ 128 * (2 ^ 64 - 1) + 2 ^ 192 * (2 ^ 64 - 1) = 2 ^ 256 - 2 ^ 128 := by decide
    have hrew : r_lo.toNat + 2 ^ 64 * r_hi.toNat + 2 ^ 128 * (2 ^ 64 - 1) + 2 ^ 192 * (2 ^ 64 - 1) =
        (r_lo.toNat + 2 ^ 64 * r_hi.toNat) + (2 ^ 128 * (2 ^ 64 - 1) + 2 ^ 192 * (2 ^ 64 - 1)) := by ring
    rw [hrew, hsum_ext, h128_nat, h128_eq]
    have h256_ge : 2 ^ 128 ≤ 2 ^ 256 := by decide
    have hsub_add : 2 ^ 128 - (-V).toNat + (2 ^ 256 - 2 ^ 128) = 2 ^ 256 - (-V).toNat := by
      zify [hle128, h256_ge, le_trans hle128 h256_ge]; ring
    exact hsub_add

def barCellCyc : Nat → Nat | 0 => 36 | 1 => 424 | _ => 961

/-- Single Bareiss cell update (`63..104`): `M[r][c] = (M[p][p]*M[r][c] - M[r][p]*M[c][p]) / (1 or M[p-1][p-1])`. -/
private theorem step_bar_cell {regions : MemoryRegions} {s : State} {s0 k outBase m p r c : Nat}
    {xpp xrc xrp xcp xpm1 : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hp : p < 3) (hpr : p < r) (hpc_lt : p < c) (hcr : c ≤ r) (hrk : r < k)
    (hpc : s.pc = pcOf 63)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 p)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 r)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 c)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (triAddr s0 p p))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r c))
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (triAddr s0 r p))
    (hxpp : read256Int s (triAddr s0 p p) = xpp)
    (hxrc : read256Int s (triAddr s0 r c) = xrc)
    (hxrp : read256Int s (triAddr s0 r p) = xrp)
    (hxcp : read256Int s (triAddr s0 c p) = xcp)
    (hxpm1 : 1 ≤ p → read256Int s (triAddr s0 (p - 1) (p - 1)) = xpm1)
    (hp0_b : p = 0 → |xpp| ≤ 2 ^ 37 ∧ |xrc| ≤ 2 ^ 37 ∧ |xrp| ≤ 2 ^ 37 ∧ |xcp| ≤ 2 ^ 37)
    (hm1 : -(2 ^ 255) ≤ xpp * xrc ∧ xpp * xrc < 2 ^ 255)
    (hm2 : -(2 ^ 255) ≤ xrp * xcp ∧ xrp * xcp < 2 ^ 255)
    (hdif : -(2 ^ 255) ≤ xpp * xrc - xrp * xcp ∧ xpp * xrc - xrp * xcp < 2 ^ 255)
    (hdiv_ok : 1 ≤ p → 1 ≤ xpm1 ∧ xpm1 < 2 ^ 128 ∧ (xpp * xrc - xrp * xcp).natAbs < 2 ^ 248 ∧
      (p = 1 → xpm1 < 2 ^ 38 ∧ (xpp * xrc - xrp * xcp).natAbs < 2 ^ 156) ∧
      (p = 2 → (xpp * xrc - xrp * xcp).natAbs < 2 ^ 248)) :
    ∃ s', RunsWithin regions Prog.image s s' (barCellCyc p) ∧
      s'.pc = pcOf 104 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 p ∧
      s'.getReg .x21 = BitVec.ofNat 64 r ∧
      s'.getReg .x22 = BitVec.ofNat 64 c ∧
      s'.getReg .x23 = BitVec.ofNat 64 (triAddr s0 p p) ∧
      s'.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r c) ∧
      s'.getReg .x25 = BitVec.ofNat 64 (triAddr s0 r p) ∧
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
  have ht0_lt := hsl_t0.hlt; have ht1_lt := hsl_t1.hlt
  -- 63..66: a2 = triAddr s0 c p
  rcases step_addi (regions := regions) (Prog.f_63 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_64 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2s, hrd2, hfr2⟩
  rcases step_jal (regions := regions) (target := 258) (Prog.f_65 s2 hpc2) hpc2 (by decide) with ⟨s3, hr3, hpc3, hm3s, hrd3, hfr3⟩
  rcases spec_tri_ptr regions s3 s0 c p 66 hpc3
    (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs6, bv64_add_zero])
    (by rw [hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x20 (by decide), hs4, bv64_add_zero])
    (hrd3 (by decide)) (by decide) hc4 (by omega) with ⟨s4, hr4, hpc4, hm4s, ha0_4, hreg4⟩
  rcases step_addi (regions := regions) (Prog.f_66 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5s, hrd5, hfr5⟩
  have hm50 : s5.mem = s.mem := hm5s.trans (hm4s.trans (hm3s.trans (hm2s.trans hm1s)))
  have ha2_5 : s5.getReg .x12 = BitVec.ofNat 64 (triAddr s0 c p) := by rw [hrd5 (by decide), ha0_4, bv64_add_zero]
  have hp5 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg), s5.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hfr5 _ (by decide), hreg4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
  have hrun5 : RunsWithin regions Prog.image s s5 13 :=
    RunsWithin.mono ((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5) (by decide)
  by_cases hp0 : p = 0
  · -- 67: bne s4, zero, bar_gen (false -> fall through to 68..85 fast 64x64->128 path!)
    have hs4_z : s5.getReg .x20 = s5.getReg .x0 := by rw [hp5 .x20 (by decide), hs4, hp0, getReg_x0]
    rcases step_bne_false (regions := regions) (Prog.f_67 s5 hpc5) hpc5 hs4_z with ⟨u0, hru0, hpcu0, hmu0, hfu0⟩
    have hmu0_0 : u0.mem = s.mem := hmu0.trans hm50
    have hpb := hp0_b hp0
    have hpb1 := abs_le.mp hpb.1; have hpb2 := abs_le.mp hpb.2.1; have hpb3 := abs_le.mp hpb.2.2.1; have hpb4 := abs_le.mp hpb.2.2.2
    have hl_pp : u0.getMem (BitVec.ofNat 64 (triAddr s0 p p)) = BitVec.ofInt 64 xpp :=
      read256Int_low64 (by rw [read256Int_of_mem_eq hmu0_0]; exact hxpp) (by omega) (by omega)
    have hl_rc : u0.getMem (BitVec.ofNat 64 (triAddr s0 r c)) = BitVec.ofInt 64 xrc :=
      read256Int_low64 (by rw [read256Int_of_mem_eq hmu0_0]; exact hxrc) (by omega) (by omega)
    have hl_rp : u0.getMem (BitVec.ofNat 64 (triAddr s0 r p)) = BitVec.ofInt 64 xrp :=
      read256Int_low64 (by rw [read256Int_of_mem_eq hmu0_0]; exact hxrp) (by omega) (by omega)
    have hl_cp : u0.getMem (BitVec.ofNat 64 (triAddr s0 c p)) = BitVec.ofInt 64 xcp :=
      read256Int_low64 (by rw [read256Int_of_mem_eq hmu0_0]; exact hxcp) (by omega) (by omega)
    -- 68..80: load 4 words, compute 128-bit product difference + sign ext
    rcases step_ld (Prog.f_68 u0 hpcu0) hpcu0 (by rw [hfu0, hp5 .x23 (by decide), hs7, bv64_add_zero]; exact hsl_pp.acc0.1)
      (by rw [hfu0, hp5 .x23 (by decide), hs7, bv64_add_zero]; exact hsl_pp.acc0.2 false) with ⟨u1, hru1, hpcu1, hmu1, hdu1, hfu1⟩
    rcases step_ld (Prog.f_69 u1 hpcu1) hpcu1 (by rw [hfu1 .x24 (by decide), hfu0, hp5 .x24 (by decide), hs8, bv64_add_zero]; exact hsl_rc.acc0.1)
      (by rw [hfu1 .x24 (by decide), hfu0, hp5 .x24 (by decide), hs8, bv64_add_zero]; exact hsl_rc.acc0.2 false) with ⟨u2, hru2, hpcu2, hmu2, hdu2, hfu2⟩
    rcases step_mul (regions := regions) (Prog.f_70 u2 hpcu2) hpcu2 with ⟨u3, hru3, hpcu3, hmu3, hdu3, hfu3⟩
    rcases step_mulh (regions := regions) (Prog.f_71 u3 hpcu3) hpcu3 with ⟨u4, hru4, hpcu4, hmu4, hdu4, hfu4⟩
    have hmu4_u0 : u4.mem = u0.mem := hmu4.trans (hmu3.trans (hmu2.trans hmu1))
    have ht0_u1 : u1.getReg .x5 = BitVec.ofInt 64 xpp := by rw [hdu1 (by decide), hfu0, hp5 .x23 (by decide), hs7, bv64_add_zero, hl_pp]
    have ht1_u2 : u2.getReg .x6 = BitVec.ofInt 64 xrc := by rw [hdu2 (by decide), hfu1 .x24 (by decide), hfu0, hp5 .x24 (by decide), hs8, bv64_add_zero, getMem_of_mem_eq hmu1, hl_rc]
    have ht2_u4 : u4.getReg .x7 = BitVec.ofInt 64 xpp * BitVec.ofInt 64 xrc := by
      rw [hfu4 .x7 (by decide), hdu3 (by decide), hfu2 .x5 (by decide), ht0_u1, ht1_u2]
    have ht3_u4 : u4.getReg .x28 = rv64_mulh (BitVec.ofInt 64 xpp) (BitVec.ofInt 64 xrc) := by
      rw [hdu4 (by decide), hfu3 .x5 (by decide), hfu2 .x5 (by decide), ht0_u1, hfu3 .x6 (by decide), ht1_u2]
    rcases step_ld (Prog.f_72 u4 hpcu4) hpcu4
      (by rw [hfu4 .x25 (by decide), hfu3 .x25 (by decide), hfu2 .x25 (by decide), hfu1 .x25 (by decide), hfu0, hp5 .x25 (by decide), hs9, bv64_add_zero]; exact hsl_rp.acc0.1)
      (by rw [hfu4 .x25 (by decide), hfu3 .x25 (by decide), hfu2 .x25 (by decide), hfu1 .x25 (by decide), hfu0, hp5 .x25 (by decide), hs9, bv64_add_zero]; exact hsl_rp.acc0.2 false)
      with ⟨u5, hru5, hpcu5, hmu5, hdu5, hfu5⟩
    rcases step_ld (Prog.f_73 u5 hpcu5) hpcu5
      (by rw [hfu5 .x12 (by decide), hfu4 .x12 (by decide), hfu3 .x12 (by decide), hfu2 .x12 (by decide), hfu1 .x12 (by decide), hfu0, ha2_5, bv64_add_zero]; exact hsl_cp.acc0.1)
      (by rw [hfu5 .x12 (by decide), hfu4 .x12 (by decide), hfu3 .x12 (by decide), hfu2 .x12 (by decide), hfu1 .x12 (by decide), hfu0, ha2_5, bv64_add_zero]; exact hsl_cp.acc0.2 false)
      with ⟨u6, hru6, hpcu6, hmu6, hdu6, hfu6⟩
    rcases step_mul (regions := regions) (Prog.f_74 u6 hpcu6) hpcu6 with ⟨u7, hru7, hpcu7, hmu7, hdu7, hfu7⟩
    rcases step_mulh (regions := regions) (Prog.f_75 u7 hpcu7) hpcu7 with ⟨u8, hru8, hpcu8, hmu8, hdu8, hfu8⟩
    rcases step_sltu (regions := regions) (Prog.f_76 u8 hpcu8) hpcu8 with ⟨u9, hru9, hpcu9, hmu9, hdu9, hfu9⟩
    rcases step_sub (regions := regions) (Prog.f_77 u9 hpcu9) hpcu9 with ⟨u10, hru10, hpcu10, hmu10, hdu10, hfu10⟩
    rcases step_sub (regions := regions) (Prog.f_78 u10 hpcu10) hpcu10 with ⟨u11, hru11, hpcu11, hmu11, hdu11, hfu11⟩
    rcases step_sub (regions := regions) (Prog.f_79 u11 hpcu11) hpcu11 with ⟨u12, hru12, hpcu12, hmu12, hdu12, hfu12⟩
    rcases step_srai (regions := regions) (Prog.f_80 u12 hpcu12) hpcu12 with ⟨u13, hru13, hpcu13, hmu13, hdu13, hfu13⟩
    have hmu13_0 : u13.mem = s.mem := hmu13.trans (hmu12.trans (hmu11.trans (hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4_u0.trans hmu0_0)))))))))
    have ht0_u5 : u5.getReg .x5 = BitVec.ofInt 64 xrp := by
      rw [hdu5 (by decide), hfu4 .x25 (by decide), hfu3 .x25 (by decide), hfu2 .x25 (by decide), hfu1 .x25 (by decide), hfu0, hp5 .x25 (by decide), hs9, bv64_add_zero, getMem_of_mem_eq hmu4_u0, hl_rp]
    have ht1_u6 : u6.getReg .x6 = BitVec.ofInt 64 xcp := by
      rw [hdu6 (by decide), hfu5 .x12 (by decide), hfu4 .x12 (by decide), hfu3 .x12 (by decide), hfu2 .x12 (by decide), hfu1 .x12 (by decide), hfu0, ha2_5, bv64_add_zero, getMem_of_mem_eq (hmu5.trans hmu4_u0), hl_cp]
    set p0_lo := BitVec.ofInt 64 xpp * BitVec.ofInt 64 xrc
    set p0_hi := rv64_mulh (BitVec.ofInt 64 xpp) (BitVec.ofInt 64 xrc)
    set p1_lo := BitVec.ofInt 64 xrp * BitVec.ofInt 64 xcp
    set p1_hi := rv64_mulh (BitVec.ofInt 64 xrp) (BitVec.ofInt 64 xcp)
    have ht4_u8 : u8.getReg .x29 = p1_lo := by rw [hfu8 .x29 (by decide), hdu7 (by decide), hfu6 .x5 (by decide), ht0_u5, ht1_u6]
    have ht5_u8 : u8.getReg .x30 = p1_hi := by rw [hdu8 (by decide), hfu7 .x5 (by decide), hfu6 .x5 (by decide), ht0_u5, hfu7 .x6 (by decide), ht1_u6]
    have ht2_u8 : u8.getReg .x7 = p0_lo := by rw [hfu8 .x7 (by decide), hfu7 .x7 (by decide), hfu6 .x7 (by decide), hfu5 .x7 (by decide), ht2_u4]
    have ht3_u8 : u8.getReg .x28 = p0_hi := by rw [hfu8 .x28 (by decide), hfu7 .x28 (by decide), hfu6 .x28 (by decide), hfu5 .x28 (by decide), ht3_u4]
    set brw : Word := if BitVec.ult p0_lo p1_lo then 1#64 else 0#64
    have ht6_u9 : u9.getReg .x31 = brw := by rw [hdu9 (by decide), ht2_u8, ht4_u8]
    have ht2_u13 : u13.getReg .x7 = p0_lo - p1_lo := by
      rw [hfu13 .x7 (by decide), hfu12 .x7 (by decide), hfu11 .x7 (by decide), hdu10 (by decide), hfu9 .x7 (by decide), ht2_u8, hfu9 .x29 (by decide), ht4_u8]
    have ht3_u13 : u13.getReg .x28 = (p0_hi - p1_hi) - brw := by
      rw [hfu13 .x28 (by decide), hdu12 (by decide), hdu11 (by decide), hfu10 .x28 (by decide), hfu9 .x28 (by decide), ht3_u8,
          hfu10 .x30 (by decide), hfu9 .x30 (by decide), ht5_u8, hfu11 .x31 (by decide), hfu10 .x31 (by decide), ht6_u9]
    have ht4_u13 : u13.getReg .x29 = BitVec.sshiftRight ((p0_hi - p1_hi) - brw) 63 := by
      rw [hdu13 (by decide), ← hfu13 .x28 (by decide), ht3_u13]; rfl
    have hpu13 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg), u13.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfu13 _ (by decide), hfu12 _ (by decide), hfu11 _ (by decide), hfu10 _ (by decide), hfu9 _ (by decide),
            hfu8 _ (by decide), hfu7 _ (by decide), hfu6 _ (by decide), hfu5 _ (by decide),
            hfu4 _ (by decide), hfu3 _ (by decide), hfu2 _ (by decide), hfu1 _ (by decide), hfu0, hp5 _ (by decide)]
    have hs8_13 : u13.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r c) := (hpu13 .x24 (by decide)).trans hs8
    -- 81..85: store 4 limbs to s8 + 0/8/16/24 & JAL 104
    rcases step_sd (Prog.f_81 u13 hpcu13) hpcu13 (by rw [hs8_13, bv64_add_zero]; exact hsl_rc.acc0.1)
      (by rw [hs8_13, bv64_add_zero]; exact hsl_rc.acc0.2 true) with ⟨u14, hru14, hpcu14, hme14, hmn14, hfu14⟩
    rw [hs8_13, bv64_add_zero, ht2_u13] at hme14; rw [hs8_13, bv64_add_zero] at hmn14
    rcases step_sd (Prog.f_82 u14 hpcu14) hpcu14 (by rw [hfu14, hs8_13, bv64_add_off _ 8 _ rfl]; exact hsl_rc.acc8.1)
      (by rw [hfu14, hs8_13, bv64_add_off _ 8 _ rfl]; exact hsl_rc.acc8.2 true) with ⟨u15, hru15, hpcu15, hme15, hmn15, hfu15⟩
    rw [hfu14, hs8_13, bv64_add_off _ 8 _ rfl, hfu14, ht3_u13] at hme15; rw [hfu14, hs8_13, bv64_add_off _ 8 _ rfl] at hmn15
    rcases step_sd (Prog.f_83 u15 hpcu15) hpcu15 (by rw [hfu15, hfu14, hs8_13, bv64_add_off _ 16 _ rfl]; exact hsl_rc.acc16.1)
      (by rw [hfu15, hfu14, hs8_13, bv64_add_off _ 16 _ rfl]; exact hsl_rc.acc16.2 true) with ⟨u16, hru16, hpcu16, hme16, hmn16, hfu16⟩
    rw [hfu15, hfu14, hs8_13, bv64_add_off _ 16 _ rfl, hfu15, hfu14, ht4_u13] at hme16; rw [hfu15, hfu14, hs8_13, bv64_add_off _ 16 _ rfl] at hmn16
    rcases step_sd (Prog.f_84 u16 hpcu16) hpcu16 (by rw [hfu16, hfu15, hfu14, hs8_13, bv64_add_off _ 24 _ rfl]; exact hsl_rc.acc24.1)
      (by rw [hfu16, hfu15, hfu14, hs8_13, bv64_add_off _ 24 _ rfl]; exact hsl_rc.acc24.2 true) with ⟨u17, hru17, hpcu17, hme17, hmn17, hfu17⟩
    rw [hfu16, hfu15, hfu14, hs8_13, bv64_add_off _ 24 _ rfl, hfu16, hfu15, hfu14, ht4_u13] at hme17
    rw [hfu16, hfu15, hfu14, hs8_13, bv64_add_off _ 24 _ rfl] at hmn17
    rcases step_jal (regions := regions) (target := 104) (Prog.f_85 u17 hpcu17) hpcu17 (by decide) with ⟨sf, hrf, hpcf, hmf, _, hfrf⟩
    have hmo_rc : MemEqOutside s sf (triAddr s0 r c) (triAddr s0 r c + 32) :=
      (memEqOutside_of_mem_eq hmu13_0).trans
        ((memEqOutside_of_store hmn14 (by omega) (by omega) hsl_rc.hlt).trans
        ((memEqOutside_of_store hmn15 (by omega) (by omega) hsl_rc.hlt).trans
        ((memEqOutside_of_store hmn16 (by omega) (by omega) hsl_rc.hlt).trans
        ((memEqOutside_of_store hmn17 (by omega) (by omega) hsl_rc.hlt).trans (memEqOutside_of_mem_eq hmf)))))
    have hbv_sf : read256Bv sf (triAddr s0 r c) = BitVec.ofInt 256 (xpp * xrc - xrp * xcp) := by
      have hrc_lt := hsl_rc.hlt
      have hl0 : sf.getMem (BitVec.ofNat 64 (triAddr s0 r c)) = p0_lo - p1_lo := by
        rw [getMem_of_mem_eq hmf, hmn17 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
            hmn16 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
            hmn15 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hme14
      have hl1 : sf.getMem (BitVec.ofNat 64 (triAddr s0 r c + 8)) = (p0_hi - p1_hi) - brw := by
        rw [getMem_of_mem_eq hmf, hmn17 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
            hmn16 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hme15
      have hl2 : sf.getMem (BitVec.ofNat 64 (triAddr s0 r c + 16)) = BitVec.sshiftRight ((p0_hi - p1_hi) - brw) 63 := by
        rw [getMem_of_mem_eq hmf, hmn17 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hme16
      have hl3 : sf.getMem (BitVec.ofNat 64 (triAddr s0 r c + 24)) = BitVec.sshiftRight ((p0_hi - p1_hi) - brw) 63 := by
        rw [getMem_of_mem_eq hmf]; exact hme17
      change pack4Bv (sf.getMem (BitVec.ofNat 64 (triAddr s0 r c))) (sf.getMem (BitVec.ofNat 64 (triAddr s0 r c + 8)))
        (sf.getMem (BitVec.ofNat 64 (triAddr s0 r c + 16))) (sf.getMem (BitVec.ofNat 64 (triAddr s0 r c + 24))) = _
      rw [hl0, hl1, hl2, hl3]
      exact pack4Bv_sub128_signExt xpp xrc xrp xcp hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2
    have hrun_p0 : RunsWithin regions Prog.image s sf (barCellCyc p) := by
      have hr_a := ((((((((((hrun5.thenDo hru0).thenDo hru1).thenDo hru2).thenDo hru3).thenDo hru4).thenDo hru5).thenDo hru6).thenDo hru7).thenDo hru8).thenDo hru9)
      have hr_b := ((((((((hr_a.thenDo hru10).thenDo hru11).thenDo hru12).thenDo hru13).thenDo hru14).thenDo hru15).thenDo hru16).thenDo hru17).thenDo hrf
      exact RunsWithin.mono hr_b (by rw [hp0]; decide)
    have hpsf : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg), sf.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfrf _ (by decide), hfu17, hfu16, hfu15, hfu14, hpu13 _ (by decide)]
    exact ⟨sf, hrun_p0, hpcf,
      (hpsf .x8 (by decide)).trans hs0, (hpsf .x9 (by decide)).trans hs1,
      (hpsf .x18 (by decide)).trans hs2, (hpsf .x19 (by decide)).trans hs3,
      (hpsf .x20 (by decide)).trans hs4, (hpsf .x21 (by decide)).trans hs5,
      (hpsf .x22 (by decide)).trans hs6, (hpsf .x23 (by decide)).trans hs7,
      (hpsf .x24 (by decide)).trans hs8, (hpsf .x25 (by decide)).trans hs9,
      by simp only [hp0, ↓reduceIte]; exact read256Int_eq_of_ofInt hbv_sf hdif.1 hdif.2,
      memEqOutside_widen hmo_rc (triAddr_ge_offM (s0 := s0) (r := r) (c := c))
        (by have := triAddr_lt_tmp0 (s0 := s0) (r := r) (c := c) hr_lt4 hcr; unfold Prog.OFF_TMP0 at this; omega),
      fun r' c' hr' hc' hne => by
        have hsl' := ScratchSlot.tri hlay hr' hc'
        exact read256Int_of_memEqOutside hmo_rc hsl'.hlt (triAddr_disj hr' hc' hr_lt4 hcr hne)⟩
  · -- General p >= 1 (67 -> 86..103 -> 104): TMP1=M[r][p]*M[c][p], TMP0=M[p][p]*M[r][c], TMP0-=TMP1, M[r][c]=TMP0/M[p-1][p-1]
    have hp1 : 1 ≤ p := by omega
    have hdiv := hdiv_ok hp1
    have hs4_nz : s5.getReg .x20 ≠ s5.getReg .x0 := by
      rw [hp5 .x20 (by decide), hs4, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) (by omega)
    rcases step_bne_true (regions := regions) (target := 86) (Prog.f_67 s5 hpc5) hpc5 hs4_nz (by decide) with ⟨g0, hrg0, hpcg0, hmg0, hfg0⟩
    -- 86..88: TMP1 = M[r][p] * M[c][p]
    rcases step_addi (regions := regions) (Prog.f_86 g0 hpcg0) hpcg0 with ⟨g1, hrg1, hpcg1, hmg1, hdg1, hfg1⟩
    rcases step_addi (regions := regions) (Prog.f_87 g1 hpcg1) hpcg1 with ⟨g2, hrg2, hpcg2, hmg2, hdg2, hfg2⟩
    rcases step_jal (regions := regions) (target := 339) (Prog.f_88 g2 hpcg2) hpcg2 (by decide) with ⟨g3, hrg3, hpcg3, hmg3, hdg3, hfg3⟩
    have hmg3_0 : g3.mem = s.mem := hmg3.trans (hmg2.trans (hmg1.trans (hmg0.trans hm50)))
    rcases spec_i256_mul regions g3 (s0 + Prog.OFF_TMP1) (triAddr s0 r p) (triAddr s0 c p) 89 hpcg3
      (by rw [hfg3 .x10 (by decide), hfg2 .x10 (by decide), hdg1 (by decide), hfg0, hp5 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
      (by rw [hfg3 .x11 (by decide), hdg2 (by decide), hfg1 .x25 (by decide), hfg0, hp5 .x25 (by decide), hs9, bv64_add_zero])
      (by rw [hfg3 .x12 (by decide), hfg2 .x12 (by decide), hfg1 .x12 (by decide), hfg0, ha2_5])
      (hdg3 (by decide)) (by decide) hsl_t1 hsl_rp hsl_cp
      (Or.inr (triAddr_lt_tmp1 (r := r) (c := p) hr_lt4 (by omega))) (Or.inr (triAddr_lt_tmp1 (r := c) (c := p) hc4 (by omega)))
      with ⟨g4, hrg4, hpcg4, hmul1_bv, hmog4, hcsg4⟩
    have htmp1_g4 : read256Int g4 (s0 + Prog.OFF_TMP1) = xrp * xcp :=
      read256Int_mul (by rw [read256Int_of_mem_eq hmg3_0]; exact hxrp) (by rw [read256Int_of_mem_eq hmg3_0]; exact hxcp) hmul1_bv hm2.1 hm2.2
    have hmog4_0 : MemEqOutside s g4 (s0 + Prog.OFF_TMP1) (s0 + Prog.OFF_TMP1 + 32) := (memEqOutside_of_mem_eq hmg3_0).trans hmog4
    have hpg4 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg), g4.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hcsg4 _ (by decide), hfg3 _ (by decide), hfg2 _ (by decide), hfg1 _ (by decide), hfg0, hp5 _ (by decide)]
    -- 89..92: TMP0 = M[p][p] * M[r][c]
    rcases step_addi (regions := regions) (Prog.f_89 g4 hpcg4) hpcg4 with ⟨g5, hrg5, hpcg5, hmg5, hdg5, hfg5⟩
    rcases step_addi (regions := regions) (Prog.f_90 g5 hpcg5) hpcg5 with ⟨g6, hrg6, hpcg6, hmg6, hdg6, hfg6⟩
    rcases step_addi (regions := regions) (Prog.f_91 g6 hpcg6) hpcg6 with ⟨g7, hrg7, hpcg7, hmg7, hdg7, hfg7⟩
    rcases step_jal (regions := regions) (target := 339) (Prog.f_92 g7 hpcg7) hpcg7 (by decide) with ⟨g8, hrg8, hpcg8, hmg8, hdg8, hfg8⟩
    have hmg8_4 : g8.mem = g4.mem := hmg8.trans (hmg7.trans (hmg6.trans hmg5))
    rcases spec_i256_mul regions g8 (s0 + Prog.OFF_TMP0) (triAddr s0 p p) (triAddr s0 r c) 93 hpcg8
      (by rw [hfg8 .x10 (by decide), hfg7 .x10 (by decide), hfg6 .x10 (by decide), hdg5 (by decide), hpg4 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfg8 .x11 (by decide), hfg7 .x11 (by decide), hdg6 (by decide), hfg5 .x23 (by decide), hpg4 .x23 (by decide), hs7, bv64_add_zero])
      (by rw [hfg8 .x12 (by decide), hdg7 (by decide), hfg6 .x24 (by decide), hfg5 .x24 (by decide), hpg4 .x24 (by decide), hs8, bv64_add_zero])
      (hdg8 (by decide)) (by decide) hsl_t0 hsl_pp hsl_rc
      (Or.inr (triAddr_lt_tmp0 (r := p) (c := p) hp4 le_rfl)) (Or.inr (triAddr_lt_tmp0 (r := r) (c := c) hr_lt4 hcr))
      with ⟨g9, hrg9, hpcg9, hmul2_bv, hmog9, hcsg9⟩
    have htmp0_g9 : read256Int g9 (s0 + Prog.OFF_TMP0) = xpp * xrc :=
      read256Int_mul
        (by rw [read256Int_of_mem_eq hmg8_4, read256Int_of_memEqOutside hmog4_0 hsl_pp.hlt (Or.inl (by have := triAddr_lt_tmp1 (s0 := s0) (r := p) (c := p) hp4 le_rfl; omega))]; exact hxpp)
        (by rw [read256Int_of_mem_eq hmg8_4, read256Int_of_memEqOutside hmog4_0 hsl_rc.hlt (Or.inl (by have := triAddr_lt_tmp1 (s0 := s0) (r := r) (c := c) hr_lt4 hcr; omega))]; exact hxrc)
        hmul2_bv hm1.1 hm1.2
    have htmp1_g9 : read256Int g9 (s0 + Prog.OFF_TMP1) = xrp * xcp := by
      rw [read256Int_of_memEqOutside hmog9 ht1_lt (Or.inr (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)), read256Int_of_mem_eq hmg8_4]; exact htmp1_g4
    have hmog9_0 : MemEqOutside s g9 (s0 + Prog.OFF_TMP0) (s0 + 512) :=
      (memEqOutside_widen hmog4_0 (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega) (by unfold Prog.OFF_TMP1; omega)).trans
        ((memEqOutside_of_mem_eq hmg8_4).trans (memEqOutside_widen hmog9 le_rfl (by unfold Prog.OFF_TMP0; omega)))
    have hpg9 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg), g9.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hcsg9 _ (by decide), hfg8 _ (by decide), hfg7 _ (by decide), hfg6 _ (by decide), hfg5 _ (by decide), hpg4 _ (by decide)]
    -- 93..96: TMP0 = TMP0 - TMP1
    rcases step_addi (regions := regions) (Prog.f_93 g9 hpcg9) hpcg9 with ⟨g10, hrg10, hpcg10, hmg10, hdg10, hfg10⟩
    rcases step_addi (regions := regions) (Prog.f_94 g10 hpcg10) hpcg10 with ⟨g11, hrg11, hpcg11, hmg11, hdg11, hfg11⟩
    rcases step_addi (regions := regions) (Prog.f_95 g11 hpcg11) hpcg11 with ⟨g12, hrg12, hpcg12, hmg12, hdg12, hfg12⟩
    rcases step_jal (regions := regions) (target := 293) (Prog.f_96 g12 hpcg12) hpcg12 (by decide) with ⟨g13, hrg13, hpcg13, hmg13, hdg13, hfg13⟩
    have hmg13_9 : g13.mem = g9.mem := hmg13.trans (hmg12.trans (hmg11.trans hmg10))
    rcases spec_i256_sub regions g13 (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP0) (s0 + Prog.OFF_TMP1) 97 hpcg13
      (by rw [hfg13 .x10 (by decide), hfg12 .x10 (by decide), hfg11 .x10 (by decide), hdg10 (by decide), hpg9 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfg13 .x11 (by decide), hfg12 .x11 (by decide), hdg11 (by decide), hfg10 .x8 (by decide), hpg9 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfg13 .x12 (by decide), hdg12 (by decide), hfg11 .x8 (by decide), hfg10 .x8 (by decide), hpg9 .x8 (by decide), hs0, bv64_add_off _ 480 _ rfl]; rfl)
      (hdg13 (by decide)) (by decide) hsl_t0 hsl_t0 hsl_t1 (Or.inl rfl) (Or.inr (Or.inl (by unfold Prog.OFF_TMP0 Prog.OFF_TMP1; omega)))
      with ⟨g14, hrg14, hpcg14, hsub_bv, hmog14, hcsg14⟩
    have htmp0_g14 : read256Int g14 (s0 + Prog.OFF_TMP0) = xpp * xrc - xrp * xcp :=
      read256Int_sub (by rw [read256Int_of_mem_eq hmg13_9]; exact htmp0_g9) (by rw [read256Int_of_mem_eq hmg13_9]; exact htmp1_g9) hsub_bv hdif.1 hdif.2
    have hmog14_0 : MemEqOutside s g14 (s0 + Prog.OFF_TMP0) (s0 + 512) :=
      hmog9_0.trans ((memEqOutside_of_mem_eq hmg13_9).trans (memEqOutside_widen hmog14 le_rfl (by unfold Prog.OFF_TMP0; omega)))
    have hpg14 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg), g14.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hcsg14 _ (by decide), hfg13 _ (by decide), hfg12 _ (by decide), hfg11 _ (by decide), hfg10 _ (by decide), hpg9 _ (by decide)]
    -- 97..103: a2 = triAddr s0 (p-1) (p-1); M[r][c] = TMP0 / M[p-1][p-1]
    rcases step_addi (regions := regions) (Prog.f_97 g14 hpcg14) hpcg14 with ⟨g15, hrg15, hpcg15, hmg15, hdg15, hfg15⟩
    rcases step_addi (regions := regions) (Prog.f_98 g15 hpcg15) hpcg15 with ⟨g16, hrg16, hpcg16, hmg16, hdg16, hfg16⟩
    rcases step_jal (regions := regions) (target := 258) (Prog.f_99 g16 hpcg16) hpcg16 (by decide) with ⟨g17, hrg17, hpcg17, hmg17, hdg17, hfg17⟩
    have ha0_17 : g17.getReg .x10 = BitVec.ofNat 64 (p - 1) := by
      rw [hfg17 .x10 (by decide), hfg16 .x10 (by decide), hdg15 (by decide), hpg14 .x20 (by decide), hs4]
      have : p = 1 ∨ p = 2 := by omega
      rcases this with rfl | rfl <;> decide
    have ha1_17 : g17.getReg .x11 = BitVec.ofNat 64 (p - 1) := by
      rw [hfg17 .x11 (by decide), hdg16 (by decide), hfg15 .x20 (by decide), hpg14 .x20 (by decide), hs4]
      have : p = 1 ∨ p = 2 := by omega
      rcases this with rfl | rfl <;> decide
    rcases spec_tri_ptr regions g17 s0 (p - 1) (p - 1) 100 hpcg17
      (by rw [hfg17 .x8 (by decide), hfg16 .x8 (by decide), hfg15 .x8 (by decide), hpg14 .x8 (by decide), hs0])
      ha0_17 ha1_17 (hdg17 (by decide)) (by decide) (by omega) le_rfl
      with ⟨g18, hrg18, hpcg18, hmg18, ha0_18, hregg18⟩
    rcases step_addi (regions := regions) (Prog.f_100 g18 hpcg18) hpcg18 with ⟨g19, hrg19, hpcg19, hmg19, hdg19, hfg19⟩
    rcases step_addi (regions := regions) (Prog.f_101 g19 hpcg19) hpcg19 with ⟨g20, hrg20, hpcg20, hmg20, hdg20, hfg20⟩
    rcases step_addi (regions := regions) (Prog.f_102 g20 hpcg20) hpcg20 with ⟨g21, hrg21, hpcg21, hmg21, hdg21, hfg21⟩
    rcases step_jal (regions := regions) (target := 611) (Prog.f_103 g21 hpcg21) hpcg21 (by decide) with ⟨g22, hrg22, hpcg22, hmg22, hdg22, hfg22⟩
    have hmg22_14 : g22.mem = g14.mem := hmg22.trans (hmg21.trans (hmg20.trans (hmg19.trans (hmg18.trans (hmg17.trans (hmg16.trans hmg15))))))
    have hsl_pm1 := ScratchSlot.tri (r := p - 1) (c := p - 1) hlay (by omega) le_rfl
    have hpm1_22 : read256Int g22 (triAddr s0 (p - 1) (p - 1)) = xpm1 := by
      rw [read256Int_of_mem_eq hmg22_14, read256Int_of_memEqOutside hmog14_0 hsl_pm1.hlt (Or.inl (by have := triAddr_lt_tmp0 (s0 := s0) (r := p - 1) (c := p - 1) (by omega) le_rfl; omega))]
      exact hxpm1 hp1
    have htmp0_22 : read256Int g22 (s0 + Prog.OFF_TMP0) = xpp * xrc - xrp * xcp := by
      rw [read256Int_of_mem_eq hmg22_14]; exact htmp0_g14
    rcases spec_i256_div_exact regions g22 (triAddr s0 r c) (s0 + Prog.OFF_TMP0) (triAddr s0 (p - 1) (p - 1)) 104 hpcg22
      (by rw [hfg22 .x10 (by decide), hfg21 .x10 (by decide), hdg20 (by decide), hfg19 .x24 (by decide), hregg18 .x24 (by decide), hfg17 .x24 (by decide), hfg16 .x24 (by decide), hfg15 .x24 (by decide), hpg14 .x24 (by decide), hs8, bv64_add_zero])
      (by rw [hfg22 .x11 (by decide), hdg21 (by decide), hfg20 .x8 (by decide), hfg19 .x8 (by decide), hregg18 .x8 (by decide), hfg17 .x8 (by decide), hfg16 .x8 (by decide), hfg15 .x8 (by decide), hpg14 .x8 (by decide), hs0, bv64_add_off _ 448 _ rfl]; rfl)
      (by rw [hfg22 .x12 (by decide), hfg21 .x12 (by decide), hfg20 .x12 (by decide), hdg19 (by decide), ha0_18, bv64_add_zero])
      (hdg22 (by decide)) (by decide) hsl_rc hsl_t0 hsl_pm1
      (by rw [hpm1_22]; exact hdiv.1) (by rw [hpm1_22]; exact hdiv.2.1) (by rw [htmp0_22]; exact hdiv.2.2.1)
      with ⟨sf, hrf, hpcf, hdiv_val, hmof, hps_f⟩
    rw [htmp0_22, hpm1_22] at hrf hdiv_val
    have hud_le : udivBound (xpp * xrc - xrp * xcp).natAbs xpm1.toNat ≤ (if p = 1 then 162 else 699) := by
      have hp_cases : p = 1 ∨ p = 2 := by omega
      rcases hp_cases with rfl | rfl
      · simp only [↓reduceIte]
        have h1 := hdiv.2.2.2.1 rfl
        have hxpm : xpm1.toNat < 2 ^ 38 := by omega
        unfold udivBound
        by_cases ha : (xpp * xrc - xrp * xcp).natAbs < 2 ^ 64 ∧ xpm1.toNat < 2 ^ 64
        · rw [ite_eq_left ha]; decide
        · rw [ite_eq_right ha]
          by_cases hb : xpm1.toNat < 2 ^ 38 ∧ (xpp * xrc - xrp * xcp).natAbs < 2 ^ 104
          · rw [ite_eq_left hb]; decide
          · rw [ite_eq_right hb, ite_eq_left ⟨hxpm, h1.2⟩]
      · simp only [show ¬((2 : Nat) = 1) by decide, ↓reduceIte]
        unfold udivBound; split_ifs <;> decide
    have hrun_gen : RunsWithin regions Prog.image s sf (barCellCyc p) := by
      have hr_a := (((((((((((((hrun5.thenDo hrg0).thenDo hrg1).thenDo hrg2).thenDo hrg3).thenDo hrg4).thenDo hrg5).thenDo hrg6).thenDo hrg7).thenDo hrg8).thenDo hrg9).thenDo hrg10).thenDo hrg11).thenDo hrg12)
      have hr_b := ((((((((((hr_a.thenDo hrg13).thenDo hrg14).thenDo hrg15).thenDo hrg16).thenDo hrg17).thenDo hrg18).thenDo hrg19).thenDo hrg20).thenDo hrg21).thenDo hrg22).thenDo hrf
      refine RunsWithin.mono hr_b ?_
      have hp_cases : p = 1 ∨ p = 2 := by omega
      rcases hp_cases with rfl | rfl
      · simp only [barCellCyc, ↓reduceIte] at hud_le ⊢; omega
      · simp only [barCellCyc, show ¬((2 : Nat) = 1) by decide, ↓reduceIte] at hud_le ⊢; omega
    have hpsf : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg), sf.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hps_f _ (by decide), hfg22 _ (by decide), hfg21 _ (by decide), hfg20 _ (by decide), hfg19 _ (by decide),
            hregg18 _ (by decide), hfg17 _ (by decide), hfg16 _ (by decide), hfg15 _ (by decide), hpg14 _ (by decide)]
    exact ⟨sf, hrun_gen, hpcf,
      (hpsf .x8 (by decide)).trans hs0, (hpsf .x9 (by decide)).trans hs1,
      (hpsf .x18 (by decide)).trans hs2, (hpsf .x19 (by decide)).trans hs3,
      (hpsf .x20 (by decide)).trans hs4, (hpsf .x21 (by decide)).trans hs5,
      (hpsf .x22 (by decide)).trans hs6, (hpsf .x23 (by decide)).trans hs7,
      (hpsf .x24 (by decide)).trans hs8, (hpsf .x25 (by decide)).trans hs9,
      by simp only [hp0, ↓reduceIte]; exact hdiv_val,
      (memEqOutside_widen hmog14_0 (by unfold Prog.OFF_TMP0; omega) le_rfl).trans
        ((memEqOutside_of_mem_eq hmg22_14).trans
          (memEqOutside_widen hmof (triAddr_ge_offM (s0 := s0) (r := r) (c := c))
            (by have := triAddr_lt_tmp0 (s0 := s0) (r := r) (c := c) hr_lt4 hcr; unfold Prog.OFF_TMP0 at this; omega))),
      fun r' c' hr' hc' hne => by
        have hsl' := ScratchSlot.tri hlay hr' hc'
        have hlt_t0 : triAddr s0 r' c' + 24 < s0 + Prog.OFF_TMP0 := by
          have := triAddr_lt_tmp0 (s0 := s0) (r := r') (c := c') hr' hc'; omega
        rw [read256Int_of_memEqOutside hmof hsl'.hlt (triAddr_disj hr' hc' hr_lt4 hcr hne),
            read256Int_of_mem_eq hmg22_14,
            read256Int_of_memEqOutside hmog14_0 hsl'.hlt (Or.inl hlt_t0)]⟩

/-- Row loop `bar_c` (`63..106 -> 107`): updates `M[r][c..r]` walking `s8` sequentially (`+32`). -/
private theorem bar_c_loop {regions : MemoryRegions} {s0 k outBase m p r : Nat}
    {src dst : Fin 4 → Fin 4 → Int} {xpm1 : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hp : p < 3) (hpr : p < r) (hrk : r < k)
    (hstep_eq : ∀ c' : Fin 4, p < c'.val → c'.val ≤ r →
      (if p = 0 then src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩
       else Int.tdiv (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩) xpm1)
      = dst ⟨r, by omega⟩ c')
    (hstep_b : ∀ c' : Fin 4, p < c'.val → c'.val ≤ r →
      (p = 0 → |src ⟨p, by omega⟩ ⟨p, by omega⟩| ≤ 2 ^ 37 ∧ |src ⟨r, by omega⟩ c'| ≤ 2 ^ 37 ∧ |src ⟨r, by omega⟩ ⟨p, by omega⟩| ≤ 2 ^ 37 ∧ |src c' ⟨p, by omega⟩| ≤ 2 ^ 37) ∧
      (-(2 ^ 255) ≤ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' ∧ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ ∧ src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ ∧
        src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ < 2 ^ 255) ∧
      (1 ≤ p → 1 ≤ xpm1 ∧ xpm1 < 2 ^ 128 ∧
        (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩).natAbs < 2 ^ 248 ∧
        (p = 1 → xpm1 < 2 ^ 38 ∧ (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩).natAbs < 2 ^ 156) ∧
        (p = 2 → (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src ⟨r, by omega⟩ c' - src ⟨r, by omega⟩ ⟨p, by omega⟩ * src c' ⟨p, by omega⟩).natAbs < 2 ^ 248)))
    (rem : Nat) :
    ∀ {s : State} (c : Nat),
      p < c → c + rem = r + 1 → 1 ≤ rem →
      s.pc = pcOf 63 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 p →
      s.getReg .x21 = BitVec.ofNat 64 r →
      s.getReg .x22 = BitVec.ofNat 64 c →
      s.getReg .x23 = BitVec.ofNat 64 (triAddr s0 p p) →
      s.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r c) →
      s.getReg .x25 = BitVec.ofNat 64 (triAddr s0 r p) →
      read256Int s (triAddr s0 p p) = src ⟨p, by omega⟩ ⟨p, by omega⟩ →
      read256Int s (triAddr s0 r p) = src ⟨r, by omega⟩ ⟨p, by omega⟩ →
      (1 ≤ p → read256Int s (triAddr s0 (p - 1) (p - 1)) = xpm1) →
      (∀ c' : Fin 4, c ≤ c'.val → c'.val ≤ r → read256Int s (triAddr s0 c'.val p) = src c' ⟨p, by omega⟩) →
      (∀ c' : Fin 4, c ≤ c'.val → c'.val ≤ r → read256Int s (triAddr s0 r c'.val) = src ⟨r, by omega⟩ c') →
      ∃ s', RunsWithin regions Prog.image s s' ((barCellCyc p + 3) * rem) ∧
        s'.pc = pcOf 107 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x19 = BitVec.ofNat 64 m ∧
        s'.getReg .x20 = BitVec.ofNat 64 p ∧
        s'.getReg .x21 = BitVec.ofNat 64 r ∧
        s'.getReg .x23 = BitVec.ofNat 64 (triAddr s0 p p) ∧
        MemEqOutside s s' (s0 + 128) (s0 + 512) ∧
        (∀ c' : Fin 4, c ≤ c'.val → c'.val ≤ r → read256Int s' (triAddr s0 r c'.val) = dst ⟨r, by omega⟩ c') ∧
        (∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' ≠ r ∨ c' < c) →
          read256Int s' (triAddr s0 r' c') = read256Int s (triAddr s0 r' c')) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro s c hpc_gt hcr _ hpc hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hpp hrp hpm1 hcp_all hrc_all
    have hcr_le : c ≤ r := by omega
    have hbd := hstep_b ⟨c, by omega⟩ hpc_gt hcr_le
    rcases step_bar_cell hlay hk4 hp hpr hpc_gt hcr_le hrk hpc hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9
      hpp (hrc_all ⟨c, by omega⟩ le_rfl hcr_le) hrp (hcp_all ⟨c, by omega⟩ le_rfl hcr_le) hpm1
      hbd.1 hbd.2.1 hbd.2.2.1 hbd.2.2.2.1 hbd.2.2.2.2
      with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs3_1, hs4_1, hs5_1, hs6_1, hs7_1, hs8_1, hs9_1, hval1, hmo1, hkeep1⟩
    rw [hstep_eq ⟨c, by omega⟩ hpc_gt hcr_le] at hval1
    -- 104: addi s8, s8, 32; 105: addi s6, s6, 1; 106: bge s5, s6, 63
    rcases step_addi (regions := regions) (Prog.f_104 s1 hpc1) hpc1 with ⟨s2a, hr2a, hpc2a, hm2a, hrd2a, hfr2a⟩
    rcases step_addi (regions := regions) (Prog.f_105 s2a hpc2a) hpc2a with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hm21 : s2.mem = s1.mem := hm2.trans hm2a
    have hs8_2 : s2.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r (c + 1)) := by
      rw [hfr2 .x24 (by decide), hrd2a (by decide), hs8_1, bv64_add_off _ 32 _ rfl]; unfold triAddr triIdx; congr 1
    have hs6_2 : s2.getReg .x22 = BitVec.ofNat 64 (c + 1) := by rw [hrd2 (by decide), hfr2a .x22 (by decide), hs6_1, bv64_add_one]
    have hs5_2 : s2.getReg .x21 = BitVec.ofNat 64 r := by rw [hfr2 .x21 (by decide), hfr2a .x21 (by decide), hs5_1]
    cases rem' with
    | zero =>
      have hceq : c = r := by omega
      have hlt_bv : BitVec.slt (s2.getReg .x21) (s2.getReg .x22) = true := by
        rw [hs5_2, hs6_2, bv64_slt_ofNat_iff r (c + 1) (by omega) (by omega)]; simp [hceq]
      rcases step_bge_false (regions := regions) (Prog.f_106 s2 hpc2) hpc2 hlt_bv with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      refine ⟨s3, RunsWithin.mono ((((hr1.thenDo hr2a).thenDo hr2).thenDo hr3)) (by omega), hpc3,
        by rw [hreg3, hfr2 .x8 (by decide), hfr2a .x8 (by decide), hs0_1],
        by rw [hreg3, hfr2 .x9 (by decide), hfr2a .x9 (by decide), hs1_1],
        by rw [hreg3, hfr2 .x18 (by decide), hfr2a .x18 (by decide), hs2_1],
        by rw [hreg3, hfr2 .x19 (by decide), hfr2a .x19 (by decide), hs3_1],
        by rw [hreg3, hfr2 .x20 (by decide), hfr2a .x20 (by decide), hs4_1],
        by rw [hreg3, hs5_2],
        by rw [hreg3, hfr2 .x23 (by decide), hfr2a .x23 (by decide), hs7_1],
        hmo1.trans (memEqOutside_of_mem_eq (hm3.trans hm21)), ?_, ?_⟩
      · intro c' h1 h2
        have hce : c' = ⟨c, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hce, read256Int_of_mem_eq (hm3.trans hm21)]; exact hval1
      · intro r' c' hr' hc' hne
        rw [read256Int_of_mem_eq (hm3.trans hm21)]
        exact hkeep1 r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))
    | succ rem'' =>
      have hge_bv : BitVec.slt (s2.getReg .x21) (s2.getReg .x22) = false := by
        rw [hs5_2, hs6_2, bv64_slt_ofNat_iff r (c + 1) (by omega) (by omega)]; simp [show ¬(r < c + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 63) (Prog.f_106 s2 hpc2) hpc2 hge_bv (by decide)
        with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hkeep3 : ∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' ≠ r ∨ c' ≠ c) →
          read256Int s3 (triAddr s0 r' c') = read256Int s (triAddr s0 r' c') :=
        fun r' c' hr' hc' hne => (read256Int_of_mem_eq (hm3.trans hm21)).trans (hkeep1 r' c' hr' hc' hne)
      rcases ih (c + 1) (by omega) (by omega) (by omega) hpc3
        (by rw [hreg3, hfr2 .x8 (by decide), hfr2a .x8 (by decide), hs0_1])
        (by rw [hreg3, hfr2 .x9 (by decide), hfr2a .x9 (by decide), hs1_1])
        (by rw [hreg3, hfr2 .x18 (by decide), hfr2a .x18 (by decide), hs2_1])
        (by rw [hreg3, hfr2 .x19 (by decide), hfr2a .x19 (by decide), hs3_1])
        (by rw [hreg3, hfr2 .x20 (by decide), hfr2a .x20 (by decide), hs4_1])
        (by rw [hreg3, hs5_2]) (by rw [hreg3, hs6_2])
        (by rw [hreg3, hfr2 .x23 (by decide), hfr2a .x23 (by decide), hs7_1])
        (by rw [hreg3, hs8_2])
        (by rw [hreg3, hfr2 .x25 (by decide), hfr2a .x25 (by decide), hs9_1])
        ((hkeep3 p p (by omega) le_rfl (Or.inl (by omega))).trans hpp)
        ((hkeep3 r p (by omega) (by omega) (Or.inr (by omega))).trans hrp)
        (fun hp1 => (hkeep3 (p - 1) (p - 1) (by omega) le_rfl (Or.inl (by omega))).trans (hpm1 hp1))
        (fun c' h1 h2 => (hkeep3 c'.val p c'.isLt (by omega) (Or.inr (by omega))).trans (hcp_all c' (by omega) h2))
        (fun c' h1 h2 => (hkeep3 r c'.val (by omega) h2 (Or.inr (by omega))).trans (hrc_all c' (by omega) h2))
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hs5f, hs7f, hmof, hwf, hkeepf⟩
      refine ⟨sf, RunsWithin.mono ((((hr1.thenDo hr2a).thenDo hr2).thenDo hr3).thenDo hrf) (by ring_nf; omega),
        hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hs5f, hs7f,
        hmo1.trans ((memEqOutside_of_mem_eq (hm3.trans hm21)).trans hmof), ?_, ?_⟩
      · intro c' h1 h2
        by_cases hceq : c'.val = c
        · have hce : c' = ⟨c, by omega⟩ := Fin.ext hceq
          rw [hce, hkeepf r c (by omega) hcr_le (Or.inr (by omega)), read256Int_of_mem_eq (hm3.trans hm21)]
          exact hval1
        · exact hwf c' (by omega) h2
      · intro r' c' hr' hc' hne
        rw [hkeepf r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))]
        exact hkeep3 r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))

def bareissBound : Nat → Nat | 1 => 73 | 2 => 628 | _ => 2630

/-- Outer row loop `bar_r` (`57..108 -> 109`): hoists `s9 = triAddr s0 r p`, `s8 = s9 + 32`. -/
private theorem bar_r_loop {regions : MemoryRegions} {s0 k outBase m p : Nat}
    {src dst : Fin 4 → Fin 4 → Int} {xpm1 : Int}
    (hlay : ValidScratch regions s0) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k) (hp : p < m)
    (hstep_eq : ∀ r' c' : Fin 4, p < c'.val → c'.val ≤ r'.val → r'.val < m + 1 →
      (if p = 0 then src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩
       else Int.tdiv (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩) xpm1)
      = dst r' c')
    (hstep_b : ∀ r' c' : Fin 4, p < c'.val → c'.val ≤ r'.val → r'.val < m + 1 →
      (p = 0 → |src ⟨p, by omega⟩ ⟨p, by omega⟩| ≤ 2 ^ 37 ∧ |src r' c'| ≤ 2 ^ 37 ∧ |src r' ⟨p, by omega⟩| ≤ 2 ^ 37 ∧ |src c' ⟨p, by omega⟩| ≤ 2 ^ 37) ∧
      (-(2 ^ 255) ≤ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' ∧ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ ∧ src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ ∧
        src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩ < 2 ^ 255) ∧
      (1 ≤ p → 1 ≤ xpm1 ∧ xpm1 < 2 ^ 128 ∧
        (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩).natAbs < 2 ^ 248 ∧
        (p = 1 → xpm1 < 2 ^ 38 ∧ (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩).natAbs < 2 ^ 156) ∧
        (p = 2 → (src ⟨p, by omega⟩ ⟨p, by omega⟩ * src r' c' - src r' ⟨p, by omega⟩ * src c' ⟨p, by omega⟩).natAbs < 2 ^ 248)))
    (rem : Nat) :
    ∀ {s : State} (r : Nat),
      p < r → r + rem = m + 1 → 1 ≤ rem →
      s.pc = pcOf 57 →
      s.getReg .x8 = BitVec.ofNat 64 s0 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x19 = BitVec.ofNat 64 m →
      s.getReg .x20 = BitVec.ofNat 64 p →
      s.getReg .x21 = BitVec.ofNat 64 r →
      s.getReg .x23 = BitVec.ofNat 64 (triAddr s0 p p) →
      read256Int s (triAddr s0 p p) = src ⟨p, by omega⟩ ⟨p, by omega⟩ →
      (1 ≤ p → read256Int s (triAddr s0 (p - 1) (p - 1)) = xpm1) →
      (∀ r' : Fin 4, p < r'.val → r'.val < m + 1 → read256Int s (triAddr s0 r'.val p) = src r' ⟨p, by omega⟩) →
      (∀ r' c' : Fin 4, r ≤ r'.val → p < c'.val → c'.val ≤ r'.val → r'.val < m + 1 →
        read256Int s (triAddr s0 r'.val c'.val) = src r' c') →
      ∃ s', RunsWithin regions Prog.image s s' ((barCellCyc p + 3) * ((m - p) * (m - p + 1) / 2 - (r - p - 1) * (r - p) / 2) + 17 * rem) ∧
        s'.pc = pcOf 109 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
        s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x19 = BitVec.ofNat 64 m ∧
        s'.getReg .x20 = BitVec.ofNat 64 p ∧
        MemEqOutside s s' (s0 + 128) (s0 + 512) ∧
        (∀ r' c' : Fin 4, r ≤ r'.val → p < c'.val → c'.val ≤ r'.val → r'.val < m + 1 →
          read256Int s' (triAddr s0 r'.val c'.val) = dst r' c') ∧
        (∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' < r ∨ c' ≤ p) →
          read256Int s' (triAddr s0 r' c') = read256Int s (triAddr s0 r' c')) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro s r hpr hrr _ hpc hs0 hs1 hs2 hs3 hs4 hs5 hs7 hpp hpm1 hrp_all hrc_all
    have hrm : r < m + 1 := by omega
    have hrk : r < k := by omega
    have hr_lt4 : r < 4 := by omega
    -- 57..62: s9 = triAddr s0 r p; s8 = s9 + 32 = triAddr s0 r (p+1); s6 = p + 1
    rcases step_addi (regions := regions) (Prog.f_57 s hpc) hpc with ⟨a1, hra1, hpca1, hma1, hrda1, hfra1⟩
    rcases step_addi (regions := regions) (Prog.f_58 a1 hpca1) hpca1 with ⟨a2, hra2, hpca2, hma2, hrda2, hfra2⟩
    rcases step_jal (regions := regions) (target := 258) (Prog.f_59 a2 hpca2) hpca2 (by decide) with ⟨a3, hra3, hpca3, hma3, hrda3, hfra3⟩
    rcases spec_tri_ptr regions a3 s0 r p 60 hpca3
      (by rw [hfra3 .x8 (by decide), hfra2 .x8 (by decide), hfra1 .x8 (by decide), hs0])
      (by rw [hfra3 .x10 (by decide), hfra2 .x10 (by decide), hrda1 (by decide), hs5, bv64_add_zero])
      (by rw [hfra3 .x11 (by decide), hrda2 (by decide), hfra1 .x20 (by decide), hs4, bv64_add_zero])
      (hrda3 (by decide)) (by decide) hr_lt4 (by omega) with ⟨a4, hra4, hpca4, hma4, ha0_4, hrega4⟩
    rcases step_addi (regions := regions) (Prog.f_60 a4 hpca4) hpca4 with ⟨a5, hra5, hpca5, hma5, hrda5, hfra5⟩
    rcases step_addi (regions := regions) (Prog.f_61 a5 hpca5) hpca5 with ⟨a6, hra6, hpca6, hma6, hrda6, hfra6⟩
    rcases step_addi (regions := regions) (Prog.f_62 a6 hpca6) hpca6 with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
    have hm10 : s1.mem = s.mem := hm1s.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
    have hrun_hd : RunsWithin regions Prog.image s s1 15 :=
      RunsWithin.mono ((((((hra1.thenDo hra2).thenDo hra3).thenDo hra4).thenDo hra5).thenDo hra6).thenDo hr1) (by decide)
    have hps1 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x23] : List Reg), s1.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfr1 _ (by decide), hfra6 _ (by decide), hfra5 _ (by decide), hrega4 _ (by decide), hfra3 _ (by decide), hfra2 _ (by decide), hfra1 _ (by decide)]
    have hs9_1 : s1.getReg .x25 = BitVec.ofNat 64 (triAddr s0 r p) := by rw [hfr1 .x25 (by decide), hfra6 .x25 (by decide), hrda5 (by decide), ha0_4, bv64_add_zero]
    have hs8_1 : s1.getReg .x24 = BitVec.ofNat 64 (triAddr s0 r (p + 1)) := by
      rw [hfr1 .x24 (by decide), hrda6 (by decide), hrda5 (by decide), ha0_4, bv64_add_zero, bv64_add_off _ 32 _ rfl]; unfold triAddr triIdx; congr 1
    have hs6_1 : s1.getReg .x22 = BitVec.ofNat 64 (p + 1) := by
      rw [hrd1 (by decide), hfra6 .x20 (by decide), hfra5 .x20 (by decide), hrega4 .x20 (by decide), hfra3 .x20 (by decide), hfra2 .x20 (by decide), hfra1 .x20 (by decide), hs4, bv64_add_one]
    rcases bar_c_loop hlay hk4 (by omega) hpr hrk
      (fun c' h1 h2 => hstep_eq ⟨r, hr_lt4⟩ c' h1 h2 hrm)
      (fun c' h1 h2 => hstep_b ⟨r, hr_lt4⟩ c' h1 h2 hrm)
      (r - p) (p + 1) (by omega) (by omega) (by omega) hpc1
      ((hps1 .x8 (by decide)).trans hs0) ((hps1 .x9 (by decide)).trans hs1)
      ((hps1 .x18 (by decide)).trans hs2) ((hps1 .x19 (by decide)).trans hs3)
      ((hps1 .x20 (by decide)).trans hs4) ((hps1 .x21 (by decide)).trans hs5)
      hs6_1 ((hps1 .x23 (by decide)).trans hs7) hs8_1 hs9_1
      (by rw [read256Int_of_mem_eq hm10]; exact hpp)
      (by rw [read256Int_of_mem_eq hm10]; exact hrp_all ⟨r, hr_lt4⟩ hpr hrm)
      (fun hp1 => by rw [read256Int_of_mem_eq hm10]; exact hpm1 hp1)
      (fun c' h1 h2 => by rw [read256Int_of_mem_eq hm10]; exact hrp_all c' (by omega) (by omega))
      (fun c' h1 h2 => by rw [read256Int_of_mem_eq hm10]; exact hrc_all ⟨r, hr_lt4⟩ c' le_rfl (by omega) h2 hrm)
      with ⟨s2, hr2, hpc2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hs7_2, hmo2, hwf2, hkeep2⟩
    -- 107: addi s5, s5, 1; 108: bge s3, s5, 57
    rcases step_addi (regions := regions) (Prog.f_107 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have hs5_3 : s3.getReg .x21 = BitVec.ofNat 64 (r + 1) := by rw [hrd3 (by decide), hs5_2, bv64_add_one]
    have hs3_3 : s3.getReg .x19 = BitVec.ofNat 64 m := by rw [hfr3 .x19 (by decide), hs3_2]
    cases rem' with
    | zero =>
      have hrm_eq : r = m := by omega
      have hlt_bv : BitVec.slt (s3.getReg .x19) (s3.getReg .x21) = true := by
        rw [hs3_3, hs5_3, bv64_slt_ofNat_iff m (r + 1) (by omega) (by omega)]; simp [show m < r + 1 by omega]
      rcases step_bge_false (regions := regions) (Prog.f_108 s3 hpc3) hpc3 hlt_bv with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hcyc : 15 + (barCellCyc p + 3) * (r - p) + 1 + 1 ≤
          (barCellCyc p + 3) * ((m - p) * (m - p + 1) / 2 - (r - p - 1) * (r - p) / 2) + 17 * 1 := by
        have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        subst hrm_eq; rcases hm_cases with rfl | rfl | rfl <;> interval_cases p <;> decide
      refine ⟨s4, RunsWithin.mono (((hrun_hd.thenDo hr2).thenDo hr3).thenDo hr4) hcyc, hpc4,
        by rw [hreg4, hfr3 .x8 (by decide), hs0_2], by rw [hreg4, hfr3 .x9 (by decide), hs1_2],
        by rw [hreg4, hfr3 .x18 (by decide), hs2_2], by rw [hreg4, hs3_3],
        by rw [hreg4, hfr3 .x20 (by decide), hs4_2],
        (memEqOutside_of_mem_eq hm10).trans (hmo2.trans (memEqOutside_of_mem_eq (hm4.trans hm3))), ?_, ?_⟩
      · intro r' c' h1 h2 h3 h4
        have hre : r' = ⟨r, hr_lt4⟩ := Fin.ext (by dsimp; omega)
        rw [hre, read256Int_of_mem_eq (hm4.trans hm3)]; exact hwf2 c' (by omega) (by rw [hre] at h3; exact h3)
      · intro r' c' hr' hc' hne
        rw [read256Int_of_mem_eq (hm4.trans hm3), hkeep2 r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega)),
            read256Int_of_mem_eq hm10]
    | succ rem'' =>
      have hge_bv : BitVec.slt (s3.getReg .x19) (s3.getReg .x21) = false := by
        rw [hs3_3, hs5_3, bv64_slt_ofNat_iff m (r + 1) (by omega) (by omega)]; simp [show ¬(m < r + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 57) (Prog.f_108 s3 hpc3) hpc3 hge_bv (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hkeep4 : ∀ r' c' : Nat, r' < 4 → c' ≤ r' → (r' ≠ r ∨ c' < p + 1) →
          read256Int s4 (triAddr s0 r' c') = read256Int s (triAddr s0 r' c') :=
        fun r' c' hr' hc' hne => (read256Int_of_mem_eq (hm4.trans hm3)).trans ((hkeep2 r' c' hr' hc' hne).trans (read256Int_of_mem_eq hm10))
      rcases ih (r + 1) (by omega) (by omega) (by omega) hpc4
        (by rw [hreg4, hfr3 .x8 (by decide), hs0_2]) (by rw [hreg4, hfr3 .x9 (by decide), hs1_2])
        (by rw [hreg4, hfr3 .x18 (by decide), hs2_2]) (by rw [hreg4, hs3_3])
        (by rw [hreg4, hfr3 .x20 (by decide), hs4_2]) (by rw [hreg4, hs5_3])
        (by rw [hreg4, hfr3 .x23 (by decide), hs7_2])
        ((hkeep4 p p (by omega) le_rfl (Or.inl (by omega))).trans hpp)
        (fun hp1 => (hkeep4 (p - 1) (p - 1) (by omega) le_rfl (Or.inl (by omega))).trans (hpm1 hp1))
        (fun r' h1 h2 => (hkeep4 r'.val p r'.isLt (by omega) (Or.inr (by omega))).trans (hrp_all r' h1 h2))
        (fun r' c' h1 h2 h3 h4 => (hkeep4 r'.val c'.val r'.isLt h3 (Or.inl (by omega))).trans (hrc_all r' c' (by omega) h2 h3 h4))
        with ⟨sf, hrf, hpcf, hs0f, hs1f, hs2f, hs3f, hs4f, hmof, hwf, hkeepf⟩
      have hcyc : 15 + (barCellCyc p + 3) * (r - p) + 1 + 1 +
          ((barCellCyc p + 3) * ((m - p) * (m - p + 1) / 2 - (r + 1 - p - 1) * (r + 1 - p) / 2) + 17 * (rem'' + 1)) ≤
          (barCellCyc p + 3) * ((m - p) * (m - p + 1) / 2 - (r - p - 1) * (r - p) / 2) + 17 * (rem'' + 2) := by
        have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm_cases with rfl | rfl | rfl <;> interval_cases p <;> interval_cases r <;> simp [barCellCyc] <;> omega
      refine ⟨sf, RunsWithin.mono ((((hrun_hd.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrf) hcyc,
        hpcf, hs0f, hs1f, hs2f, hs3f, hs4f,
        (memEqOutside_of_mem_eq hm10).trans (hmo2.trans ((memEqOutside_of_mem_eq (hm4.trans hm3)).trans hmof)), ?_, ?_⟩
      · intro r' c' h1 h2 h3 h4
        by_cases hreq : r'.val = r
        · have hre : r' = ⟨r, hr_lt4⟩ := Fin.ext hreq
          rw [hre, hkeepf r c'.val (by omega) (by rw [hre] at h3; exact h3) (Or.inl (by omega)),
              read256Int_of_mem_eq (hm4.trans hm3)]
          exact hwf2 c' (by omega) (by rw [hre] at h3; exact h3)
        · exact hwf r' c' (by omega) h2 h3 h4
      · intro r' c' hr' hc' hne
        rw [hkeepf r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl (by omega); exact Or.inr h2)]
        exact hkeep4 r' c' hr' hc' (by rcases hne with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))

/-- Pivot entry helper (`52..56 -> 57`): sets `s7 = triAddr s0 p p`, `s5 = p + 1` (`14` cycles). -/
private theorem bar_p_head {regions : MemoryRegions} {s : State} {s0 k outBase m p : Nat}
    (hp4 : p < 4)
    (hpc : s.pc = pcOf 52)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase) (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 p) :
    ∃ s', RunsWithin regions Prog.image s s' 14 ∧
      s'.pc = pcOf 57 ∧ s'.mem = s.mem ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧ s'.getReg .x19 = BitVec.ofNat 64 m ∧
      s'.getReg .x20 = BitVec.ofNat 64 p ∧ s'.getReg .x21 = BitVec.ofNat 64 (p + 1) ∧
      s'.getReg .x23 = BitVec.ofNat 64 (triAddr s0 p p) := by
  rcases step_addi (regions := regions) (Prog.f_52 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_53 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_jal (regions := regions) (target := 258) (Prog.f_54 s2 hpc2) hpc2 (by decide) with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases spec_tri_ptr regions s3 s0 p p 55 hpc3
    (by rw [hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0])
    (by rw [hfr3 .x10 (by decide), hfr2 .x10 (by decide), hrd1 (by decide), hs4, bv64_add_zero])
    (by rw [hfr3 .x11 (by decide), hrd2 (by decide), hfr1 .x20 (by decide), hs4, bv64_add_zero])
    (hrd3 (by decide)) (by decide) hp4 le_rfl with ⟨s4, hr4, hpc4, hm4, ha0_4, hreg4⟩
  rcases step_addi (regions := regions) (Prog.f_55 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  rcases step_addi (regions := regions) (Prog.f_56 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have hps6 : ∀ reg ∈ ([.x8, .x9, .x18, .x19, .x20] : List Reg), s6.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl <;>
      rw [hfr6 _ (by decide), hfr5 _ (by decide), hreg4 _ (by decide), hfr3 _ (by decide), hfr2 _ (by decide), hfr1 _ (by decide)]
  exact ⟨s6, RunsWithin.mono (((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6) (by decide),
    hpc6, hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))),
    (hps6 .x8 (by decide)).trans hs0, (hps6 .x9 (by decide)).trans hs1,
    (hps6 .x18 (by decide)).trans hs2, (hps6 .x19 (by decide)).trans hs3,
    (hps6 .x20 (by decide)).trans hs4,
    by rw [hrd6 (by decide), hfr5 .x20 (by decide), hreg4 .x20 (by decide), hfr3 .x20 (by decide), hfr2 .x20 (by decide), hfr1 .x20 (by decide), hs4, bv64_add_one],
    by rw [hfr6 .x23 (by decide), hrd5 (by decide), ha0_4, bv64_add_zero]⟩

/-- Stage 2 (v3): Prefix in-place lower-triangle Bareiss (`51..110 -> 111`), `≤ bareissBound m` cycles. -/
theorem spec_bareiss {regions : MemoryRegions} {s : State} {s0 k outBase m : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) (hm1 : 1 ≤ m) (hmk : m < k)
    (hpad : RowPadded k B) (hdet : (extractBasis hk4 B).det ≠ 0)
    (hpc : s.pc = pcOf 51)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 m)
    (hB : BasisInMem s s0 B)
    (hM : TriInMem s s0 (m + 1) (gram B))
    (hBnorm : ∀ i : Fin 4, i.val < k → normSq4 (B i) ≤ 2 ^ 37) :
    ∃ s', RunsWithin regions Prog.image s s' (bareissBound m) ∧
      s'.pc = pcOf 111 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x19 = BitVec.ofNat 64 m ∧
      BasisInMem s' s0 B ∧
      TriBareissInMem s' s0 (m + 1) B ∧
      MemEqOutside s s' (s0 + 128) (s0 + 512) := by
  have hd_pos := barD_pos (by omega) hk4 B hpad hdet
  rcases step_addi (regions := regions) (Prog.f_51 s hpc) hpc with ⟨s1, hr1, hpc1, hm1s, hrd1, hfr1⟩
  have hs4_1 : s1.getReg .x20 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
  rcases bar_p_head (p := 0) (by decide) hpc1
    (by rw [hfr1 .x8 (by decide), hs0]) (by rw [hfr1 .x9 (by decide), hs1])
    (by rw [hfr1 .x18 (by decide), hs2]) (by rw [hfr1 .x19 (by decide), hs3]) hs4_1
    with ⟨s2, hr2, hpc2, hm2, hs0_2, hs1_2, hs2_2, hs3_2, hs4_2, hs5_2, hs7_2⟩
  have hm20 : s2.mem = s.mem := hm2.trans hm1s
  have h0b : ∀ r' c' : Fin 4, 0 < c'.val → c'.val ≤ r'.val → r'.val < m + 1 →
      (0 = 0 → |gram B 0 0| ≤ 2 ^ 37 ∧ |gram B r' c'| ≤ 2 ^ 37 ∧ |gram B r' 0| ≤ 2 ^ 37 ∧ |gram B c' 0| ≤ 2 ^ 37) ∧
      (-(2 ^ 255) ≤ gram B 0 0 * gram B r' c' ∧ gram B 0 0 * gram B r' c' < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ gram B r' 0 * gram B c' 0 ∧ gram B r' 0 * gram B c' 0 < 2 ^ 255) ∧
      (-(2 ^ 255) ≤ gram B 0 0 * gram B r' c' - gram B r' 0 * gram B c' 0 ∧
        gram B 0 0 * gram B r' c' - gram B r' 0 * gram B c' 0 < 2 ^ 255) ∧
      (1 ≤ 0 → 1 ≤ (1 : Int) ∧ (1 : Int) < 2 ^ 128 ∧ (gram B 0 0 * gram B r' c' - gram B r' 0 * gram B c' 0).natAbs < 2 ^ 248 ∧
        (0 = 1 → (1 : Int) < 2 ^ 38 ∧ (gram B 0 0 * gram B r' c' - gram B r' 0 * gram B c' 0).natAbs < 2 ^ 156) ∧
        (0 = 2 → (gram B 0 0 * gram B r' c' - gram B r' 0 * gram B c' 0).natAbs < 2 ^ 248)) := by
    intro r' c' _ hcr hrm
    have h00 : |gram B 0 0| ≤ 2 ^ 37 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm 0 (by omega)) (hBnorm 0 (by omega))
    have hrc : |gram B r' c'| ≤ 2 ^ 37 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm r' (by omega)) (hBnorm c' (by omega))
    have hr0 : |gram B r' 0| ≤ 2 ^ 37 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm r' (by omega)) (hBnorm 0 (by omega))
    have hc0 : |gram B c' 0| ≤ 2 ^ 37 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm c' (by omega)) (hBnorm 0 (by omega))
    have h00' := abs_le.mp h00; have hrc' := abs_le.mp hrc; have hr0' := abs_le.mp hr0; have hc0' := abs_le.mp hc0
    have hm1' : -(2 ^ 74 : Int) ≤ gram B 0 0 * gram B r' c' ∧ gram B 0 0 * gram B r' c' ≤ 2 ^ 74 := ⟨by nlinarith, by nlinarith⟩
    have hm2' : -(2 ^ 74 : Int) ≤ gram B r' 0 * gram B c' 0 ∧ gram B r' 0 * gram B c' 0 ≤ 2 ^ 74 := ⟨by nlinarith, by nlinarith⟩
    exact ⟨fun _ => ⟨h00, hrc, hr0, hc0⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, fun h => by omega⟩
  -- p = 0 pass
  rcases bar_r_loop (p := 0) (src := gram B) (dst := barU1 B) (xpm1 := 1) hlay hk4 hm1 hmk (by omega)
    (fun r' c' _ _ _ => by simp [barU1]) h0b m 1 (by omega) (by omega) hm1 hpc2
    hs0_2 hs1_2 hs2_2 hs3_2 hs4_2 hs5_2 hs7_2
    (by rw [read256Int_of_mem_eq hm20]; exact hM 0 0 le_rfl (by omega))
    (fun h => by omega)
    (fun r' _ hrm => by rw [read256Int_of_mem_eq hm20]; exact hM r' 0 (Nat.zero_le _) hrm)
    (fun r' c' _ _ hcr hrm => by rw [read256Int_of_mem_eq hm20]; exact hM r' c' hcr hrm)
    with ⟨s3, hr3, hpc3, hs0_3, hs1_3, hs2_3, hs3_3, hs4_3, hmo3, hw3, hkeep3⟩
  have hmo3_0 : MemEqOutside s s3 (s0 + 128) (s0 + 512) := (memEqOutside_of_mem_eq hm20).trans hmo3
  have hU1_mem : ∀ r' c' : Fin 4, c'.val ≤ r'.val → r'.val < m + 1 →
      read256Int s3 (triAddr s0 r'.val c'.val) = if c'.val = 0 then gram B r' 0 else barU1 B r' c' := by
    intro r' c' hcr hrm
    by_cases hc0 : c'.val = 0
    · have hce : c' = 0 := Fin.ext hc0
      rw [ite_eq_left hc0, hce]; dsimp only [Fin.val_zero]
      rw [hkeep3 r'.val 0 r'.isLt (Nat.zero_le _) (Or.inr le_rfl), read256Int_of_mem_eq hm20]
      exact hM r' 0 (Nat.zero_le _) hrm
    · rw [ite_eq_right hc0]; exact hw3 r' c' (by omega) (by omega) hcr hrm
  -- 109: addi s4, s4, 1; 110: blt s4, s3, 52
  rcases step_addi (regions := regions) (Prog.f_109 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hs4_4 : s4.getReg .x20 = BitVec.ofNat 64 1 := by rw [hrd4 (by decide), hs4_3, bv64_add_one]
  have hs3_4 : s4.getReg .x19 = BitVec.ofNat 64 m := by rw [hfr4 .x19 (by decide), hs3_3]
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hge_bv : BitVec.slt (s4.getReg .x20) (s4.getReg .x19) = false := by
      rw [hs4_4, hs3_4, bv64_slt_ofNat_iff 1 1 (by decide) (by decide)]; decide
    rcases step_blt_false (regions := regions) (Prog.f_110 s4 hpc4) hpc4 hge_bv with ⟨sf, hrf, hpcf, hmf, hregf⟩
    have hmof : MemEqOutside s sf (s0 + 128) (s0 + 512) := hmo3_0.trans (memEqOutside_of_mem_eq (hmf.trans hm4))
    refine ⟨sf, RunsWithin.mono (((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrf)) (by decide), hpcf,
      by rw [hregf, hfr4 .x8 (by decide), hs0_3], by rw [hregf, hfr4 .x9 (by decide), hs1_3],
      by rw [hregf, hfr4 .x18 (by decide), hs2_3], by rw [hregf, hs3_4],
      basisInMem_of_memEqOutside hlay hB hmof le_rfl, ⟨?_, ?_⟩, hmof⟩
    · intro r hr; rw [read256Int_of_mem_eq (hmf.trans hm4), hU1_mem r r le_rfl hr]
      have : r = 0 ∨ r = 1 := by fin_cases r <;> simp_all
      rcases this with rfl | rfl <;> simp [barD, barD1, barD2, barU1, gram, normSq4]
    · intro r c hcr hrm; rw [read256Int_of_mem_eq (hmf.trans hm4), hU1_mem r c (by omega) hrm]
      have hr1' : r = 1 := by fin_cases r <;> simp_all <;> omega
      have hc0' : c = 0 := by fin_cases c <;> simp_all <;> omega
      subst hr1'; subst hc0'; simp [barNu, gram]
  · -- m >= 2: run p = 1 pass!
    have hm2_ge : 2 ≤ m := by omega
    have hlt_bv : BitVec.slt (s4.getReg .x20) (s4.getReg .x19) = true := by
      rw [hs4_4, hs3_4, bv64_slt_ofNat_iff 1 m (by decide) (by omega)]; simp [show 1 < m by omega]
    rcases step_blt_true (regions := regions) (target := 52) (Prog.f_110 s4 hpc4) hpc4 hlt_bv (by decide)
      with ⟨s5, hr5, hpc5, hm5, hreg5⟩
    rcases bar_p_head (p := 1) (by decide) hpc5
      (by rw [hreg5, hfr4 .x8 (by decide), hs0_3]) (by rw [hreg5, hfr4 .x9 (by decide), hs1_3])
      (by rw [hreg5, hfr4 .x18 (by decide), hs2_3]) (by rw [hreg5, hs3_4]) (by rw [hreg5, hs4_4])
      with ⟨s6, hr6, hpc6, hm6, hs0_6, hs1_6, hs2_6, hs3_6, hs4_6, hs5_6, hs7_6⟩
    have hm63 : s6.mem = s3.mem := hm6.trans (hm5.trans hm4)
    have hd1_pos : 0 < barD1 B := hd_pos 1 (by omega)
    have hd1_le : barD1 B ≤ 2 ^ 37 := by simpa [barD1, gram, normSq4] using hBnorm 0 (by omega)
    have h1eq : ∀ r' c' : Fin 4, 1 < c'.val → c'.val ≤ r'.val → r'.val < m + 1 →
        (if (1 : Nat) = 0 then barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1
         else Int.tdiv (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1) (barD1 B)) = barU2 B r' c' := by
      intro r' c' hc1 hcr _
      simp only [show ¬((1 : Nat) = 0) by decide, ↓reduceIte]
      have hdiv := bareiss_p1_id B r' c'
      change barD1 B * barU2 B r' c' = barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 at hdiv
      rw [← hdiv, Int.mul_tdiv_cancel_left _ (by omega)]
    have h1b : ∀ r' c' : Fin 4, 1 < c'.val → c'.val ≤ r'.val → r'.val < m + 1 →
        ((1 : Nat) = 0 → |barU1 B 1 1| ≤ 2 ^ 37 ∧ |barU1 B r' c'| ≤ 2 ^ 37 ∧ |barU1 B r' 1| ≤ 2 ^ 37 ∧ |barU1 B c' 1| ≤ 2 ^ 37) ∧
        (-(2 ^ 255) ≤ barU1 B 1 1 * barU1 B r' c' ∧ barU1 B 1 1 * barU1 B r' c' < 2 ^ 255) ∧
        (-(2 ^ 255) ≤ barU1 B r' 1 * barU1 B c' 1 ∧ barU1 B r' 1 * barU1 B c' 1 < 2 ^ 255) ∧
        (-(2 ^ 255) ≤ barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 ∧
          barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1 < 2 ^ 255) ∧
        (1 ≤ (1 : Nat) → 1 ≤ barD1 B ∧ barD1 B < 2 ^ 128 ∧
          (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1).natAbs < 2 ^ 248 ∧
          ((1 : Nat) = 1 → barD1 B < 2 ^ 38 ∧ (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1).natAbs < 2 ^ 156) ∧
          ((1 : Nat) = 2 → (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1).natAbs < 2 ^ 248)) := by
      intro r' c' hc1 hcr hrm
      have h11 := barU1_abs_le (B := B) (i := 1) (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by omega)) (hBnorm 1 (by omega)) (hBnorm 1 (by omega))
      have hrc := barU1_abs_le (B := B) (i := r') (j := c') (M := 2 ^ 37) (by decide) (hBnorm 0 (by omega)) (hBnorm r' (by omega)) (hBnorm c' (by omega))
      have hr1 := barU1_abs_le (B := B) (i := r') (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by omega)) (hBnorm r' (by omega)) (hBnorm 1 (by omega))
      have hc1' := barU1_abs_le (B := B) (i := c') (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by omega)) (hBnorm c' (by omega)) (hBnorm 1 (by omega))
      have h74 : (2 ^ 37 : Int) ^ 2 = 2 ^ 74 := by decide
      rw [h74] at h11 hrc hr1 hc1'
      have ha_abs : |barU1 B 1 1 * barU1 B r' c'| ≤ 2 ^ 148 := by
        rw [abs_mul]; exact le_trans (mul_le_mul h11 hrc (abs_nonneg _) (by decide)) (by decide)
      have hb_abs : |barU1 B r' 1 * barU1 B c' 1| ≤ 2 ^ 148 := by
        rw [abs_mul]; exact le_trans (mul_le_mul hr1 hc1' (abs_nonneg _) (by decide)) (by decide)
      have ha := abs_le.mp ha_abs
      have hb := abs_le.mp hb_abs
      have hdif_le : (barU1 B 1 1 * barU1 B r' c' - barU1 B r' 1 * barU1 B c' 1).natAbs ≤ 2 ^ 149 := by omega
      exact ⟨fun h => by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        fun _ => ⟨by omega, by omega, lt_of_le_of_lt hdif_le (Nat.pow_lt_pow_right (by decide) (by decide)),
          fun _ => ⟨by omega, lt_of_le_of_lt hdif_le (Nat.pow_lt_pow_right (by decide) (by decide))⟩, fun h => by omega⟩⟩
    rcases bar_r_loop (p := 1) (src := barU1 B) (dst := barU2 B) (xpm1 := barD1 B) hlay hk4 hm1 hmk (by omega)
      h1eq h1b (m - 1) 2 (by omega) (by omega) (by omega) hpc6
      hs0_6 hs1_6 hs2_6 hs3_6 hs4_6 hs5_6 hs7_6
      (by rw [read256Int_of_mem_eq hm63]; simpa using hU1_mem 1 1 le_rfl (by omega))
      (fun _ => by rw [read256Int_of_mem_eq hm63]; simpa [barD1, gram] using hU1_mem 0 0 le_rfl (by omega))
      (fun r' hr1 hrm => by rw [read256Int_of_mem_eq hm63]; simpa using hU1_mem r' 1 (by omega) hrm)
      (fun r' c' _ hc1 hcr hrm => by rw [read256Int_of_mem_eq hm63, hU1_mem r' c' hcr hrm, ite_eq_right (by omega)])
      with ⟨s7, hr7, hpc7, hs0_7, hs1_7, hs2_7, hs3_7, hs4_7, hmo7, hw7, hkeep7⟩
    have hmo7_0 : MemEqOutside s s7 (s0 + 128) (s0 + 512) := hmo3_0.trans ((memEqOutside_of_mem_eq hm63).trans hmo7)
    have hU2_mem : ∀ r' c' : Fin 4, c'.val ≤ r'.val → r'.val < m + 1 →
        read256Int s7 (triAddr s0 r'.val c'.val) =
          if c'.val = 0 then gram B r' 0 else if c'.val = 1 then barU1 B r' 1 else barU2 B r' c' := by
      intro r' c' hcr hrm
      by_cases hc0 : c'.val = 0
      · have hce : c' = 0 := Fin.ext hc0
        rw [ite_eq_left hc0, hce]; dsimp only [Fin.val_zero]
        rw [hkeep7 r'.val 0 r'.isLt (Nat.zero_le _) (Or.inr (by omega)), read256Int_of_mem_eq hm63]
        simpa using hU1_mem r' 0 (Nat.zero_le _) hrm
      · by_cases hc1 : c'.val = 1
        · have hce : c' = 1 := Fin.ext hc1
          rw [ite_eq_right hc0, ite_eq_left hc1, hce]; dsimp only [Fin.val_one]
          rw [hkeep7 r'.val 1 r'.isLt (by omega) (Or.inr le_rfl), read256Int_of_mem_eq hm63]
          simpa using hU1_mem r' 1 (by omega) hrm
        · rw [ite_eq_right hc0, ite_eq_right hc1]; exact hw7 r' c' (by omega) (by omega) hcr hrm
    -- 109: addi s4, s4, 1; 110: blt s4, s3, 52
    rcases step_addi (regions := regions) (Prog.f_109 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    have hs4_8 : s8.getReg .x20 = BitVec.ofNat 64 2 := by rw [hrd8 (by decide), hs4_7, bv64_add_one]
    have hs3_8 : s8.getReg .x19 = BitVec.ofNat 64 m := by rw [hfr8 .x19 (by decide), hs3_7]
    by_cases hm_eq2 : m = 2
    · subst hm_eq2
      have hge_bv : BitVec.slt (s8.getReg .x20) (s8.getReg .x19) = false := by
        rw [hs4_8, hs3_8, bv64_slt_ofNat_iff 2 2 (by decide) (by decide)]; decide
      rcases step_blt_false (regions := regions) (Prog.f_110 s8 hpc8) hpc8 hge_bv with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmof : MemEqOutside s sf (s0 + 128) (s0 + 512) := hmo7_0.trans (memEqOutside_of_mem_eq (hmf.trans hm8))
      refine ⟨sf, RunsWithin.mono ((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hrf) (by decide), hpcf,
        by rw [hregf, hfr8 .x8 (by decide), hs0_7], by rw [hregf, hfr8 .x9 (by decide), hs1_7],
        by rw [hregf, hfr8 .x18 (by decide), hs2_7], by rw [hregf, hs3_8],
        basisInMem_of_memEqOutside hlay hB hmof le_rfl, ⟨?_, ?_⟩, hmof⟩
      · intro r hr; rw [read256Int_of_mem_eq (hmf.trans hm8), hU2_mem r r le_rfl hr]
        have hr_cases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 := by omega
        rcases hr_cases with h | h | h
        · have he : r = 0 := Fin.ext h; subst he; simp [barD, barD1, gram]
        · have he : r = 1 := Fin.ext h; subst he; simp [barD, barD2]
        · have he : r = 2 := Fin.ext h; subst he; simp [barD, barD3]
      · intro r c hcr hrm; rw [read256Int_of_mem_eq (hmf.trans hm8), hU2_mem r c (by omega) hrm]
        fin_cases r <;> fin_cases c <;> (try (dsimp at hcr hrm; omega)) <;> simp [barNu]
    · -- m = 3 (k = 4): run p = 2 pass (1 cell: r = 3, c = 3)!
      have hm3_eq : m = 3 := by omega
      have hk4_eq : k = 4 := by omega
      subst hm3_eq; subst hk4_eq
      have hlt_bv : BitVec.slt (s8.getReg .x20) (s8.getReg .x19) = true := by
        rw [hs4_8, hs3_8, bv64_slt_ofNat_iff 2 3 (by decide) (by decide)]; decide
      rcases step_blt_true (regions := regions) (target := 52) (Prog.f_110 s8 hpc8) hpc8 hlt_bv (by decide)
        with ⟨s9, hr9, hpc9, hm9, hreg9⟩
      rcases bar_p_head (p := 2) (by decide) hpc9
        (by rw [hreg9, hfr8 .x8 (by decide), hs0_7]) (by rw [hreg9, hfr8 .x9 (by decide), hs1_7])
        (by rw [hreg9, hfr8 .x18 (by decide), hs2_7]) (by rw [hreg9, hs3_8]) (by rw [hreg9, hs4_8])
        with ⟨s10, hr10, hpc10, hm10, hs0_10, hs1_10, hs2_10, hs3_10, hs4_10, hs5_10, hs7_10⟩
      have hm10_7 : s10.mem = s7.mem := hm10.trans (hm9.trans hm8)
      have hd2_pos : 0 < barD2 B := hd_pos 2 (by decide)
      have hd2_le : barD2 B ≤ 2 ^ 74 := by
        have h := barU1_abs_le (B := B) (i := 1) (j := 1) (M := 2 ^ 37) (by decide) (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm 1 (by decide))
        have h74 : (2 ^ 37 : Int) ^ 2 = 2 ^ 74 := by decide
        rw [h74, abs_le] at h; simpa [barD2] using h.2
      have h2eq : ∀ r' c' : Fin 4, 2 < c'.val → c'.val ≤ r'.val → r'.val < 3 + 1 →
          (if (2 : Nat) = 0 then barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2
           else Int.tdiv (barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2) (barD2 B)) = gramDet4 B := by
        intro r' c' hc2 hcr _
        simp only [show ¬((2 : Nat) = 0) by decide, ↓reduceIte]
        have hr3' : r' = 3 := Fin.ext (by omega)
        have hc3' : c' = 3 := Fin.ext (by omega)
        subst hr3'; subst hc3'
        have hid := bareiss_p2_id B
        change barD2 B * gramDet4 B = barU2 B 2 2 * barU2 B 3 3 - barU2 B 3 2 * barU2 B 3 2 at hid
        rw [← hid, Int.mul_tdiv_cancel_left _ (by omega)]
      have h2b : ∀ r' c' : Fin 4, 2 < c'.val → c'.val ≤ r'.val → r'.val < 3 + 1 →
          ((2 : Nat) = 0 → |barU2 B 2 2| ≤ 2 ^ 37 ∧ |barU2 B r' c'| ≤ 2 ^ 37 ∧ |barU2 B r' 2| ≤ 2 ^ 37 ∧ |barU2 B c' 2| ≤ 2 ^ 37) ∧
          (-(2 ^ 255) ≤ barU2 B 2 2 * barU2 B r' c' ∧ barU2 B 2 2 * barU2 B r' c' < 2 ^ 255) ∧
          (-(2 ^ 255) ≤ barU2 B r' 2 * barU2 B c' 2 ∧ barU2 B r' 2 * barU2 B c' 2 < 2 ^ 255) ∧
          (-(2 ^ 255) ≤ barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2 ∧
            barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2 < 2 ^ 255) ∧
          (1 ≤ (2 : Nat) → 1 ≤ barD2 B ∧ barD2 B < 2 ^ 128 ∧
            (barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2).natAbs < 2 ^ 248 ∧
            ((2 : Nat) = 1 → barD2 B < 2 ^ 38 ∧ (barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2).natAbs < 2 ^ 156) ∧
            ((2 : Nat) = 2 → (barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2).natAbs < 2 ^ 248)) := by
        intro r' c' hc2 hcr _
        have h22 := barU2_abs_le (B := B) (i := 2) (j := 2) (M := 2 ^ 37) (by decide) hd1_pos hd2_pos (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm 2 (by decide)) (hBnorm 2 (by decide))
        have hrc := barU2_abs_le (B := B) (i := r') (j := c') (M := 2 ^ 37) (by decide) hd1_pos hd2_pos (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm r' (by omega)) (hBnorm c' (by omega))
        have hr2 := barU2_abs_le (B := B) (i := r') (j := 2) (M := 2 ^ 37) (by decide) hd1_pos hd2_pos (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm r' (by omega)) (hBnorm 2 (by decide))
        have hc2' := barU2_abs_le (B := B) (i := c') (j := 2) (M := 2 ^ 37) (by decide) hd1_pos hd2_pos (hBnorm 0 (by decide)) (hBnorm 1 (by decide)) (hBnorm c' (by omega)) (hBnorm 2 (by decide))
        have h111 : (2 ^ 37 : Int) ^ 3 = 2 ^ 111 := by decide
        rw [h111] at h22 hrc hr2 hc2'
        have ha_abs : |barU2 B 2 2 * barU2 B r' c'| ≤ 2 ^ 222 := by
          rw [abs_mul]; exact le_trans (mul_le_mul h22 hrc (abs_nonneg _) (by positivity)) (le_of_eq (by rw [← pow_add]))
        have hb_abs : |barU2 B r' 2 * barU2 B c' 2| ≤ 2 ^ 222 := by
          rw [abs_mul]; exact le_trans (mul_le_mul hr2 hc2' (abs_nonneg _) (by positivity)) (le_of_eq (by rw [← pow_add]))
        have ha := abs_le.mp ha_abs
        have hb := abs_le.mp hb_abs
        have hdif_abs : |barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2| ≤ 2 ^ 223 := by
          have h1 : (2 ^ 222 : Int) + 2 ^ 222 = 2 ^ 223 := by rw [pow_succ]; ring
          exact le_trans (abs_sub _ _) (by rw [← h1]; exact add_le_add ha_abs hb_abs)
        have hdif_le : (barU2 B 2 2 * barU2 B r' c' - barU2 B r' 2 * barU2 B c' 2).natAbs ≤ 2 ^ 223 := by
          exact Int.ofNat_le.mp (by rw [← Int.abs_eq_natAbs]; exact_mod_cast hdif_abs)
        have h222_255 : (2 ^ 222 : Int) < 2 ^ 255 := pow_lt_pow_right₀ (by decide) (by decide)
        have h223_255 : (2 ^ 223 : Int) < 2 ^ 255 := pow_lt_pow_right₀ (by decide) (by decide)
        have h223_248 : 2 ^ 223 < 2 ^ 248 := Nat.pow_lt_pow_right (by decide) (by decide)
        have hdif_lr := abs_le.mp hdif_abs
        exact ⟨fun h => by omega,
          ⟨le_trans (neg_le_neg (le_of_lt h222_255)) ha.1, lt_of_le_of_lt ha.2 h222_255⟩,
          ⟨le_trans (neg_le_neg (le_of_lt h222_255)) hb.1, lt_of_le_of_lt hb.2 h222_255⟩,
          ⟨le_trans (neg_le_neg (le_of_lt h223_255)) hdif_lr.1, lt_of_le_of_lt hdif_lr.2 h223_255⟩,
          fun _ => ⟨by omega, by omega, lt_of_le_of_lt hdif_le h223_248, fun h => by omega, fun _ => lt_of_le_of_lt hdif_le h223_248⟩⟩
      rcases bar_r_loop (k := 4) (m := 3) (p := 2) (src := barU2 B) (dst := fun _ _ => gramDet4 B) (xpm1 := barD2 B)
        hlay le_rfl (by decide) (by decide) (by decide) h2eq h2b 1 3 (by decide) (by decide) (by decide) hpc10
        hs0_10 hs1_10 hs2_10 hs3_10 hs4_10 hs5_10 hs7_10
        (by rw [read256Int_of_mem_eq hm10_7]; simpa using hU2_mem 2 2 le_rfl (by decide))
        (fun _ => by rw [read256Int_of_mem_eq hm10_7]; simpa [barD2] using hU2_mem 1 1 le_rfl (by decide))
        (fun r' hr2 _ => by rw [read256Int_of_mem_eq hm10_7]; simpa using hU2_mem r' 2 (by omega) (by omega))
        (fun r' c' _ hc2 hcr _ => by rw [read256Int_of_mem_eq hm10_7, hU2_mem r' c' hcr (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])
        with ⟨s11, hr11, hpc11, hs0_11, hs1_11, hs2_11, hs3_11, hs4_11, hmo11, hw11, hkeep11⟩
      have hmo11_0 : MemEqOutside s s11 (s0 + 128) (s0 + 512) := hmo7_0.trans ((memEqOutside_of_mem_eq hm10_7).trans hmo11)
      -- 109: addi s4, s4, 1; 110: blt s4, s3, 52 (3 < 3 false -> 111)
      rcases step_addi (regions := regions) (Prog.f_109 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
      have hs4_12 : s12.getReg .x20 = BitVec.ofNat 64 3 := by rw [hrd12 (by decide), hs4_11, bv64_add_one]
      have hs3_12 : s12.getReg .x19 = BitVec.ofNat 64 3 := by rw [hfr12 .x19 (by decide), hs3_11]
      have hge_bv : BitVec.slt (s12.getReg .x20) (s12.getReg .x19) = false := by
        rw [hs4_12, hs3_12, bv64_slt_ofNat_iff 3 3 (by decide) (by decide)]; decide
      rcases step_blt_false (regions := regions) (Prog.f_110 s12 hpc12) hpc12 hge_bv with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmof : MemEqOutside s sf (s0 + 128) (s0 + 512) := hmo11_0.trans (memEqOutside_of_mem_eq (hmf.trans hm12))
      have hrun_all : RunsWithin regions Prog.image s sf (bareissBound 3) :=
        RunsWithin.mono ((((((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12).thenDo hrf) (by decide)
      refine ⟨sf, hrun_all, hpcf,
        by rw [hregf, hfr12 .x8 (by decide), hs0_11], by rw [hregf, hfr12 .x9 (by decide), hs1_11],
        by rw [hregf, hfr12 .x18 (by decide), hs2_11], by rw [hregf, hs3_12],
        basisInMem_of_memEqOutside hlay hB hmof le_rfl, ⟨?_, ?_⟩, hmof⟩
      · intro r _
        rw [read256Int_of_mem_eq (hmf.trans hm12)]
        fin_cases r
        · rw [hkeep11 0 0 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm10_7]; simpa [barD, barD1, gram] using hU2_mem 0 0 le_rfl (by decide)
        · rw [hkeep11 1 1 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm10_7]; simpa [barD, barD2] using hU2_mem 1 1 le_rfl (by decide)
        · rw [hkeep11 2 2 (by decide) le_rfl (Or.inl (by decide)), read256Int_of_mem_eq hm10_7]; simpa [barD, barD3] using hU2_mem 2 2 le_rfl (by decide)
        · exact hw11 3 3 le_rfl (by decide) le_rfl (by decide)
      · intro r c hcr _
        rw [read256Int_of_mem_eq (hmf.trans hm12), hkeep11 r.val c.val r.isLt (by omega) (Or.inr (by omega)),
            read256Int_of_mem_eq hm10_7, hU2_mem r c (by omega) (by omega)]
        fin_cases r <;> fin_cases c <;> (try (dsimp at hcr; omega)) <;> simp [barNu]

end HermiteSVP.Dim4
