import Submission.PrimalEnumFresh1
import Submission.PrimalEnumFresh2
import Submission.PrimalEnumTry

set_option autoImplicit false

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## 7. Loop Dispatch (`1281..1285`), Return (`1797..1798`), and `bD` Bounds -/

/-- `pe_loop` dispatch (`1281..1285`): branches to `1797` if `j ≥ c`, `1548` if `fresh = 0`,
else falls through to `1286`. -/
theorem pe_loop_dispatch {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c j fresh : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hj_le : j ≤ c) (hfresh_b : fresh = 0 ∨ fresh = 1)
    {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1281))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 j)
    (h416 : rdW s (sb + 416) = BitVec.ofNat 64 fresh) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 5 5 ∧
      sf.mem = s.mem ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 → sf.getReg r = s.getReg r) ∧
      (j = c → sf.pc = BitVec.ofNat 64 (4096 + 4 * 1797)) ∧
      (j < c → fresh = 0 → sf.pc = BitVec.ofNat 64 (4096 + 4 * 1548)) ∧
      (j < c → fresh = 1 → sf.pc = BitVec.ofNat 64 (4096 + 4 * 1286)) := by
  have hk33 := ctx.hk33; have hck := ctx.hck
  have h408r := ctx.hhdr.slot (off := 51) (by decide)
  have h272r := ctx.hhdr.slot (off := 34) (by decide)
  have h416r := ctx.hhdr.slot (off := 52) (by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1281) (addr := sb + 408) (by omega) hpc dec_1281 (by rw [hinv.2.2.2.2.1, show (408 : BitVec 12) = BitVec.ofNat 12 408 from rfl, bv64_add_sext12_nat (off := 408) (by decide)]) h408r.1 h408r.2.1 h408r.2.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1) (idx := 1282) (addr := sb + 272) (by omega) hpc1 dec_1282 (by rw [(hr1 .x21 (by decide)).trans hinv.2.2.2.2.1, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (off := 272) (by decide)]) h272r.1 h272r.2.1 h272r.2.2.2 (by decide)
  have hm2_s : s2.mem = s.mem := hm2.trans hm1
  by_cases hjc : j = c
  · subst hjc
    have hge : ((s2.getReg .x5).slt (s2.getReg .x6)) = false := by
      rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h408), hx6_2, pe_rdW_of_mem_eq (s1 := s1) (s2 := s) (by simp [hm1]), hinv.2.2.2.2.2.2.2.2.2.1]
      exact enum_bv64_slt_false le_rfl (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1283) (target := 1797) (by omega) hpc2 dec_1283 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hge]; simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          rw [show (2056 : BitVec 13) = BitVec.ofNat 13 2056 from rfl]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 1283) (target := 1797) (off := 2056) (by decide) (by decide)))
    exact ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega),
      hm3.trans hm2_s, fun r hn => (hr3 r).trans ((hr2 r hn.2).trans (hr1 r hn.1)),
      fun _ => hpc3, fun hlt _ => (by omega : False).elim, fun hlt _ => (by omega : False).elim⟩
  · have hlt_j : j < c := by omega
    have hlt : ((s2.getReg .x5).slt (s2.getReg .x6)) = true := by
      rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h408), hx6_2, pe_rdW_of_mem_eq (s1 := s1) (s2 := s) (by simp [hm1]), hinv.2.2.2.2.2.2.2.2.2.1]
      exact enum_bv64_slt_true hlt_j (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2) (idx := 1283) (target := 1284) (by omega) hpc2 dec_1283 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hlt]; simp only [not_true_eq_false, ite_false, hpc2]; exact congrArg s2.setPC (pc_add4 1283))
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3) (idx := 1284) (addr := sb + 416) (by omega) hpc3 dec_1284 (by rw [(hr3 .x21).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hinv.2.2.2.2.1)), show (416 : BitVec 12) = BitVec.ofNat 12 416 from rfl, bv64_add_sext12_nat (off := 416) (by decide)]) h416r.1 h416r.2.1 h416r.2.2.2 (by decide)
    have h416_s4 : s4.getReg .x6 = BitVec.ofNat 64 fresh :=
      hx6_4.trans (by rw [pe_rdW_of_mem_eq (s1 := s3) (s2 := s) (by simp [hm3, hm2_s]), h416])
    rcases hfresh_b with rfl | rfl
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4) (idx := 1285) (target := 1548) (by omega) hpc4 dec_1285 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [h416_s4, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpc4]
            rw [show (1052 : BitVec 13) = BitVec.ofNat 13 1052 from rfl]
            exact congrArg s4.setPC (pc_branch_fwd (idx := 1285) (target := 1548) (off := 1052) (by decide) (by decide)))
      exact ⟨s5, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).mono (by omega) (by omega),
        hm5.trans (hm4.trans (hm3.trans hm2_s)), fun r hn => (hr5 r).trans ((hr4 r hn.2).trans ((hr3 r).trans ((hr2 r hn.2).trans (hr1 r hn.1)))),
        fun heq => (hjc heq).elim, fun _ _ => hpc5, fun _ h => (by omega : False).elim⟩
    · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4) (idx := 1285) (target := 1286) (by omega) hpc4 dec_1285 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [h416_s4, getReg_x0]; simp only [beq_iff_eq, show (1#64 : BitVec 64) ≠ 0#64 by decide, ite_false, hpc4]; exact congrArg s4.setPC (pc_add4 1285))
      exact ⟨s5, (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).mono (by omega) (by omega),
        hm5.trans (hm4.trans (hm3.trans hm2_s)), fun r hn => (hr5 r).trans ((hr4 r hn.2).trans ((hr3 r).trans ((hr2 r hn.2).trans (hr1 r hn.1)))),
        fun heq => (hjc heq).elim, fun _ h => (by omega : False).elim, fun _ _ => hpc5⟩

/-- `pe_done` (`1797..1798`): restore `ra` from `sb + 400` and return. -/
theorem pe_ret {regions : MemoryRegions} {sb ret : Nat} {s : State}
    (hhdr : AepsHdrOk regions sb) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1797))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (h400 : rdW s (sb + 400) = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State,
      GuardedRunsLe regions s sf 2 2 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      sf.mem = s.mem ∧
      (∀ r, r ≠ .x1 → sf.getReg r = s.getReg r) := by
  have h400r := hhdr.slot (off := 50) (by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ := step_ld_ex (regions := regions) (s := s) (idx := 1797) (addr := sb + 400) (by omega) hpc dec_1797 (by rw [hx21, show (400 : BitVec 12) = BitVec.ofNat 12 400 from rfl, bv64_add_sext12_nat (off := 400) (by decide)]) h400r.1 h400r.2.1 h400r.2.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_ret_ex (regions := regions) (s := s1) (idx := 1798) (target := ret) (by omega) hpc1 dec_1798 (hx1_1.trans h400) hret
  exact ⟨s2, (GuardedRunsLe.of_exact (r1.thenDo r2)).mono (by omega) (by omega), hpc2, hm2.trans hm1,
    fun r h1 => (hr2 r).trans (hr1 r h1)⟩

/-! ## 8. Pure Windowed Enumeration Helpers -/

/-- `lo ≤ hi + 1` for `lo = cdiv (-sj - rad) d` and `hi = fdiv (-sj + rad) d` (`0 ≤ rad`, `0 < d`). -/
theorem pe_lo_le_hi_add_one {sj rad d : Int} (hrad : 0 ≤ rad) (hd : 0 < d) :
    (-sj - rad + d - 1) / d ≤ (-sj + rad) / d + 1 := by
  have h1 : (-sj - rad + d - 1) / d * d ≤ -sj - rad + d - 1 :=
    Int.ediv_mul_le _ (ne_of_gt hd)
  have h2 : -sj + rad < ((-sj + rad) / d + 1) * d := by
    have := Int.mul_ediv_add_emod (-sj + rad) d
    have hm := Int.emod_lt_of_pos (-sj + rad) hd
    nlinarith
  have h3 : (-sj - rad + d - 1) / d * d < ((-sj + rad) / d + 2) * d := by nlinarith
  have h4 : (-sj - rad + d - 1) / d < (-sj + rad) / d + 2 := by nlinarith
  omega

/-- Suffix congruence for `peSjSum`. -/
theorem pe_sj_congr_suffix {k : Nat} (B : Fin k → Fin k → Int) (x y : Nat → Int) (j c : Nat)
    (hxy : ∀ m, j + 1 ≤ m → m < c → x m = y m) :
    peSjSum B x j (j + 1) c = peSjSum B y j (j + 1) c := by
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_Ico.mp hm
  rw [hxy m hm'.1 hm'.2]

/-- Suffix congruence for `primalBlockTail`. -/
theorem pe_tail_congr_suffix {k : Nat} (B : Fin k → Fin k → Int) (c : Nat) (x y : Nat → Int)
    (j : Nat) (hxy : ∀ m, j ≤ m → m < c → x m = y m) :
    primalBlockTail B c x j = primalBlockTail B c y j := by
  unfold primalBlockTail
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_Ico.mp hi
  split_ifs with hik
  · rw [hxy i hi'.1 hi'.2]
    congr 2; congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_Ico.mp ht
    split_ifs with htk
    · rw [hxy t (by omega) ht'.2]
    · rfl
  · rfl

/-- Windowed out-of-range lower bound: if `y j ∉ [lo, hi]` with `lo = cdiv (-sj - rad) d` and
`hi = fdiv (-sj + rad) d`, then `f * d_j ≤ (d * y j + sj)^2`. -/
theorem pe_out_of_range_ge {f dj d sj yj : Int} (hf : 0 < f) (hdj : 0 < dj) (hd : 0 < d) :
    let rad : Int := (Nat.sqrt (f * dj - 1).toNat : Int)
    let lo : Int := (-sj - rad + d - 1) / d
    let hi : Int := (-sj + rad) / d
    (yj < lo ∨ hi < yj) → f * dj ≤ (d * yj + sj) ^ 2 := by
  intro rad lo hi hor
  have hsq_gt : f * dj - 1 < (rad + 1) ^ 2 := by
    have hpos : 0 ≤ f * dj - 1 := by nlinarith
    have hns := Nat.lt_succ_sqrt (f * dj - 1).toNat
    have : ((f * dj - 1).toNat : Int) < ((Nat.sqrt (f * dj - 1).toNat + 1 : Nat) : Int) ^ 2 := by
      rw [sq]; exact_mod_cast (by nlinarith : (f * dj - 1).toNat < (Nat.sqrt (f * dj - 1).toNat + 1) * (Nat.sqrt (f * dj - 1).toNat + 1))
    rw [Int.toNat_of_nonneg hpos] at this
    simpa [rad, sq] using this
  have hrad_nn : 0 ≤ rad := Nat.cast_nonneg _
  have hgt : rad < |d * yj + sj| := by
    rcases hor with hlt | hgt'
    · have hlo : d * (lo - 1) < -sj - rad := by
        have := Int.mul_ediv_add_emod (-sj - rad + d - 1) d
        have hm0 := Int.emod_nonneg (-sj - rad + d - 1) (ne_of_gt hd)
        have hm := Int.emod_lt_of_pos (-sj - rad + d - 1) hd
        dsimp only [lo]; nlinarith
      have : d * yj ≤ d * (lo - 1) := by nlinarith
      have : d * yj + sj < -rad := by linarith
      rw [abs_of_neg (by linarith)]; linarith
    · have hhi : -sj + rad < d * (hi + 1) := by
        have := Int.mul_ediv_add_emod (-sj + rad) d
        have hm := Int.emod_lt_of_pos (-sj + rad) hd
        dsimp only [hi]; nlinarith
      have : d * (hi + 1) ≤ d * yj := by nlinarith
      have : rad < d * yj + sj := by linarith
      rw [abs_of_pos (by linarith)]; linarith
  have h1 : rad + 1 ≤ |d * yj + sj| := by omega
  have h2 : (rad + 1) ^ 2 ≤ (d * yj + sj) ^ 2 := by
    have hrnn : 0 ≤ rad + 1 := by positivity
    calc (rad + 1) ^ 2 ≤ |d * yj + sj| ^ 2 := pow_le_pow_left₀ hrnn h1 2
      _ = (d * yj + sj) ^ 2 := sq_abs _
  omega

/-- Full window size-reduction implies `|minorB (gramMat B) j m j| ≤ 2 ^ 1847` (`k ≤ 33, BlllBdBounds`). -/
theorem pe_minorB_le {k j m : Nat} (B : Fin k → Fin k → Int)
    (hk33 : k ≤ 33) (hjm : j < m) (hmk : m < k)
    (hbd : BlllBdBounds B)
    (hred : 2 * |minorB (gramMat B) j m j| ≤ bD (gramMat B) (j + 1)) :
    |minorB (gramMat B) j m j| ≤ 2 ^ 1847 := by
  have hd : bD (gramMat B) (j + 1) ≤ 2 ^ 1848 := pe_bD_le B hk33 hbd (by omega)
  have h2 : (2 : Int) ^ 1848 = 2 * 2 ^ 1847 := by
    rw [show (1848 : Nat) = 1847 + 1 by decide, pow_succ, mul_comm]
  rw [h2] at hd
  linarith only [hred, hd]

/-- Windowed `sj` sum bound: `|peSjSum B x j (j+1) c| < 2 ^ 1911` when `c - j ≤ 16`
and `|x m| ≤ 2 ^ 59` for all `j + 1 ≤ m < c`. -/
theorem pe_sj_bound {k j c : Nat} (B : Fin k → Fin k → Int)
    (hk33 : k ≤ 33) (hc : c ≤ k) (hwin : c - j ≤ 16)
    (hbd : BlllBdBounds B)
    (hred : ∀ m, j + 1 ≤ m → m < c → 2 * |minorB (gramMat B) j m j| ≤ bD (gramMat B) (j + 1))
    (x : Nat → Int) (htail : ∀ m, j + 1 ≤ m → m < c → |x m| ≤ 2 ^ 59) :
    |peSjSum B x j (j + 1) c| < 2 ^ 1911 := by
  have hsum : |peSjSum B x j (j + 1) c| ≤ ∑ _m ∈ Finset.Ico (j + 1) c, (2 : Int) ^ 1906 := by
    calc |peSjSum B x j (j + 1) c|
        ≤ ∑ m ∈ Finset.Ico (j + 1) c, |minorB (gramMat B) j m j * x m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Ico (j + 1) c, (2 : Int) ^ 1906 :=
          Finset.sum_le_sum fun m hm => by
            have hm' := Finset.mem_Ico.mp hm
            have hmb := pe_minorB_le B hk33 (by omega) (by omega) hbd (hred m hm'.1 hm'.2)
            have hxb := htail m hm'.1 hm'.2
            rw [abs_mul]
            exact (mul_le_mul hmb hxb (abs_nonneg _) (by positivity)).trans (by rw [← pow_add])
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hcard : ((c - (j + 1) : Nat) : Int) ≤ 16 := by omega
  have h16 : ((c - (j + 1) : Nat) : Int) * 2 ^ 1906 ≤ 16 * 2 ^ 1906 :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have hlt : (16 : Int) * 2 ^ 1906 < 2 ^ 1911 := by
    have hpow : (2 : Int) ^ 1911 = 32 * 2 ^ 1906 := by
      rw [show (1911 : Nat) = 1906 + 5 by decide, pow_add]; ring
    rw [hpow]
    exact mul_lt_mul_of_pos_right (by norm_num : (16 : Int) < 32) (by positivity)
  exact hsum.trans_lt (h16.trans_lt hlt)

/-! ## 9. Recursive Windowed DFS (`pe_subtree_run`) and Top-Level `run_primal_block_enum` -/

/-- `peReadE` matches `readE` definitionally. -/
private theorem peReadE_eq_getS (s : State) (eBase k L bank idx : Nat) :
    peReadE s eBase k L bank idx = getS s (eAddr eBase k L bank idx) L := rfl

/-- `primalBlockTail B c x c = 0`. -/
private theorem pe_tail_self {k : Nat} (B : Fin k → Fin k → Int) (c : Nat) (x : Nat → Int) :
    primalBlockTail B c x c = 0 := by
  simp [primalBlockTail]

/-- `0 ≤ primalBlockTail B c x t`. -/
private theorem pe_tail_nonneg {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (c : Nat) (x : Nat → Int) (t : Nat) :
    0 ≤ primalBlockTail B c x t := by
  unfold primalBlockTail
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs with hs
  · exact mul_nonneg (bStar_props B hdet s hs).2.1.le (sq_nonneg _)
  · exact le_rfl

/-- `primalBlockTail B c x a ≤ primalBlockTail B c x t` for `a ≤ t`. -/
private theorem pe_tail_mono {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (c : Nat) (x : Nat → Int) {a t : Nat} (hat : a ≤ t) :
    primalBlockTail B c x t ≤ primalBlockTail B c x a := by
  unfold primalBlockTail
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico hat le_rfl) fun s _ _ => by
    split_ifs with hs
    · exact mul_nonneg (bStar_props B hdet s hs).2.1.le (sq_nonneg _)
    · exact le_rfl

/-- Scale-invariant coordinate bound for `primal_block_enum` on `[a, c)` (`c - a ≤ 16`):
with exact RHS `erhs` satisfying `erhs - 1 < d_j * d_{j+1} * gsSqQ B a`,
`rad = ⌊√(erhs - 1)⌋ ≤ 10 * d_{j+1}` and `|x| ≤ 2^(5 + (c - 1 - j))` (`≤ 2^20 << 2^59`).
Requires NO absolute lower bound on `gsSqQ`! -/
private theorem pe_coord_bound {k a c j : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (haj : a ≤ j) (hjc : j < c) (hck : c ≤ k) (hwin : c - a ≤ 16)
    (hred_win : ∀ t, a + 1 ≤ t → t < c → 2 * |minorB (gramMat B) (t - 1) t (t - 1)| ≤ bD (gramMat B) t)
    (hred_all : ∀ r l, a ≤ l → l < r → r < c → 2 * |minorB (gramMat B) l r l| ≤ bD (gramMat B) (l + 1))
    (hlov_win : ∀ t, a + 1 ≤ t → t < c →
      (99 : Int) * bD (gramMat B) t ^ 2 - (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1)))
    {erhs : Int} (herhs_pos : 0 < erhs)
    (herhs_le : ((erhs - 1 : Int) : ℚ) ≤ (bD (gramMat B) j : ℚ) * (bD (gramMat B) (j + 1) : ℚ) * gsSqQ B a (by omega))
    (x : Nat → Int) (htail : ∀ m, j + 1 ≤ m → m < c → |x m| ≤ 2 ^ (5 + (c - 1 - m)))
    {xj : Int}
    (hlo : (-peSjSum B x j (j + 1) c - (Nat.sqrt (erhs - 1).toNat : Int) +
      bD (gramMat B) (j + 1) - 1) / bD (gramMat B) (j + 1) ≤ xj)
    (hhi : xj ≤ (-peSjSum B x j (j + 1) c + (Nat.sqrt (erhs - 1).toNat : Int)) /
      bD (gramMat B) (j + 1) + 1) :
    |xj| ≤ 2 ^ (5 + (c - 1 - j)) := by
  let G := gramMat B
  let d_j := bD G j
  let d_jp1 := bD G (j + 1)
  let sj := peSjSum B x j (j + 1) c
  let rad : Int := (Nat.sqrt (erhs - 1).toNat : Int)
  have hd_j : 0 < d_j := bD_gram_pos B hdet (by omega)
  have hd_jp1 : 0 < d_jp1 := bD_gram_pos B hdet (by omega)
  have hd_jQ : (0 : ℚ) < d_j := by exact_mod_cast hd_j
  have hd_jp1Q : (0 : ℚ) < d_jp1 := by exact_mod_cast hd_jp1
  -- Scale-invariant bound: rad ≤ 10 * d_jp1
  have hrad_le : rad ≤ 10 * d_jp1 := by
    have hsq_nat : (Nat.sqrt (erhs - 1).toNat) ^ 2 ≤ (erhs - 1).toNat := by
      simpa [sq] using Nat.sqrt_le (erhs - 1).toNat
    have hrad_sq : (rad : ℚ) ^ 2 ≤ ((erhs - 1 : Int) : ℚ) := by
      have hz : rad ^ 2 ≤ erhs - 1 := by
        have h1 : rad ^ 2 ≤ ((erhs - 1).toNat : Int) := by dsimp only [rad]; exact_mod_cast hsq_nat
        rwa [Int.toNat_of_nonneg (by omega)] at h1
      exact_mod_cast hz
    have hchain : gsSqQ B a (by omega) ≤ ((50 : ℚ) / 37) ^ (j - a) * gsSqQ B j (by omega) :=
      gsSqQ_ratio_99_window B hdet haj (by omega)
        (fun r hr1 hr2 => hred_win r (by omega) (by omega))
        (fun r hr1 hr2 => hlov_win r (by omega) (by omega))
    have hpow_le : ((50 : ℚ) / 37) ^ (j - a) ≤ 100 :=
      (pow_le_pow_right₀ (by norm_num) (by omega : j - a ≤ 15)).trans (by norm_num)
    have hgs_j_eq : gsSqQ B j (by omega) = (d_jp1 : ℚ) / (d_j : ℚ) :=
      gsSqQ_eq_bD_div B hdet (by omega)
    have hratio : gsSqQ B a (by omega) * (d_j : ℚ) ≤ 100 * (d_jp1 : ℚ) := by
      have h1 : gsSqQ B a (by omega) ≤ 100 * ((d_jp1 : ℚ) / (d_j : ℚ)) := by
        rw [← hgs_j_eq]; exact hchain.trans (mul_le_mul_of_nonneg_right hpow_le (bStar_props B hdet j (by omega)).2.1.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hd_jQ.le
      have hcancel : (d_jp1 : ℚ) / (d_j : ℚ) * (d_j : ℚ) = (d_jp1 : ℚ) := div_mul_cancel₀ _ hd_jQ.ne'
      linarith
    have hsq_bound : (rad : ℚ) ^ 2 ≤ (10 * (d_jp1 : ℚ)) ^ 2 := by
      nlinarith [hrad_sq, herhs_le, hratio, hd_jp1Q]
    have hrad_Q : (rad : ℚ) ≤ 10 * (d_jp1 : ℚ) := by
      have hrhs_nn : (0 : ℚ) ≤ 10 * (d_jp1 : ℚ) := by positivity
      nlinarith [sq_nonneg ((rad : ℚ) - 10 * (d_jp1 : ℚ)), sq_nonneg ((rad : ℚ) + 10 * (d_jp1 : ℚ))]
    exact_mod_cast hrad_Q
  -- Bound 2 * |sj| ≤ (∑_{m=j+1}^{c-1} |x m|) * d_jp1
  have hsj_abs : 2 * |sj| ≤ (∑ m ∈ Finset.Ico (j + 1) c, |x m|) * d_jp1 := by
    have h1 : |sj| ≤ ∑ m ∈ Finset.Ico (j + 1) c, |minorB G j m j * x m| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ m ∈ Finset.Ico (j + 1) c, 2 * |minorB G j m j * x m| ≤
        ∑ m ∈ Finset.Ico (j + 1) c, |x m| * d_jp1 :=
      Finset.sum_le_sum fun m hm => by
        have hm' := Finset.mem_Ico.mp hm
        have hmb := hred_all m j haj (by omega) hm'.2
        rw [abs_mul]
        calc 2 * (|minorB G j m j| * |x m|) = |x m| * (2 * |minorB G j m j|) := by ring
          _ ≤ |x m| * d_jp1 := mul_le_mul_of_nonneg_left hmb (abs_nonneg _)
    calc 2 * |sj| ≤ 2 * ∑ m ∈ Finset.Ico (j + 1) c, |minorB G j m j * x m| := by linarith
      _ = ∑ m ∈ Finset.Ico (j + 1) c, 2 * |minorB G j m j * x m| := by rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.Ico (j + 1) c, |x m| * d_jp1 := h2
      _ = (∑ m ∈ Finset.Ico (j + 1) c, |x m|) * d_jp1 := by rw [Finset.sum_mul]
  -- Geometric sum bound: ∑_{m=j+1}^{c-1} 2^(5 + (c - 1 - m)) ≤ 2^(5 + (c - 1 - j)) - 32
  have hsum_x : ∑ m ∈ Finset.Ico (j + 1) c, |x m| ≤ 2 ^ (5 + (c - 1 - j)) - 32 := by
    have h1 : ∑ m ∈ Finset.Ico (j + 1) c, |x m| ≤
        ∑ m ∈ Finset.Ico (j + 1) c, (2 : Int) ^ (5 + (c - 1 - m)) :=
      Finset.sum_le_sum fun m hm => htail m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
    have hgeom : ∀ n : Nat, ∑ i ∈ Finset.range n, (2 : Int) ^ (5 + i) = 2 ^ (5 + n) - 2 ^ 5 := by
      intro n; induction n with
      | zero => simp
      | succ n' ih =>
        rw [Finset.sum_range_succ, ih, show 5 + (n' + 1) = (5 + n') + 1 by omega, pow_succ]; ring
    have hbij : ∑ m ∈ Finset.Ico (j + 1) c, (2 : Int) ^ (5 + (c - 1 - m)) =
        ∑ i ∈ Finset.range (c - (j + 1)), (2 : Int) ^ (5 + i) :=
      Finset.sum_nbij (fun m => c - 1 - m)
        (fun m hm => by have := Finset.mem_Ico.mp hm; simp; omega)
        (fun m1 hm1 m2 hm2 heq => by have := Finset.mem_Ico.mp hm1; have := Finset.mem_Ico.mp hm2; dsimp only at heq; omega)
        (fun i hi => by
          simp only [Finset.mem_coe, Finset.mem_range] at hi
          exact ⟨c - 1 - i, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩)
        (fun _ _ => rfl)
    rw [hbij, hgeom] at h1
    have hpow_le : (2 : Int) ^ (5 + (c - (j + 1))) ≤ 2 ^ (5 + (c - 1 - j)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  -- Combine: |xj| * d_jp1 ≤ |sj| + rad + d_jp1
  have hlo_mul : -sj - rad ≤ xj * d_jp1 := by
    have h1 := mul_le_mul_of_nonneg_right hlo hd_jp1.le
    have h2 := Int.mul_ediv_add_emod (-sj - rad + d_jp1 - 1) d_jp1
    have hm := Int.emod_lt_of_pos (-sj - rad + d_jp1 - 1) hd_jp1
    nlinarith
  have hhi_mul : xj * d_jp1 ≤ -sj + rad + d_jp1 := by
    have h1 := mul_le_mul_of_nonneg_right hhi hd_jp1.le
    have h2 := Int.ediv_mul_le (-sj + rad) (ne_of_gt hd_jp1)
    nlinarith
  have hxj_mul : |xj| * d_jp1 ≤ |sj| + rad + d_jp1 := by
    have habs : |xj * d_jp1| ≤ |sj| + rad + d_jp1 :=
      abs_le.mpr ⟨by have := neg_abs_le sj; have := le_abs_self sj; linarith, by have := neg_abs_le sj; have := le_abs_self sj; linarith⟩
    rwa [abs_mul, abs_of_pos hd_jp1] at habs
  have h2pow_ge : (2 : Int) ^ 4 ≤ 2 ^ (4 + (c - 1 - j)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2pow_split : (2 : Int) ^ (5 + (c - 1 - j)) = 2 * 2 ^ (4 + (c - 1 - j)) := by
    rw [show 5 + (c - 1 - j) = (4 + (c - 1 - j)) + 1 by omega, pow_succ]; ring
  have hsj_half : 2 * |sj| ≤ (2 ^ (5 + (c - 1 - j)) - 32) * d_jp1 :=
    hsj_abs.trans (mul_le_mul_of_nonneg_right hsum_x hd_jp1.le)
  have hfinal_mul : 2 * (|xj| * d_jp1) ≤ 2 * (2 ^ (5 + (c - 1 - j)) * d_jp1) := by
    nlinarith [hxj_mul, hrad_le, hsj_half, h2pow_ge, h2pow_split, hd_jp1]
  nlinarith

private theorem pe_ellip_mem_le {k a c j : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (ha : a < k) (hj : j < k)
    {x0 : Nat → Int} {t : Int}
    (ht : ((t : ℚ) * (bD (gramMat B) (j + 1) : ℚ) + (peSjSum B x0 j (j + 1) c : ℚ)) ^ 2 ≤
      (bD (gramMat B) j : ℚ) * (bD (gramMat B) (j + 1) : ℚ) *
        (gsSqQ B a ha - primalBlockTail B c x0 (j + 1))) :
    let G := gramMat B
    let center : ℝ := -(peSjSum B x0 j (j + 1) c : ℝ) / (bD G (j + 1) : ℝ)
    let axis : ℝ := Real.sqrt ((gsSqQ B a ha : ℝ) / (gsSqQ B j hj : ℝ))
    let u : ℝ := ((gsSqQ B a ha : ℝ) - (primalBlockTail B c x0 (j + 1) : ℝ)) / (gsSqQ B a ha : ℝ)
    ((t : ℝ) - center) ^ 2 / axis ^ 2 ≤ u := by
  intro G center axis u
  have hd_jR : (0 : ℝ) < (bD G j : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_jp1R : (0 : ℝ) < (bD G (j + 1) : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hga_pos : (0 : ℝ) < (gsSqQ B a ha : ℝ) := by exact_mod_cast (bStar_props B hdet a ha).2.1
  have hgj_eq : (gsSqQ B j hj : ℝ) = (bD G (j + 1) : ℝ) / (bD G j : ℝ) := by
    have := congrArg ((↑) : ℚ → ℝ) (gsSqQ_eq_bD_div B hdet hj); simpa using this
  have haxis_sq : axis ^ 2 = (gsSqQ B a ha : ℝ) / ((bD G (j + 1) : ℝ) / (bD G j : ℝ)) := by
    dsimp only [axis]; rw [Real.sq_sqrt (by rw [hgj_eq]; positivity), hgj_eq]
  have htR : ((t : ℝ) * (bD G (j + 1) : ℝ) + (peSjSum B x0 j (j + 1) c : ℝ)) ^ 2 ≤
      (bD G j : ℝ) * (bD G (j + 1) : ℝ) *
        ((gsSqQ B a ha : ℝ) - (primalBlockTail B c x0 (j + 1) : ℝ)) := by
    have := Rat.cast_le (K := ℝ).mpr ht; push_cast at this; exact this
  rw [haxis_sq]; dsimp only [center, u]
  have hden_pos : (0 : ℝ) < (bD G j : ℝ) * (bD G (j + 1) : ℝ) * (gsSqQ B a ha : ℝ) := by positivity
  have hlhs : ((t : ℝ) - -(peSjSum B x0 j (j + 1) c : ℝ) / (bD G (j + 1) : ℝ)) ^ 2 /
      ((gsSqQ B a ha : ℝ) / ((bD G (j + 1) : ℝ) / (bD G j : ℝ))) =
      ((t : ℝ) * (bD G (j + 1) : ℝ) + (peSjSum B x0 j (j + 1) c : ℝ)) ^ 2 /
        ((bD G j : ℝ) * (bD G (j + 1) : ℝ) * (gsSqQ B a ha : ℝ)) := by
    field_simp [hd_jR.ne', hd_jp1R.ne', hga_pos.ne']; ring
  rw [hlhs, div_le_iff₀ hden_pos]
  have hrhs : ((gsSqQ B a ha : ℝ) - (primalBlockTail B c x0 (j + 1) : ℝ)) / (gsSqQ B a ha : ℝ) *
      ((bD G j : ℝ) * (bD G (j + 1) : ℝ) * (gsSqQ B a ha : ℝ)) =
      (bD G j : ℝ) * (bD G (j + 1) : ℝ) *
        ((gsSqQ B a ha : ℝ) - (primalBlockTail B c x0 (j + 1) : ℝ)) := by
    field_simp [hga_pos.ne']
  linarith

/-- Ellipsoid `u` step equation for `primal_block_enum`. -/
private theorem pe_ellip_u_step {k a c j : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (ha : a < k) (hjc : j < c) (hck : c ≤ k)
    (x0 x1 : Nat → Int) {cur : Int}
    (hx1_j : x1 j = cur) (hx1_tail : ∀ m, j + 1 ≤ m → m < c → x1 m = x0 m) :
    let G := gramMat B
    let center : ℝ := -(peSjSum B x0 j (j + 1) c : ℝ) / (bD G (j + 1) : ℝ)
    let axis : ℝ := Real.sqrt ((gsSqQ B a ha : ℝ) / (gsSqQ B j (by omega) : ℝ))
    let u : ℝ := ((gsSqQ B a ha : ℝ) - (primalBlockTail B c x0 (j + 1) : ℝ)) / (gsSqQ B a ha : ℝ)
    ((gsSqQ B a ha : ℝ) - (primalBlockTail B c x1 j : ℝ)) / (gsSqQ B a ha : ℝ) =
      u - ((cur : ℝ) - center) ^ 2 / axis ^ 2 := by
  intro G center axis u
  have hd_jR : (0 : ℝ) < (bD G j : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hd_jp1R : (0 : ℝ) < (bD G (j + 1) : ℝ) := by exact_mod_cast bD_gram_pos B hdet (by omega)
  have hga_pos : (0 : ℝ) < (gsSqQ B a ha : ℝ) := by exact_mod_cast (bStar_props B hdet a ha).2.1
  have hgj_eq : (gsSqQ B j (by omega) : ℝ) = (bD G (j + 1) : ℝ) / (bD G j : ℝ) := by
    have := congrArg ((↑) : ℚ → ℝ) (gsSqQ_eq_bD_div B hdet (by omega : j < k)); simpa using this
  have haxis_sq : axis ^ 2 = (gsSqQ B a ha : ℝ) / ((bD G (j + 1) : ℝ) / (bD G j : ℝ)) := by
    dsimp only [axis]; rw [Real.sq_sqrt (by rw [hgj_eq]; positivity), hgj_eq]
  have htail_eq : primalBlockTail B c x1 (j + 1) = primalBlockTail B c x0 (j + 1) :=
    pe_tail_congr_suffix B c x1 x0 (j + 1) hx1_tail
  have hsj_eq : peSjSum B x1 j (j + 1) c = peSjSum B x0 j (j + 1) c :=
    pe_sj_congr_suffix B x1 x0 j c hx1_tail
  have hstepQ := primalBlockTail_step B c x1 hjc (by omega)
  have hnumQ := primalBlockNum_sq_eq B hdet hjc hck x1
  have hnum_eq : primalBlockNum G c x1 j = cur * bD G (j + 1) + peSjSum B x0 j (j + 1) c := by
    unfold primalBlockNum peSjSum at *; rw [hx1_j]
    exact congrArg (cur * bD G (j + 1) + ·) (Finset.sum_congr rfl fun m hm => by
      have hm' := Finset.mem_Ico.mp hm; rw [hx1_tail m hm'.1 hm'.2])
  have hdiffQ : (primalBlockTail B c x1 j - primalBlockTail B c x0 (j + 1)) *
      ((bD G j : ℚ) * (bD G (j + 1) : ℚ)) =
      ((cur * bD G (j + 1) + peSjSum B x0 j (j + 1) c : Int) : ℚ) ^ 2 := by
    rw [htail_eq] at hstepQ
    rw [hnum_eq] at hnumQ
    have : primalBlockTail B c x1 j - primalBlockTail B c x0 (j + 1) =
        gsSqQ B j (by omega) * ((x1 j : ℚ) + ∑ u ∈ Finset.Ico (j + 1) c,
          if hu : u < k then (x1 u : ℚ) * gsMuQ B u j hu (by omega) else 0) ^ 2 := by
      linarith
    rw [this]; simpa [mul_comm, mul_left_comm, mul_assoc] using hnumQ.symm
  have hdiffR : ((primalBlockTail B c x1 j : ℝ) - (primalBlockTail B c x0 (j + 1) : ℝ)) *
      ((bD G j : ℝ) * (bD G (j + 1) : ℝ)) =
      ((cur : ℝ) * (bD G (j + 1) : ℝ) + (peSjSum B x0 j (j + 1) c : ℝ)) ^ 2 := by
    have := congrArg ((↑) : ℚ → ℝ) hdiffQ; push_cast at this; exact this
  rw [haxis_sq]; dsimp only [center, u]
  field_simp [hd_jR.ne', hd_jp1R.ne', hga_pos.ne']
  nlinarith [hdiffR]


private theorem pe_ellipPoly_nonneg (fresh tryLeaf tryInt tailUp j : Nat) (u : ℝ) :
    0 ≤ ellipPoly fresh tryLeaf tryInt tailUp j u := by
  unfold ellipPoly
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) m)

set_option maxHeartbeats 1600000 in
/-- Single level `j = a + depth` of the windowed DFS (`1281 → 1281`), parameterized by
a per-candidate child cycle bound `childBound : Int → ℝ` on good candidates (`isGood cur`). -/
private theorem pe_subtree_step {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c depth : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hlt : a + depth < c)
    (childBound : Int → ℝ) (hcb_nn : ∀ t, 0 ≤ childBound t)
    (cChildOverhead : Nat)
    {s : State} {best : Int} {x0 : Nat → Int}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1281))
    (hinv : PrimalEnumInv ctx s)
    (h408 : rdW s (sb + 408) = BitVec.ofNat 64 (a + depth))
    (h416 : rdW s (sb + 416) = 1#64)
    (hbest : getS s (tb + 16 * (8 * L)) L = best)
    (hbp : 0 < best) (hble : best ≤ bD (gramMat B) (a + 1))
    (hnz : ∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 1 u ≠ 0)
    (hbq : (bD (gramMat B) a : ℚ) * primalBlockTail B c (fun u => peReadE s eBase k L 1 u) a = (best : ℚ))
    (hx : ∀ m, a + depth + 1 ≤ m → m < c → peReadE s eBase k L 0 m = x0 m)
    (hxbnd : ∀ m, a + depth + 1 ≤ m → m < c → |x0 m| ≤ 2 ^ (5 + (c - 1 - m)))
    (hpjp1 : (peReadE s eBase k L 4 (a + depth + 1) : ℚ) =
      (bD (gramMat B) (a + depth + 1) : ℚ) * primalBlockTail B c x0 (a + depth + 1))
    (hpnn : 0 ≤ peReadE s eBase k L 4 (a + depth + 1))
    (htail_le : primalBlockTail B c x0 (a + depth + 1) ≤ gsSqQ B a (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right a depth) hlt) ctx.hck))
    (hz : getS s (tb + 28 * (8 * L)) L = 0)
    (hz2 : getS s (tb + 28 * (8 * L)) (2 * L) = 0)
    (hchild : ∀ (t2 : State) (cur curBest pnew : Int),
      let j := a + depth
      let G := gramMat B
      let xcur : Nat → Int := fun m => if m = j then cur else x0 m
      let sj := peSjSum B x0 j (j + 1) c
      let rad : Int := (Nat.sqrt (((((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) / bD G a) - 1).toNat) : Int)
      let lo : Int := (-sj - rad + bD G (j + 1) - 1) / bD G (j + 1)
      let hi : Int := (-sj + rad) / bD G (j + 1)
      lo ≤ cur → cur ≤ hi →
      |cur| ≤ 2 ^ (5 + (c - 1 - j)) →
      pnew * bD G a < curBest * bD G j →
      (pnew : ℚ) = (bD G j : ℚ) * primalBlockTail B c xcur j →
      0 ≤ pnew →
      primalBlockTail B c xcur j < gsSqQ B a (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right a depth) hlt) ctx.hck) →
      (if j = a then
          t2.pc = BitVec.ofNat 64 (4096 + 4 * 1744) ∧ rdW t2 (sb + 408) = BitVec.ofNat 64 j
       else
          t2.pc = BitVec.ofNat 64 (4096 + 4 * 1281) ∧
          rdW t2 (sb + 408) = BitVec.ofNat 64 (j - 1) ∧
          rdW t2 (sb + 416) = 1#64) →
      PrimalEnumInv ctx t2 →
      peReadE t2 eBase k L 0 j = cur →
      peReadE t2 eBase k L 3 j = hi →
      (∀ m, j + 1 ≤ m → m < c → peReadE t2 eBase k L 0 m = x0 m) →
      peReadE t2 eBase k L 4 j = pnew →
      peReadE t2 eBase k L 4 (j + 1) = peReadE s eBase k L 4 (j + 1) →
      getS t2 (tb + 16 * (8 * L)) L = curBest →
      0 < curBest → curBest ≤ best →
      (∃ u, a ≤ u ∧ u < c ∧ peReadE t2 eBase k L 1 u ≠ 0) →
      (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE t2 eBase k L 1 u) a = (curBest : ℚ) →
      getS t2 (tb + 28 * (8 * L)) L = 0 →
      getS t2 (tb + 28 * (8 * L)) (2 * L) = 0 →
      ∃ (mid : State) (midBest : Int) (cMid : Nat),
        GuardedRunsLe regions t2 mid cMid cMid ∧
        (cMid : ℝ) ≤ childBound cur ∧
        mid.pc = BitVec.ofNat 64 (4096 + 4 * 1548) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → mid.getReg r = t2.getReg r) ∧
        MemExcept t2 mid (PrimalEnumLoopMod eBase k L sb tb) ∧
        rdW mid (sb + 408) = BitVec.ofNat 64 j ∧
        peReadE mid eBase k L 0 j = cur ∧
        peReadE mid eBase k L 3 j = hi ∧
        (∀ m, j + 1 ≤ m → m < c → peReadE mid eBase k L 0 m = x0 m) ∧
        peReadE mid eBase k L 4 (j + 1) = peReadE s eBase k L 4 (j + 1) ∧
        getS mid (tb + 16 * (8 * L)) L = midBest ∧
        0 < midBest ∧ midBest ≤ curBest ∧
        (∃ u, a ≤ u ∧ u < c ∧ peReadE mid eBase k L 1 u ≠ 0) ∧
        (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE mid eBase k L 1 u) a = (midBest : ℚ) ∧
        getS mid (tb + 28 * (8 * L)) L = 0 ∧
        getS mid (tb + 28 * (8 * L)) (2 * L) = 0 ∧
        (∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
          peReadE mid eBase k L bank u = peReadE t2 eBase k L bank u) ∧
        (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
          (∀ m, j + 1 ≤ m → m < c → y m = x0 m) → y j = cur →
          (midBest : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a)) :
    let j := a + depth
    let G := gramMat B
    let d := c - a
    let f : Int := (bD G (j + 1) * best + bD G a - 1) / bD G a - peReadE s eBase k L 4 (j + 1)
    let sj := peSjSum B x0 j (j + 1) c
    let rad : Int := (Nat.sqrt (((((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) / bD G a) - 1).toNat) : Int)
    let lo : Int := (-sj - rad + bD G (j + 1) - 1) / bD G (j + 1)
    let hi : Int := (-sj + rad) / bD G (j + 1)
    let A_rat : ℚ := (bD G j : ℚ) * (bD G (j + 1) : ℚ) * (gsSqQ B a (lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_right a depth) hlt) ctx.hck) - primalBlockTail B c x0 (j + 1))
    let Sgood : Finset Int := (Finset.Icc lo hi).filter fun t =>
      ((t : ℚ) * (bD G (j + 1) : ℚ) + (sj : ℚ)) ^ 2 ≤ A_rat
    ∃ (sf : State) (best' : Int) (cSub : Nat),
      GuardedRunsLe regions s sf cSub cSub ∧
      (cSub : ℝ) ≤ (cPeFresh d L : ℝ) + ((24 + cPeUp L : Nat) : ℝ) +
        ∑ t ∈ Sgood, (((cPeTry d L + cPeStep L : Nat) : ℝ) + childBound t) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1281) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (PrimalEnumLoopMod eBase k L sb tb) ∧
      rdW sf (sb + 408) = BitVec.ofNat 64 (j + 1) ∧
      rdW sf (sb + 416) = 0#64 ∧
      getS sf (tb + 16 * (8 * L)) L = best' ∧
      0 < best' ∧ best' ≤ best ∧
      (∃ u, a ≤ u ∧ u < c ∧ peReadE sf eBase k L 1 u ≠ 0) ∧
      (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE sf eBase k L 1 u) a = (best' : ℚ) ∧
      getS sf (tb + 28 * (8 * L)) L = 0 ∧
      getS sf (tb + 28 * (8 * L)) (2 * L) = 0 ∧
      (∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
        peReadE sf eBase k L bank u = peReadE s eBase k L bank u) ∧
      (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
        (∀ m, j + 1 ≤ m → m < c → y m = x0 m) →
        (best' : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a) := by
  intro j G d f sj rad lo hi A_rat Sgood
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hac := ctx.hac; have hck := ctx.hck
  have hd16 := ctx.hd16; have hdet := ctx.hdet
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; omega
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; rw [show (5 * k + 1) * (8 * L) = 8 * ((5 * k + 1) * L) by ring]; omega
  have hjc : j < c := hlt
  have hjk : j < k := by omega
  have hda_pos : 0 < bD G a := bD_gram_pos B hdet (by omega)
  have hda1_pos : 0 < bD G (a + 1) := bD_gram_pos B hdet (by omega)
  have hdj_pos : 0 < bD G j := bD_gram_pos B hdet (by omega)
  have hdjp1_pos : 0 < bD G (j + 1) := bD_gram_pos B hdet (by omega)
  have hda_le : bD G a ≤ 2 ^ 1848 := pe_bD_le B hk33 ctx.hrows.1 (by omega)
  have hda1_le : bD G (a + 1) ≤ 2 ^ 1848 := pe_bD_le B hk33 ctx.hrows.1 (by omega)
  have hdj_le : bD G j ≤ 2 ^ 1848 := pe_bD_le B hk33 ctx.hrows.1 (by omega)
  have hdjp1_le : bD G (j + 1) ≤ 2 ^ 1848 := pe_bD_le B hk33 ctx.hrows.1 (by omega)
  have hbest_ub : best ≤ 2 ^ 59 * bD G a := by
    have hgs_a := ctx.hgs a (by omega)
    rw [gsSqQ_eq_bD_div B hdet (by omega : a < k)] at hgs_a
    have hda1Q : (bD G (a + 1) : ℚ) ≤ 2 ^ 59 * (bD G a : ℚ) := (div_le_iff₀ (by exact_mod_cast hda_pos)).mp hgs_a
    have hda1Z : bD G (a + 1) ≤ 2 ^ 59 * bD G a := by exact_mod_cast hda1Q
    exact hble.trans hda1Z
  have hbest_div_ub : (bD G (j + 1) * best + bD G a - 1) / bD G a ≤ bD G (j + 1) * 2 ^ 59 + 1 :=
    Int.ediv_le_of_le_mul hda_pos (by nlinarith only [hbest_ub, hdjp1_pos, hda_pos])
  have hp_ub : peReadE s eBase k L 4 (j + 1) ≤ bD G (j + 1) * 2 ^ 59 := by
    have hgs_a := ctx.hgs a (by omega)
    have ht_ub : primalBlockTail B c x0 (j + 1) ≤ (2 : ℚ) ^ 59 := htail_le.trans hgs_a
    have hQ : (peReadE s eBase k L 4 (j + 1) : ℚ) ≤ (bD G (j + 1) : ℚ) * (2 : ℚ) ^ 59 := by
      rw [hpjp1]; exact mul_le_mul_of_nonneg_left ht_ub (by exact_mod_cast hdjp1_pos.le)
    exact_mod_cast hQ
  have h_2p1907 : bD G (j + 1) * 2 ^ 59 ≤ 2 ^ 1907 :=
    (mul_le_mul_of_nonneg_right hdjp1_le (by positivity)).trans (by rw [← pow_add])
  have hf_abs : |f| < 2 ^ 1908 := by
    have hc_nn : 0 ≤ (bD G (j + 1) * best + bD G a - 1) / bD G a := Int.ediv_nonneg (by nlinarith only [hdjp1_pos, hbp, hda_pos]) hda_pos.le
    have hq_ub : (bD G (j + 1) * best + bD G a - 1) / bD G a < 2 ^ 1908 :=
      lt_of_le_of_lt (hbest_div_ub.trans (Int.add_le_add_right h_2p1907 1)) (pe_two_pow_add_one_lt (b := 1907) (c := 1908) (by omega) (by omega))
    have hp_lt : peReadE s eBase k L 4 (j + 1) < 2 ^ 1908 :=
      lt_of_le_of_lt (hp_ub.trans h_2p1907) (pow_lt_pow_right₀ (by norm_num) (by omega))
    dsimp only [f]; rw [abs_lt]
    exact ⟨by linarith only [hc_nn, hp_lt], by linarith only [hq_ub, hpnn]⟩
  have hfit_f_mul : |bD G (j + 1) * best| < (2 ^ (64 * (2 * L) - 1) : Int) - 1 := by
    rw [abs_of_pos (mul_pos hdjp1_pos hbp)]
    have h1 : bD G (j + 1) * best ≤ 2 ^ 3696 :=
      (mul_le_mul hdjp1_le (hble.trans hda1_le) hbp.le (by positivity)).trans (by rw [← pow_add])
    have h3696 : (2 : Int) ^ 3696 + 1 < 2 ^ 3839 := pe_two_pow_add_one_lt (b := 3696) (c := 3839) (by omega) (by omega)
    have h3839 : 64 * (2 * L) - 1 = 3839 := by omega
    rw [h3839]; exact lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (Int.add_le_add_right h1 1) h3696)
  have hfit_f : |f| < (2 ^ (64 * L - 1) : Int) :=
    lt_of_lt_of_le hf_abs (by rw [hL30]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hxbnd59 : ∀ m, j + 1 ≤ m → m < c → |x0 m| ≤ 2 ^ 59 := fun m h1 h2 =>
    (hxbnd m h1 h2).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hfit_sj : ∀ m, j + 1 ≤ m → m ≤ c → |peSjSum B x0 j (j + 1) m| < (2 ^ (64 * L - 1) : Int) := fun m h1 h2 =>
    lt_of_lt_of_le
      (pe_sj_bound B hk33 (by omega : m ≤ k) (by omega) ctx.hrows.1
        (fun u hu1 hu2 => ctx.hred_all u j (by omega) (by omega) (by omega)) x0 (fun u hu1 hu2 => hxbnd59 u hu1 (by omega)))
      (by rw [hL30]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hfit_term : ∀ m, j + 1 ≤ m → m < c → |minorB G j m j * x0 m| < (2 ^ (64 * L - 1) : Int) := fun m h1 h2 => by
    have hmb := pe_minorB_le B hk33 (by omega) (by omega) ctx.hrows.1 (ctx.hred_all m j (by omega) (by omega) h2)
    rw [abs_mul]
    have := mul_le_mul hmb (hxbnd59 m h1 h2) (abs_nonneg _) (by positivity)
    rw [← pow_add] at this
    exact lt_of_le_of_lt this (by rw [hL30]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num))
  have hfit_rad2 : |f * bD G j| < (2 ^ (64 * (2 * L) - 1) : Int) := by
    rw [abs_mul, abs_of_pos hdj_pos]
    calc |f| * bD G j < 2 ^ 1908 * 2 ^ 1848 :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right hf_abs hdj_pos) (mul_le_mul_of_nonneg_left hdj_le (by positivity))
      _ = 2 ^ 3756 := by rw [← pow_add]
      _ < 2 ^ (64 * (2 * L) - 1) := by rw [hL30]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
  have hsum_nn : 0 ≤ ∑ t ∈ Sgood, (((cPeTry d L + cPeStep L : Nat) : ℝ) + childBound t) :=
    Finset.sum_nonneg fun t _ => by linarith [Nat.cast_nonneg (α := ℝ) (cPeTry d L + cPeStep L), hcb_nn t]
  -- 1. Dispatch 1281..1285 → 1286
  obtain ⟨d1, rd1, hmd1, hrd1, _, _, hpc1⟩ := pe_loop_dispatch ctx (by omega) (Or.inr rfl) hpc hinv h408 h416
  have hinv1 : PrimalEnumInv ctx d1 := peInv_preserve ctx hinv
    (fun r hr h1 => hrd1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))
    (MemExcept.of_mem_eq hmd1 _)
  have hd1_e1 : ∀ u, peReadE d1 eBase k L 1 u = peReadE s eBase k L 1 u := fun u =>
    getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd1]
  -- Helper: finish via pe_up_block from PC 1787
  have hup_exit : ∀ (st : State) (cst : Nat),
      GuardedRunsLe regions s st cst cst →
      st.pc = BitVec.ofNat 64 (4096 + 4 * 1787) →
      PrimalEnumInv ctx st →
      (∀ r, IsCalleeSaved r → r ≠ .x1 → st.getReg r = s.getReg r) →
      MemExcept s st (PrimalEnumLoopMod eBase k L sb tb) →
      rdW st (sb + 408) = BitVec.ofNat 64 j →
      getS st (tb + 16 * (8 * L)) L = best →
      (∃ u, a ≤ u ∧ u < c ∧ peReadE st eBase k L 1 u ≠ 0) →
      (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE st eBase k L 1 u) a = (best : ℚ) →
      getS st (tb + 28 * (8 * L)) L = 0 →
      getS st (tb + 28 * (8 * L)) (2 * L) = 0 →
      (∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
        peReadE st eBase k L bank u = peReadE s eBase k L bank u) →
      (cst + cPeUp L : ℝ) ≤ (cPeFresh d L : ℝ) + ((24 + cPeUp L : Nat) : ℝ) +
        ∑ t ∈ Sgood, (((cPeTry d L + cPeStep L : Nat) : ℝ) + childBound t) →
      (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
        (∀ m, j + 1 ≤ m → m < c → y m = x0 m) →
        (best : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a) →
      ∃ (sf : State) (best' : Int) (cSub : Nat),
        GuardedRunsLe regions s sf cSub cSub ∧
        (cSub : ℝ) ≤ (cPeFresh d L : ℝ) + ((24 + cPeUp L : Nat) : ℝ) +
          ∑ t ∈ Sgood, (((cPeTry d L + cPeStep L : Nat) : ℝ) + childBound t) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1281) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (PrimalEnumLoopMod eBase k L sb tb) ∧
        rdW sf (sb + 408) = BitVec.ofNat 64 (j + 1) ∧
        rdW sf (sb + 416) = 0#64 ∧
        getS sf (tb + 16 * (8 * L)) L = best' ∧
        0 < best' ∧ best' ≤ best ∧
        (∃ u, a ≤ u ∧ u < c ∧ peReadE sf eBase k L 1 u ≠ 0) ∧
        (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE sf eBase k L 1 u) a = (best' : ℚ) ∧
        getS sf (tb + 28 * (8 * L)) L = 0 ∧
        getS sf (tb + 28 * (8 * L)) (2 * L) = 0 ∧
        (∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
          peReadE sf eBase k L bank u = peReadE s eBase k L bank u) ∧
        (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
          (∀ m, j + 1 ≤ m → m < c → y m = x0 m) →
          (best' : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a) := by
    intro st cst rst hpcst hinvst hregst hmemst h408st hbestst hnzst hbqst hzst hz2st hpres_st hcle hcovst
    obtain ⟨sf, rup, hpcf, hregf, hmemf, h408f, h416f, _⟩ := pe_up_block ctx hjc hpcst hinvst h408st
    have hmem_up_st : MemExcept st sf (PrimalEnumLoopMod eBase k L sb tb) :=
      hmemf.mono fun addr ha => by
        have hge := eAddr_ge eBase k L 0 j
        have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
        rcases ha with h|h|h
        · simp only [InRange] at h
          refine ⟨Or.inl ⟨by omega, by omega⟩, ?_⟩
          rcases ctx.he_hdr with h1|h1 <;> omega
        · exact ⟨Or.inr (Or.inr (by simp [EnumHdr, h])), by omega⟩
        · exact ⟨Or.inr (Or.inr (by simp [EnumHdr, h])), by omega⟩
    have hx1f : ∀ u, u < k → peReadE sf eBase k L 1 u = peReadE st eBase k L 1 u := fun u hu =>
      getS_congr fun l hl => by
        have hge := eAddr_ge eBase k L 1 u
        have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, hu⟩)
        exact hmemf _ (by omega) (by
          rintro (h|h|h)
          · rcases pe_eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show 1 * k + u ≠ 0 * k + j by omega) with h1|h1 <;>
              simp only [InRange] at h <;> omega
          · rcases ctx.he_hdr with h1|h1 <;> omega
          · rcases ctx.he_hdr with h1|h1 <;> omega)
    have htb_keep : ∀ slot w, slot * 8 + w * 8 ≤ 47 * 8 → getS sf (tb + slot * (8 * L)) (w * L) = getS st (tb + slot * (8 * L)) (w * L) :=
      fun slot w hw => getS_congr fun l hl => by
        have hslot_le : slot + w ≤ 47 := by omega
        have hlt_slot : tb + slot * (8 * L) + 8 * l < tb + 47 * (8 * L) := by
          have h1 : (slot + w) * (8 * L) ≤ 47 * (8 * L) := Nat.mul_le_mul_right _ hslot_le
          have h2 : 8 * l < w * (8 * L) := by
            have : 8 * l < 8 * (w * L) := Nat.mul_lt_mul_of_pos_left hl (by decide)
            rwa [show 8 * (w * L) = w * (8 * L) by ring] at this
          rw [Nat.add_mul] at h1; omega
        have hge0 := eAddr_ge eBase k L 0 j
        have hle0 := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
        exact hmemf _ (by omega) (by
          rintro (h|h|h)
          · simp only [InRange] at h; rcases ctx.he_tb with h1|h1 <;> omega
          · rcases ctx.htb_hdr with h1|h1 <;> omega
          · rcases ctx.htb_hdr with h1|h1 <;> omega)
    have hpres_up : ∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
        peReadE sf eBase k L bank u = peReadE st eBase k L bank u := fun bank u hbk hju hidx =>
      getS_congr fun l hl => by
        have hge := eAddr_ge eBase k L bank u; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
        exact hmemf _ (by omega) (by
          rintro (h|h|h)
          · rcases pe_eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show bank * k + u ≠ 0 * k + j by rcases hbk with rfl|rfl|rfl <;> omega) with h1|h1 <;>
              simp only [InRange] at h <;> omega
          · rcases ctx.he_hdr with h1|h1 <;> omega
          · rcases ctx.he_hdr with h1|h1 <;> omega)
    exact ⟨sf, best, cst + cPeUp L, rst.thenDo rup, by rw [Nat.cast_add]; exact hcle, hpcf,
      fun r hr h1 => (hregf r hr h1).trans (hregst r hr h1), hmemst.trans hmem_up_st,
      h408f, h416f, (show getS sf (tb + 16 * (8 * L)) L = getS st (tb + 16 * (8 * L)) L by simpa using htb_keep 16 1 (by decide)).trans hbestst, hbp, le_rfl,
      let ⟨u, hu1, hu2, hune⟩ := hnzst; ⟨u, hu1, hu2, by rwa [hx1f u (by omega)]⟩,
      by rw [pe_tail_congr_suffix B c _ _ a fun m _ hm => hx1f m (by omega)]; exact hbqst,
      (show getS sf (tb + 28 * (8 * L)) L = getS st (tb + 28 * (8 * L)) L by simpa using htb_keep 28 1 (by decide)).trans hzst,
      (show getS sf (tb + 28 * (8 * L)) (2 * L) = getS st (tb + 28 * (8 * L)) (2 * L) by simpa using htb_keep 28 2 (by decide)).trans hz2st,
      fun bank u hbk hju hidx => (hpres_up bank u hbk hju hidx).trans (hpres_st bank u hbk hju hidx), hcovst⟩
  -- 2. pe_fresh_part1 (1286..1439 → 1787 | 1440)
  obtain ⟨f1, rf1, hregf1, hmemf1, hf1_x0, hf1_x1, hf1_x3, hf1_p, hbest_f1, h408_f1, hf_le_br, hf_pos_br⟩ :=
    pe_fresh_part1 ctx (by omega) hjc hbp hpnn hfit_f_mul
      (by have h1919 : 64 * L - 1 = 1919 := by omega
          rw [h1919]
          exact lt_of_le_of_lt (hbest_div_ub.trans (Int.add_le_add_right h_2p1907 1))
            (pe_two_pow_add_one_lt (b := 1907) (c := 1919) (by omega) (by omega)))
      hfit_f hfit_sj hfit_term hfit_rad2
      (hpc1 hjc rfl) hinv1
      (by rw [pe_rdW_of_mem_eq hmd1]; exact h408)
      ((getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _).trans hbest)
      (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _)
      (fun m h1 h2 => (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _).trans (hx m h1 h2))
      ((getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _).trans hz)
      ((getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _).trans hz2)
  have hinv_f1 : PrimalEnumInv ctx f1 := peInv_preserve ctx hinv1 hregf1 hmemf1
  have hz_f1 : getS f1 (tb + 28 * (8 * L)) L = 0 :=
    (getS_congr fun l hl => hmemf1 _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1)).trans
      ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd1]).trans hz)
  have hz2_f1 : getS f1 (tb + 28 * (8 * L)) (2 * L) = 0 :=
    (getS_congr fun l hl => hmemf1 _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1)).trans
      ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd1]).trans hz2)
  by_cases hf_le : f ≤ 0
  · refine hup_exit f1 (5 + cPeFresh1 (c - (j + 1)) L) ((rd1.mono (by omega) (by omega)).thenDo rf1)
      (hf_le_br hf_le) hinv_f1
      (fun r hr h1 => (hregf1 r hr h1).trans (hrd1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)))
      ((MemExcept.of_mem_eq hmd1 _).trans hmemf1) h408_f1 hbest_f1
      (let ⟨u, hu1, hu2, hune⟩ := hnz; ⟨u, hu1, hu2, by rwa [hf1_x1 u (by omega), hd1_e1 u]⟩)
      (by rw [pe_tail_congr_suffix B c _ _ a fun m _ _ => (hf1_x1 m (by omega)).trans (hd1_e1 m)]; exact hbq)
      hz_f1 hz2_f1
      (fun bank u hbk _ hidx => by
        rcases hbk with rfl|rfl|rfl
        · exact (hf1_x0 u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _)
        · exact (hf1_x3 u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _)
        · exact (hf1_p u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _))
      ?_ ?_
    · have hle_nat : 5 + cPeFresh1 (c - (j + 1)) L + cPeUp L ≤ cPeFresh d L + (24 + cPeUp L) := by
        unfold cPeFresh cPeFresh1; have : c - (j + 1) ≤ d := by omega
        have : (c - (j + 1)) * cPeSjStep L ≤ d * cPeSjStep L := Nat.mul_le_mul_right _ this
        omega
      have hle_R : ((5 + cPeFresh1 (c - (j + 1)) L : Nat) : ℝ) + (cPeUp L : ℝ) ≤ (cPeFresh d L : ℝ) + ((24 + cPeUp L : Nat) : ℝ) := by
        rw [← Nat.cast_add, ← Nat.cast_add]; exact_mod_cast hle_nat
      exact hle_R.trans (le_add_of_nonneg_right hsum_nn)
    · intro y _ hmy
      have ht_eq : primalBlockTail B c y (j + 1) = primalBlockTail B c x0 (j + 1) :=
        pe_tail_congr_suffix B c y x0 (j + 1) hmy
      have hfQ : (f : ℚ) ≤ 0 := by exact_mod_cast hf_le
      have hcdiv_ge : ((bD G (j + 1) : ℚ) * (best : ℚ)) / (bD G a : ℚ) ≤
          (((bD G (j + 1) * best + bD G a - 1) / bD G a : Int) : ℚ) := by
        have := Int.mul_ediv_add_emod (bD G (j + 1) * best + bD G a - 1) (bD G a)
        have hm := Int.emod_lt_of_pos (bD G (j + 1) * best + bD G a - 1) hda_pos
        exact (div_le_iff₀ (by exact_mod_cast hda_pos)).mpr (by exact_mod_cast (by linarith : bD G (j + 1) * best ≤ ((bD G (j + 1) * best + bD G a - 1) / bD G a) * bD G a))
      have h1 : (best : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y (j + 1) := by
        rw [ht_eq]; dsimp only [f] at hfQ; push_cast at hfQ; rw [hpjp1] at hfQ
        have hdaQ : (0 : ℚ) < bD G a := by exact_mod_cast hda_pos
        have hmul := mul_le_mul_of_nonneg_right hcdiv_ge hdaQ.le
        rw [div_mul_cancel₀ _ hdaQ.ne'] at hmul
        have h2 : (bD G (j + 1) : ℚ) * (best : ℚ) ≤ (bD G (j + 1) : ℚ) * ((bD G a : ℚ) * primalBlockTail B c x0 (j + 1)) := by
          nlinarith only [hfQ, hmul, hdaQ]
        exact le_of_mul_le_mul_left h2 (by exact_mod_cast hdjp1_pos)
      exact h1.trans (mul_le_mul_of_nonneg_left (pe_tail_mono B hdet c y (by omega)) (by exact_mod_cast hda_pos.le))
  · have hf_pos : 0 < f := by omega
    obtain ⟨hpc_f1, hsj_f1, hrad_f1⟩ := hf_pos_br hf_pos
    have hrad_nn : 0 ≤ rad := Int.natCast_nonneg _
    have hsj_bnd : |sj| < 2 ^ 1911 :=
      pe_sj_bound B hk33 hck (by omega) ctx.hrows.1
        (fun u hu1 hu2 => ctx.hred_all u j (by omega) (by omega) (by omega)) x0 hxbnd59
    let R_ex : Int := ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) / bD G a
    have hRex_pos : 0 < R_ex := by
      have hmod1 := Int.mul_ediv_add_emod (bD G (j + 1) * best + bD G a - 1) (bD G a)
      have hr1 := Int.emod_nonneg (bD G (j + 1) * best + bD G a - 1) hda_pos.ne'
      have hdiff_pos : 0 < bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a := by
        dsimp only [f] at hf_pos; nlinarith only [hf_pos, hda_pos, hmod1, hr1]
      have hmul_pos : 0 < (bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j :=
        mul_pos hdiff_pos hdj_pos
      have hmod2 := Int.mul_ediv_add_emod ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) (bD G a)
      have hr2 := Int.emod_lt_of_pos ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) hda_pos
      dsimp only [R_ex]; nlinarith only [hmul_pos, hda_pos, hmod2, hr2]
    have hRex_le : R_ex ≤ f * bD G j := by
      have hmod1 := Int.mul_ediv_add_emod (bD G (j + 1) * best + bD G a - 1) (bD G a)
      have hr1 := Int.emod_lt_of_pos (bD G (j + 1) * best + bD G a - 1) hda_pos
      have hfda : bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a ≤ f * bD G a := by
        dsimp only [f]; nlinarith only [hmod1, hr1]
      have hmul : (bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1 < (f * bD G j + 1) * bD G a := by
        nlinarith only [hfda, hdj_pos, hda_pos]
      have hmod2 := Int.mul_ediv_add_emod ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) (bD G a)
      have hr2 := Int.emod_nonneg ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) hda_pos.ne'
      dsimp only [R_ex]; nlinarith only [hmul, hda_pos, hmod2, hr2]
    have hrad_ub : rad ≤ 2 ^ 1878 := by
      have hf_lt : f < 2 ^ 1908 := lt_of_le_of_lt (le_abs_self f) hf_abs
      have hprod_le : R_ex ≤ 2 ^ 3756 := hRex_le.trans <|
        (mul_le_mul hf_lt.le hdj_le hdj_pos.le (by positivity)).trans (by rw [← pow_add])
      have hnat : (R_ex - 1).toNat ≤ 2 ^ 1878 * 2 ^ 1878 := by
        have hle1 : (R_ex - 1).toNat ≤ 2 ^ 3756 := by
          have : ((R_ex - 1).toNat : Int) ≤ 2 ^ 3756 := by
            rw [Int.toNat_of_nonneg (by omega)]; omega
          exact_mod_cast this
        exact hle1.trans (le_of_eq (by rw [← pow_add]))
      have hsq_le : Nat.sqrt (R_ex - 1).toNat ≤ 2 ^ 1878 := by
        obtain ⟨N, hN⟩ : ∃ N : Nat, N = 2 ^ 1878 := ⟨2 ^ 1878, rfl⟩
        rw [← hN] at hnat ⊢
        by_contra hgt; push_neg at hgt
        have h1 : (N + 1) * (N + 1) ≤ Nat.sqrt (R_ex - 1).toNat * Nat.sqrt (R_ex - 1).toNat := Nat.mul_le_mul hgt hgt
        have h2 := Nat.sqrt_le (R_ex - 1).toNat
        have h3 : N * N < (N + 1) * (N + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _)
        exact Nat.lt_irrefl _ (lt_of_lt_of_le h3 (h1.trans (h2.trans hnat)))
      dsimp only [rad]; exact_mod_cast hsq_le
    have hfit_nsj : |sj| < (2 ^ (64 * L - 1) : Int) :=
      lt_of_lt_of_le hsj_bnd (by rw [hL30]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1919 : 64 * L - 1 = 1919 := by omega
    have hsum_1919 : (2 : Int) ^ 1878 + 2 ^ 1911 < 2 ^ 1919 := pe_two_pow_add_lt (a := 1878) (b := 1911) (c := 1919) (by omega) (by omega)
    have hfit_lo_num : |-sj - rad| < (2 ^ (64 * L - 1) : Int) := by
      rw [h1919]
      calc |-sj - rad| = |-sj + (-rad)| := by ring_nf
        _ ≤ |-sj| + |-rad| := abs_add_le (-sj) (-rad)
        _ = |sj| + rad := by rw [abs_neg, abs_neg, abs_of_nonneg hrad_nn]
        _ < 2 ^ 1911 + 2 ^ 1878 := add_lt_add_of_lt_of_le hsj_bnd hrad_ub
        _ = 2 ^ 1878 + 2 ^ 1911 := add_comm _ _
        _ < 2 ^ 1919 := hsum_1919
    have hfit_hi_num : |-sj + rad| < (2 ^ (64 * L - 1) : Int) := by
      rw [h1919]
      calc |-sj + rad| ≤ |-sj| + |rad| := abs_add_le (-sj) rad
        _ = |sj| + rad := by rw [abs_neg, abs_of_nonneg hrad_nn]
        _ < 2 ^ 1911 + 2 ^ 1878 := add_lt_add_of_lt_of_le hsj_bnd hrad_ub
        _ = 2 ^ 1878 + 2 ^ 1911 := add_comm _ _
        _ < 2 ^ 1919 := hsum_1919
    -- 3. pe_fresh_part2 (1440..1547 → 1787 | 1568)
    obtain ⟨f2, rf2, hregf2, hmemf2, hf2_x0, hf2_x1, hf2_x3, hf2_p, hf2_best, h408_f2, hlo_empty_br, hlo_nonempty_br⟩ :=
      pe_fresh_part2 ctx (by omega) hjc hrad_nn hfit_nsj hfit_lo_num hfit_hi_num
        hpc_f1 hinv_f1 h408_f1 hsj_f1 hrad_f1
    have hinv_f2 : PrimalEnumInv ctx f2 := peInv_preserve ctx hinv_f1 hregf2 hmemf2
    have hbest_f2 : getS f2 (tb + 16 * (8 * L)) L = best := hf2_best.trans hbest_f1
    have hz_f2 : getS f2 (tb + 28 * (8 * L)) L = 0 :=
      (getS_congr fun l hl => hmemf2 _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1)).trans hz_f1
    have hz2_f2 : getS f2 (tb + 28 * (8 * L)) (2 * L) = 0 :=
      (getS_congr fun l hl => hmemf2 _ (by omega) (fun h => not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩ h.1)).trans hz2_f1
    have hf_ubQ : (f : ℚ) ≤ (bD G (j + 1) : ℚ) * gsSqQ B a (by omega) + 1 := by
      dsimp only [f]; push_cast
      have hcdiv_le : (((bD G (j + 1) * best + bD G a - 1) / bD G a : Int) : ℚ) ≤
          (bD G (j + 1) : ℚ) * gsSqQ B a (by omega) + 1 := by
        have h1 := Int.ediv_mul_le (bD G (j + 1) * best + bD G a - 1) (ne_of_gt hda_pos)
        have h1Q : (((bD G (j + 1) * best + bD G a - 1) / bD G a : Int) : ℚ) * (bD G a : ℚ) ≤
            (bD G (j + 1) : ℚ) * (best : ℚ) + (bD G a : ℚ) := by exact_mod_cast (by linarith : _ ≤ bD G (j + 1) * best + bD G a)
        have hbleQ : (best : ℚ) ≤ (bD G (a + 1) : ℚ) := by exact_mod_cast hble
        rw [gsSqQ_eq_bD_div B hdet (by omega : a < k)]
        have hdjp1Q : (0 : ℚ) < bD G (j + 1) := by exact_mod_cast hdjp1_pos
        have := (le_div_iff₀ (by exact_mod_cast hda_pos : (0 : ℚ) < bD G a)).mpr (h1Q.trans (add_le_add (mul_le_mul_of_nonneg_left hbleQ hdjp1Q.le) le_rfl))
        have heq : ((bD G (j + 1) : ℚ) * (bD G (a + 1) : ℚ) + (bD G a : ℚ)) / (bD G a : ℚ) =
            (bD G (j + 1) : ℚ) * ((bD G (a + 1) : ℚ) / (bD G a : ℚ)) + 1 := by
          field_simp [(by exact_mod_cast hda_pos.ne' : (bD G a : ℚ) ≠ 0)]
        linarith only [this, heq]
      linarith only [hcdiv_le, (by exact_mod_cast hpnn : (0 : ℚ) ≤ peReadE s eBase k L 4 (j + 1))]
    have h_no_cand : ∀ (y : Nat → Int),
        (∀ m, j + 1 ≤ m → m < c → y m = x0 m) →
        (y j < lo ∨ hi < y j) →
        (best : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a := by
      intro y hmy hout
      have hor := pe_out_of_range_ge hRex_pos zero_lt_one hdjp1_pos (by simpa only [mul_one] using hout)
      have ht_eq := pe_tail_congr_suffix B c y x0 (j + 1) hmy
      have hsj_eq := pe_sj_congr_suffix B y x0 j c hmy
      have hstep := primalBlockTail_step B c y hjc hjk
      have hnum := primalBlockNum_sq_eq B hdet hjc hck y
      have hnum_eq : primalBlockNum G c y j = bD G (j + 1) * y j + sj := by
        unfold primalBlockNum; rw [show ∑ u ∈ Finset.Ico (j + 1) c, _ = peSjSum B y j (j + 1) c from rfl, hsj_eq]; ring
      have hge_R : (R_ex : ℚ) ≤ ((bD G (j + 1) * y j + sj : Int) : ℚ) ^ 2 := by
        have hor' : R_ex ≤ (bD G (j + 1) * y j + sj) ^ 2 := by simpa only [mul_one] using hor
        exact_mod_cast hor'
      have hRex_ge : ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j : ℚ) ≤ (R_ex : ℚ) * (bD G a : ℚ) := by
        have hmod := Int.mul_ediv_add_emod ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) (bD G a)
        have hm := Int.emod_lt_of_pos ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) hda_pos
        exact_mod_cast (by dsimp only [R_ex]; linarith : (bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j ≤ R_ex * bD G a)
      have hge_j : (best : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y j := by
        rw [hnum_eq] at hnum; rw [ht_eq] at hstep
        have hmul_j : (bD G j : ℚ) * (bD G (j + 1) : ℚ) * primalBlockTail B c y j =
            (bD G j : ℚ) * (bD G (j + 1) : ℚ) * primalBlockTail B c x0 (j + 1) +
              ((bD G (j + 1) * y j + sj : Int) : ℚ) ^ 2 := by rw [hstep, mul_add, hnum]
        have hge_rhs : (bD G j : ℚ) * (bD G (j + 1) : ℚ) * ((best : ℚ) / (bD G a : ℚ)) ≤
            (bD G j : ℚ) * (bD G (j + 1) : ℚ) * primalBlockTail B c x0 (j + 1) +
              ((bD G (j + 1) * y j + sj : Int) : ℚ) ^ 2 := by
          have hdaQ : (0 : ℚ) < bD G a := by exact_mod_cast hda_pos
          have hRex_div : ((bD G (j + 1) : ℚ) * (best : ℚ) - (peReadE s eBase k L 4 (j + 1) : ℚ) * (bD G a : ℚ)) * (bD G j : ℚ) / (bD G a : ℚ) ≤ (R_ex : ℚ) :=
            (div_le_iff₀ hdaQ).mpr (by push_cast at hRex_ge; exact hRex_ge)
          have hdiv_eq : ((bD G (j + 1) : ℚ) * (best : ℚ) - (peReadE s eBase k L 4 (j + 1) : ℚ) * (bD G a : ℚ)) * (bD G j : ℚ) / (bD G a : ℚ) =
              (bD G j : ℚ) * (bD G (j + 1) : ℚ) * ((best : ℚ) / (bD G a : ℚ)) - (bD G j : ℚ) * (bD G (j + 1) : ℚ) * primalBlockTail B c x0 (j + 1) := by
            rw [hpjp1]; field_simp [hdaQ.ne']; ring
          linarith [hRex_div, hdiv_eq, hge_R]
        have h1 : (best : ℚ) / (bD G a : ℚ) ≤ primalBlockTail B c y j :=
          le_of_mul_le_mul_left (hmul_j.symm ▸ hge_rhs) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (by exact_mod_cast hda_pos.le : (0 : ℚ) ≤ bD G a)
        rwa [mul_div_cancel₀ _ (by exact_mod_cast hda_pos.ne')] at h2
      exact hge_j.trans (mul_le_mul_of_nonneg_left (pe_tail_mono B hdet c y (by omega)) (by exact_mod_cast hda_pos.le))
    by_cases hlohi : hi < lo
    · refine hup_exit f2 (5 + cPeFresh1 (c - (j + 1)) L + cPeFresh2 L)
        (((rd1.mono (by omega) (by omega)).thenDo rf1).thenDo rf2)
        (hlo_empty_br hlohi) hinv_f2
        (fun r hr h1 => (hregf2 r hr h1).trans ((hregf1 r hr h1).trans (hrd1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))))
        (((MemExcept.of_mem_eq hmd1 _).trans hmemf1).trans hmemf2) h408_f2 hbest_f2
        (let ⟨u, hu1, hu2, hune⟩ := hnz; ⟨u, hu1, hu2, by rwa [hf2_x1 u (by omega), hf1_x1 u (by omega), hd1_e1 u]⟩)
        (by rw [pe_tail_congr_suffix B c _ _ a fun m _ _ => (hf2_x1 m (by omega)).trans ((hf1_x1 m (by omega)).trans (hd1_e1 m))]; exact hbq)
        hz_f2 hz2_f2
        (fun bank u hbk hju hidx => by
          rcases hbk with rfl|rfl|rfl
          · exact (hf2_x0 u (by omega) (by omega)).trans ((hf1_x0 u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _))
          · exact (hf2_x3 u (by omega) (by omega)).trans ((hf1_x3 u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _))
          · exact (hf2_p u (by omega)).trans ((hf1_p u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _)))
        ?_ (fun y _ hmy => h_no_cand y hmy (by omega))
      have hle_nat : 5 + cPeFresh1 (c - (j + 1)) L + cPeFresh2 L + cPeUp L ≤ cPeFresh d L + (24 + cPeUp L) := by
        unfold cPeFresh cPeFresh1; have : c - (j + 1) ≤ d := by omega
        have : (c - (j + 1)) * cPeSjStep L ≤ d * cPeSjStep L := Nat.mul_le_mul_right _ this
        omega
      have hle_R : ((5 + cPeFresh1 (c - (j + 1)) L + cPeFresh2 L : Nat) : ℝ) + (cPeUp L : ℝ) ≤ (cPeFresh d L : ℝ) + ((24 + cPeUp L : Nat) : ℝ) := by
        rw [← Nat.cast_add, ← Nat.cast_add]; exact_mod_cast hle_nat
      exact hle_R.trans (le_add_of_nonneg_right hsum_nn)
    · -- Nonempty [lo, hi] ⇒ run candidate loop!
      have hlo_le_hi : lo ≤ hi := by omega
      obtain ⟨hpc_f2, _, hhi_f2, hx_f2⟩ := hlo_nonempty_br hlo_le_hi
      let isGood (t : Int) : Prop := ((t : ℚ) * (bD G (j + 1) : ℚ) + (sj : ℚ)) ^ 2 ≤ A_rat
      let cPrune : Nat := cPeTry d L + cPeStep L
      have hloop : ∀ (rem : Nat) (cur : Int) (st : State) (curBest : Int),
          0 < rem →
          cur + (rem : Int) = hi + 1 →
          lo ≤ cur →
          st.pc = BitVec.ofNat 64 (4096 + 4 * 1568) →
          PrimalEnumInv ctx st →
          rdW st (sb + 408) = BitVec.ofNat 64 j →
          peReadE st eBase k L 0 j = cur →
          peReadE st eBase k L 3 j = hi →
          (∀ m, j + 1 ≤ m → m < c → peReadE st eBase k L 0 m = x0 m) →
          peReadE st eBase k L 4 (j + 1) = peReadE s eBase k L 4 (j + 1) →
          getS st (tb + 16 * (8 * L)) L = curBest →
          0 < curBest → curBest ≤ best →
          (∃ u, a ≤ u ∧ u < c ∧ peReadE st eBase k L 1 u ≠ 0) →
          (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE st eBase k L 1 u) a = (curBest : ℚ) →
          getS st (tb + 28 * (8 * L)) L = 0 →
          getS st (tb + 28 * (8 * L)) (2 * L) = 0 →
          (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
            (∀ m, j + 1 ≤ m → m < c → y m = x0 m) → lo ≤ y j → y j < cur →
            (curBest : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a) →
          ∃ (sf : State) (best' : Int) (cLoop : Nat),
            GuardedRunsLe regions st sf cLoop cLoop ∧
            (cLoop : ℝ) ≤
              (∑ t ∈ (Finset.Icc cur hi).filter isGood, ((cPrune : ℝ) + childBound t)) +
              (((Finset.Icc cur hi).filter (fun t => ¬isGood t)).card * cPrune : Nat) ∧
            sf.pc = BitVec.ofNat 64 (4096 + 4 * 1787) ∧
            (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = st.getReg r) ∧
            MemExcept st sf (PrimalEnumLoopMod eBase k L sb tb) ∧
            rdW sf (sb + 408) = BitVec.ofNat 64 j ∧
            getS sf (tb + 16 * (8 * L)) L = best' ∧
            0 < best' ∧ best' ≤ curBest ∧
            (∃ u, a ≤ u ∧ u < c ∧ peReadE sf eBase k L 1 u ≠ 0) ∧
            (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE sf eBase k L 1 u) a = (best' : ℚ) ∧
            getS sf (tb + 28 * (8 * L)) L = 0 ∧
            getS sf (tb + 28 * (8 * L)) (2 * L) = 0 ∧
            (∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
              peReadE sf eBase k L bank u = peReadE st eBase k L bank u) ∧
            (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
              (∀ m, j + 1 ≤ m → m < c → y m = x0 m) → lo ≤ y j → y j ≤ hi →
              (best' : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a) := by
        intro rem
        induction rem with
        | zero =>
          intro cur st _ hpos
          exact absurd hpos (Nat.lt_irrefl 0)
        | succ rem' ih_r =>
          intro cur st curBest _ hsum hlo_cur hpcst hinvst h408st hxj_st hhi_st hx_st hp_eq_st
            hbest_st hbp_st hble_st hnz_st hbq_st hz_st hz2_st hcov_st
          have hcur_le_hi : cur ≤ hi := by omega
          let xcur : Nat → Int := fun m => if m = j then cur else x0 m
          have hxcur_eq : ∀ m, j ≤ m → m < c → peReadE st eBase k L 0 m = xcur m := fun m h1 h2 => by
            dsimp only [xcur]; split_ifs with heq
            · subst heq; exact hxj_st
            · exact hx_st m (by omega) h2
          have herhs_le' : ((R_ex - 1 : Int) : ℚ) ≤
              (bD G j : ℚ) * (bD G (j + 1) : ℚ) * (gsSqQ B a (by omega) - primalBlockTail B c x0 (j + 1)) := by
            have h1 := Int.ediv_mul_le ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) hda_pos.ne'
            have h1Q : ((R_ex - 1 : Int) : ℚ) * (bD G a : ℚ) ≤
                ((bD G (j + 1) : ℚ) * (best : ℚ) - (peReadE s eBase k L 4 (j + 1) : ℚ) * (bD G a : ℚ)) * (bD G j : ℚ) := by
              exact_mod_cast (by dsimp only [R_ex]; linarith only [h1] :
                (R_ex - 1) * bD G a ≤ (bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j)
            have hdaQ : (0 : ℚ) < bD G a := by exact_mod_cast hda_pos
            have hdjQ : (0 : ℚ) < bD G j := by exact_mod_cast hdj_pos
            have hdjp1Q : (0 : ℚ) < bD G (j + 1) := by exact_mod_cast hdjp1_pos
            have hbleQ : (best : ℚ) ≤ (bD G (a + 1) : ℚ) := by exact_mod_cast hble
            have hA_mul : (bD G a : ℚ) * ((bD G j : ℚ) * (bD G (j + 1) : ℚ) * (gsSqQ B a (by omega) - primalBlockTail B c x0 (j + 1))) =
                (bD G j : ℚ) * (bD G (j + 1) : ℚ) * ((bD G (a + 1) : ℚ) - (bD G a : ℚ) * primalBlockTail B c x0 (j + 1)) := by
              dsimp only [G] at hdaQ ⊢
              rw [gsSqQ_eq_bD_div B hdet (lt_of_lt_of_le ctx.hac ctx.hck)]
              field_simp [hdaQ.ne']
            rw [hpjp1] at h1Q
            have hmul_le : ((R_ex - 1 : Int) : ℚ) * (bD G a : ℚ) ≤
                (bD G a : ℚ) * ((bD G j : ℚ) * (bD G (j + 1) : ℚ) * (gsSqQ B a (by omega) - primalBlockTail B c x0 (j + 1))) := by
              rw [hA_mul]
              have h2 : (bD G (j + 1) : ℚ) * (best : ℚ) ≤ (bD G (j + 1) : ℚ) * (bD G (a + 1) : ℚ) :=
                mul_le_mul_of_nonneg_left hbleQ hdjp1Q.le
              have h3 : ((bD G (j + 1) : ℚ) * (best : ℚ) - (bD G (j + 1) : ℚ) * primalBlockTail B c x0 (j + 1) * (bD G a : ℚ)) * (bD G j : ℚ) ≤
                  ((bD G (j + 1) : ℚ) * (bD G (a + 1) : ℚ) - (bD G (j + 1) : ℚ) * primalBlockTail B c x0 (j + 1) * (bD G a : ℚ)) * (bD G j : ℚ) :=
                mul_le_mul_of_nonneg_right (sub_le_sub_right h2 _) hdjQ.le
              exact h1Q.trans (h3.trans (le_of_eq (by ring)))
            exact le_of_mul_le_mul_right (hmul_le.trans (le_of_eq (mul_comm _ _))) hdaQ
          have herhs_le_gs : ((R_ex - 1 : Int) : ℚ) ≤ (bD G j : ℚ) * (bD G (j + 1) : ℚ) * gsSqQ B a (by omega) := by
            have htnn := pe_tail_nonneg B hdet c x0 (j + 1)
            have hdjQ : (0 : ℚ) < bD G j := by exact_mod_cast hdj_pos
            have hdjp1Q : (0 : ℚ) < bD G (j + 1) := by exact_mod_cast hdjp1_pos
            exact herhs_le'.trans (mul_le_mul_of_nonneg_left (sub_le_self _ htnn) (mul_nonneg hdjQ.le hdjp1Q.le))
          have hxcur_bnd := pe_coord_bound B hdet (by omega) hjc hck hd16 ctx.hred_win ctx.hred_all ctx.hlov_win hRex_pos herhs_le_gs x0 hxbnd hlo_cur (hcur_le_hi.trans (Int.le_add_of_nonneg_right zero_le_one))
          have hxcur_59 : |cur| ≤ 2 ^ 59 := hxcur_bnd.trans (pow_le_pow_right₀ (by norm_num) (by omega))
          have hsj_xcur : peSjSum B xcur j (j + 1) c = sj :=
            pe_sj_congr_suffix B xcur x0 j c fun m h1 _ => by simp [xcur, show m ≠ j by omega]
          have hfit_dx : |bD G (j + 1) * xcur j| < (2 ^ (64 * L - 1) : Int) := by
            simp only [xcur, ite_true]; rw [abs_mul, abs_of_pos hdjp1_pos]
            have := (mul_le_mul hdjp1_le hxcur_59 (abs_nonneg _) (by positivity)).trans (by rw [← pow_add])
            exact lt_of_le_of_lt this (by rw [hL30]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num))
          have hfit_num : |bD G (j + 1) * xcur j + peSjSum B xcur j (j + 1) c| < (2 ^ (64 * L - 1) : Int) := by
            rw [hsj_xcur]; simp only [xcur, ite_true]
            have h1 : |bD G (j + 1) * cur| ≤ 2 ^ 1907 := by
              rw [abs_mul, abs_of_pos hdjp1_pos]
              exact (mul_le_mul hdjp1_le hxcur_59 (abs_nonneg _) (by positivity)).trans (by rw [← pow_add])
            rw [h1919]
            calc |bD G (j + 1) * cur + sj| ≤ |bD G (j + 1) * cur| + |sj| := abs_add_le _ _
              _ < 2 ^ 1907 + 2 ^ 1911 := add_lt_add_of_le_of_lt h1 hsj_bnd
              _ < 2 ^ 1919 := pe_two_pow_add_lt (a := 1907) (b := 1911) (c := 1919) (by omega) (by omega)
          -- pe_try_part1 (1568..1651 → 1652)
          obtain ⟨t1, rt1, hpct1, hregt1, hmemt1, ht1_x0, ht1_x1, ht1_x3, ht1_p, ht1_z, ht1_z2, ht1_best, h408_t1, hnsq_t1, hdj_t1⟩ :=
            pe_try_part1 ctx (by omega) hjc
              (fun m h1 h2 => by rw [pe_sj_congr_suffix B xcur x0 j m (fun u hu1 _ => by simp [xcur, show u ≠ j by omega])]; exact hfit_sj m h1 h2)
              (fun m h1 h2 => by simp only [xcur, show m ≠ j by omega, ite_false]; exact hfit_term m h1 h2)
              hfit_dx hfit_num hpcst hinvst h408st hxcur_eq
          have hinv_t1 : PrimalEnumInv ctx t1 := peInv_preserve ctx hinvst hregt1 hmemt1
          have hbest_t1 : getS t1 (tb + 16 * (8 * L)) L = curBest := ht1_best.trans hbest_st
          let num := bD G (j + 1) * cur + sj
          have hnum_eq : bD G (j + 1) * xcur j + peSjSum B xcur j (j + 1) c = num := by
            rw [hsj_xcur]; simp [xcur, num]
          rw [hnum_eq] at hnsq_t1
          have hnum_eq_pb : primalBlockNum G c xcur j = num := by
            unfold primalBlockNum
            rw [show ∑ u ∈ Finset.Ico (j + 1) c, _ = peSjSum B xcur j (j + 1) c from rfl, hsj_xcur]
            simp [xcur, num, mul_comm]
          obtain ⟨pnew, hpnew_Q, hdiv_pnew, hpnew_eq⟩ : ∃ pnew : Int,
              (pnew : ℚ) = (bD G j : ℚ) * primalBlockTail B c xcur j ∧
              bD G (j + 1) ∣ (peReadE s eBase k L 4 (j + 1) * bD G j + num * num) ∧
              (peReadE s eBase k L 4 (j + 1) * bD G j + num * num) / bD G (j + 1) = pnew := by
            obtain ⟨z, hz⟩ := bD_mul_primalBlockTail_int B hdet hck xcur (by omega : j ≤ k)
            have hs := primal_block_partial_step B hdet hjc hck xcur
              (by rw [pe_tail_congr_suffix B c xcur x0 (j + 1) (fun m h1 _ => by simp [xcur, show m ≠ j by omega])]; exact hpjp1)
              hz.symm
            dsimp only at hs
            rw [hnum_eq_pb, sq] at hs
            exact ⟨z, hz.symm, hs.1, hs.2⟩
          have hpnew_nn : 0 ≤ pnew := by
            have hQ : (0 : ℚ) ≤ (pnew : ℚ) := by
              rw [hpnew_Q]; exact mul_nonneg (by exact_mod_cast hdj_pos.le) (pe_tail_nonneg B hdet c xcur j)
            exact_mod_cast hQ
          have hnum_abs : |num| < 2 ^ 1912 := by
            have h1 : |bD G (j + 1) * cur| ≤ 2 ^ 1907 := by
              rw [abs_mul, abs_of_pos hdjp1_pos]
              exact (mul_le_mul hdjp1_le hxcur_59 (abs_nonneg _) (by positivity)).trans (by rw [← pow_add])
            calc |num| ≤ |bD G (j + 1) * cur| + |sj| := abs_add_le _ _
              _ < 2 ^ 1907 + 2 ^ 1911 := add_lt_add_of_le_of_lt h1 hsj_bnd
              _ < 2 ^ 1912 := pe_two_pow_add_lt (a := 1907) (b := 1911) (c := 1912) (by omega) (by omega)
          have hfit_tot : peReadE s eBase k L 4 (j + 1) * bD G j + num * num < (2 ^ (64 * (2 * L) - 1) : Int) := by
            have hnum_sq : num * num < 2 ^ 3824 := by
              have h2 : |num| * |num| < 2 ^ 1912 * 2 ^ 1912 :=
                mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hnum_abs hnum_abs.le (abs_nonneg num) (by positivity)
              rw [← abs_mul, ← pow_add] at h2
              exact lt_of_le_of_lt (le_abs_self _) h2
            have hp_mul : peReadE s eBase k L 4 (j + 1) * bD G j ≤ 2 ^ 3755 :=
              (mul_le_mul (hp_ub.trans h_2p1907) hdj_le hdj_pos.le (by positivity)).trans (by rw [← pow_add])
            have h3839 : 64 * (2 * L) - 1 = 3839 := by omega
            rw [h3839]
            calc peReadE s eBase k L 4 (j + 1) * bD G j + num * num
                < 2 ^ 3755 + 2 ^ 3824 := add_lt_add_of_le_of_lt hp_mul hnum_sq
              _ < 2 ^ 3839 := pe_two_pow_add_lt (a := 3755) (b := 3824) (c := 3839) (by omega) (by omega)
          have hfit_pnew : (peReadE s eBase k L 4 (j + 1) * bD G j + num * num) / bD G (j + 1) < (2 ^ (64 * L - 1) : Int) := by
            rw [hpnew_eq, h1919]
            have htail_j_ub : primalBlockTail B c xcur j ≤ (2 : ℚ) ^ 59 := by
              have hstep := primalBlockTail_step B c xcur hjc hjk
              have hnum_sqQ := primalBlockNum_sq_eq B hdet hjc hck xcur
              rw [hnum_eq_pb] at hnum_sqQ
              rw [pe_tail_congr_suffix B c xcur x0 (j + 1) (fun m h1 _ => by simp [xcur, show m ≠ j by omega])] at hstep
              have hnum_le_f : (num : ℚ) ^ 2 ≤ (bD G j : ℚ) * (bD G (j + 1) : ℚ) * (gsSqQ B a (by omega) - primalBlockTail B c x0 (j + 1)) := by
                have h1 : -sj - rad ≤ cur * bD G (j + 1) := by
                  have h' := mul_le_mul_of_nonneg_right hlo_cur hdjp1_pos.le
                  have hm1 := Int.mul_ediv_add_emod (-sj - rad + bD G (j + 1) - 1) (bD G (j + 1))
                  have hm2 := Int.emod_lt_of_pos (-sj - rad + bD G (j + 1) - 1) hdjp1_pos
                  dsimp only [lo] at h'; nlinarith only [h', hm1, hm2, hdjp1_pos]
                have h2 : cur * bD G (j + 1) ≤ -sj + rad := by
                  have h' := mul_le_mul_of_nonneg_right hcur_le_hi hdjp1_pos.le
                  have hm1 := Int.ediv_mul_le (-sj + rad) (ne_of_gt hdjp1_pos)
                  dsimp only [hi] at h'; nlinarith only [h', hm1]
                have habs : |num| ≤ rad := abs_le.mpr ⟨by dsimp only [num]; linarith only [h1], by dsimp only [num]; linarith only [h2]⟩
                have hsq1 : num ^ 2 ≤ rad ^ 2 := by rw [← sq_abs num]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
                have hsq2Q : (rad : ℚ) ^ 2 ≤ (bD G j : ℚ) * (bD G (j + 1) : ℚ) * (gsSqQ B a (by omega) - primalBlockTail B c x0 (j + 1)) := by
                  have hz' : rad ^ 2 ≤ ((R_ex - 1).toNat : Int) := by
                    dsimp only [rad]; exact_mod_cast (by simpa [sq] using Nat.sqrt_le (R_ex - 1).toNat)
                  rw [Int.toNat_of_nonneg (by omega : 0 ≤ R_ex - 1)] at hz'
                  exact (by exact_mod_cast hz' : (rad : ℚ) ^ 2 ≤ ((R_ex - 1 : Int) : ℚ)).trans herhs_le'
                exact (by exact_mod_cast hsq1 : (num : ℚ) ^ 2 ≤ (rad : ℚ) ^ 2).trans hsq2Q
              have htot : primalBlockTail B c xcur j ≤ gsSqQ B a (by omega) := by
                have hmul : (bD G j : ℚ) * (bD G (j + 1) : ℚ) * primalBlockTail B c xcur j ≤
                    (bD G j : ℚ) * (bD G (j + 1) : ℚ) * gsSqQ B a (by omega) := by
                  rw [hstep, mul_add, ← hnum_sqQ]
                  linarith only [hnum_le_f]
                exact le_of_mul_le_mul_left hmul (by positivity)
              exact htot.trans (ctx.hgs a (by omega))
            have hpnew_Q_ub : (pnew : ℚ) < (2 : ℚ) ^ 1919 := by
              rw [hpnew_Q]
              have h1 : (bD G j : ℚ) * primalBlockTail B c xcur j ≤ (2 : ℚ) ^ 1848 * (2 : ℚ) ^ 59 :=
                mul_le_mul (by exact_mod_cast hdj_le) htail_j_ub (pe_tail_nonneg B hdet c xcur j) (by positivity)
              rw [← pow_add] at h1
              exact lt_of_le_of_lt h1 (pow_lt_pow_right₀ (by norm_num) (by omega))
            exact_mod_cast hpnew_Q_ub
          -- pe_try_part2 (1652..1743 → 1548 | 1744 | 1281)
          obtain ⟨t2, rt2, hregt2, hmemt2, ht2_x0, ht2_x1, ht2_x3, ht2_p, ht2_z, ht2_z2, hbest_t2, ht2_pj, hprune_br, hleaf_br, hdesc_br⟩ :=
            pe_try_part2 ctx (by omega) hjc hpnn hbp_st hdiv_pnew hfit_tot hfit_pnew
              hpct1 hinv_t1 h408_t1 (by rw [ht1_p (j + 1) (by omega), hp_eq_st]) hnsq_t1 hdj_t1 hbest_t1
          rw [hpnew_eq] at ht2_pj hprune_br hleaf_br hdesc_br
          have hinv_t2 : PrimalEnumInv ctx t2 := peInv_preserve ctx hinv_t1 hregt2 hmemt2
          have hmid_ex : ∃ (mid : State) (midBest : Int) (cMid : Nat),
              GuardedRunsLe regions t2 mid cMid cMid ∧
              (cMid : ℝ) ≤ (if isGood cur then childBound cur else 0) ∧
              mid.pc = BitVec.ofNat 64 (4096 + 4 * 1548) ∧
              (∀ r, IsCalleeSaved r → r ≠ .x1 → mid.getReg r = t2.getReg r) ∧
              MemExcept t2 mid (PrimalEnumLoopMod eBase k L sb tb) ∧
              rdW mid (sb + 408) = BitVec.ofNat 64 j ∧
              peReadE mid eBase k L 0 j = cur ∧
              peReadE mid eBase k L 3 j = hi ∧
              (∀ m, j + 1 ≤ m → m < c → peReadE mid eBase k L 0 m = x0 m) ∧
              peReadE mid eBase k L 4 (j + 1) = peReadE s eBase k L 4 (j + 1) ∧
              getS mid (tb + 16 * (8 * L)) L = midBest ∧
              0 < midBest ∧ midBest ≤ curBest ∧
              (∃ u, a ≤ u ∧ u < c ∧ peReadE mid eBase k L 1 u ≠ 0) ∧
              (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE mid eBase k L 1 u) a = (midBest : ℚ) ∧
              getS mid (tb + 28 * (8 * L)) L = 0 ∧
              getS mid (tb + 28 * (8 * L)) (2 * L) = 0 ∧
              (∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
                peReadE mid eBase k L bank u = peReadE t2 eBase k L bank u) ∧
              (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
                (∀ m, j + 1 ≤ m → m < c → y m = x0 m) → y j = cur →
                (midBest : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a) := by
            by_cases hpr : curBest * bD G j ≤ pnew * bD G a
            · obtain ⟨hpc_m, h408_m⟩ := hprune_br hpr
              refine ⟨t2, curBest, 0, GuardedRunsLe.zero t2, by split_ifs; exact hcb_nn cur; exact le_rfl,
                hpc_m, fun _ _ _ => rfl, MemExcept.of_mem_eq rfl _, h408_m,
                (ht2_x0 j hjk).trans ((ht1_x0 j hjk).trans hxj_st),
                (ht2_x3 j hjk).trans ((ht1_x3 j hjk).trans hhi_st),
                fun m h1 h2 => (ht2_x0 m (by omega)).trans ((ht1_x0 m (by omega)).trans (hx_st m h1 h2)),
                (ht2_p (j + 1) (by omega) (by omega)).trans ((ht1_p (j + 1) (by omega)).trans hp_eq_st),
                hbest_t2, hbp_st, le_rfl,
                let ⟨u, hu1, hu2, hune⟩ := hnz_st; ⟨u, hu1, hu2, by rwa [ht2_x1 u (by omega), ht1_x1 u (by omega)]⟩,
                by rw [pe_tail_congr_suffix B c _ _ a fun m _ hm => (ht2_x1 m (by omega)).trans (ht1_x1 m (by omega))]; exact hbq_st,
                ht2_z.trans (ht1_z.trans hz_st),
                ht2_z2.trans (ht1_z2.trans hz2_st),
                fun _ _ _ _ _ => rfl,
                fun y _ hmy hyj => by
                  have hy_eq : primalBlockTail B c y j = primalBlockTail B c xcur j :=
                    pe_tail_congr_suffix B c y xcur j fun m h1 h2 => by
                      dsimp only [xcur]; split_ifs with heq
                      · subst heq; exact hyj
                      · exact hmy m (by omega) h2
                  have hge_j : (curBest : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y j := by
                    rw [hy_eq]
                    have hprQ : (curBest : ℚ) * (bD G j : ℚ) ≤ (pnew : ℚ) * (bD G a : ℚ) := by exact_mod_cast hpr
                    rw [hpnew_Q] at hprQ
                    exact le_of_mul_le_mul_right (by linarith : (curBest : ℚ) * (bD G j : ℚ) ≤ ((bD G a : ℚ) * primalBlockTail B c xcur j) * (bD G j : ℚ)) (by exact_mod_cast hdj_pos)
                  exact hge_j.trans (mul_le_mul_of_nonneg_left (pe_tail_mono B hdet c y (by omega)) (by exact_mod_cast hda_pos.le))⟩
            · have hlt_p : pnew * bD G a < curBest * bD G j := by omega
              have htail_lt : primalBlockTail B c xcur j < gsSqQ B a (by omega) := by
                have hltQ : (pnew : ℚ) * (bD G a : ℚ) < (curBest : ℚ) * (bD G j : ℚ) := by exact_mod_cast hlt_p
                rw [hpnew_Q] at hltQ
                have h1 : primalBlockTail B c xcur j < (curBest : ℚ) / (bD G a : ℚ) := by
                  have hmul : (bD G a : ℚ) * (bD G j : ℚ) * primalBlockTail B c xcur j <
                      (bD G a : ℚ) * (bD G j : ℚ) * ((curBest : ℚ) / (bD G a : ℚ)) := by
                    have : (bD G a : ℚ) * (bD G j : ℚ) * ((curBest : ℚ) / (bD G a : ℚ)) = (curBest : ℚ) * (bD G j : ℚ) := by
                      field_simp [(by exact_mod_cast hda_pos.ne' : (bD G a : ℚ) ≠ 0)]
                    linarith
                  exact lt_of_mul_lt_mul_left hmul (by positivity)
                have h2 : (curBest : ℚ) / (bD G a : ℚ) ≤ gsSqQ B a (by omega) := by
                  rw [gsSqQ_eq_bD_div B hdet (by omega : a < k)]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast (hble_st.trans hble)) (by exact_mod_cast hda_pos.le)
                linarith
              have hgood_cur : isGood cur := by
                dsimp only [isGood, A_rat]
                have hstep := primalBlockTail_step B c xcur hjc hjk
                have hnum := primalBlockNum_sq_eq B hdet hjc hck xcur
                rw [hnum_eq_pb] at hnum
                rw [pe_tail_congr_suffix B c xcur x0 (j + 1) (fun m h1 _ => by simp [xcur, show m ≠ j by omega])] at hstep
                have hnum_Q : (num : ℚ) ^ 2 = (bD G j : ℚ) * (bD G (j + 1) : ℚ) *
                    (primalBlockTail B c xcur j - primalBlockTail B c x0 (j + 1)) := by
                  rw [hstep, add_sub_cancel_left]; exact hnum
                have hcast : ((cur : ℚ) * (bD G (j + 1) : ℚ) + (sj : ℚ)) = (num : ℚ) := by dsimp only [num]; push_cast; ring
                rw [hcast, hnum_Q]
                exact mul_le_mul_of_nonneg_left (sub_le_sub_right htail_lt.le _) (mul_nonneg (by exact_mod_cast hdj_pos.le) (by exact_mod_cast hdjp1_pos.le))
              have hbr_c : (if j = a then
                  t2.pc = BitVec.ofNat 64 (4096 + 4 * 1744) ∧ rdW t2 (sb + 408) = BitVec.ofNat 64 j
                else
                  t2.pc = BitVec.ofNat 64 (4096 + 4 * 1281) ∧ rdW t2 (sb + 408) = BitVec.ofNat 64 (j - 1) ∧ rdW t2 (sb + 416) = 1#64) := by
                by_cases hja : j = a
                · rw [ite_eq_left hja]; exact hleaf_br hlt_p hja
                · rw [ite_eq_right hja]; exact hdesc_br hlt_p (by omega)
              obtain ⟨mid, midBest, cMid, rmid, hcMid_le, hpcmid, hregmid, hmemmid, h408_mid, hxj_mid, hhi_mid, hx_mid, hp_mid,
                hbest_mid, hmbp, hmble, hnz_mid, hbq_mid, hz_mid, hz2_mid, hpres_mid, hcov_mid⟩ :=
                hchild t2 cur curBest pnew hlo_cur hcur_le_hi hxcur_bnd hlt_p hpnew_Q hpnew_nn htail_lt hbr_c hinv_t2
                  ((ht2_x0 j hjk).trans ((ht1_x0 j hjk).trans hxj_st))
                  ((ht2_x3 j hjk).trans ((ht1_x3 j hjk).trans hhi_st))
                  (fun m h1 h2 => (ht2_x0 m (by omega)).trans ((ht1_x0 m (by omega)).trans (hx_st m h1 h2)))
                  ht2_pj
                  ((ht2_p (j + 1) (by omega) (by omega)).trans ((ht1_p (j + 1) (by omega)).trans hp_eq_st))
                  hbest_t2 hbp_st hble_st
                  (let ⟨u, hu1, hu2, hune⟩ := hnz_st; ⟨u, hu1, hu2, by rwa [ht2_x1 u (by omega), ht1_x1 u (by omega)]⟩)
                  (by rw [pe_tail_congr_suffix B c _ _ a fun m _ hm => (ht2_x1 m (by omega)).trans (ht1_x1 m (by omega))]; exact hbq_st)
                  (ht2_z.trans (ht1_z.trans hz_st))
                  (ht2_z2.trans (ht1_z2.trans hz2_st))
              exact ⟨mid, midBest, cMid, rmid, by rw [ite_eq_left hgood_cur]; exact hcMid_le, hpcmid, hregmid, hmemmid,
                h408_mid, hxj_mid, hhi_mid, hx_mid, hp_mid, hbest_mid, hmbp, hmble, hnz_mid, hbq_mid, hz_mid, hz2_mid, hpres_mid, hcov_mid⟩
          obtain ⟨mid, midBest, cMid, rmid, hcMid_le, hpcmid, hregmid, hmemmid, h408_mid, hxj_mid, hhi_mid, hx_mid, hp_mid,
            hbest_mid, hmbp, hmble, hnz_mid, hbq_mid, hz_mid, hz2_mid, hpres_mid, hcov_cur⟩ := hmid_ex
          have hinv_mid : PrimalEnumInv ctx mid := peInv_preserve ctx hinv_t2 hregmid hmemmid
          have hfit_cur1 : |peReadE mid eBase k L 0 j + 1| < 2 ^ (64 * L - 1) := by
            rw [hxj_mid, h1919]
            have h1 : |cur + 1| ≤ 2 ^ 59 + 1 := (abs_add_le cur 1).trans (by rw [abs_one]; exact Int.add_le_add_right hxcur_59 1)
            exact lt_of_le_of_lt h1 (pe_two_pow_add_one_lt (b := 59) (c := 1919) (by omega) (by omega))
          -- pe_step_block (1548..1567 → 1787 | 1568)
          obtain ⟨nxt, rnxt, hpcnxt, hregnxt, hmemnxt, hxj_nxt⟩ := pe_step_block ctx hjc hpcmid hinv_mid h408_mid hfit_cur1
          have hmem_nxt_mid : MemExcept mid nxt (PrimalEnumLoopMod eBase k L sb tb) :=
            MemExcept.of_memOnlyIn hmemnxt fun addr h1 h2 => by
              have hge := eAddr_ge eBase k L 0 j
              have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
              refine ⟨Or.inl ⟨by omega, by omega⟩, ?_⟩
              rcases ctx.he_hdr with h3|h3 <;> omega
          have hinv_nxt : PrimalEnumInv ctx nxt := peInv_preserve ctx hinv_mid hregnxt hmem_nxt_mid
          have hstep_keep : ∀ bank u, (bank * k + u ≠ 0 * k + j) → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
              peReadE nxt eBase k L bank u = peReadE mid eBase k L bank u := fun bank u hne hidx =>
            getS_congr fun l hl => by
              have hge := eAddr_ge eBase k L bank u; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
              exact hmemnxt _ (by omega) (by
                have hd := pe_eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) hne
                rcases hd with h1|h1 <;> omega)
          have htb_nxt : ∀ slot w, slot * 8 + w * 8 ≤ 47 * 8 →
              getS nxt (tb + slot * (8 * L)) (w * L) = getS mid (tb + slot * (8 * L)) (w * L) := fun slot w hw =>
            getS_congr fun l hl => by
              have hslot_le : slot + w ≤ 47 := by omega
              have hlt_slot : tb + slot * (8 * L) + 8 * l < tb + 47 * (8 * L) := by
                have h1 : (slot + w) * (8 * L) ≤ 47 * (8 * L) := Nat.mul_le_mul_right _ hslot_le
                have h2 : 8 * l < w * (8 * L) := by
                  have : 8 * l < 8 * (w * L) := Nat.mul_lt_mul_of_pos_left hl (by decide)
                  rwa [show 8 * (w * L) = w * (8 * L) by ring] at this
                rw [Nat.add_mul] at h1; omega
              have hge0 := eAddr_ge eBase k L 0 j
              have hle0 := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
              exact hmemnxt _ (by omega) (by rcases ctx.he_tb with h1|h1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
          have h408_nxt : rdW nxt (sb + 408) = BitVec.ofNat 64 j := by
            have hge0 := eAddr_ge eBase k L 0 j
            have hle0 := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
            rw [hmemnxt.rdW_eq (by omega) (ctx.he_hdr.elim (fun h1 => Or.inr (by omega)) (fun h1 => Or.inl (by omega))), h408_mid]
          have hbest_nxt : getS nxt (tb + 16 * (8 * L)) L = midBest := (show getS nxt (tb + 16 * (8 * L)) L = getS mid (tb + 16 * (8 * L)) L by simpa using htb_nxt 16 1 (by decide)).trans hbest_mid
          have hz_nxt : getS nxt (tb + 28 * (8 * L)) L = 0 := (show getS nxt (tb + 28 * (8 * L)) L = getS mid (tb + 28 * (8 * L)) L by simpa using htb_nxt 28 1 (by decide)).trans hz_mid
          have hz2_nxt : getS nxt (tb + 28 * (8 * L)) (2 * L) = 0 := (show getS nxt (tb + 28 * (8 * L)) (2 * L) = getS mid (tb + 28 * (8 * L)) (2 * L) by simpa using htb_nxt 28 2 (by decide)).trans hz2_mid
          have hnz_nxt : ∃ u, a ≤ u ∧ u < c ∧ peReadE nxt eBase k L 1 u ≠ 0 :=
            let ⟨u, hu1, hu2, hune⟩ := hnz_mid
            ⟨u, hu1, hu2, by rwa [hstep_keep 1 u (by omega) (Or.inl ⟨by decide, by omega⟩)]⟩
          have hbq_nxt : (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE nxt eBase k L 1 u) a = (midBest : ℚ) := by
            rw [pe_tail_congr_suffix B c _ _ a fun m _ hm => hstep_keep 1 m (by omega) (Or.inl ⟨by decide, by omega⟩)]; exact hbq_mid
          have hpres_nxt_st : ∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
              peReadE nxt eBase k L bank u = peReadE st eBase k L bank u := fun bank u hbk hju hidx =>
            (hstep_keep bank u (by rcases hbk with rfl|rfl|rfl <;> omega) hidx).trans
              ((hpres_mid bank u hbk hju hidx).trans (by
                rcases hbk with rfl|rfl|rfl
                · exact (ht2_x0 u (by omega)).trans (ht1_x0 u (by omega))
                · exact (ht2_x3 u (by omega)).trans (ht1_x3 u (by omega))
                · exact (ht2_p u (by omega) (by omega)).trans (ht1_p u (by omega))))
          have r_iter := (((rt1.thenDo rt2).thenDo rmid).thenDo rnxt)
          have hcs_nxt : ∀ r, IsCalleeSaved r → r ≠ .x1 → nxt.getReg r = st.getReg r := fun r hr h1 =>
            (hregnxt r hr h1).trans ((hregmid r hr h1).trans ((hregt2 r hr h1).trans (hregt1 r hr h1)))
          have hmem_nxt_st : MemExcept st nxt (PrimalEnumLoopMod eBase k L sb tb) :=
            hmemt1.trans (hmemt2.trans (hmemmid.trans hmem_nxt_mid))
          let cTry12 : Nat :=
            (120 + (c - (j + 1)) * cPeSjStep L + (120 + 64 * L + L * (13 + 21 * L)) * 2 + (4 + 15 * L) + 2 * (3 + 8 * L)) +
            (100 + 3 * (120 + 64 * L + L * (13 + 21 * L)) + (4 + 15 * (2 * L)) +
              (180 + 180 * L + 128 * L * (76 + 40 * L)) + (4 + 10 * L) + (14 + 10 * (2 * L)))
          have hcTry_le : cTry12 ≤ cPeTry d L := by
            dsimp only [cTry12, cPeTry, d, j]
            clear * - hL30 hac hck hlt
            have hsub : c - (a + depth + 1) ≤ c - a := by omega
            have hmul : (c - (a + depth + 1)) * cPeSjStep L ≤ (c - a) * cPeSjStep L := Nat.mul_le_mul_right _ hsub
            rw [hL30] at hmul ⊢
            omega
          by_cases hlast : hi < cur + 1
          · -- Done! nxt.pc = 1787
            have hrem0 : rem' = 0 := by omega
            have hIcc_eq : Finset.Icc cur hi = {cur} := by ext t; simp; omega
            rw [hxj_mid, hhi_mid, ite_eq_left hlast] at hpcnxt
            refine ⟨nxt, midBest, cTry12 + cMid + cPeStep L, r_iter, ?_, hpcnxt, hcs_nxt, hmem_nxt_st,
              h408_nxt, hbest_nxt, hmbp, hmble, hnz_nxt, hbq_nxt, hz_nxt, hz2_nxt, hpres_nxt_st,
              fun y hy hmy hylo hyhi => by
                by_cases heq : y j = cur
                · exact hcov_cur y hy hmy heq
                · exact (by exact_mod_cast hmble : (midBest : ℚ) ≤ (curBest : ℚ)).trans (hcov_st y hy hmy hylo (by omega))⟩
            rw [hIcc_eq]
            have hprune_le : ((cTry12 + cPeStep L : Nat) : ℝ) ≤ (cPrune : ℝ) := by exact_mod_cast (by dsimp only [cPrune]; omega)
            by_cases hg : isGood cur
            · simp only [Finset.filter_singleton, ite_eq_left hg, ite_eq_right (not_not.mpr hg), Finset.sum_singleton, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
              rw [ite_eq_left hg] at hcMid_le
              push_cast at hprune_le ⊢; linarith only [hprune_le, hcMid_le]
            · simp only [Finset.filter_singleton, ite_eq_right hg, ite_eq_left hg, Finset.sum_empty, Finset.card_singleton, one_mul, zero_add]
              rw [ite_eq_right hg] at hcMid_le
              push_cast at hprune_le ⊢; linarith only [hprune_le, hcMid_le]
          · -- Continue loop at cur + 1: nxt.pc = 1568
            rw [hxj_mid, hhi_mid, ite_eq_right hlast] at hpcnxt
            obtain ⟨sf, best', cRest, rrest, hcRest_le, hpcf, hregf, hmemf, h408_f, hbest_f, hbfp, hbfle, hnz_f, hbq_f, hz_f, hz2_f, hpres_rest, hcov_f⟩ :=
              ih_r (cur + 1) nxt midBest (by omega) (by omega) (by omega) hpcnxt hinv_nxt h408_nxt
                (by rw [hxj_nxt, hxj_mid])
                ((hstep_keep 3 j (by omega) (Or.inl ⟨by decide, hjk⟩)).trans hhi_mid)
                (fun m h1 h2 => (hstep_keep 0 m (by omega) (Or.inl ⟨by decide, by omega⟩)).trans (hx_mid m h1 h2))
                ((hstep_keep 4 (j + 1) (by omega) (by omega)).trans hp_mid)
                hbest_nxt hmbp (hmble.trans hble_st) hnz_nxt hbq_nxt hz_nxt hz2_nxt
                (fun y hy hmy hylo hycur1 => by
                  by_cases heq : y j = cur
                  · exact hcov_cur y hy hmy heq
                  · exact (by exact_mod_cast hmble : (midBest : ℚ) ≤ (curBest : ℚ)).trans (hcov_st y hy hmy hylo (by omega)))
            have hIcc_ins : Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) := by
              ext t; simp; omega
            have hnot_mem : cur ∉ Finset.Icc (cur + 1) hi := by simp
            refine ⟨sf, best', cTry12 + cMid + cPeStep L + cRest, r_iter.thenDo rrest, ?_, hpcf,
              fun r hr h1 => (hregf r hr h1).trans (hcs_nxt r hr h1),
              hmem_nxt_st.trans hmemf, h408_f, hbest_f, hbfp, hbfle.trans hmble, hnz_f, hbq_f, hz_f, hz2_f,
              fun bank u hbk hju hidx => (hpres_rest bank u hbk hju hidx).trans (hpres_nxt_st bank u hbk hju hidx), hcov_f⟩
            rw [hIcc_ins]
            have hprune_le : ((cTry12 + cPeStep L : Nat) : ℝ) ≤ (cPrune : ℝ) := by
              exact_mod_cast (by dsimp only [cPrune]; omega)
            by_cases hg : isGood cur
            · simp only [Finset.filter_insert, ite_eq_left hg, ite_eq_right (not_not.mpr hg),
                Finset.sum_insert (by simp [hnot_mem] : cur ∉ (Finset.Icc (cur + 1) hi).filter isGood)]
              rw [ite_eq_left hg] at hcMid_le
              push_cast at hprune_le hcRest_le ⊢; linarith only [hprune_le, hcMid_le, hcRest_le]
            · simp only [Finset.filter_insert, ite_eq_right hg, ite_eq_left hg,
                Finset.card_insert_of_notMem (by simp [hnot_mem] : cur ∉ (Finset.Icc (cur + 1) hi).filter (fun t => ¬isGood t))]
              rw [ite_eq_right hg] at hcMid_le
              push_cast at hprune_le hcRest_le ⊢; linarith only [hprune_le, hcMid_le, hcRest_le]
      -- Call hloop starting from cur = lo, rem = (hi - lo + 1).toNat
      let rem0 : Nat := (hi - lo + 1).toNat
      have hrem0 : lo + (rem0 : Int) = hi + 1 := by
        have : (rem0 : Int) = hi - lo + 1 := Int.toNat_of_nonneg (by omega); omega
      obtain ⟨lSt, best', cLoop, rloop, hcLoop_le, hpcl, hregl, hmeml, h408_l, hbest_l, hbp_l, hble_l, hnz_l, hbq_l, hz_l, hz2_l, hpres_l, hcov_in⟩ :=
        hloop rem0 lo f2 best (by omega) hrem0 le_rfl hpc_f2 hinv_f2 h408_f2 hx_f2 hhi_f2
          (fun m h1 h2 => (hf2_x0 m (by omega) (by omega)).trans ((hf1_x0 m (by omega)).trans ((getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd1]).trans (hx m h1 h2))))
          ((hf2_p (j + 1) (by omega)).trans ((hf1_p (j + 1) (by omega)).trans (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmd1])))
          hbest_f2 hbp le_rfl
          (let ⟨u, hu1, hu2, hune⟩ := hnz; ⟨u, hu1, hu2, by rwa [hf2_x1 u (by omega), hf1_x1 u (by omega), hd1_e1 u]⟩)
          (by rw [pe_tail_congr_suffix B c _ _ a fun m _ _ => (hf2_x1 m (by omega)).trans ((hf1_x1 m (by omega)).trans (hd1_e1 m))]; exact hbq)
          hz_f2 hz2_f2 (fun _ _ _ h1 h2 => (not_lt_of_ge h1 h2).elim)
      -- With exact_rhs, every t ∈ Icc lo hi satisfies isGood t (zero prune band!).
      have hprune_card : ((Finset.Icc lo hi).filter (fun t => ¬isGood t)).card = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t ht => ?_)
        have hm := Finset.mem_Icc.mp ht
        have h1 : -sj - rad ≤ t * bD G (j + 1) := by
          have h' := mul_le_mul_of_nonneg_right hm.1 hdjp1_pos.le
          have hm1 := Int.mul_ediv_add_emod (-sj - rad + bD G (j + 1) - 1) (bD G (j + 1))
          have hm2 := Int.emod_lt_of_pos (-sj - rad + bD G (j + 1) - 1) hdjp1_pos
          dsimp only [lo] at h'; nlinarith only [h', hm1, hm2, hdjp1_pos]
        have h2 : t * bD G (j + 1) ≤ -sj + rad := by
          have h' := mul_le_mul_of_nonneg_right hm.2 hdjp1_pos.le
          have hm1 := Int.ediv_mul_le (-sj + rad) (ne_of_gt hdjp1_pos)
          dsimp only [hi] at h'; nlinarith only [h', hm1]
        have habsZ : |t * bD G (j + 1) + sj| ≤ rad := abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
        have hsqZ : (t * bD G (j + 1) + sj) ^ 2 ≤ rad ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habsZ 2
        have hsqQ : ((t : ℚ) * (bD G (j + 1) : ℚ) + (sj : ℚ)) ^ 2 ≤ (rad : ℚ) ^ 2 := by exact_mod_cast hsqZ
        have hrad_le_A : (rad : ℚ) ^ 2 ≤ A_rat := by
          have hradZ : rad ^ 2 ≤ R_ex - 1 := by
            have h1 : (Nat.sqrt (R_ex - 1).toNat : Int) ^ 2 ≤ ((R_ex - 1).toNat : Int) := by
              exact_mod_cast (by simpa [sq] using Nat.sqrt_le (R_ex - 1).toNat)
            rwa [Int.toNat_of_nonneg (by omega : 0 ≤ R_ex - 1)] at h1
          have hradQ : (rad : ℚ) ^ 2 ≤ ((R_ex - 1 : Int) : ℚ) := by exact_mod_cast hradZ
          have h1 := Int.ediv_mul_le ((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) hda_pos.ne'
          have hZQ : ((R_ex - 1 : Int) : ℚ) * (bD G a : ℚ) ≤
              ((bD G (j + 1) : ℚ) * (best : ℚ) - (peReadE s eBase k L 4 (j + 1) : ℚ) * (bD G a : ℚ)) * (bD G j : ℚ) := by
            exact_mod_cast (by dsimp only [R_ex]; linarith only [h1] :
              (R_ex - 1) * bD G a ≤ (bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j)
          have hdaQ : (0 : ℚ) < bD G a := by exact_mod_cast hda_pos
          have hdjQ : (0 : ℚ) < bD G j := by exact_mod_cast hdj_pos
          have hdjp1Q : (0 : ℚ) < bD G (j + 1) := by exact_mod_cast hdjp1_pos
          have hbleQ : (best : ℚ) ≤ (bD G (a + 1) : ℚ) := by exact_mod_cast hble
          have hA_mul : (bD G a : ℚ) * A_rat =
              (bD G j : ℚ) * (bD G (j + 1) : ℚ) * ((bD G (a + 1) : ℚ) - (bD G a : ℚ) * primalBlockTail B c x0 (j + 1)) := by
            dsimp only [A_rat, G] at hdaQ ⊢
            rw [gsSqQ_eq_bD_div B hdet (lt_of_lt_of_le ctx.hac ctx.hck)]
            field_simp [hdaQ.ne']
          rw [hpjp1] at hZQ
          have hmul_le : ((R_ex - 1 : Int) : ℚ) * (bD G a : ℚ) ≤ (bD G a : ℚ) * A_rat := by
            rw [hA_mul]
            have h2 : (bD G (j + 1) : ℚ) * (best : ℚ) ≤ (bD G (j + 1) : ℚ) * (bD G (a + 1) : ℚ) :=
              mul_le_mul_of_nonneg_left hbleQ hdjp1Q.le
            have h3 : ((bD G (j + 1) : ℚ) * (best : ℚ) - (bD G (j + 1) : ℚ) * primalBlockTail B c x0 (j + 1) * (bD G a : ℚ)) * (bD G j : ℚ) ≤
                ((bD G (j + 1) : ℚ) * (bD G (a + 1) : ℚ) - (bD G (j + 1) : ℚ) * primalBlockTail B c x0 (j + 1) * (bD G a : ℚ)) * (bD G j : ℚ) :=
              mul_le_mul_of_nonneg_right (sub_le_sub_right h2 _) hdjQ.le
            exact hZQ.trans (h3.trans (le_of_eq (by ring)))
          exact hradQ.trans (le_of_mul_le_mul_right (hmul_le.trans (le_of_eq (mul_comm _ _))) hdaQ)
        exact not_not.mpr (hsqQ.trans hrad_le_A)
      -- Exit via pe_up_block (1787..1796 → 1281)
      have hinv_l : PrimalEnumInv ctx lSt := peInv_preserve ctx hinv_f2 hregl hmeml
      obtain ⟨sf, rup, hpcf, hregf, hmemf, h408_f, h416_f, _⟩ := pe_up_block ctx hjc hpcl hinv_l h408_l
      have hmem_up : MemExcept lSt sf (PrimalEnumLoopMod eBase k L sb tb) :=
        hmemf.mono fun addr ha => by
          have hge := eAddr_ge eBase k L 0 j
          have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
          rcases ha with h|h|h
          · simp only [InRange] at h
            refine ⟨Or.inl ⟨by omega, by omega⟩, ?_⟩
            rcases ctx.he_hdr with h1|h1 <;> omega
          · exact ⟨Or.inr (Or.inr (by simp [EnumHdr, h])), by omega⟩
          · exact ⟨Or.inr (Or.inr (by simp [EnumHdr, h])), by omega⟩
      have hx1f : ∀ u, u < k → peReadE sf eBase k L 1 u = peReadE lSt eBase k L 1 u := fun u hu =>
        getS_congr fun l hl => by
          have hge := eAddr_ge eBase k L 1 u
          have hle := eAddr_le_end (eBase := eBase) (L := L) (bank := 1) (Or.inl ⟨by decide, hu⟩)
          exact hmemf _ (by omega) (by
            rintro (h|h|h)
            · rcases pe_eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show 1 * k + u ≠ 0 * k + j by omega) with h1|h1 <;>
                simp only [InRange] at h <;> omega
            · rcases ctx.he_hdr with h1|h1 <;> omega
            · rcases ctx.he_hdr with h1|h1 <;> omega)
      have htb_keep : ∀ slot w, slot * 8 + w * 8 ≤ 47 * 8 → getS sf (tb + slot * (8 * L)) (w * L) = getS lSt (tb + slot * (8 * L)) (w * L) :=
        fun slot w hw => getS_congr fun l hl => by
          have hslot_le : slot + w ≤ 47 := by omega
          have hlt_slot : tb + slot * (8 * L) + 8 * l < tb + 47 * (8 * L) := by
            have h1 : (slot + w) * (8 * L) ≤ 47 * (8 * L) := Nat.mul_le_mul_right _ hslot_le
            have h2 : 8 * l < w * (8 * L) := by
              have : 8 * l < 8 * (w * L) := Nat.mul_lt_mul_of_pos_left hl (by decide)
              rwa [show 8 * (w * L) = w * (8 * L) by ring] at this
            rw [Nat.add_mul] at h1; omega
          have hge0 := eAddr_ge eBase k L 0 j
          have hle0 := eAddr_le_end (eBase := eBase) (L := L) (bank := 0) (Or.inl ⟨by decide, hjk⟩)
          exact hmemf _ (by omega) (by
            rintro (h|h|h)
            · simp only [InRange] at h; rcases ctx.he_tb with h1|h1 <;> omega
            · rcases ctx.htb_hdr with h1|h1 <;> omega
            · rcases ctx.htb_hdr with h1|h1 <;> omega)
      have hpres_final : ∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
          peReadE sf eBase k L bank u = peReadE s eBase k L bank u := fun bank u hbk hju hidx => by
        have hup_e : peReadE sf eBase k L bank u = peReadE lSt eBase k L bank u :=
          getS_congr fun l hl => by
            have hge := eAddr_ge eBase k L bank u; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
            exact hmemf _ (by omega) (by
              rintro (h|h|h)
              · rcases pe_eAddr_disj_eAddr (eBase := eBase) (k := k) (L := L) (show bank * k + u ≠ 0 * k + j by rcases hbk with rfl|rfl|rfl <;> omega) with h1|h1 <;>
                  simp only [InRange] at h <;> omega
              · rcases ctx.he_hdr with h1|h1 <;> omega
              · rcases ctx.he_hdr with h1|h1 <;> omega)
        refine hup_e.trans ((hpres_l bank u hbk hju hidx).trans ?_)
        rcases hbk with rfl|rfl|rfl
        · exact (hf2_x0 u (by omega) (by omega)).trans ((hf1_x0 u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _))
        · exact (hf2_x3 u (by omega) (by omega)).trans ((hf1_x3 u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _))
        · exact (hf2_p u (by omega)).trans ((hf1_p u (by omega)).trans (getS_congr fun _ _ => pe_rdW_of_mem_eq hmd1 _))
      have r_all := ((((rd1.thenDo rf1).thenDo rf2).thenDo rloop).thenDo rup)
      have hc_tot : ((5 + cPeFresh1 (c - (j + 1)) L + cPeFresh2 L + cLoop + cPeUp L : Nat) : ℝ) ≤
          (cPeFresh d L : ℝ) + ((24 + cPeUp L : Nat) : ℝ) +
            ∑ t ∈ Sgood, (((cPeTry d L + cPeStep L : Nat) : ℝ) + childBound t) := by
        have hfr_le : 5 + cPeFresh1 (c - (j + 1)) L + cPeFresh2 L ≤ cPeFresh d L + 24 := by
          unfold cPeFresh cPeFresh1; have : c - (j + 1) ≤ d := by omega
          have : (c - (j + 1)) * cPeSjStep L ≤ d * cPeSjStep L := Nat.mul_le_mul_right _ this
          omega
        have hpr_le : (((Finset.Icc lo hi).filter (fun t => ¬isGood t)).card * cPrune : Nat) = 0 := by
          rw [hprune_card, zero_mul]
        have hfrR : ((5 + cPeFresh1 (c - (j + 1)) L + cPeFresh2 L : Nat) : ℝ) ≤ (cPeFresh d L : ℝ) + 24 := by exact_mod_cast hfr_le
        have hprR : ((((Finset.Icc lo hi).filter (fun t => ¬isGood t)).card * cPrune : Nat) : ℝ) = 0 := by exact_mod_cast hpr_le
        dsimp only [Sgood, cPrune] at hcLoop_le hprR ⊢
        push_cast at hfrR hprR hcLoop_le ⊢
        linarith only [hfrR, hprR, hcLoop_le]
      refine ⟨sf, best', 5 + cPeFresh1 (c - (j + 1)) L + cPeFresh2 L + cLoop + cPeUp L,
        r_all, hc_tot, hpcf,
        fun r hr h1 => (hregf r hr h1).trans ((hregl r hr h1).trans ((hregf2 r hr h1).trans ((hregf1 r hr h1).trans (hrd1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide))))),
        ((((MemExcept.of_mem_eq hmd1 _).trans hmemf1).trans hmemf2).trans hmeml).trans hmem_up,
        h408_f, h416_f, (show getS sf (tb + 16 * (8 * L)) L = getS lSt (tb + 16 * (8 * L)) L by simpa using htb_keep 16 1 (by decide)).trans hbest_l, hbp_l, hble_l,
        let ⟨u, hu1, hu2, hune⟩ := hnz_l; ⟨u, hu1, hu2, by rwa [hx1f u (by omega)]⟩,
        by rw [pe_tail_congr_suffix B c _ _ a fun m _ hm => hx1f m (by omega)]; exact hbq_l,
        (show getS sf (tb + 28 * (8 * L)) L = getS lSt (tb + 28 * (8 * L)) L by simpa using htb_keep 28 1 (by decide)).trans hz_l,
        (show getS sf (tb + 28 * (8 * L)) (2 * L) = getS lSt (tb + 28 * (8 * L)) (2 * L) by simpa using htb_keep 28 2 (by decide)).trans hz2_l,
        hpres_final,
        fun y hy hmy => by
          by_cases hin : lo ≤ y j ∧ y j ≤ hi
          · exact hcov_in y hy hmy hin.1 hin.2
          · exact (by exact_mod_cast hble_l : (best' : ℚ) ≤ (best : ℚ)).trans (h_no_cand y hmy (by omega))⟩

set_option maxHeartbeats 800000 in
/-- Full recursive DFS subtree for `primal_block_enum` on window `[a, c)` (`a ≤ j < c`, `c - a ≤ 16`).
Starts and ends at PC `1281` with exact `ellipPoly` cycle bound and complete soundness. -/
theorem pe_subtree_run {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B) :
    ∀ (depth : Nat), a + depth < c →
    ∀ (s : State) (best : Int) (x0 : Nat → Int),
      let j := a + depth
      let G := gramMat B
      let d := c - a
      s.pc = BitVec.ofNat 64 (4096 + 4 * 1281) →
      PrimalEnumInv ctx s →
      rdW s (sb + 408) = BitVec.ofNat 64 j →
      rdW s (sb + 416) = 1#64 →
      getS s (tb + 16 * (8 * L)) L = best →
      0 < best → best ≤ bD G (a + 1) →
      (∃ u, a ≤ u ∧ u < c ∧ peReadE s eBase k L 1 u ≠ 0) →
      (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE s eBase k L 1 u) a = (best : ℚ) →
      (∀ m, j + 1 ≤ m → m < c → peReadE s eBase k L 0 m = x0 m) →
      (∀ m, j + 1 ≤ m → m < c → |x0 m| ≤ 2 ^ (5 + (c - 1 - m))) →
      (peReadE s eBase k L 4 (j + 1) : ℚ) = (bD G (j + 1) : ℚ) * primalBlockTail B c x0 (j + 1) →
      0 ≤ peReadE s eBase k L 4 (j + 1) →
      primalBlockTail B c x0 (j + 1) ≤ gsSqQ B a (lt_of_lt_of_le ctx.hac ctx.hck) →
      getS s (tb + 28 * (8 * L)) L = 0 →
      getS s (tb + 28 * (8 * L)) (2 * L) = 0 →
      ∃ (sf : State) (best' : Int) (cSub : Nat),
        GuardedRunsLe regions s sf cSub cSub ∧
        (cSub : ℝ) ≤
          ellipPoly (cPeFresh d L) (cPeTry d L + cPeLeaf d L + cPeStep L)
            (cPeTry d L + 8 + cPeStep L) (24 + cPeUp L) depth
            (((gsSqQ B a (lt_of_lt_of_le ctx.hac ctx.hck) : ℝ) - (primalBlockTail B c x0 (j + 1) : ℝ)) /
              (gsSqQ B a (lt_of_lt_of_le ctx.hac ctx.hck) : ℝ)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1281) ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
        MemExcept s sf (PrimalEnumLoopMod eBase k L sb tb) ∧
        rdW sf (sb + 408) = BitVec.ofNat 64 (j + 1) ∧
        rdW sf (sb + 416) = 0#64 ∧
        getS sf (tb + 16 * (8 * L)) L = best' ∧
        0 < best' ∧ best' ≤ best ∧
        (∃ u, a ≤ u ∧ u < c ∧ peReadE sf eBase k L 1 u ≠ 0) ∧
        (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE sf eBase k L 1 u) a = (best' : ℚ) ∧
        getS sf (tb + 28 * (8 * L)) L = 0 ∧
        getS sf (tb + 28 * (8 * L)) (2 * L) = 0 ∧
        (∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j < u → ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
          peReadE sf eBase k L bank u = peReadE s eBase k L bank u) ∧
        (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
          (∀ m, j + 1 ≤ m → m < c → y m = x0 m) →
          (best' : ℚ) ≤ (bD G a : ℚ) * primalBlockTail B c y a) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hac := ctx.hac; have hck := ctx.hck
  have hd16 := ctx.hd16; have hdet := ctx.hdet
  have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; omega
  have he_lt : eBase + (5 * k + 1) * (8 * L) ≤ 2 ^ 64 := by have := ctx.he.lt_pow64; rw [show (5 * k + 1) * (8 * L) = 8 * ((5 * k + 1) * L) by ring]; omega
  let fresh := cPeFresh (c - a) L
  let tryLeaf := cPeTry (c - a) L + cPeLeaf (c - a) L + cPeStep L
  let tryInt := cPeTry (c - a) L + 8 + cPeStep L
  let tailUp := 24 + cPeUp L
  intro depth
  induction depth with
  | zero =>
    intro hlt s best x0; dsimp only
    intro hpc hinv h408 h416 hbest hbp hble hnz hbq hx hxbnd hpjp1 hpnn htail_le hz hz2
    let G := gramMat B
    obtain ⟨sf, best', cSub, rsub, hcSub_le, hpcf, hregf, hmemf, h408_f, h416_f, hbest_f, hbp_f, hble_f, hnz_f, hbq_f, hz_f, hz2_f, hpres_f, hcov_f⟩ :=
      pe_subtree_step ctx hlt (fun _ => (cPeLeaf (c - a) L : ℝ)) (fun _ => Nat.cast_nonneg _) 0
        hpc hinv h408 h416 hbest hbp hble hnz hbq hx hxbnd hpjp1 hpnn htail_le hz hz2
        (fun t2 cur curBest pnew _ _ _ hlt_p hpnew_Q _ _ hbr hinv2 hxj2 hhi2 hx2 hpj2 hpjp1_2 hbest2 hbp2 hble2 hnz2 hbq2 hz2_t hz22_t => by
          simp only [Nat.add_zero, ↓reduceIte] at hbr
          obtain ⟨lf, rlf, hpc_lf, hreg_lf, hmem_lf, hres_lf⟩ := pe_leaf_block ctx hbr.1 hinv2
          have h2k : 2 * k * (8 * L) ≤ (5 * k + 1) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
          have hmem_sub : MemExcept t2 lf (PrimalEnumLoopMod eBase k L sb tb) :=
            hmem_lf.mono fun addr ha => by
              rcases ha with h|h|h
              · exact ⟨Or.inr (Or.inl (by simp only [EnumTmp, InRange] at h ⊢; omega)),
                  by rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega⟩
              · exact ⟨Or.inl ⟨by simp only [InRange] at h; omega, by simp only [InRange] at h; omega⟩,
                  by rcases ctx.he_hdr with h1|h1 <;> simp only [InRange] at h <;> omega⟩
              · exact ⟨Or.inr (Or.inr (by simp [EnumHdr, h])), by omega⟩
          have hpres_lf : ∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) →
              ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
              peReadE lf eBase k L bank u = peReadE t2 eBase k L bank u := fun bank u hbk hidx =>
            getS_congr fun l hl => by
              have hge := eAddr_ge eBase k L bank u; have hle := eAddr_le_end (eBase := eBase) (L := L) hidx
              exact hmem_lf _ (by omega) (by
                rintro (h|h|h)
                · rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega
                · simp only [InRange] at h; unfold eAddr at h
                  rcases hbk with rfl|rfl|rfl
                  · have h1 : (0 * k + u + 1) * (8 * L) ≤ k * (8 * L) := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; omega
                  · have h1 : 2 * k * (8 * L) ≤ (3 * k + u) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
                    omega
                  · have h1 : 2 * k * (8 * L) ≤ (4 * k + u) * (8 * L) := Nat.mul_le_mul_right _ (by omega)
                    omega
                · rcases ctx.he_hdr with h1|h1 <;> omega)
          have hx0_lf : ∀ u, u < k → peReadE lf eBase k L 0 u = peReadE t2 eBase k L 0 u := fun u hu =>
            hpres_lf 0 u (Or.inl rfl) (Or.inl ⟨by decide, hu⟩)
          have hx3_lf : peReadE lf eBase k L 3 (a + 0) = peReadE t2 eBase k L 3 (a + 0) :=
            hpres_lf 3 (a + 0) (Or.inr (Or.inl rfl)) (Or.inl ⟨by decide, by omega⟩)
          have hp_lf : peReadE lf eBase k L 4 (a + 0 + 1) = peReadE t2 eBase k L 4 (a + 0 + 1) :=
            hpres_lf 4 (a + 0 + 1) (Or.inr (Or.inr rfl)) (by omega)
          have h408_lf : rdW lf (sb + 408) = BitVec.ofNat 64 (a + 0) := by
            rw [hmem_lf _ (by omega) (by rintro (h|h|h) <;> first | (rcases ctx.htb_hdr with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.he_hdr with h1|h1 <;> simp only [InRange] at h <;> omega) | omega)]
            simpa only [Nat.add_zero] using hbr.2
          have htz_lf : getS lf (tb + 28 * (8 * L)) L = 0 :=
            (getS_congr fun l hl => hmem_lf _ (by omega) (by rintro (h|h|h) <;> first | (simp only [InRange] at h; omega) | (rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.htb_hdr with h1|h1 <;> omega))).trans hz2_t
          have htz2_lf : getS lf (tb + 28 * (8 * L)) (2 * L) = 0 :=
            (getS_congr fun l hl => hmem_lf _ (by omega) (by rintro (h|h|h) <;> first | (simp only [InRange] at h; omega) | (rcases ctx.he_tb with h1|h1 <;> simp only [InRange] at h <;> omega) | (rcases ctx.htb_hdr with h1|h1 <;> omega))).trans hz22_t
          have hy_eq : ∀ y : Nat → Int, (∀ m, a + 0 + 1 ≤ m → m < c → y m = x0 m) → y (a + 0) = cur →
              primalBlockTail B c y a = primalBlockTail B c (fun u => peReadE t2 eBase k L 0 u) a := fun y hmy hya =>
            pe_tail_congr_suffix B c y _ a fun m h1 h2 => by
              by_cases heq : m = a
              · subst heq; exact hya.trans hxj2.symm
              · exact (hmy m (by omega) h2).trans (hx2 m (by omega) h2).symm
          split_ifs at hres_lf with hnz_t2
          · -- Updated best := P[a] = pnew!
            have hda_pos : 0 < bD G a := bD_gram_pos B hdet (by omega)
            have hdj_eq : bD G (a + 0) = bD G a := rfl
            have hpnew_lt : pnew < curBest := by
              rw [hdj_eq] at hlt_p; exact lt_of_mul_lt_mul_right hlt_p hda_pos.le
            have hpnew_pos : 0 < pnew := by
              have hdet_ne := hdet
              obtain ⟨u, hu1, hu2, hune⟩ := hnz_t2
              have ht_pos : 0 < primalBlockTail B c (fun u => peReadE t2 eBase k L 0 u) a := by
                by_contra hle0; push Not at hle0
                have hzero : primalBlockTail B c (fun u => peReadE t2 eBase k L 0 u) a = 0 :=
                  le_antisymm hle0 (pe_tail_nonneg B hdet c _ a)
                -- highest nonzero index m < c contributes strictly positive gsSqQ * (x m)^2
                let S := (Finset.Ico a c).filter fun m => peReadE t2 eBase k L 0 m ≠ 0
                have hne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hu1, hu2⟩, hune⟩⟩
                let mmax := S.max' hne
                have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S hne)
                have hm_ico := Finset.mem_Ico.mp hm_mem.1
                have hm_zero : ∀ w ∈ Finset.Ico (mmax + 1) c, peReadE t2 eBase k L 0 w = 0 := fun w hw => by
                  have hw' := Finset.mem_Ico.mp hw
                  by_contra hwnz
                  have hle_m := Finset.le_max' S w (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hw'.2⟩, hwnz⟩)
                  omega
                have hterm_pos : 0 < (if hs : mmax < k then gsSqQ B mmax hs * ((peReadE t2 eBase k L 0 mmax : ℚ) +
                    ∑ w ∈ Finset.Ico (mmax + 1) c, if hw : w < k then (peReadE t2 eBase k L 0 w : ℚ) * gsMuQ B w mmax hw hs else 0) ^ 2 else 0) := by
                  simp only [show mmax < k by omega, dif_pos]
                  have hsum0 : ∑ w ∈ Finset.Ico (mmax + 1) c, (if hw : w < k then (peReadE t2 eBase k L 0 w : ℚ) * gsMuQ B w mmax hw (by omega) else 0) = 0 :=
                    Finset.sum_eq_zero fun w hw => by rw [hm_zero w hw]; simp
                  rw [hsum0, add_zero]
                  exact mul_pos (bStar_props B hdet mmax (by omega)).2.1 (sq_pos_of_ne_zero (by exact_mod_cast hm_mem.2))
                have hle_sum : _ ≤ primalBlockTail B c (fun u => peReadE t2 eBase k L 0 u) a :=
                  Finset.single_le_sum (fun m _ => by
                    split_ifs with hs
                    · exact mul_nonneg (bStar_props B hdet m hs).2.1.le (sq_nonneg _)
                    · exact le_rfl) hm_mem.1
                linarith
              have hQ : (0 : ℚ) < (pnew : ℚ) := by
                rw [hpnew_Q, hdj_eq]
                have hteq : primalBlockTail B c (fun m => if m = a + 0 then cur else x0 m) (a + 0) =
                    primalBlockTail B c (fun u => peReadE t2 eBase k L 0 u) a :=
                  pe_tail_congr_suffix B c _ _ a fun m h1 h2 => by
                    split_ifs with heq
                    · subst heq; exact hxj2.symm
                    · exact (hx2 m (by omega) h2).symm
                rw [hteq]; exact mul_pos (by exact_mod_cast hda_pos) ht_pos
              exact_mod_cast hQ
            refine ⟨lf, pnew, cPeLeaf (c - a) L, rlf, le_rfl, hpc_lf, hreg_lf, hmem_sub, h408_lf,
              (hx0_lf (a + 0) (by omega)).trans hxj2, hx3_lf.trans hhi2,
              fun m h1 h2 => (hx0_lf m (by omega)).trans (hx2 m h1 h2), hp_lf.trans hpjp1_2,
              hres_lf.1.trans hpj2, hpnew_pos, hpnew_lt.le,
              let ⟨u, hu1, hu2, hune⟩ := hnz_t2; ⟨u, hu1, hu2, by rwa [hres_lf.2 u hu1 hu2]⟩,
              by rw [pe_tail_congr_suffix B c _ _ a fun m h1 h2 => hres_lf.2 m h1 h2,
                     ← pe_tail_congr_suffix B c (fun m => if m = a + 0 then cur else x0 m) (fun u => peReadE t2 eBase k L 0 u) a
                       (fun m h1 h2 => by
                         split_ifs with heq
                         · subst heq; exact hxj2.symm
                         · exact (hx2 m (by omega) h2).symm)]
                 exact hpnew_Q.symm,
              htz_lf, htz2_lf,
              fun bank u hbk _ hidx => hpres_lf bank u hbk hidx,
              fun y _ hmy hya => by
                rw [hy_eq y hmy hya,
                    ← pe_tail_congr_suffix B c (fun m => if m = a + 0 then cur else x0 m) (fun u => peReadE t2 eBase k L 0 u) a
                       (fun m h1 h2 => by
                         split_ifs with heq
                         · subst heq; exact hxj2.symm
                         · exact (hx2 m (by omega) h2).symm)]
                exact hpnew_Q.le⟩
          · -- x[a..c-1] = 0 ⇒ keep curBest
            refine ⟨lf, curBest, cPeLeaf (c - a) L, rlf, le_rfl, hpc_lf, hreg_lf, hmem_sub, h408_lf,
              (hx0_lf (a + 0) (by omega)).trans hxj2, hx3_lf.trans hhi2,
              fun m h1 h2 => (hx0_lf m (by omega)).trans (hx2 m h1 h2), hp_lf.trans hpjp1_2,
              hres_lf.1.trans hbest2, hbp2, le_rfl,
              let ⟨u, hu1, hu2, hune⟩ := hnz2; ⟨u, hu1, hu2, by rwa [hres_lf.2 u hu1 hu2]⟩,
              by rw [pe_tail_congr_suffix B c _ _ a fun m h1 h2 => hres_lf.2 m h1 h2]; exact hbq2,
              htz_lf, htz2_lf,
              fun bank u hbk _ hidx => hpres_lf bank u hbk hidx,
              fun y hy hmy hya => by
                obtain ⟨u, hu1, hu2, hune⟩ := hy
                exfalso; apply hnz_t2
                refine ⟨u, hu1, hu2, ?_⟩
                by_cases heq : u = a
                · subst heq; rw [show peReadE t2 eBase k L 0 u = cur from hxj2]; exact hya ▸ hune
                · rw [hx2 u (by omega) hu2]; exact (hmy u (by omega) hu2) ▸ hune⟩)
    -- Apply ellipPoly_base_le
    let G := gramMat B
    let rad0 : Int := (Nat.sqrt (((((bD G (a + 0 + 1) * best - peReadE s eBase k L 4 (a + 0 + 1) * bD G a) * bD G (a + 0) + bD G a - 1) / bD G a) - 1).toNat) : Int)
    let lo0 : Int := (-peSjSum B x0 (a + 0) (a + 0 + 1) c - rad0 + bD G (a + 0 + 1) - 1) / bD G (a + 0 + 1)
    let hi0 : Int := (-peSjSum B x0 (a + 0) (a + 0 + 1) c + rad0) / bD G (a + 0 + 1)
    let S0 : Finset Int := (Finset.Icc lo0 hi0).filter fun t =>
      ((t : ℚ) * (bD G (a + 0 + 1) : ℚ) + (peSjSum B x0 (a + 0) (a + 0 + 1) c : ℚ)) ^ 2 ≤
        (bD G (a + 0) : ℚ) * (bD G (a + 0 + 1) : ℚ) * (gsSqQ B a (by omega) - primalBlockTail B c x0 (a + 0 + 1))
    let u0 : ℝ := ((gsSqQ B a (by omega) : ℝ) - (primalBlockTail B c x0 (a + 0 + 1) : ℝ)) / (gsSqQ B a (by omega) : ℝ)
    let c0 : ℝ := -(peSjSum B x0 (a + 0) (a + 0 + 1) c : ℝ) / (bD G (a + 0 + 1) : ℝ)
    let a0 : ℝ := Real.sqrt ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B (a + 0) (by omega) : ℝ))
    have hga_pos : (0 : ℝ) < (gsSqQ B a (by omega) : ℝ) := by exact_mod_cast (bStar_props B hdet a (by omega)).2.1
    have ha0_eq : a0 = 1 := by dsimp only [a0]; simp [div_self hga_pos.ne']
    by_cases hu0_pos : 0 < u0
    · have hbase := ellipPoly_base_le (fresh := fresh) (tryLeaf := tryLeaf) (tryInt := tryInt) (tailUp := tailUp)
        (c := c0) (a := a0) (u := u0) (by rw [ha0_eq]; norm_num) (by rw [ha0_eq]) hu0_pos S0
        (fun t ht => pe_ellip_mem_le B hdet (by omega) (by omega) (Finset.mem_filter.mp ht).2)
      have hsum_const : ∑ _t ∈ S0, (((cPeTry (c - a) L + cPeStep L : Nat) : ℝ) + (cPeLeaf (c - a) L : ℝ)) =
          (S0.card : ℝ) * (tryLeaf : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [tryLeaf]; push_cast; ring
      refine ⟨sf, best', cSub, rsub, ?_, hpcf, hregf, hmemf, h408_f, h416_f, hbest_f, hbp_f, hble_f, hnz_f, hbq_f, hz_f, hz2_f, hpres_f, hcov_f⟩
      dsimp only [fresh, tailUp, S0, lo0, hi0, rad0] at hbase hsum_const ⊢; linarith [hcSub_le, hsum_const, hbase]
    · have hu0_zero : u0 = 0 := le_antisymm (le_of_not_gt hu0_pos) (div_nonneg (by
        have : (primalBlockTail B c x0 (a + 0 + 1) : ℝ) ≤ (gsSqQ B a (by omega) : ℝ) := by exact_mod_cast htail_le
        linarith) hga_pos.le)
      have hS_card : S0.card ≤ 1 := by
        have htail_eq : primalBlockTail B c x0 (a + 0 + 1) = gsSqQ B a (by omega) := by
          have : (primalBlockTail B c x0 (a + 0 + 1) : ℝ) = (gsSqQ B a (by omega) : ℝ) := by
            dsimp only [u0] at hu0_zero; have := (div_eq_zero_iff.mp hu0_zero).resolve_right hga_pos.ne'; linarith
          exact_mod_cast this
        refine Finset.card_le_one.mpr fun t1 ht1 t2 ht2 => ?_
        have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
        rw [htail_eq, sub_self, mul_zero] at h1 h2
        have h10 : (t1 : ℚ) * (bD G (a + 0 + 1) : ℚ) + (peSjSum B x0 (a + 0) (a + 0 + 1) c : ℚ) = 0 :=
          sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        have h20 : (t2 : ℚ) * (bD G (a + 0 + 1) : ℚ) + (peSjSum B x0 (a + 0) (a + 0 + 1) c : ℚ) = 0 :=
          sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
        have hd_ne : (bD G (a + 0 + 1) : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
        have : (t1 : ℚ) = (t2 : ℚ) := mul_right_cancel₀ hd_ne (by linarith)
        exact_mod_cast this
      have hbase0 : (fresh : ℝ) + (tailUp : ℝ) + (S0.card : ℝ) * (tryLeaf : ℝ) ≤
          ellipPoly fresh tryLeaf tryInt tailUp 0 u0 := by
        rw [hu0_zero]; unfold ellipPoly
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
          ellipCoeff, Real.sqrt_zero, mul_zero, add_zero, Nat.cast_add]
        have hS_le : (S0.card : ℝ) ≤ 1 := by exact_mod_cast hS_card
        have hmul : (S0.card : ℝ) * (tryLeaf : ℝ) ≤ 1 * (tryLeaf : ℝ) :=
          mul_le_mul_of_nonneg_right hS_le (Nat.cast_nonneg _)
        linarith only [hmul]
      have hsum_const : ∑ _t ∈ S0, (((cPeTry (c - a) L + cPeStep L : Nat) : ℝ) + (cPeLeaf (c - a) L : ℝ)) =
          (S0.card : ℝ) * (tryLeaf : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [tryLeaf]; push_cast; ring
      refine ⟨sf, best', cSub, rsub, ?_, hpcf, hregf, hmemf, h408_f, h416_f, hbest_f, hbp_f, hble_f, hnz_f, hbq_f, hz_f, hz2_f, hpres_f, hcov_f⟩
      dsimp only [fresh, tailUp, S0, lo0, hi0, rad0] at hbase0 hsum_const ⊢; linarith [hcSub_le, hsum_const, hbase0]
  | succ depth' ih =>
    intro hlt s best x0; dsimp only
    intro hpc hinv h408 h416 hbest hbp hble hnz hbq hx hxbnd hpjp1 hpnn htail_le hz hz2
    let G := gramMat B
    let j := a + (depth' + 1)
    let cJ : ℝ := -(peSjSum B x0 j (j + 1) c : ℝ) / (bD G (j + 1) : ℝ)
    let aJ : ℝ := Real.sqrt ((gsSqQ B a (by omega) : ℝ) / (gsSqQ B j (by omega) : ℝ))
    let uJ : ℝ := ((gsSqQ B a (by omega) : ℝ) - (primalBlockTail B c x0 (j + 1) : ℝ)) / (gsSqQ B a (by omega) : ℝ)
    let childB : Int → ℝ := fun t => (8 : ℝ) + ellipPoly fresh tryLeaf tryInt tailUp depth' (uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2)
    have hchildB_nn : ∀ t, 0 ≤ childB t := fun t => by
      dsimp only [childB]; linarith [pe_ellipPoly_nonneg fresh tryLeaf tryInt tailUp depth' (uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2)]
    obtain ⟨sf, best', cSub, rsub, hcSub_le, hpcf, hregf, hmemf, h408_f, h416_f, hbest_f, hbp_f, hble_f, hnz_f, hbq_f, hz_f, hz2_f, hpres_f, hcov_f⟩ :=
      pe_subtree_step ctx hlt childB hchildB_nn 8
        hpc hinv h408 h416 hbest hbp hble hnz hbq hx hxbnd hpjp1 hpnn htail_le hz hz2
        (fun t2 cur curBest pnew _ _ hcur_bnd _ hpnew_Q hpnew_nn htail_lt hbr hinv2 hxj2 hhi2 hx2 hpj2 hpjp1_2 hbest2 hbp2 hble2 hnz2 hbq2 hz2_t hz22_t => by
          rw [ite_eq_right (by omega : j ≠ a)] at hbr
          let xcur : Nat → Int := fun m => if m = j then cur else x0 m
          have hxbnd_c : ∀ m, a + depth' + 1 ≤ m → m < c → |xcur m| ≤ 2 ^ (5 + (c - 1 - m)) := fun m h1 h2 => by
            dsimp only [xcur]; split_ifs with heq
            · subst heq; exact hcur_bnd
            · exact hxbnd m (by omega) h2
          have hx_c : ∀ m, a + depth' + 1 ≤ m → m < c → peReadE t2 eBase k L 0 m = xcur m := fun m h1 h2 => by
            dsimp only [xcur]; split_ifs with heq
            · subst heq; exact hxj2
            · exact hx2 m (by omega) h2
          obtain ⟨sub, midBest, cChild, rsub_c, hcChild_le, hpcsub, hregsub, hmemsub, h408_sub, h416_sub,
            hbest_sub, hmbp, hmble, hnz_sub, hbq_sub, hz_sub, hz2_sub, hpres_sub_ih, hcov_sub⟩ :=
            ih (by omega) t2 curBest xcur hbr.1 hinv2
              (by simpa [show a + depth' = j - 1 by omega] using hbr.2.1) hbr.2.2 hbest2 hbp2 (hble2.trans hble)
              hnz2 hbq2 hx_c hxbnd_c
              (by rw [show a + depth' + 1 = j by omega, hpj2]; exact hpnew_Q)
              (by rw [show a + depth' + 1 = j by omega, hpj2]; exact hpnew_nn)
              (by rw [show a + depth' + 1 = j by omega]; exact htail_lt.le)
              hz2_t hz22_t
          have hinv_sub : PrimalEnumInv ctx sub := peInv_preserve ctx hinv2 hregsub hmemsub
          -- 5-step dispatch: 1281..1285 → 1548
          obtain ⟨mid, rdisp, hmdisp, hrdisp, _, hpc_mid, _⟩ :=
            pe_loop_dispatch (j := j) ctx (by omega) (Or.inl rfl) hpcsub hinv_sub
              (by simpa [show a + depth' + 1 = j by omega] using h408_sub) h416_sub
          have hpc_mid' : mid.pc = BitVec.ofNat 64 (4096 + 4 * 1548) := hpc_mid hlt rfl
          have hu_step := pe_ellip_u_step (a := a) B hdet (by omega) hlt hck x0 xcur (cur := cur) (by simp only [xcur, j, ↓reduceIte]) (fun m h1 _ => by dsimp only [xcur, j] at h1 ⊢; exact ite_eq_right (by omega))
          have hc_le : ((cChild + 5 : Nat) : ℝ) ≤ childB cur := by
            dsimp only [childB, fresh, tryLeaf, tryInt, tailUp] at hcChild_le ⊢
            rw [show a + depth' + 1 = j by omega, hu_step] at hcChild_le
            push_cast; linarith
          have hpres_sub : ∀ bank u, (bank = 0 ∨ bank = 3 ∨ bank = 4) → j ≤ u →
              ((bank < 5 ∧ u < k) ∨ (bank = 4 ∧ u = k)) →
              peReadE sub eBase k L bank u = peReadE t2 eBase k L bank u := fun bank u hbk hju hidx =>
            hpres_sub_ih bank u hbk (by omega) hidx
          have hmd_e1 : ∀ u, peReadE mid eBase k L 1 u = peReadE sub eBase k L 1 u := fun u =>
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]
          refine ⟨mid, midBest, cChild + 5, rsub_c.thenDo rdisp, hc_le, hpc_mid',
            fun r hr h1 => (hrdisp r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans (hregsub r hr h1),
            hmemsub.trans (MemExcept.of_mem_eq hmdisp _),
            by rw [pe_rdW_of_mem_eq hmdisp, h408_sub, Nat.add_assoc],
            (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]).trans ((hpres_sub 0 j (Or.inl rfl) le_rfl (Or.inl ⟨by decide, by omega⟩)).trans hxj2),
            (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]).trans ((hpres_sub 3 j (Or.inr (Or.inl rfl)) le_rfl (Or.inl ⟨by decide, by omega⟩)).trans hhi2),
            fun m h1 h2 => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]).trans ((hpres_sub 0 m (Or.inl rfl) (by omega) (Or.inl ⟨by decide, by omega⟩)).trans (hx2 m h1 h2)),
            (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]).trans ((hpres_sub 4 (j + 1) (Or.inr (Or.inr rfl)) (by omega) (by omega)).trans hpjp1_2),
            (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]).trans hbest_sub,
            hmbp, hmble,
            let ⟨u, hu1, hu2, hune⟩ := hnz_sub; ⟨u, hu1, hu2, by rwa [hmd_e1 u]⟩,
            by rw [pe_tail_congr_suffix B c _ _ a fun m _ _ => hmd_e1 m]; exact hbq_sub,
            (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]).trans hz_sub,
            (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]).trans hz2_sub,
            fun bank u hbk hju hidx => (getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmdisp]).trans (hpres_sub bank u hbk (by omega) hidx),
            fun y hy hmy hyj => hcov_sub y hy fun m h1 h2 => by
              dsimp only [xcur]; split_ifs with heq
              · subst heq; exact hyj
              · exact hmy m (by omega) h2⟩)
    -- Apply ellipPoly_step_le
    let radJ : Int := (Nat.sqrt (((((bD G (j + 1) * best - peReadE s eBase k L 4 (j + 1) * bD G a) * bD G j + bD G a - 1) / bD G a) - 1).toNat) : Int)
    let loJ : Int := (-peSjSum B x0 j (j + 1) c - radJ + bD G (j + 1) - 1) / bD G (j + 1)
    let hiJ : Int := (-peSjSum B x0 j (j + 1) c + radJ) / bD G (j + 1)
    let SJ : Finset Int := (Finset.Icc loJ hiJ).filter fun t =>
      ((t : ℚ) * (bD G (j + 1) : ℚ) + (peSjSum B x0 j (j + 1) c : ℚ)) ^ 2 ≤
        (bD G j : ℚ) * (bD G (j + 1) : ℚ) * (gsSqQ B a (by omega) - primalBlockTail B c x0 (j + 1))
    have hga_pos : (0 : ℝ) < (gsSqQ B a (by omega) : ℝ) := by exact_mod_cast (bStar_props B hdet a (by omega)).2.1
    have hgj_pos : (0 : ℝ) < (gsSqQ B j (by omega) : ℝ) := by exact_mod_cast (bStar_props B hdet j (by omega)).2.1
    have haJ_pos : 0 < aJ := Real.sqrt_pos.mpr (div_pos hga_pos hgj_pos)
    have haJ_le : aJ ≤ (alphaSqrtNum (depth' + 1) : ℝ) / 1000 := by
      have h := primal_ellip_a_le B hdet (by omega : a ≤ j) hlt hck hd16 ctx.hred_win ctx.hlov_win (le_refl (gsSqQ B a (by omega) : ℝ))
      simpa [show j - a = depth' + 1 by omega] using h
    have hsum_eq : ∑ t ∈ SJ, (((cPeTry (c - a) L + cPeStep L : Nat) : ℝ) + childB t) =
        ∑ t ∈ SJ, ((tryInt : ℝ) + ellipPoly fresh tryLeaf tryInt tailUp depth' (uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2)) := by
      refine Finset.sum_congr rfl fun t _ => ?_; dsimp only [childB, tryInt]; push_cast; ring
    by_cases huJ_pos : 0 < uJ
    · have hstep_ep := ellipPoly_step_le (fresh := fresh) (tryLeaf := tryLeaf) (tryInt := tryInt) (tailUp := tailUp)
        (j := depth') (by omega : depth' + 1 < 16) haJ_pos haJ_le huJ_pos SJ
        (fun t ht => pe_ellip_mem_le B hdet (by omega) (by omega) (Finset.mem_filter.mp ht).2)
      refine ⟨sf, best', cSub, rsub, ?_, hpcf, hregf, hmemf, h408_f, h416_f, hbest_f, hbp_f, hble_f, hnz_f, hbq_f, hz_f, hz2_f, hpres_f, hcov_f⟩
      dsimp only [fresh, tailUp, SJ, loJ, hiJ, radJ] at hstep_ep hsum_eq ⊢; linarith [hcSub_le, hsum_eq, hstep_ep]
    · have huJ_zero : uJ = 0 := le_antisymm (le_of_not_gt huJ_pos) (div_nonneg (by
        have : (primalBlockTail B c x0 (j + 1) : ℝ) ≤ (gsSqQ B a (by omega) : ℝ) := by exact_mod_cast htail_le
        linarith) hga_pos.le)
      have hS_card : SJ.card ≤ 1 := by
        have htail_eq : primalBlockTail B c x0 (j + 1) = gsSqQ B a (by omega) := by
          have : (primalBlockTail B c x0 (j + 1) : ℝ) = (gsSqQ B a (by omega) : ℝ) := by
            dsimp only [uJ] at huJ_zero; have := (div_eq_zero_iff.mp huJ_zero).resolve_right hga_pos.ne'; linarith
          exact_mod_cast this
        refine Finset.card_le_one.mpr fun t1 ht1 t2 ht2 => ?_
        have h1 := (Finset.mem_filter.mp ht1).2; have h2 := (Finset.mem_filter.mp ht2).2
        rw [htail_eq, sub_self, mul_zero] at h1 h2
        have h10 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        have h20 := sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
        have hd_ne : (bD G (j + 1) : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
        have : (t1 : ℚ) = (t2 : ℚ) := mul_right_cancel₀ hd_ne (by linarith)
        exact_mod_cast this
      have hsum_le : ∑ t ∈ SJ, ((tryInt : ℝ) + ellipPoly fresh tryLeaf tryInt tailUp depth' (uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2)) ≤
          (ellipCoeff fresh tryLeaf tryInt tailUp depth' 0 + tryInt : Nat) := by
        have hterm_le : ∀ t ∈ SJ, (tryInt : ℝ) + ellipPoly fresh tryLeaf tryInt tailUp depth' (uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2) ≤
            (ellipCoeff fresh tryLeaf tryInt tailUp depth' 0 + tryInt : Nat) := fun t _ => by
          have harg_le : uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2 ≤ 0 := by rw [huJ_zero]; linarith [div_nonneg (sq_nonneg ((t : ℝ) - cJ)) (sq_nonneg aJ)]
          have hsq0 : √(uJ - ((t : ℝ) - cJ) ^ 2 / aJ ^ 2) = 0 := Real.sqrt_eq_zero_of_nonpos harg_le
          unfold ellipPoly; rw [Finset.sum_range_succ']
          simp only [hsq0, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add, pow_zero, mul_one, Nat.cast_add]
          linarith
        calc ∑ t ∈ SJ, _ ≤ ∑ _t ∈ SJ, ((ellipCoeff fresh tryLeaf tryInt tailUp depth' 0 + tryInt : Nat) : ℝ) := Finset.sum_le_sum hterm_le
          _ = (SJ.card : ℝ) * ((ellipCoeff fresh tryLeaf tryInt tailUp depth' 0 + tryInt : Nat) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * ((ellipCoeff fresh tryLeaf tryInt tailUp depth' 0 + tryInt : Nat) : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) (Nat.cast_nonneg _)
          _ = _ := one_mul _
      have hrhs_ge : ((fresh : ℝ) + (tailUp : ℝ)) + ((ellipCoeff fresh tryLeaf tryInt tailUp depth' 0 + tryInt : Nat) : ℝ) ≤
          ellipPoly fresh tryLeaf tryInt tailUp (depth' + 1) uJ := by
        rw [huJ_zero]; unfold ellipPoly; rw [Finset.sum_range_succ']
        simp only [Real.sqrt_zero, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, zero_add, pow_zero, mul_one, ellipCoeff]
        simp only [ite_true, Nat.zero_lt_succ, Nat.not_le_of_lt (Nat.zero_lt_succ 0), false_and, ite_false, add_zero, Nat.cast_add]
        linarith
      refine ⟨sf, best', cSub, rsub, ?_, hpcf, hregf, hmemf, h408_f, h416_f, hbest_f, hbp_f, hble_f, hnz_f, hbq_f, hz_f, hz2_f, hpres_f, hcov_f⟩
      dsimp only [fresh, tailUp, SJ, loJ, hiJ, radJ] at hsum_eq hsum_le hrhs_ge ⊢; linarith [hcSub_le, hsum_eq, hsum_le, hrhs_ge]

/-- Top-level verified windowed primal block enumeration (`primal_block_enum`, `1209..1798`).
Finds a nonzero integer coefficient vector `best_x[a..c-1]` in `eBase` bank `1` minimizing
`primalBlockTail B c x a` (≤ `gsSqQ B a`) with exact cycle bound `cPrimalBlockEnum (c - a) L`. -/
theorem run_primal_block_enum {regions : MemoryRegions} {bBase mBase eBase k L sb tb a c ret : Nat}
    {B : Fin k → Fin k → Int}
    (ctx : PrimalEnumCtx regions bBase mBase eBase k L sb tb a c B)
    (hret : 4096 + 4 * ret < 2 ^ 64) {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_primal_block_enum))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 k)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 bBase)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 eBase)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 mBase)
    (h264_v : rdW s (sb + 264) = BitVec.ofNat 64 a)
    (h272_v : rdW s (sb + 272) = BitVec.ofNat 64 c)
    (hzero : getS s (tb + 28 * (8 * L)) L = 0)
    (hzero2 : getS s (tb + 28 * (8 * L)) (2 * L) = 0)
    (htone : getS s (tb + 30 * (8 * L)) L = 1)
    (hM : ∀ r col, r < k → col ≤ r → getS s (triAddr mBase L r col) L = minorB (gramMat B) col r col) :
    ∃ sf : State,
      GuardedRunsLe regions s sf (cPrimalBlockEnum (c - a) L + 16) (cPrimalBlockEnum (c - a) L + 16) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (EnumMod eBase k L sb tb) ∧
      (∃ u, a ≤ u ∧ u < c ∧ peReadE sf eBase k L 1 u ≠ 0) ∧
      primalBlockTail B c (fun u => peReadE sf eBase k L 1 u) a ≤ gsSqQ B a (lt_of_lt_of_le ctx.hac ctx.hck) ∧
      (∀ y : Nat → Int, (∃ u, a ≤ u ∧ u < c ∧ y u ≠ 0) →
        primalBlockTail B c (fun u => peReadE sf eBase k L 1 u) a ≤ primalBlockTail B c y a) := by
  have hL30 := ctx.hL30; have hk33 := ctx.hk33; have hac := ctx.hac; have hck := ctx.hck
  have hdet := ctx.hdet; have hh_lt := ctx.hhdr.lt_pow64
  have htb_lt : tb + 47 * (8 * L) ≤ 2 ^ 64 := by have := ctx.htb.lt_pow64; nlinarith
  let G := gramMat B
  have hda_pos : 0 < bD G a := bD_gram_pos B hdet (by omega)
  have hda1_pos : 0 < bD G (a + 1) := bD_gram_pos B hdet (by omega)
  -- 1. pe_init_block (1209..1280 → 1281)
  obtain ⟨s1, r1, hpc1, hreg1, hmem1, hinv1, h400_1, h408_1, h416_1, hbest1, hpc_val, hbx_a, hbx_gt, _⟩ :=
    pe_init_block ctx hret hpc hra hx8 hx9 hx18 hx19 hx21 hx22 hx23 hx24 h264_v h272_v htone hM
  have hz1 : getS s1 (tb + 28 * (8 * L)) L = 0 :=
    (getS_congr fun l hl => hmem1 _ (by omega) (not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩)).trans hzero
  have hz2_1 : getS s1 (tb + 28 * (8 * L)) (2 * L) = 0 :=
    (getS_congr fun l hl => hmem1 _ (by omega) (not_enumMod_zero_one ctx.he_tb ctx.htb_hdr ⟨by omega, by omega⟩)).trans hzero2
  have hbx_tail : primalBlockTail B c (fun u => peReadE s1 eBase k L 1 u) a = gsSqQ B a (by omega) := by
    unfold primalBlockTail
    rw [Finset.sum_eq_single a]
    · simp only [show a < k by omega, dif_pos, hbx_a, Int.cast_one]
      have hsum0 : ∑ u ∈ Finset.Ico (a + 1) c, (if hu : u < k then (peReadE s1 eBase k L 1 u : ℚ) * gsMuQ B u a hu (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by have := Finset.mem_Ico.mp hu; rw [hbx_gt u (by omega) this.2]; simp
      rw [hsum0, add_zero, one_pow, mul_one]
    · intro s' hs' hne
      have hs'' := Finset.mem_Ico.mp hs'
      simp only [show s' < k by omega, dif_pos, hbx_gt s' (by omega) hs''.2, Int.cast_zero]
      have hsum0 : ∑ u ∈ Finset.Ico (s' + 1) c, (if hu : u < k then (peReadE s1 eBase k L 1 u : ℚ) * gsMuQ B u s' hu (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by have := Finset.mem_Ico.mp hu; rw [hbx_gt u (by omega) this.2]; simp
      rw [hsum0, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · intro h; exact (h (Finset.mem_Ico.mpr ⟨le_rfl, hac⟩)).elim
  have hbq1 : (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE s1 eBase k L 1 u) a = (bD G (a + 1) : ℚ) := by
    rw [hbx_tail, gsSqQ_eq_bD_div B hdet (by omega : a < k)]
    exact mul_div_cancel₀ _ (by exact_mod_cast hda_pos.ne')
  -- 2. pe_subtree_run at depth = c - a - 1 (j = c - 1)
  have hdepth_eq : a + (c - a - 1) = c - 1 := by omega
  obtain ⟨s2, best', cSub, r2, hcSub_le, hpc2, hreg2, hmem2, h408_2, h416_2, _, _, hble2, hnz2, hbq2, _, _, _, hcov2⟩ :=
    pe_subtree_run ctx (c - a - 1) (by omega) s1 (bD G (a + 1)) (fun _ => 0)
      hpc1 hinv1 (by rwa [hdepth_eq]) h416_1 hbest1 hda1_pos le_rfl
      ⟨a, le_rfl, hac, by rw [hbx_a]; decide⟩ hbq1
      (fun m h1 h2 => by omega) (fun m h1 h2 => by omega)
      (by rw [show a + (c - a - 1) + 1 = c by omega, hpc_val, pe_tail_self]; simp)
      (by rw [show a + (c - a - 1) + 1 = c by omega, hpc_val])
      (by rw [show a + (c - a - 1) + 1 = c by omega, pe_tail_self]; exact (bStar_props B hdet a (by omega)).2.1.le)
      hz1 hz2_1
  have hcSub_nat : cSub ≤ cPeEllip (c - a) L := by
    have hu1 : (((gsSqQ B a (by omega) : ℝ) - (primalBlockTail B c (fun _ => 0) (a + (c - a - 1) + 1) : ℝ)) /
        (gsSqQ B a (by omega) : ℝ)) = 1 := by
      rw [show a + (c - a - 1) + 1 = c by omega, pe_tail_self, Rat.cast_zero, sub_zero,
          div_self (by exact_mod_cast (bStar_props B hdet a (by omega)).2.1.ne')]
    rw [hu1] at hcSub_le
    have := ellipPoly_le_ellipBoundNat (cPeFresh (c - a) L) (cPeTry (c - a) L + cPeLeaf (c - a) L + cPeStep L)
      (cPeTry (c - a) L + 8 + cPeStep L) (24 + cPeUp L)
      (d := c - a) (by omega) (by norm_num) le_rfl
    have hleR : (cSub : ℝ) ≤ (cPeEllip (c - a) L : ℝ) := hcSub_le.trans this
    exact_mod_cast hleR
  have hinv2 : PrimalEnumInv ctx s2 := peInv_preserve ctx hinv1 hreg2 hmem2
  -- 3. Dispatch 1281..1285 → 1797 and pe_ret (1797..1798 → ret)
  obtain ⟨s3, r3, hm3, hreg3, hpc3, _, _⟩ :=
    pe_loop_dispatch (j := c) ctx (by omega) (Or.inl rfl) hpc2 hinv2
      (by simpa [show a + (c - a - 1) + 1 = c by omega] using h408_2) h416_2
  have h400_3 : rdW s3 (sb + 400) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [show rdW s3 (sb + 400) = rdW s2 (sb + 400) by simp [rdW, MachineState.getMem, hm3],
        hmem2 (sb + 400) (by omega) (fun h => h.2 (Or.inr rfl)), h400_1]
  obtain ⟨sf, r4, hpcf, hmf, hreg4⟩ :=
    pe_ret ctx.hhdr hret (hpc3 rfl)
      ((hreg3 .x21 (by decide)).trans hinv2.2.2.2.2.1) h400_3
  have hm_sf_2 : sf.mem = s2.mem := hmf.trans hm3
  have hpe_sf_2 : ∀ m, peReadE sf eBase k L 1 m = peReadE s2 eBase k L 1 m := fun m =>
    getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_sf_2]
  have r_all := ((r1.thenDo r2).thenDo r3).thenDo r4
  have hbest_tail_le : primalBlockTail B c (fun u => peReadE sf eBase k L 1 u) a ≤ gsSqQ B a (by omega) := by
    rw [pe_tail_congr_suffix B c _ _ a fun m _ _ => hpe_sf_2 m]
    have hQ : (bD G a : ℚ) * primalBlockTail B c (fun u => peReadE s2 eBase k L 1 u) a ≤ (bD G (a + 1) : ℚ) := by
      rw [hbq2]; exact_mod_cast hble2
    rw [gsSqQ_eq_bD_div B hdet (by omega : a < k)]
    exact (le_div_iff₀ (by exact_mod_cast hda_pos)).mpr (by linarith)
  refine ⟨sf, r_all.mono (by unfold cPrimalBlockEnum; omega) (by unfold cPrimalBlockEnum; omega),
    hpcf,
    fun r hr h1 => (hreg4 r h1).trans ((hreg3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact (h1 rfl).elim | decide)).trans ((hreg2 r hr h1).trans (hreg1 r hr h1))),
    hmem1.trans ((hmem2.mono fun _ h => h.1).trans (MemExcept.of_mem_eq hm_sf_2 _)),
    let ⟨u, hu1, hu2, hune⟩ := hnz2; ⟨u, hu1, hu2, by rwa [hpe_sf_2 u]⟩,
    hbest_tail_le,
    fun y hy => by
      rw [pe_tail_congr_suffix B c _ _ a fun m _ _ => hpe_sf_2 m]
      have h1 := hcov2 y hy (fun m h1 h2 => by omega)
      rw [← hbq2] at h1
      exact le_of_mul_le_mul_left h1 (by exact_mod_cast hda_pos)⟩

end HermiteSVP.Gen
