import Submission.GenFPEnum128Init
import Submission.GenFPRowOps

/-!
# Verified `en128_fresh` Blocks (`GenFPEnum128Fresh`, PC `2182..2351 → 2352`)

Certifies:
1. `run_en128_fresh_sj` (`2182..2221 → 2222`): computes `sjArr[r] = ∑_{t=r+1}^{q-1} x[t] * mu[a+t, a+r]`
   with `int128` coordinates via `run_bi_addmul_i128`.
2. `run_en128_rad64_fast` (`2222..2291 → 2292`): top-limb scan + 4-case normalized shift + `DIVU` +
   24-step pure-register binary `isqrt64` storing 3-limb `fpRad64Fast rem D_r` in `slot 15` (`≤ 800` cycles!).
3. `run_en128_iv_fast` (`2222..2351 → 2352`): computes `hiArr[r] = fpHiFast` and `xArr[r] = fpLoFast`
   as exact 2-limb `int128` values (`≤ 1,164` cycles total — 38,000× faster than exact `bi_fdiv_pos`!).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Section 1: Cycle Budgets & Bit-Manipulation Helpers -/

def cyEn128SjStep : Nat := 40 + cyBiAddmul128 FP_L_W

def cyEn128FreshSj (q : Nat) : Nat := 35 + (3 + 6 * FP_L_W) + q * cyEn128SjStep

def cyEn128FreshIv : Nat := 600 + 6 * FP_L_W

private theorem fpRegs_of_leaf_fr {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r (by
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsNotLeafTemp])) hr

private theorem rdW_of_getS_nonneg {s : State} {ptr L j : Nat} {v : Int}
    (hnn : 0 ≤ v) (hj : j < L) (hv : getS s ptr L = v) :
    rdW s (ptr + 8 * j) = BitVec.ofNat 64 ((v.toNat / 2 ^ (64 * j)) % 2 ^ 64) ∧
    (rdW s (ptr + 8 * j)).toNat = (v.toNat / 2 ^ (64 * j)) % 2 ^ 64 := by
  have hU_eq : getU s ptr L = v.toNat := by
    unfold getS at hv; dsimp only at hv
    split_ifs at hv with h
    · omega
    · have := getU_lt_pow64 s ptr L; omega
  have hsp1 := getU_split s ptr j (L - j)
  rw [Nat.add_sub_of_le (le_of_lt hj)] at hsp1
  have hdiv : getU s (ptr + 8 * j) (L - j) = v.toNat / 2 ^ (64 * j) := by
    have hlt := getU_lt_pow64 s ptr j
    have h1 : v.toNat = getU s ptr j + 2 ^ (64 * j) * getU s (ptr + 8 * j) (L - j) := by rw [← hU_eq, hsp1]
    rw [h1, mul_comm (2 ^ (64 * j)), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  have hsp2 := getU_split s (ptr + 8 * j) 1 (L - j - 1)
  rw [show 1 + (L - j - 1) = L - j by omega] at hsp2
  have h1 : getU s (ptr + 8 * j) 1 = (rdW s (ptr + 8 * j)).toNat := by
    unfold getU; simp
  have hmod : (rdW s (ptr + 8 * j)).toNat = (v.toNat / 2 ^ (64 * j)) % 2 ^ 64 := by
    have hlt := (rdW s (ptr + 8 * j)).isLt
    rw [← hdiv, hsp2, h1, show 64 * 1 = 64 by decide, mul_comm (2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, hmod⟩
  apply BitVec.eq_of_toNat_eq
  rw [hmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

private theorem nat_lor_mul_pow2_eq_add : ∀ (sh b a : Nat), a < 2 ^ sh → (b * 2 ^ sh) ||| a = b * 2 ^ sh + a
  | 0, b, a, ha => by
      have ha0 : a = 0 := by omega
      subst ha0; simp
  | sh + 1, b, a, ha => by
      have ih := nat_lor_mul_pow2_eq_add sh b (a / 2) (by rw [Nat.pow_succ] at ha; omega)
      have hmul : b * 2 ^ (sh + 1) = 2 * (b * 2 ^ sh) := by rw [Nat.pow_succ]; ring
      have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      rw [hmul, ha_eq]
      have hstep : ∀ (x y r : Nat), r < 2 → (2 * x) ||| (2 * y + r) = 2 * (x ||| y) + r := fun x y r hr => by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          have h1 : (2 * x) % 2 = 0 := by omega
          have h2 : (2 * y + r) % 2 = r := by omega
          have h3 : (2 * (x ||| y) + r) % 2 = r := by omega
          rw [h1, h2, h3]; simp
        | succ k =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
              show (2 * x) / 2 = x by omega, show (2 * y + r) / 2 = y by omega,
              show (2 * (x ||| y) + r) / 2 = x ||| y by omega, Nat.testBit_or]
      rw [hstep (b * 2 ^ sh) (a / 2) (a % 2) (by omega), ih]; ring

private theorem pc_branch_bwd {idx off target : Nat} (hidx : idx < 2 ^ 40) (hlo : 4096 ≤ off) (hhi : off < 8192)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hse, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hidx64 : 4096 + 4 * idx < 2 ^ 64 := by omega
  have ht64 : 4096 + 4 * target < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hidx64, Nat.mod_eq_of_lt ht64]
  have hsum : 4096 + 4 * idx + (2 ^ 64 - (8192 - off)) = 4096 + 4 * target + 2 ^ 64 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht64]

private theorem bv64_or_shift_add {a b sh : Nat} (hsh : sh < 64)
    (ha : a < 2 ^ sh) (hb : b * 2 ^ sh < 2 ^ 64) :
    (BitVec.ofNat 64 (b * 2 ^ sh) ||| BitVec.ofNat 64 a) = BitVec.ofNat 64 (b * 2 ^ sh + a) := by
  have hsum : b * 2 ^ sh + a < 2 ^ 64 := by
    have hpow : 2 ^ sh ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hpow
    have hbq : b < q := by nlinarith
    nlinarith
  have ha64 : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hsh)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hsum]
  exact nat_lor_mul_pow2_eq_add sh b a ha

private theorem bv64_or_comm_shift_add {a b sh : Nat} (hsh : sh < 64)
    (ha : a < 2 ^ sh) (hb : b * 2 ^ sh < 2 ^ 64) :
    (BitVec.ofNat 64 a ||| BitVec.ofNat 64 (b * 2 ^ sh)) = BitVec.ofNat 64 (b * 2 ^ sh + a) := by
  rw [BitVec.or_comm]; exact bv64_or_shift_add hsh ha hb

private theorem bv64_add_sext12_neg8 {a : Nat} (ha : 8 ≤ a) :
    BitVec.ofNat 64 a + signExtend12 (4088 : BitVec 12) = BitVec.ofNat 64 (a - 8) := by
  have hsext : signExtend12 (4088 : BitVec 12) = BitVec.ofInt 64 (-8) := by decide
  rw [hsext]
  have h1 : BitVec.ofNat 64 (a - 8) + BitVec.ofNat 64 8 = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel ha]
  have h2 : BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 := by decide
  rw [← h1, BitVec.add_assoc, h2, BitVec.add_zero]

private theorem step_slli_mod_ex {regions : MemoryRegions} {s : State} {idx a sh : Nat}
    {rd rs1 : Reg} {shbv : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 shbv)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a)
    (hsh : shbv = BitVec.ofNat 6 sh) (hsh_lt : sh < 64) (ha : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 ((a * 2 ^ sh) % 2 ^ 64) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hval : BitVec.ofNat 64 a <<< shbv.toNat = BitVec.ofNat 64 ((a * 2 ^ sh) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt ha, Nat.shiftLeft_eq, Nat.mod_mod]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 ((a * 2 ^ sh) % 2 ^ 64))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hval]) hrd
  simpa only [instructionCycles] using h

/-! ## Section 2: `run_en128_sj_lp` (`2193..2221`) & `run_en128_fresh_sj` (`2182..2221 → 2222`) -/

private theorem run_en128_sj_lp {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL)
    (MU : Nat → Nat → Int) (x : Nat → Int) {a b r : Nat}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hx_bnd : ∀ u, r + 1 ≤ u → u < b - a → -(2 ^ 127 : Int) < x u)
    (hacc_bnd : ∀ t, r + 1 ≤ t → t < b - a →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) :
    ∀ (rem t : Nat) (s : State),
      r + 1 ≤ t → t + rem = b - a →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_sj_lp) →
      FPRegs elay.toFPLayout s →
      EnumPtrs elay a b s →
      rdW s (elay.eb + 24) = BitVec.ofNat 64 r →
      rdW s (elay.eb + 32) = BitVec.ofNat 64 t →
      (∀ u, r + 1 ≤ u → u < b - a → getS s (elay.xAddr u) 2 = x u) →
      (∀ u, r + 1 ≤ u → u < b - a → getS s (elay.muAddr (a + u) (a + r)) FP_L_MU = MU (a + u) (a + r)) →
      getS s (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) →
      ∃ sf : State, GuardedRunsLe regions s sf (4 + rem * cyEn128SjStep) (4 + rem * cyEn128SjStep) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_iv) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
          InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
        getS sf (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (b - a), x u * MU (a + u) (a + r) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he32r := elay.ehdr_ok.toRead.word (show 4 < 16 by decide)
  have he32w := elay.ehdr_ok.word (show 4 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hlt_eb := elay.ehdr_ok.lt_pow64
  have hlt_sb := elay.hdr_ok.lt_pow64
  have hkN := elay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
    simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
      FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q ≤ elay.sjBase ∧
      elay.sjBase + r * (8 * FP_L_W) = elay.sjAddr r := by
    refine ⟨rfl, ?_, rfl⟩
    simp only [EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase]; omega
  intro rem
  induction rem with
  | zero =>
    intro t s ht_ge ht_eq hpc hregs hptrs hcur ht_mem _ _ hsj_mem
    have ht_b : t = b - a := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2193) (addr := elay.sb + 240) (by decide) hpc dec_2193
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2194) (addr := elay.eb + 32) (by decide) hpc1 dec_2194
      (by rw [hx5_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) he32r.1 he32r.2.1 he32r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2195) (addr := elay.eb + 48) (by decide) hpc2 dec_2195
      (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he48.1 he48.2.1 he48.2.2 (by decide)
    have hbge : ¬ BitVec.slt (s3.getReg .x28) (s3.getReg .x29) := by
      have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
      rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, ht_mem, hx29_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq,
          bv64_slt_of_nat_lt63_sd (by omega) (by omega)]
      omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2196) (target := lbl_en128_iv) (by decide) hpc3 dec_2196
      (Or.inl ⟨hbge, pc_branch_fwd (idx := 2196) (off := 104) (target := 2222) (by decide) (by decide)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
    refine ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hregs4, MemExcept.of_mem_eq hm4_s _, ?_⟩
    rw [getS_of_mem_eq hm4_s, hsj_mem, ht_b]
  | succ rem' ih =>
    intro t s ht_ge ht_eq hpc hregs hptrs hcur ht_mem hx_mem hmu_mem hsj_mem
    have ht_lt : t < b - a := by omega
    have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2193) (addr := elay.sb + 240) (by decide) hpc dec_2193
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2194) (addr := elay.eb + 32) (by decide) hpc1 dec_2194
      (by rw [hx5_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) he32r.1 he32r.2.1 he32r.2.2 (by decide)
    have hx28_2v : s2.getReg .x28 = BitVec.ofNat 64 t := by rw [hx28_2, rdW_of_mem_eq hm1, ht_mem]
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2195) (addr := elay.eb + 48) (by decide) hpc2 dec_2195
      (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he48.1 he48.2.1 he48.2.2 (by decide)
    have hlt_t : BitVec.slt (s3.getReg .x28) (s3.getReg .x29) = true := by
      rw [hr3 .x28 (by decide), hx28_2v, hx29_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq,
          bv64_slt_of_nat_lt63_sd (by omega) (by omega)]; exact ht_lt
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2196) (target := 2197) (by decide) hpc3 dec_2196 (Or.inr ⟨hlt_t, rfl⟩)
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v))
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 t := (hr4 .x28).trans ((hr3 .x28 (by decide)).trans hx28_2v)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
    -- 2197..2200: x10 = sjAddr r
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (idx := 2197) (addr := elay.eb + 24) (by decide) hpc4 dec_2197
      (by rw [hx5_4, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
    have hx6_5v : s5.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_5, rdW_of_mem_eq hm4_s, hcur]
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 2198) (by decide) hpc5 dec_2198 hx6_5v ((hr5 .x18 (by decide)).trans hregs4.hx18) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_ld_ex (idx := 2199) (addr := elay.eb + 120) (by decide) hpc6 dec_2199
      (by rw [(hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
      he120.1 he120.2.1 he120.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (idx := 2200) (by decide) hpc7 dec_2200
      (by rw [hx10_7, rdW_of_mem_eq (hm6.trans (hm5.trans hm4_s)), hptrs.hpsj]) ((hr7 .x7 (by decide)).trans hx7_6) (by decide)
    -- 2201..2210: x11 = muAddr (a+t) (a+r)
    have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4)))
    have hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 r :=
      (hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5v))
    have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 t :=
      (hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4)))
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s)))
    have hregs8 : FPRegs elay.toFPLayout s8 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 reg hne.2.2).trans ((hr7 reg hne.2.2).trans ((hr6 reg hne.2.1).trans (hr5 reg hne.1)))) hregs4
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_ld_ex (idx := 2201) (addr := elay.eb + 8) (by decide) hpc8 dec_2201
      (by rw [hx5_8, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2 (by decide)
    have hx7_9v : s9.getReg .x7 = BitVec.ofNat 64 a := by rw [hx7_9, rdW_of_mem_eq hm8_s, hptrs.ha]
    obtain ⟨s10, r10, hpc10, hm10, hx30_10, hr10⟩ := step_add_nat_ex (idx := 2202) (by decide) hpc9 dec_2202 hx7_9v ((hr9 .x28 (by decide)).trans hx28_8) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx31_11, hr11⟩ := step_add_nat_ex (idx := 2203) (by decide) hpc10 dec_2203
      ((hr10 .x7 (by decide)).trans hx7_9v) ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans hx6_8)) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx14_12, hr12⟩ := step_addi_neg1_ex (idx := 2204) (by decide) hpc11 dec_2204
      ((hr11 .x30 (by decide)).trans hx30_10) (by omega) (by omega) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx14_13, hr13⟩ := step_mul_nat_ex (idx := 2205) (by decide) hpc12 dec_2205
      ((hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans hx30_10)) hx14_12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx14_14, hr14⟩ := step_srli1_nat_ex (idx := 2206) (by decide) hpc13 dec_2206 hx14_13
      (by have : (a + t) * (a + t - 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega); nlinarith) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx14_15, hr15⟩ := step_add_nat_ex (idx := 2207) (by decide) hpc14 dec_2207 hx14_14
      ((hr14 .x31 (by decide)).trans ((hr13 .x31 (by decide)).trans ((hr12 .x31 (by decide)).trans hx31_11))) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_li_nat_ex (idx := 2208) (rd := .x11) (rd_nat := 8 * FP_L_MU) (by decide) hpc15 dec_2208 (by decide) (by decide) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx14_17, hr17⟩ := step_mul_nat_ex (idx := 2209) (by decide) hpc16 dec_2209 ((hr16 .x14 (by decide)).trans hx14_15) hx11_16 (by decide)
    have hregs17 : FPRegs elay.toFPLayout s17 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x14 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr17 reg hne.2.2.1).trans ((hr16 reg hne.2.1).trans ((hr15 reg hne.2.2.1).trans ((hr14 reg hne.2.2.1).trans
        ((hr13 reg hne.2.2.1).trans ((hr12 reg hne.2.2.1).trans ((hr11 reg hne.2.2.2.2).trans ((hr10 reg hne.2.2.2.1).trans (hr9 reg hne.1))))))))) hregs8
    obtain ⟨s18, r18, hpc18, hm18, hx11_18, hr18⟩ := step_add_nat_ex (idx := 2210) (by decide) hpc17 dec_2210 hregs17.hx26 hx14_17 (by decide)
    have hkeep18 : ∀ reg, reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x14 → reg ≠ .x30 → reg ≠ .x31 → s18.getReg reg = s8.getReg reg := fun reg h7 h11 h14 h30 h31 =>
      (hr18 reg h11).trans ((hr17 reg h14).trans ((hr16 reg h11).trans ((hr15 reg h14).trans ((hr14 reg h14).trans
        ((hr13 reg h14).trans ((hr12 reg h14).trans ((hr11 reg h31).trans ((hr10 reg h30).trans (hr9 reg h7)))))))))
    have hm18_s : s18.mem = s.mem :=
      hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s)))))))))
    -- 2211..2216: x12 = xAddr t, x13 = FP_L_MU, x14 = FP_L_W, JAL lbl_bi_addmul_i128
    obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_ld_ex (idx := 2211) (addr := elay.eb + 64) (by decide) hpc18 dec_2211
      (by rw [hkeep18 .x5 (by decide) (by decide) (by decide) (by decide) (by decide), hx5_8,
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he64.1 he64.2.1 he64.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx14_20, hr20⟩ := step_slli4_nat_ex (idx := 2212) (by decide) hpc19 dec_2212
      ((hr19 .x28 (by decide)).trans ((hkeep18 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_8)) (by omega) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_add_nat_ex (idx := 2213) (by decide) hpc20 dec_2213
      ((hr20 .x12 (by decide)).trans (by rw [hx12_19, rdW_of_mem_eq hm18_s, hptrs.hpx])) hx14_20 (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_li_nat_ex (idx := 2214) (rd := .x13) (rd_nat := FP_L_MU) (by decide) hpc21 dec_2214 (by decide) (by decide) (by decide)
    obtain ⟨s23, r23, hpc23, hm23, hx14_23, hr23⟩ := step_addi_nat_ex (idx := 2215) (rd := .x14) (off := 0) (by decide) hpc22 dec_2215
      ((hr22 .x9 (by decide)).trans ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans hregs17.hx9)))))
      (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx14_23
    obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (idx := 2216) (target := lbl_bi_addmul_i128) (rd := .x1) (by decide) hpc23 dec_2216
      (pc_jal_bwd (idx := 2216) (off := 2096128) (target := 1960) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm24_s : s24.mem = s.mem := hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18_s)))))
    have hregs24 : FPRegs elay.toFPLayout s24 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 reg hne.1).trans ((hr23 reg hne.2.2.2.2).trans ((hr22 reg hne.2.2.2.1).trans ((hr21 reg hne.2.2.1).trans
        ((hr20 reg hne.2.2.2.2).trans ((hr19 reg hne.2.2.1).trans (hr18 reg hne.2.1))))))) hregs17
    have hmu_ok := elay.muAddr_ok (a := a + t) (b := a + r) (by omega) (by omega)
    have hxt_ok := elay.xAddr_ok (r := t) (by omega)
    have hmu_lt_eb : elay.muAddr (a + t) (a + r) + 8 * FP_L_MU ≤ elay.eb := by
      have hm_lt := elay.muTriIdx_lt (a := a + t) (b := a + r) (by omega) (by omega)
      have h1 : (elay.muTriIdx (a + t) (a + r) + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU :=
        Nat.mul_le_mul_right FP_L_MU hm_lt
      have h2 : (elay.muTriIdx (a + t) (a + r) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := by
        have := Nat.mul_le_mul_left 8 h1; linarith
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; rw [Nat.add_mul, Nat.one_mul] at h2; linarith
    have hmu_ge_s20 : elay.slot 20 + 8 * FP_L_W ≤ elay.muAddr (a + t) (a + r) := by
      simp only [FPLayout.muAddr]; omega
    obtain ⟨s25, r25, hpc25, hregs25, hmem25, hsj25⟩ := run_bi_addmul_i128 elay.toFPLayout
      hsj_ok hmu_ok.toRead hxt_ok.toRead (by decide) (by decide) (by decide) (by decide)
      (Or.inr (by simp only [FPLayout.slot, FP_L_W] at hge_eb ⊢; omega))
      (Or.inr (by simp only [FPLayout.slot, FP_L_W] at hge_eb ⊢; omega))
      (Or.inr (by simp only [FPLayout.slot, FP_L_W] at hmu_ge_s20 ⊢; omega))
      (Or.inr (by simp only [FPLayout.slot, FP_L_W] at hmu_ge_s20 ⊢; omega))
      (Or.inr (by omega)) (hx_bnd t ht_ge ht_lt) (hacc_bnd t ht_ge ht_lt) (by omega)
      hpc24 hregs24 hx1_24
      (by rw [hr24 .x10 (by decide), hr23 .x10 (by decide), hr22 .x10 (by decide), hr21 .x10 (by decide),
              hr20 .x10 (by decide), hr19 .x10 (by decide), hkeep18 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_8]; rfl)
      (by rw [hr24 .x11 (by decide), hr23 .x11 (by decide), hr22 .x11 (by decide), hr21 .x11 (by decide),
              hr20 .x11 (by decide), hr19 .x11 (by decide), hx11_18]; rfl)
      (by rw [hr24 .x12 (by decide), hr23 .x12 (by decide), hr22 .x12 (by decide), hx12_21]; rfl)
      ((hr24 .x13 (by decide)).trans ((hr23 .x13 (by decide)).trans hx13_22))
      ((hr24 .x14 (by decide)).trans hx14_23)
      (by rw [getS_of_mem_eq hm24_s, hsj_mem])
      (by rw [getS_of_mem_eq hm24_s, hmu_mem t ht_ge ht_lt])
      (by rw [getS_of_mem_eq hm24_s, hx_mem t ht_ge ht_lt])
    have hmem25_s : MemExcept s s25 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm24_s _).trans (hmem25.mono fun addr h => by
        rcases h with h | h | h
        · exact Or.inr h
        · unfold InRange at h; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega, by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩)))
        · unfold InRange at h; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega, by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩))))
    have hdisj25_eb : ∀ off < 128, ¬ (EnumScratchMod elay (elay.eb + off) ∨ InRange (elay.eb + off) (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
      fun off hoff h => by
        unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with (h|h|h|h)|h <;> omega
    have hdisj25_s240 : ¬ (EnumScratchMod elay (elay.sb + 240) ∨ InRange (elay.sb + 240) (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) := fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega
    -- 2217..2221: cur_t := t + 1; JAL lbl_en128_sj_lp
    obtain ⟨s26, r26, hpc26, hm26, hx5_26, hr26⟩ := step_ld_ex (idx := 2217) (addr := elay.sb + 240) (by decide) hpc25 dec_2217
      (by rw [hregs25.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_26v : s26.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_26, hmem25_s _ (by omega) hdisj25_s240, hptrs.heb]
    obtain ⟨s27, r27, hpc27, hm27, hx28_27, hr27⟩ := step_ld_ex (idx := 2218) (addr := elay.eb + 32) (by decide) hpc26 dec_2218
      (by rw [hx5_26v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) he32r.1 he32r.2.1 he32r.2.2 (by decide)
    obtain ⟨s28, r28, hpc28, hm28, hx28_28, hr28⟩ := step_addi_nat_ex (idx := 2219) (rd := .x28) (off := 1) (by decide) hpc27 dec_2219
      (by rw [hx28_27, rdW_of_mem_eq hm26, hmem25_s _ (by omega) (hdisj25_eb 32 (by decide)), ht_mem]) (by decide) (by decide) (by decide)
    obtain ⟨s29, r29, hpc29, hwr29, hfr29, hr29⟩ := step_sd_ex (idx := 2220) (addr := elay.eb + 32) (by decide) hpc28 dec_2220
      (by rw [(hr28 .x5 (by decide)).trans ((hr27 .x5 (by decide)).trans hx5_26v), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      he32w.1 he32w.2.1 he32w.2.2
    obtain ⟨s30, r30, hpc30, hm30, hr30⟩ := step_j_ex (idx := 2221) (target := lbl_en128_sj_lp) (by decide) hpc29 dec_2221
      (pc_jal_bwd (idx := 2221) (off := 2097040) (target := 2193) (by decide) (by decide) (by decide) (by decide))
    have hregs30 : FPRegs elay.toFPLayout s30 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr30 reg).trans ((hr29 reg).trans ((hr28 reg hne.2).trans ((hr27 reg hne.2).trans (hr26 reg hne.1))))) hregs25
    have hmem30_25 : MemExcept s25 s30 (fun addr => addr = elay.eb + 32) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm30, hfr29 addr ha hne, rdW_of_mem_eq (hm28.trans (hm27.trans hm26))]
    have hmem30_s : MemExcept s s30 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
        InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
      (hmem25_s.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr h))).trans (hmem30_25.mono fun _ h => Or.inr (Or.inl h))
    have hptrs30 : EnumPtrs elay a b s30 :=
      enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem30_s.mono fun addr h => by
        rcases h with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega,
             by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
    have hsj30 : getS s30 (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) := by
      rw [Finset.sum_Ico_succ_top ht_ge]
      rw [hmem30_25.getS_eq hsj_ok.lt_pow64 (fun w hw h => by omega), hsj25]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hsjf⟩ := ih (t + 1) s30 (by omega) (by omega) hpc30 hregs30 hptrs30
      (by
        rw [hmem30_s (elay.eb + 24) (by omega) (by
          rintro (h | h | h)
          · exact hdisj25_eb 24 (by decide) (Or.inl h)
          · omega
          · exact hdisj25_eb 24 (by decide) (Or.inr h)), hcur])
      (by rw [rdW_of_mem_eq hm30, hwr29, hx28_28])
      (fun u hu1 hu2 => by
        have hok := elay.xAddr_ok (r := u) (by omega)
        rw [hmem30_s.getS_eq hok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hx_mem u hu1 hu2])
      (fun u hu1 hu2 => by
        have hok := elay.muAddr_ok (a := a + u) (b := a + r) (by omega) (by omega)
        have hmu_lt := elay.muTriIdx_lt (a := a + u) (b := a + r) (by omega) (by omega)
        have hlt_eb_u : elay.muAddr (a + u) (a + r) + 8 * FP_L_MU ≤ elay.eb := by
          have h1 : (elay.muTriIdx (a + u) (a + r) + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU := Nat.mul_le_mul_right FP_L_MU hmu_lt
          have h2 : (elay.muTriIdx (a + u) (a + r) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := by
            have := Nat.mul_le_mul_left 8 h1; linarith
          simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; rw [Nat.add_mul, Nat.one_mul] at h2; linarith
        rw [hmem30_s.getS_eq hok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hge_mu hlt_eb_u hord
          rcases h with (h|h|h|h)|h|h <;> omega), hmu_mem u hu1 hu2])
      hsj30
    have hr_a := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hr_b := ((((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)
    have hr_c := (((((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
      (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
      (GuardedRunsLe.of_exact r24)).thenDo r25
    have hr_d := ((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)
    have hmul_cy : (rem' + 1) * cyEn128SjStep = rem' * cyEn128SjStep + cyEn128SjStep := by ring
    refine ⟨sf, (((((hr_a.thenDo hr_b).thenDo hr_c).thenDo hr_d).thenDo rf).mono
        (by unfold cyEn128SjStep at hmul_cy ⊢; omega) (by unfold cyEn128SjStep at hmul_cy ⊢; omega)),
      hpcf, hregsf, hmem30_s.trans hmemf, hsjf⟩

/-- Part 1 of `en128_fresh` (`2182..2221 → 2222`): computes `sjArr[r] = ∑_{u=r+1}^{q-1} x[u] * MU (a+u) (a+r)`. -/
theorem run_en128_fresh_sj {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL)
    (MU : Nat → Nat → Int) (x : Nat → Int) {a b r : Nat} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hx_bnd : ∀ u, r + 1 ≤ u → u < b - a → -(2 ^ 127 : Int) < x u)
    (hacc_bnd : ∀ t, r + 1 ≤ t → t < b - a →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hx_mem : ∀ u, r + 1 ≤ u → u < b - a → getS s (elay.xAddr u) 2 = x u)
    (hmu_mem : ∀ u, r + 1 ≤ u → u < b - a → getS s (elay.muAddr (a + u) (a + r)) FP_L_MU = MU (a + u) (a + r)) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128FreshSj (b - a)) (cyEn128FreshSj (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_iv) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
        InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
      getS sf (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (b - a), x u * MU (a + u) (a + r) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he32w := elay.ehdr_ok.word (show 4 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hlt_eb := elay.ehdr_ok.lt_pow64
  have hlt_sb := elay.hdr_ok.lt_pow64
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q ≤ elay.sjBase ∧
      elay.sjBase + r * (8 * FP_L_W) = elay.sjAddr r := by
    refine ⟨rfl, ?_, rfl⟩
    simp only [EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase]; omega
  -- 2182..2188: bi_zero(sjAddr r, FP_L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2182) (addr := elay.sb + 240) (by decide) hpc dec_2182
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2183) (addr := elay.eb + 24) (by decide) hpc1 dec_2183
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_mul_nat_ex (idx := 2184) (by decide) hpc2 dec_2184
    (by rw [hx6_2, rdW_of_mem_eq hm1, hcur]) ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_ld_ex (idx := 2185) (addr := elay.eb + 120) (by decide) hpc3 dec_2185
    (by rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 2186) (by decide) hpc4 dec_2186
    (by rw [hx10_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpsj]) ((hr4 .x7 (by decide)).trans hx7_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_addi_nat_ex (idx := 2187) (rd := .x11) (off := 0) (by decide) hpc5 dec_2187
    ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hregs.hx9)))))
    (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_6
  obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (idx := 2188) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc6 dec_2188
    (pc_jal_bwd (idx := 2188) (off := 2088764) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 reg hne.1).trans ((hr6 reg hne.2.2.2.2.2).trans ((hr5 reg hne.2.2.2.2.1).trans ((hr4 reg hne.2.2.2.2.1).trans
      ((hr3 reg hne.2.2.2.1).trans ((hr2 reg hne.2.2.1).trans (hr1 reg hne.2.1))))))) hregs
  obtain ⟨s8, r8, hpc8, hreg8, hmem8, hz8⟩ := run_bi_zero hsj_ok (by decide) (by omega) hpc7 hx1_7
    (by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hx10_5]; rfl) ((hr7 .x11 (by decide)).trans hx11_6)
  have hregs8 := fpRegs_of_leaf_fr hreg8 hregs7
  have hmem8_s : MemExcept s s8 (fun addr => InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm7_s _).trans (MemExcept.of_memOnlyIn_range hmem8)
  -- 2189..2192: eb[32] := r + 1
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (idx := 2189) (addr := elay.sb + 240) (by decide) hpc8 dec_2189
    (by rw [hregs8.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_9v : s9.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_9, hmem8_s _ (by omega) (fun h => by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h hge_eb; omega), hptrs.heb]
  have hcur8 : rdW s8 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem8_s _ (by omega) (fun h => by unfold InRange at h; omega), hcur]
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_ld_ex (idx := 2190) (addr := elay.eb + 24) (by decide) hpc9 dec_2190
    (by rw [hx5_9v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_addi_nat_ex (idx := 2191) (rd := .x6) (off := 1) (by decide) hpc10 dec_2191
    (by rw [hx6_10, rdW_of_mem_eq hm9, hcur8]) (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (idx := 2192) (addr := elay.eb + 32) (by decide) hpc11 dec_2192
    (by rw [(hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9v), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    he32w.1 he32w.2.1 he32w.2.2
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 reg).trans ((hr11 reg hne.2).trans ((hr10 reg hne.2).trans (hr9 reg hne.1)))) hregs8
  have hmem12_8 : MemExcept s8 s12 (fun addr => addr = elay.eb + 32) := fun addr ha hne => by
    rw [hfr12 addr ha hne, rdW_of_mem_eq (hm11.trans (hm10.trans hm9))]
  have hmem12_s : MemExcept s s12 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
      InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
    (hmem8_s.mono fun _ h => Or.inr (Or.inr h)).trans (hmem12_8.mono fun _ h => Or.inr (Or.inl h))
  have hptrs12 : EnumPtrs elay a b s12 :=
    enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem12_s.mono fun addr h => by
      rcases h with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega,
           by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
  have hsj12 : getS s12 (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (r + 1), x u * MU (a + u) (a + r) := by
    simp only [Finset.Ico_self, Finset.sum_empty]
    have hU0 : getU s12 (elay.sjAddr r) FP_L_W = 0 := by
      rw [hmem12_8.getU_eq hsj_ok.lt_pow64 (fun w hw h => by omega), hz8]
    unfold getS; rw [hU0]; simp
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hsjf⟩ := run_en128_sj_lp elay MU x hrq hab hq_le hx_bnd hacc_bnd
    (b - a - (r + 1)) (r + 1) s12 le_rfl (by omega) hpc12 hregs12 hptrs12
    (by rw [hmem12_8 (elay.eb + 24) (by omega) (by omega), hcur8])
    (hwr12.trans hx6_11)
    (fun u hu1 hu2 => by
      have hok := elay.xAddr_ok (r := u) (by omega)
      rw [hmem12_s.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
        rcases h with (h|h|h|h)|h|h <;> omega), hx_mem u hu1 hu2])
    (fun u hu1 hu2 => by
      have hok := elay.muAddr_ok (a := a + u) (b := a + r) (by omega) (by omega)
      have hmu_lt := elay.muTriIdx_lt (a := a + u) (b := a + r) (by omega) (by omega)
      have hlt_eb_u : elay.muAddr (a + u) (a + r) + 8 * FP_L_MU ≤ elay.eb := by
        have h1 : (elay.muTriIdx (a + u) (a + r) + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU := Nat.mul_le_mul_right FP_L_MU hmu_lt
        have h2 : (elay.muTriIdx (a + u) (a + r) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := by
          have := Nat.mul_le_mul_left 8 h1; linarith
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; rw [Nat.add_mul, Nat.one_mul] at h2; linarith
      have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
        simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
          FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      rw [hmem12_s.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h; simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hge_mu hlt_eb_u hord
        rcases h with (h|h|h|h)|h|h <;> omega), hmu_mem u hu1 hu2])
    hsj12
  have hr_pre := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo
    ((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)))
  have hle_mul : (b - a - (r + 1)) * cyEn128SjStep ≤ (b - a) * cyEn128SjStep := Nat.mul_le_mul_right _ (by omega)
  exact ⟨sf, (hr_pre.thenDo rf).mono (by unfold cyEn128FreshSj; omega) (by unfold cyEn128FreshSj; omega),
    hpcf, hregsf, hmem12_s.trans hmemf, hsjf⟩

/-! ## Section 3: Fast Top-Word Radius (`2222..2291 → 2292`) -/

private theorem run_iv_scan {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {D_r : Int}
    (hrq : r < b - a) (hab : b ≤ k)
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hD_lt : D_r < (2 : Int) ^ (64 * (FP_L_W - 1))) :
    ∀ (steps : Nat) (s : State),
      fpTopLimb D_r + steps < FP_L_W →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_scan) →
      FPRegs elay.toFPLayout s →
      s.getReg .x10 = BitVec.ofNat 64 (elay.dAddr (a + r)) →
      s.getReg .x11 = BitVec.ofNat 64 (elay.remAddr (r + 1)) →
      s.getReg .x6 = BitVec.ofNat 64 (fpTopLimb D_r + steps) →
      getS s (elay.dAddr (a + r)) FP_L_W = D_r →
      ∃ sf : State, GuardedRunsLe regions s sf (4 + 6 * steps) (4 + 6 * steps) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_found) ∧
        sf.mem = s.mem ∧
        FPRegs elay.toFPLayout sf ∧
        sf.getReg .x6 = BitVec.ofNat 64 (fpTopLimb D_r) ∧
        sf.getReg .x7 = BitVec.ofNat 64 (8 * fpTopLimb D_r) ∧
        sf.getReg .x10 = BitVec.ofNat 64 (elay.dAddr (a + r)) ∧
        sf.getReg .x11 = BitVec.ofNat 64 (elay.remAddr (r + 1)) ∧
        sf.getReg .x12 = BitVec.ofNat 64 (elay.dAddr (a + r) + 8 * fpTopLimb D_r) ∧
        sf.getReg .x28 = BitVec.ofNat 64 (D_r.toNat / 2 ^ (64 * fpTopLimb D_r)) := by
  clear hD_lt
  have hD_nn : 0 ≤ D_r := le_trans (by decide : (0 : Int) ≤ (2 : Int) ^ 64) hD_ge
  have hW_lt20 : FP_L_W < 2 ^ 20 := by decide
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hspec := fpTopLimb_spec hD_ge
  set w := fpTopLimb D_r
  intro steps
  induction steps with
  | zero =>
    intro s hw_lt hpc hregs hx10 hx11 hx6 hD_mem
    simp only [Nat.add_zero] at hw_lt hx6
    have hw_ok := hd_ok.toRead.word hw_lt
    have hDw_lt : D_r.toNat / 2 ^ (64 * w) < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show 64 * w + 64 = 64 * (w + 1) by ring]; exact hspec.2.2)
    have hDw_pos : 0 < D_r.toNat / 2 ^ (64 * w) := Nat.div_pos hspec.2.1 (by positivity)
    have hrd_w : rdW s (elay.dAddr (a + r) + 8 * w) = BitVec.ofNat 64 (D_r.toNat / 2 ^ (64 * w)) := by
      have h1 := (rdW_of_getS_nonneg hD_nn hw_lt hD_mem).1
      rwa [Nat.mod_eq_of_lt hDw_lt] at h1
    have hrd_ne : rdW s (elay.dAddr (a + r) + 8 * w) ≠ 0#64 := by
      intro h0
      have htn := congrArg BitVec.toNat (hrd_w.symm.trans h0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDw_lt, show (0#64).toNat = 0 from rfl] at htn
      omega
    obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_slli3_nat_ex (idx := 2233) (by decide) hpc dec_2233 hx6 (by omega) (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx12_2, hr2⟩ := step_add_nat_ex (idx := 2234) (by decide) hpc1 dec_2234 ((hr1 .x10 (by decide)).trans hx10) hx7_1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_ld_ex (idx := 2235) (addr := elay.dAddr (a + r) + 8 * w) (by decide) hpc2 dec_2235
      (by rw [hx12_2, sext12_zero, BitVec.add_zero]) hw_ok.1 hw_ok.2.1 hw_ok.2.2 (by decide)
    have hx28_3v : s3.getReg .x28 = BitVec.ofNat 64 (D_r.toNat / 2 ^ (64 * w)) := by
      rw [hx28_3, rdW_of_mem_eq (hm2.trans hm1), hrd_w]
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 2236) (target := lbl_iv_found) (by decide) hpc3 dec_2236
      (Or.inl ⟨by rw [hx28_3, rdW_of_mem_eq (hm2.trans hm1), getReg_x0]; exact hrd_ne,
        pc_branch_fwd (idx := 2236) (off := 12) (target := 2239) (by decide) (by decide)⟩)
    have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x12 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
    refine ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), hregs4,
      (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6))),
      (hr4 .x7).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans hx7_1)),
      (hr4 .x10).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))),
      (hr4 .x11).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))),
      (hr4 .x12).trans ((hr3 .x12 (by decide)).trans hx12_2),
      (hr4 .x28).trans hx28_3v⟩
  | succ st ih =>
    intro s hj_lt hpc hregs hx10 hx11 hx6 hD_mem
    have hj_ok := hd_ok.toRead.word hj_lt
    have hrd_0 : rdW s (elay.dAddr (a + r) + 8 * (w + (st + 1))) = 0#64 := by
      have h1 := (rdW_of_getS_nonneg hD_nn hj_lt hD_mem).1
      have hpow : 2 ^ (64 * (w + 1)) ≤ 2 ^ (64 * (w + (st + 1))) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv0 : D_r.toNat / 2 ^ (64 * (w + (st + 1))) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hspec.2.2 hpow)
      rw [hdiv0] at h1; simpa using h1
    obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_slli3_nat_ex (idx := 2233) (by decide) hpc dec_2233 hx6 (by omega) (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx12_2, hr2⟩ := step_add_nat_ex (idx := 2234) (by decide) hpc1 dec_2234 ((hr1 .x10 (by decide)).trans hx10) hx7_1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_ld_ex (idx := 2235) (addr := elay.dAddr (a + r) + 8 * (w + (st + 1))) (by decide) hpc2 dec_2235
      (by rw [hx12_2, sext12_zero, BitVec.add_zero]) hj_ok.1 hj_ok.2.1 hj_ok.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 2236) (target := 2237) (by decide) hpc3 dec_2236
      (Or.inr ⟨by rw [hx28_3, rdW_of_mem_eq (hm2.trans hm1), hrd_0, getReg_x0], rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_addi_neg1_ex (idx := 2237) (by decide) hpc4 dec_2237
      ((hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6))))
      (by omega) (by omega) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (idx := 2238) (target := lbl_iv_scan) (by decide) hpc5 dec_2238
      (pc_jal_bwd (idx := 2238) (off := 2097132) (target := 2233) (by decide) (by decide) (by decide) (by decide))
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x12 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg).trans ((hr5 reg hne.1).trans ((hr4 reg).trans ((hr3 reg hne.2.2.2).trans ((hr2 reg hne.2.2.1).trans (hr1 reg hne.2.1)))))) hregs
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hxf6, hxf7, hxf10, hxf11, hxf12, hxf28⟩ := ih s6 (by omega) hpc6 hregs6
      ((hr6 .x10).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))))))
      ((hr6 .x11).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))))))
      (by rw [hr6 .x6, hx6_5, show w + (st + 1) - 1 = w + st by omega])
      (by rw [getS_of_mem_eq hm6_s, hD_mem])
    have hr_step := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    exact ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans hm6_s, hregsf, hxf6, hxf7, hxf10, hxf11, hxf12, hxf28⟩

private theorem div_comb_hi32 (n w : Nat) :
    n / 2 ^ (64 * (w + 1)) * 2 ^ 32 + ((n / 2 ^ (64 * w)) % 2 ^ 64) / 2 ^ 32 =
    n / 2 ^ (64 * w + 32) := by
  have h1 : 2 ^ (64 * (w + 1)) = 2 ^ (64 * w) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  have h2 : 2 ^ (64 * w + 32) = 2 ^ (64 * w) * 2 ^ 32 := by rw [Nat.pow_add]
  rw [h1, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  set q := n / 2 ^ (64 * w)
  have hdm := Nat.div_add_mod q (2 ^ 64)
  have hmod_lt := Nat.mod_lt q (by decide : 0 < 2 ^ 64)
  have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  omega

private theorem div_comb_low16 (n w : Nat) (hw1 : 1 ≤ w) :
    n / 2 ^ (64 * w) * 2 ^ 16 + ((n / 2 ^ (64 * (w - 1))) % 2 ^ 64) / 2 ^ 48 =
    n / 2 ^ (64 * w - 16) := by
  have h1 : 2 ^ (64 * w) = 2 ^ (64 * (w - 1)) * 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have h2 : 2 ^ (64 * w - 16) = 2 ^ (64 * (w - 1)) * 2 ^ 48 := by rw [← Nat.pow_add]; congr 1; omega
  rw [h1, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  set q := n / 2 ^ (64 * (w - 1))
  have hdm := Nat.div_add_mod q (2 ^ 64)
  have hmod_lt := Nat.mod_lt q (by decide : 0 < 2 ^ 64)
  have h64 : 2 ^ 64 = 2 ^ 48 * 2 ^ 16 := by decide
  omega

private theorem run_iv_norm {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {D_r rem : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hD_lt : D_r < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_found))
    (hregs : FPRegs elay.toFPLayout s)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (8 * fpTopLimb D_r))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (elay.remAddr (r + 1)))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (elay.dAddr (a + r) + 8 * fpTopLimb D_r))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (D_r.toNat / 2 ^ (64 * fpTopLimb D_r)))
    (hD_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem) :
    ∃ sf : State, GuardedRunsLe regions s sf 25 25 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_div) ∧
      sf.mem = s.mem ∧
      FPRegs elay.toFPLayout sf ∧
      sf.getReg .x12 = BitVec.ofNat 64 (fpDLoFast D_r) ∧
      sf.getReg .x13 = BitVec.ofNat 64 (fpRHiFast rem D_r) := by
  have hspec := fpTopLimb_spec hD_ge
  have hw_le := fpTopLimb_lt hD_ge hD_lt
  clear hD_lt
  have hD_nn : 0 ≤ D_r := le_trans (by decide : (0 : Int) ≤ (2 : Int) ^ 64) hD_ge
  set w := fpTopLimb D_r
  set Dw := D_r.toNat / 2 ^ (64 * w)
  have hw1 : 1 ≤ w := hspec.1
  have hw_lt : w < FP_L_W := by omega
  have hwm1_lt : w - 1 < FP_L_W := by omega
  have hwp1_lt : w + 1 < FP_L_W := by omega
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hrem_ok := elay.remAddr_ok (r := r + 1) (by omega)
  have hDw_lt : Dw < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show 64 * w + 64 = 64 * (w + 1) by ring]; exact hspec.2.2)
  have hd_ge8 : 8 ≤ elay.dAddr (a + r) + 8 * w := by omega
  have hd_sub8 : elay.dAddr (a + r) + 8 * w - 8 = elay.dAddr (a + r) + 8 * (w - 1) := by omega
  have hr_ge8 : 8 ≤ elay.remAddr (r + 1) + 8 * w := by omega
  have hr_sub8 : elay.remAddr (r + 1) + 8 * w - 8 = elay.remAddr (r + 1) + 8 * (w - 1) := by omega
  have hr_add8 : elay.remAddr (r + 1) + 8 * w + 8 = elay.remAddr (r + 1) + 8 * (w + 1) := by omega
  have hrd_D_m1 := (rdW_of_getS_nonneg hD_nn hwm1_lt hD_mem).1
  have hrd_R_w := (rdW_of_getS_nonneg hrem_pos.le hw_lt hrem_mem).1
  have hrd_R_m1 := (rdW_of_getS_nonneg hrem_pos.le hwm1_lt hrem_mem).1
  have hrd_R_p1 := (rdW_of_getS_nonneg hrem_pos.le hwp1_lt hrem_mem).1
  -- 2239..2243: load D_{w-1}, rem_w, rem_{w-1}, rem_{w+1}
  have hd_m1_ok := hd_ok.toRead.word hwm1_lt
  have hr_w_ok := hrem_ok.toRead.word hw_lt
  have hr_m1_ok := hrem_ok.toRead.word hwm1_lt
  have hr_p1_ok := hrem_ok.toRead.word hwp1_lt
  obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_ld_ex (idx := 2239) (addr := elay.dAddr (a + r) + 8 * (w - 1)) (by decide) hpc dec_2239
    (by rw [hx12, bv64_add_sext12_neg8 hd_ge8, hd_sub8]) hd_m1_ok.1 hd_m1_ok.2.1 hd_m1_ok.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx13_2, hr2⟩ := step_add_nat_ex (idx := 2240) (by decide) hpc1 dec_2240
    ((hr1 .x11 (by decide)).trans hx11) ((hr1 .x7 (by decide)).trans hx7) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_ld_ex (idx := 2241) (addr := elay.remAddr (r + 1) + 8 * w) (by decide) hpc2 dec_2241
    (by rw [hx13_2, sext12_zero, BitVec.add_zero]) hr_w_ok.1 hr_w_ok.2.1 hr_w_ok.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_ld_ex (idx := 2242) (addr := elay.remAddr (r + 1) + 8 * (w - 1)) (by decide) hpc3 dec_2242
    (by rw [(hr3 .x13 (by decide)).trans hx13_2, bv64_add_sext12_neg8 hr_ge8, hr_sub8]) hr_m1_ok.1 hr_m1_ok.2.1 hr_m1_ok.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_ld_ex (idx := 2243) (addr := elay.remAddr (r + 1) + 8 * (w + 1)) (by decide) hpc4 dec_2243
    (by rw [(hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans hx13_2),
            show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide), hr_add8])
    hr_p1_ok.1 hr_p1_ok.2.1 hr_p1_ok.2.2 (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hregs5 : FPRegs elay.toFPLayout s5 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr5 reg hne.2.1).trans ((hr4 reg hne.2.2.2.2).trans ((hr3 reg hne.2.2.2.1).trans ((hr2 reg hne.1).trans (hr1 reg hne.2.2.1))))) hregs
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 Dw :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28))))
  have hx29_5 : s5.getReg .x29 = BitVec.ofNat 64 ((D_r.toNat / 2 ^ (64 * (w - 1))) % 2 ^ 64) := by
    rw [hr5 .x29 (by decide), hr4 .x29 (by decide), hr3 .x29 (by decide), hr2 .x29 (by decide), hx29_1, hrd_D_m1]
  have hx30_5 : s5.getReg .x30 = BitVec.ofNat 64 ((rem.toNat / 2 ^ (64 * w)) % 2 ^ 64) := by
    rw [hr5 .x30 (by decide), hr4 .x30 (by decide), hx30_3, rdW_of_mem_eq (hm2.trans hm1), hrd_R_w]
  have hx31_5 : s5.getReg .x31 = BitVec.ofNat 64 ((rem.toNat / 2 ^ (64 * (w - 1))) % 2 ^ 64) := by
    rw [hr5 .x31 (by decide), hx31_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hrd_R_m1]
  have hx14_5v : s5.getReg .x14 = BitVec.ofNat 64 ((rem.toNat / 2 ^ (64 * (w + 1))) % 2 ^ 64) := by
    rw [hx14_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hrd_R_p1]
  have hr_pre := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
  have hrem_nat_lt : rem.toNat < 2 ^ 14 * D_r.toNat := by
    have hI : (rem.toNat : Int) < ((2 ^ 14 * D_r.toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hrem_pos.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg hD_nn]
      exact hrem_lt
    exact Int.ofNat_lt.mp hI
  -- 2244: SRLI x15, x28, 48
  obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ := step_srli_nat_ex (regions := regions) (idx := 2244) (sh := 48) (by decide) hpc5 dec_2244 hx28_5 rfl (by decide) hDw_lt (by decide)
  by_cases h48 : 2 ^ 48 ≤ Dw
  · -- Case 3: Dw >= 2^48 -> lbl_iv_c48 (2265..2269)
    have hshift : fpNormShift D_r = 64 * w + 32 := by
      unfold fpNormShift fpNormCase; change 64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else _) - 16 = 64 * w + 32; rw [if_pos h48]; omega
    have hne48 : BitVec.ofNat 64 (Dw / 2 ^ 48) ≠ 0#64 := by
      intro h0; have htn := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; simp at htn; omega
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (idx := 2245) (target := lbl_iv_c48) (by decide) hpc6 dec_2245
      (Or.inl ⟨by rw [hx15_6, getReg_x0]; exact hne48, pc_branch_fwd (idx := 2245) (off := 80) (target := 2265) (by decide) (by decide)⟩)
    obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_srli_nat_ex (idx := 2265) (sh := 32) (by decide) hpc7 dec_2265
      ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5)) rfl (by decide) hDw_lt (by decide)
    have hrem_p1_lt : rem.toNat / 2 ^ (64 * (w + 1)) < 2 ^ 14 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith only [hrem_nat_lt, hspec.2.2]
    have hx14_7 : s7.getReg .x14 = BitVec.ofNat 64 (rem.toNat / 2 ^ (64 * (w + 1))) := by
      rw [hr7 .x14, hr6 .x14 (by decide), hx14_5v, Nat.mod_eq_of_lt (lt_trans hrem_p1_lt (by decide))]
    obtain ⟨s9, r9, hpc9, hm9, hx15_9, hr9⟩ := step_slli_nat_ex (idx := 2266) (sh := 32) (by decide) hpc8 dec_2266
      ((hr8 .x14 (by decide)).trans hx14_7) rfl (by decide) (by omega) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_srli_nat_ex (idx := 2267) (sh := 32) (by decide) hpc9 dec_2267
      ((hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30).trans ((hr6 .x30 (by decide)).trans hx30_5))))
      rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_or_bv_ex (idx := 2268) (by decide) hpc10 dec_2268 hx13_10 ((hr10 .x15 (by decide)).trans hx15_9) (by decide)
    have hrw_div_lt : ((rem.toNat / 2 ^ (64 * w)) % 2 ^ 64) / 2 ^ 32 < 2 ^ 32 := by
      have := Nat.mod_lt (rem.toNat / 2 ^ (64 * w)) (by decide : 0 < 2 ^ 64); omega
    have hrem_div_eq : rem.toNat / 2 ^ (64 * (w + 1)) * 2 ^ 32 + ((rem.toNat / 2 ^ (64 * w)) % 2 ^ 64) / 2 ^ 32 =
        rem.toNat / 2 ^ (64 * w + 32) := div_comb_hi32 rem.toNat w
    have hx13_11v : s11.getReg .x13 = BitVec.ofNat 64 (rem.toNat / 2 ^ (64 * w + 32)) := by
      rw [hx13_11, bv64_or_comm_shift_add (by decide) hrw_div_lt (by omega), hrem_div_eq]
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_addi_nat_ex (idx := 2269) (rd := .x13) (off := 1) (by decide) hpc11 dec_2269 hx13_11v (by decide) (by decide) (by decide)
    have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x15 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 reg hne.2.1).trans ((hr11 reg hne.2.1).trans ((hr10 reg hne.2.1).trans ((hr9 reg hne.2.2).trans
        ((hr8 reg hne.1).trans ((hr7 reg).trans (hr6 reg hne.2.2))))))) hregs5
    have hd_eq : fpDLoFast D_r = Dw / 2 ^ 32 := by
      unfold fpDLoFast; rw [hshift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hr_eq : fpRHiFast rem D_r = rem.toNat / 2 ^ (64 * w + 32) + 1 := by unfold fpRHiFast; rw [hshift]
    have hr_tail := ((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
    refine ⟨s12, (hr_pre.thenDo hr_tail).mono (by omega) (by omega), hpc12,
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))))), hregs12,
      by rw [hr12 .x12 (by decide), hr11 .x12 (by decide), hr10 .x12 (by decide), hr9 .x12 (by decide), hx12_8, hd_eq],
      by rw [hx13_12, hr_eq]⟩
  · -- Dw < 2^48
    have hdiv48_0 : BitVec.ofNat 64 (Dw / 2 ^ 48) = 0#64 := by
      rw [Nat.div_eq_of_lt (by omega)]
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (idx := 2245) (target := 2246) (by decide) hpc6 dec_2245
      (Or.inr ⟨by rw [hx15_6, hdiv48_0, getReg_x0], rfl⟩)
    obtain ⟨s8, r8, hpc8, hm8, hx15_8, hr8⟩ := step_srli_nat_ex (idx := 2246) (sh := 32) (by decide) hpc7 dec_2246
      ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5)) rfl (by decide) hDw_lt (by decide)
    have hrem_w_lt : rem.toNat / 2 ^ (64 * w) < 2 ^ 62 := by
      have hD_lt48 : D_r.toNat < 2 ^ 48 * 2 ^ (64 * w) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega : Dw < 2 ^ 48)
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith only [hrem_nat_lt, hD_lt48]
    have hx30_8 : s8.getReg .x30 = BitVec.ofNat 64 (rem.toNat / 2 ^ (64 * w)) := by
      rw [hr8 .x30 (by decide), hr7 .x30, hr6 .x30 (by decide), hx30_5, Nat.mod_eq_of_lt (lt_trans hrem_w_lt (by decide))]
    by_cases h32 : 2 ^ 32 ≤ Dw
    · -- Case 2: 2^32 <= Dw < 2^48 -> lbl_iv_c32 (2261..2264)
      have hshift : fpNormShift D_r = 64 * w + 16 := by
        unfold fpNormShift fpNormCase; change 64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else if 2 ^ 32 ≤ Dw then 2 else _) - 16 = 64 * w + 16
        rw [if_neg h48, if_pos h32]; omega
      have hne32 : BitVec.ofNat 64 (Dw / 2 ^ 32) ≠ 0#64 := by
        intro h0; have htn := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; simp at htn; omega
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bne_ex (idx := 2247) (target := lbl_iv_c32) (by decide) hpc8 dec_2247
        (Or.inl ⟨by rw [hx15_8, getReg_x0]; exact hne32, pc_branch_fwd (idx := 2247) (off := 56) (target := 2261) (by decide) (by decide)⟩)
      obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_srli_nat_ex (idx := 2261) (sh := 16) (by decide) hpc9 dec_2261
        ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5)))) rfl (by decide) hDw_lt (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_srli_nat_ex (idx := 2262) (sh := 16) (by decide) hpc10 dec_2262
        ((hr10 .x30 (by decide)).trans ((hr9 .x30).trans hx30_8)) rfl (by decide) (lt_trans hrem_w_lt (by decide)) (by decide)
      obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_addi_nat_ex (idx := 2263) (rd := .x13) (off := 1) (by decide) hpc11 dec_2263 hx13_11 (by decide) (by decide) (by decide)
      obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (idx := 2264) (target := lbl_iv_div) (by decide) hpc12 dec_2264
        (pc_jal_fwd (idx := 2264) (off := 24) (target := 2270) (by decide) (by decide))
      have hregs13 : FPRegs elay.toFPLayout s13 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x15 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr13 reg).trans ((hr12 reg hne.2.1).trans ((hr11 reg hne.2.1).trans ((hr10 reg hne.1).trans
          ((hr9 reg).trans ((hr8 reg hne.2.2).trans ((hr7 reg).trans (hr6 reg hne.2.2)))))))) hregs5
      have hd_eq : fpDLoFast D_r = Dw / 2 ^ 16 := by unfold fpDLoFast; rw [hshift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hr_eq : fpRHiFast rem D_r = (rem.toNat / 2 ^ (64 * w)) / 2 ^ 16 + 1 := by
        unfold fpRHiFast; rw [hshift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hr_tail := (((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)
      refine ⟨s13, (hr_pre.thenDo hr_tail).mono (by omega) (by omega), hpc13,
        hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s))))))), hregs13,
        by rw [hr13 .x12, hr12 .x12 (by decide), hr11 .x12 (by decide), hx12_10, hd_eq],
        by rw [hr13 .x13, hx13_12, hr_eq]⟩
    · -- Dw < 2^32
      have hdiv32_0 : BitVec.ofNat 64 (Dw / 2 ^ 32) = 0#64 := by rw [Nat.div_eq_of_lt (by omega)]
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bne_ex (idx := 2247) (target := 2248) (by decide) hpc8 dec_2247
        (Or.inr ⟨by rw [hx15_8, hdiv32_0, getReg_x0], rfl⟩)
      obtain ⟨s10, r10, hpc10, hm10, hx15_10, hr10⟩ := step_srli_nat_ex (idx := 2248) (sh := 16) (by decide) hpc9 dec_2248
        ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5)))) rfl (by decide) hDw_lt (by decide)
      by_cases h16 : 2 ^ 16 ≤ Dw
      · -- Case 1: 2^16 <= Dw < 2^32 -> lbl_iv_c16 (2258..2260)
        have hshift : fpNormShift D_r = 64 * w := by
          unfold fpNormShift fpNormCase
          change 64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else if 2 ^ 32 ≤ Dw then 2 else if 2 ^ 16 ≤ Dw then 1 else 0) - 16 = 64 * w
          rw [if_neg h48, if_neg h32, if_pos h16]; omega
        have hne16 : BitVec.ofNat 64 (Dw / 2 ^ 16) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; simp at htn; omega
        obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_bne_ex (idx := 2249) (target := lbl_iv_c16) (by decide) hpc10 dec_2249
          (Or.inl ⟨by rw [hx15_10, getReg_x0]; exact hne16, pc_branch_fwd (idx := 2249) (off := 36) (target := 2258) (by decide) (by decide)⟩)
        obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_addi_nat_ex (idx := 2258) (rd := .x12) (off := 0) (by decide) hpc11 dec_2258
          ((hr11 .x28).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5))))))
          (by decide) (by decide) (by decide)
        rw [Nat.add_zero] at hx12_12
        obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_addi_nat_ex (idx := 2259) (rd := .x13) (off := 1) (by decide) hpc12 dec_2259
          ((hr12 .x30 (by decide)).trans ((hr11 .x30).trans ((hr10 .x30 (by decide)).trans ((hr9 .x30).trans hx30_8)))) (by decide) (by decide) (by decide)
        obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_j_ex (idx := 2260) (target := lbl_iv_div) (by decide) hpc13 dec_2260
          (pc_jal_fwd (idx := 2260) (off := 40) (target := 2270) (by decide) (by decide))
        have hregs14 : FPRegs elay.toFPLayout s14 := FPRegs.of_sregs (fun reg hmem => by
          have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x15 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr14 reg).trans ((hr13 reg hne.2.1).trans ((hr12 reg hne.1).trans ((hr11 reg).trans ((hr10 reg hne.2.2).trans
            ((hr9 reg).trans ((hr8 reg hne.2.2).trans ((hr7 reg).trans (hr6 reg hne.2.2))))))))) hregs5
        have hd_eq : fpDLoFast D_r = Dw := by unfold fpDLoFast; rw [hshift]
        have hr_eq : fpRHiFast rem D_r = rem.toNat / 2 ^ (64 * w) + 1 := by unfold fpRHiFast; rw [hshift]
        have hr_tail := ((((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
          (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
          (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
        refine ⟨s14, (hr_pre.thenDo hr_tail).mono (by omega) (by omega), hpc14,
          hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))))))), hregs14,
          by rw [hr14 .x12, hr13 .x12 (by decide), hx12_12, hd_eq],
          by rw [hr14 .x13, hx13_13, hr_eq]⟩
      · -- Case 0: 1 <= Dw < 2^16 -> 2250..2257
        have hshift : fpNormShift D_r = 64 * w - 16 := by
          unfold fpNormShift fpNormCase
          change 64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else if 2 ^ 32 ≤ Dw then 2 else if 2 ^ 16 ≤ Dw then 1 else 0) - 16 = 64 * w - 16
          rw [if_neg h48, if_neg h32, if_neg h16]; omega
        have hdiv16_0 : BitVec.ofNat 64 (Dw / 2 ^ 16) = 0#64 := by rw [Nat.div_eq_of_lt (by omega)]
        obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_bne_ex (idx := 2249) (target := 2250) (by decide) hpc10 dec_2249
          (Or.inr ⟨by rw [hx15_10, hdiv16_0, getReg_x0], rfl⟩)
        have hkeep11 : ∀ reg, reg ≠ .x15 → s11.getReg reg = s5.getReg reg := fun reg h15 =>
          (hr11 reg).trans ((hr10 reg h15).trans ((hr9 reg).trans ((hr8 reg h15).trans ((hr7 reg).trans (hr6 reg h15)))))
        obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_slli_nat_ex (idx := 2250) (sh := 16) (by decide) hpc11 dec_2250
          ((hkeep11 .x28 (by decide)).trans hx28_5) rfl (by decide) (by omega) (by decide)
        obtain ⟨s13, r13, hpc13, hm13, hx15_13, hr13⟩ := step_srli_nat_ex (idx := 2251) (sh := 48) (by decide) hpc12 dec_2251
          ((hr12 .x29 (by decide)).trans ((hkeep11 .x29 (by decide)).trans hx29_5)) rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide)
        obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_or_bv_ex (idx := 2252) (by decide) hpc13 dec_2252
          ((hr13 .x12 (by decide)).trans hx12_12) hx15_13 (by decide)
        have hrem_w_lt30 : rem.toNat / 2 ^ (64 * w) < 2 ^ 30 := by
          have hD_lt16 : D_r.toNat < 2 ^ 16 * 2 ^ (64 * w) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega : Dw < 2 ^ 16)
          rw [Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith only [hrem_nat_lt, hD_lt16]
        obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_slli_nat_ex (idx := 2253) (sh := 16) (by decide) hpc14 dec_2253
          ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans ((hkeep11 .x30 (by decide)).trans
            (by rw [hx30_5, Nat.mod_eq_of_lt (lt_trans hrem_w_lt30 (by decide))]))))) rfl (by decide) (by omega) (by decide)
        obtain ⟨s16, r16, hpc16, hm16, hx15_16, hr16⟩ := step_srli_nat_ex (idx := 2254) (sh := 48) (by decide) hpc15 dec_2254
          ((hr15 .x31 (by decide)).trans ((hr14 .x31 (by decide)).trans ((hr13 .x31 (by decide)).trans ((hr12 .x31 (by decide)).trans ((hkeep11 .x31 (by decide)).trans hx31_5)))))
          rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide)
        obtain ⟨s17, r17, hpc17, hm17, hx13_17, hr17⟩ := step_or_bv_ex (idx := 2255) (by decide) hpc16 dec_2255
          ((hr16 .x13 (by decide)).trans hx13_15) hx15_16 (by decide)
        have hcomb_eq : ∀ n : Nat, n / 2 ^ (64 * w) * 2 ^ 16 + ((n / 2 ^ (64 * (w - 1))) % 2 ^ 64) / 2 ^ 48 =
            n / 2 ^ (64 * w - 16) := fun n => div_comb_low16 n w hw1
        have hx12_14v : s14.getReg .x12 = BitVec.ofNat 64 (fpDLoFast D_r) := by
          have hmod_lt := Nat.mod_lt (D_r.toNat / 2 ^ (64 * (w - 1))) (by decide : 0 < 2 ^ 64)
          rw [hx12_14, bv64_or_shift_add (by decide) (by omega) (by omega), hcomb_eq D_r.toNat]
          unfold fpDLoFast; rw [hshift]
        have hx13_17v : s17.getReg .x13 = BitVec.ofNat 64 (rem.toNat / 2 ^ (64 * w - 16)) := by
          have hmod_lt := Nat.mod_lt (rem.toNat / 2 ^ (64 * (w - 1))) (by decide : 0 < 2 ^ 64)
          rw [hx13_17, bv64_or_shift_add (by decide) (by omega) (by omega), hcomb_eq rem.toNat]
        obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_addi_nat_ex (idx := 2256) (rd := .x13) (off := 1) (by decide) hpc17 dec_2256 hx13_17v (by decide) (by decide) (by decide)
        obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (idx := 2257) (target := lbl_iv_div) (by decide) hpc18 dec_2257
          (pc_jal_fwd (idx := 2257) (off := 52) (target := 2270) (by decide) (by decide))
        have hregs19 : FPRegs elay.toFPLayout s19 := FPRegs.of_sregs (fun reg hmem => by
          have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x15 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr19 reg).trans ((hr18 reg hne.2.1).trans ((hr17 reg hne.2.1).trans ((hr16 reg hne.2.2).trans
            ((hr15 reg hne.2.1).trans ((hr14 reg hne.1).trans ((hr13 reg hne.2.2).trans ((hr12 reg hne.1).trans (hkeep11 reg hne.2.2))))))))) hregs5
        have hr_eq : fpRHiFast rem D_r = rem.toNat / 2 ^ (64 * w - 16) + 1 := by unfold fpRHiFast; rw [hshift]
        have hr_tail1 := ((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
          (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
        have hr_tail2 : GuardedRunsLe regions s12 s19 _ _ := ((((((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
          (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
        refine ⟨s19, ((hr_pre.thenDo hr_tail1).thenDo hr_tail2).mono (by omega) (by omega), hpc19,
          hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans
            (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s))))))))))))), hregs19,
          by rw [hr19 .x12, hr18 .x12 (by decide), hr17 .x12 (by decide), hr16 .x12 (by decide), hr15 .x12 (by decide), hx12_14v],
          by rw [hr19 .x13, hx13_18, hr_eq]⟩

private theorem run_iv_sq_lp {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {q32 : Nat} (hq32_lt : q32 < 2 ^ 47) :
    ∀ (j acc : Nat) (s : State),
      acc + 2 ^ (j + 1) ≤ 2 ^ 24 →
      acc * acc ≤ q32 →
      q32 < (acc + 2 ^ (j + 1)) * (acc + 2 ^ (j + 1)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_sq_lp) →
      FPRegs elay.toFPLayout s →
      s.getReg .x14 = BitVec.ofNat 64 q32 →
      s.getReg .x15 = BitVec.ofNat 64 acc →
      s.getReg .x16 = BitVec.ofNat 64 (2 ^ j) →
      ∃ sf : State, GuardedRunsLe regions s sf (7 * (j + 1)) (7 * (j + 1)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2283) ∧
        sf.mem = s.mem ∧
        FPRegs elay.toFPLayout sf ∧
        sf.getReg .x15 = BitVec.ofNat 64 (Nat.sqrt q32) := by
  intro j
  induction j with
  | zero =>
    intro acc s hle hlo hhi hpc hregs hx14 hx15 hx16
    have ht_lt : acc + 1 < 2 ^ 24 := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx17_1, hr1⟩ := step_add_nat_ex (regions := regions) (idx := 2277) (by decide) hpc dec_2277 hx15 hx16 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_mul_nat_ex (regions := regions) (idx := 2278) (by decide) hpc1 dec_2278 hx17_1 hx17_1 (by decide)
    have hsq_lt64 : (acc + 1) * (acc + 1) < 2 ^ 64 := by nlinarith
    have hq_lt64 : q32 < 2 ^ 64 := lt_trans hq32_lt (by decide)
    have hult_iff : BitVec.ult (s2.getReg .x14) (s2.getReg .x28) = true ↔ q32 < (acc + 1) * (acc + 1) := by
      rw [hr2 .x14 (by decide), hr1 .x14 (by decide), hx14, hx28_2]
      simp only [pow_zero]
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hq_lt64, Nat.mod_eq_of_lt hsq_lt64]
    by_cases hlt : q32 < (acc + 1) * (acc + 1)
    · have hsqrt : acc = Nat.sqrt q32 :=
        le_antisymm (Nat.le_sqrt.mpr hlo) (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [pow_two] using hlt)))
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 2279) (target := lbl_iv_sq_skip) (by decide) hpc2 dec_2279
        (Or.inl ⟨hult_iff.mpr hlt, pc_branch_fwd (idx := 2279) (off := 8) (target := 2281) (by decide) (by decide)⟩)
      obtain ⟨s4, r4, hpc4, hm4, hx16_4, hr4⟩ := step_srli_nat_ex (idx := 2281) (sh := 1) (by decide) hpc3 dec_2281
        ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16))) rfl (by decide) (by decide) (by decide)
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bne_ex (idx := 2282) (target := 2283) (by decide) hpc4 dec_2282
        (Or.inr ⟨by rw [hx16_4, getReg_x0]; rfl, rfl⟩)
      have hregs5 : FPRegs elay.toFPLayout s5 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 reg).trans ((hr4 reg hne.1).trans ((hr3 reg).trans ((hr2 reg hne.2.2).trans (hr1 reg hne.2.1))))) hregs
      refine ⟨s5, (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega),
        hpc5, hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), hregs5,
        by rw [hr5 .x15, hr4 .x15 (by decide), hr3 .x15, hr2 .x15 (by decide), hr1 .x15 (by decide), hx15, hsqrt]⟩
    · have hge : (acc + 1) * (acc + 1) ≤ q32 := Nat.le_of_not_lt hlt
      have hsqrt : acc + 1 = Nat.sqrt q32 :=
        le_antisymm (Nat.le_sqrt.mpr hge) (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [pow_two, Nat.add_assoc] using hhi)))
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 2279) (target := 2280) (by decide) hpc2 dec_2279
        (Or.inr ⟨Bool.eq_false_iff.mpr (mt hult_iff.mp hlt), rfl⟩)
      obtain ⟨s4, r4, hpc4, hm4, hx15_4, hr4⟩ := step_addi_nat_ex (idx := 2280) (rd := .x15) (off := 0) (by decide) hpc3 dec_2280
        ((hr3 .x17).trans ((hr2 .x17 (by decide)).trans hx17_1)) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx15_4
      obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ := step_srli_nat_ex (idx := 2281) (sh := 1) (by decide) hpc4 dec_2281
        ((hr4 .x16 (by decide)).trans ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16))))
        rfl (by decide) (by decide) (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (idx := 2282) (target := 2283) (by decide) hpc5 dec_2282
        (Or.inr ⟨by rw [hx16_5, getReg_x0]; rfl, rfl⟩)
      have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr6 reg).trans ((hr5 reg hne.2.1).trans ((hr4 reg hne.1).trans ((hr3 reg).trans ((hr2 reg hne.2.2.2).trans (hr1 reg hne.2.2.1)))))) hregs
      refine ⟨s6, ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega),
        hpc6, hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hregs6,
        by rw [hr6 .x15, hr5 .x15 (by decide), hx15_4, show 2 ^ 0 = 1 by decide, hsqrt]⟩
  | succ j' ih =>
    intro acc s hle hlo hhi hpc hregs hx14 hx15 hx16
    have hpow_step : 2 ^ (j' + 1 + 1) = 2 ^ (j' + 1) + 2 ^ (j' + 1) := by rw [Nat.pow_succ]; omega
    have hpow_le24 : 2 ^ (j' + 1) ≤ 2 ^ 24 := by omega
    have hpow_j_lt64 : 2 ^ (j' + 1) < 2 ^ 64 := lt_of_le_of_lt hpow_le24 (by decide)
    have hacc_lt24 : acc < 2 ^ 24 := by nlinarith only [hlo, hq32_lt]
    have ht_lt25 : acc + 2 ^ (j' + 1) ≤ 2 ^ 25 := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx17_1, hr1⟩ := step_add_nat_ex (regions := regions) (idx := 2277) (by decide) hpc dec_2277 hx15 hx16 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_mul_nat_ex (regions := regions) (idx := 2278) (by decide) hpc1 dec_2278 hx17_1 hx17_1 (by decide)
    have hsq_lt64 : (acc + 2 ^ (j' + 1)) * (acc + 2 ^ (j' + 1)) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul ht_lt25 ht_lt25) (by decide)
    have hq_lt64 : q32 < 2 ^ 64 := lt_trans hq32_lt (by decide)
    have hult_iff : BitVec.ult (s2.getReg .x14) (s2.getReg .x28) = true ↔ q32 < (acc + 2 ^ (j' + 1)) * (acc + 2 ^ (j' + 1)) := by
      rw [hr2 .x14 (by decide), hr1 .x14 (by decide), hx14, hx28_2, BitVec.ult_iff_toNat_lt,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt64, Nat.mod_eq_of_lt hsq_lt64]
    have hdiv2_eq : 2 ^ (j' + 1) / 2 ^ 1 = 2 ^ j' := by rw [Nat.pow_succ, pow_one, Nat.mul_div_cancel _ (by decide)]
    have hdiv2_ne : BitVec.ofNat 64 (2 ^ j') ≠ 0#64 := by
      intro h0; have htn := congrArg BitVec.toNat h0
      have hlt64 : 2 ^ j' < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ j')) hpow_j_lt64
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, show (0#64).toNat = 0 from rfl] at htn
      have hpos : 0 < 2 ^ j' := by positivity
      omega
    by_cases hlt : q32 < (acc + 2 ^ (j' + 1)) * (acc + 2 ^ (j' + 1))
    · obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 2279) (target := lbl_iv_sq_skip) (by decide) hpc2 dec_2279
        (Or.inl ⟨hult_iff.mpr hlt, pc_branch_fwd (idx := 2279) (off := 8) (target := 2281) (by decide) (by decide)⟩)
      obtain ⟨s4, r4, hpc4, hm4, hx16_4, hr4⟩ := step_srli_nat_ex (idx := 2281) (sh := 1) (by decide) hpc3 dec_2281
        ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16))) rfl (by decide) hpow_j_lt64 (by decide)
      rw [hdiv2_eq] at hx16_4
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bne_ex (idx := 2282) (target := lbl_iv_sq_lp) (by decide) hpc4 dec_2282
        (Or.inl ⟨by rw [hx16_4, getReg_x0]; exact hdiv2_ne, pc_branch_bwd (idx := 2282) (off := 8172) (target := 2277) (by decide) (by decide) (by decide) (by decide)⟩)
      have hregs5 : FPRegs elay.toFPLayout s5 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 reg).trans ((hr4 reg hne.1).trans ((hr3 reg).trans ((hr2 reg hne.2.2).trans (hr1 reg hne.2.1))))) hregs
      obtain ⟨sf, rf, hpcf, hmf, hregsf, hxf15⟩ := ih acc s5 (by omega) hlo hlt hpc5 hregs5
        ((hr5 .x14).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14)))))
        ((hr5 .x15).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15)))))
        ((hr5 .x16).trans hx16_4)
      have hr_step := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
      exact ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hregsf, hxf15⟩
    · have hge : (acc + 2 ^ (j' + 1)) * (acc + 2 ^ (j' + 1)) ≤ q32 := Nat.le_of_not_lt hlt
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 2279) (target := 2280) (by decide) hpc2 dec_2279
        (Or.inr ⟨Bool.eq_false_iff.mpr (mt hult_iff.mp hlt), rfl⟩)
      obtain ⟨s4, r4, hpc4, hm4, hx15_4, hr4⟩ := step_addi_nat_ex (idx := 2280) (rd := .x15) (off := 0) (by decide) hpc3 dec_2280
        ((hr3 .x17).trans ((hr2 .x17 (by decide)).trans hx17_1)) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx15_4
      obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ := step_srli_nat_ex (idx := 2281) (sh := 1) (by decide) hpc4 dec_2281
        ((hr4 .x16 (by decide)).trans ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16))))
        rfl (by decide) hpow_j_lt64 (by decide)
      rw [hdiv2_eq] at hx16_5
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (idx := 2282) (target := lbl_iv_sq_lp) (by decide) hpc5 dec_2282
        (Or.inl ⟨by rw [hx16_5, getReg_x0]; exact hdiv2_ne, pc_branch_bwd (idx := 2282) (off := 8172) (target := 2277) (by decide) (by decide) (by decide) (by decide)⟩)
      have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr6 reg).trans ((hr5 reg hne.2.1).trans ((hr4 reg hne.1).trans ((hr3 reg).trans ((hr2 reg hne.2.2.2).trans (hr1 reg hne.2.2.1)))))) hregs
      obtain ⟨sf, rf, hpcf, hmf, hregsf, hxf15⟩ := ih (acc + 2 ^ (j' + 1)) s6 (by omega) hge (by simpa [hpow_step, Nat.add_assoc] using hhi) hpc6 hregs6
        ((hr6 .x14).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14))))))
        ((hr6 .x15).trans ((hr5 .x15 (by decide)).trans hx15_4))
        ((hr6 .x16).trans hx16_5)
      have hr_step := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
      exact ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), hregsf, hxf15⟩

/-- Part 2a of `en128_fresh` (`2222..2291 → 2292`): computes 3-limb `slot 15 = fpRad64Fast rem D_r` in `≤ 250 + 6 * FP_L_W` cycles! -/
private theorem run_en128_rad64_fast {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {rem D_r : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hD_lt : D_r < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_iv))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hD_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r) :
    ∃ sf : State, GuardedRunsLe regions s sf (250 + 6 * FP_L_W) (250 + 6 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2292) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 15) 3 = fpRad64Fast rem D_r := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have hs15_3 : BufOk regions (elay.slot 15) 3 true :=
    (elay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)
  have hs15_w0 := hs15_3.word (show 0 < 3 by decide)
  have hs15_w1 := hs15_3.word (show 1 < 3 by decide)
  have hs15_w2 := hs15_3.word (show 2 < 3 by decide)
  -- 2222..2232: x10 = dAddr(a+r), x11 = remAddr(r+1), x6 = FP_L_W - 1
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2222) (addr := elay.sb + 240) (by decide) hpc dec_2222
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2223) (addr := elay.eb + 24) (by decide) hpc1 dec_2223
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_2, rdW_of_mem_eq hm1, hcur]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2224) (addr := elay.eb + 8) (by decide) hpc2 dec_2224
    (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_add_nat_ex (idx := 2225) (by decide) hpc3 dec_2225
    (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.ha]) ((hr3 .x6 (by decide)).trans hx6_2v) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_mul_nat_ex (idx := 2226) (by decide) hpc4 dec_2226 hx10_4
    ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (idx := 2227) (by decide) hpc5 dec_2227
    ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans ((hr3 .x23 (by decide)).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans hregs.hx23)))))
    hx10_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_addi_nat_ex (idx := 2228) (rd := .x11) (off := 1) (by decide) hpc6 dec_2228
    ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2v)))) (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_mul_nat_ex (idx := 2229) (by decide) hpc7 dec_2229 hx11_7
    ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans
      ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))))) (by decide)
  have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
      ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v))))))
  obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_ld_ex (idx := 2230) (addr := elay.eb + 96) (by decide) hpc8 dec_2230
    (by rw [hx5_8, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)]) he96.1 he96.2.1 he96.2.2 (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (idx := 2231) (by decide) hpc9 dec_2231
    (by rw [hx7_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))), hptrs.hprem])
    ((hr9 .x11 (by decide)).trans hx11_8) (by decide)
  have hregs10 : FPRegs elay.toFPLayout s10 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr10 reg hne.2.2.2.2).trans ((hr9 reg hne.2.2.1).trans ((hr8 reg hne.2.2.2.2).trans ((hr7 reg hne.2.2.2.2).trans
      ((hr6 reg hne.2.2.2.1).trans ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans
        ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))))))) hregs
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_addi_neg1_ex (idx := 2232) (by decide) hpc10 dec_2232 hregs10.hx9 (by decide) (by decide) (by decide)
  have hm11_s : s11.mem = s.mem := hm11.trans (hm10.trans hm9_s)
  have hregs11 : FPRegs elay.toFPLayout s11 := FPRegs.of_sregs (fun reg hmem => hr11 reg (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs10
  have hw_le := fpTopLimb_lt hD_ge hD_lt
  have hw_sub : fpTopLimb D_r + (FP_L_W - 1 - fpTopLimb D_r) = FP_L_W - 1 := by
    have : fpTopLimb D_r ≤ FP_L_W - 1 := by omega
    omega
  -- 2233..2238: iv_scan
  obtain ⟨s12, r12, hpc12, hm12, hregs12, _, hx7_12, _, hx11_12, hx12_12, hx28_12⟩ :=
    run_iv_scan elay hrq hab hD_ge hD_lt (FP_L_W - 1 - fpTopLimb D_r) s11 (by rw [hw_sub]; decide) hpc11 hregs11
      (by rw [hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hx10_6]; rfl)
      (by rw [hr11 .x11 (by decide), hx11_10]; rfl)
      (by rw [hx6_11, hw_sub])
      (by rw [getS_of_mem_eq hm11_s, hD_mem])
  -- 2239..2269: iv_norm
  obtain ⟨s13, r13, hpc13, hm13, hregs13, hx12_13, hx13_13⟩ :=
    run_iv_norm elay hrq hab hq_le hD_ge hD_lt hrem_pos hrem_lt hpc12 hregs12 hx7_12 hx11_12 hx12_12 hx28_12
      (by rw [getS_of_mem_eq (hm12.trans hm11_s), hD_mem]) (by rw [getS_of_mem_eq (hm12.trans hm11_s), hrem_mem])
  have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
  -- 2270..2276: lbl_iv_div
  have hd_bnds := fpDLoFast_bounds hD_ge
  have hfast := fpFast_range_bounds hD_ge hrem_pos hrem_lt
  obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_slli_nat_ex (idx := 2270) (sh := 16) (by decide) hpc13 dec_2270 hx13_13 rfl (by decide) (by omega) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx14_15, hr15⟩ := step_divu_nat_ex (idx := 2271) (by decide) hpc14 dec_2271 hx13_14 ((hr14 .x12 (by decide)).trans hx12_13)
    (by omega) (by omega) (by omega) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx14_16, hr16⟩ := step_addi_nat_ex (idx := 2272) (rd := .x14) (off := 1) (by decide) hpc15 dec_2272 hx14_15 (by decide) (by decide) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx14_17, hr17⟩ := step_slli_nat_ex (idx := 2273) (sh := 16) (by decide) hpc16 dec_2273 hx14_16 rfl (by decide)
    (by unfold fpQ16Fast at hfast; omega) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx15_18, hr18⟩ := step_li_nat_ex (idx := 2274) (rd := .x15) (rd_nat := 0) (by decide) hpc17 dec_2274 (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx16_19, hr19⟩ := step_li_nat_ex (idx := 2275) (rd := .x16) (rd_nat := 1) (by decide) hpc18 dec_2275 (by decide) (by decide) (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx16_20, hr20⟩ := step_slli_nat_ex (idx := 2276) (sh := 23) (by decide) hpc19 dec_2276 hx16_19 rfl (by decide) (by decide) (by decide)
  have hregs20 : FPRegs elay.toFPLayout s20 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr20 reg hne.2.2.2).trans ((hr19 reg hne.2.2.2).trans ((hr18 reg hne.2.2.1).trans ((hr17 reg hne.2.1).trans
      ((hr16 reg hne.2.1).trans ((hr15 reg hne.2.1).trans (hr14 reg hne.1))))))) hregs13
  have hm20_s : s20.mem = s.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_s))))))
  -- 2277..2282: 24-step binary isqrt64
  obtain ⟨s21, r21, hpc21, hm21, hregs21, hx15_21⟩ := run_iv_sq_lp elay (q32 := fpQ32Fast rem D_r) hfast.2.2.1 23 0 s20
    (by decide) (by omega) (by have := hfast.2.2.1; omega) hpc20 hregs20
    ((hr20 .x14 (by decide)).trans ((hr19 .x14 (by decide)).trans ((hr18 .x14 (by decide)).trans hx14_17)))
    ((hr20 .x15 (by decide)).trans ((hr19 .x15 (by decide)).trans hx15_18))
    (by simpa using hx16_20)
  -- 2283..2291: rad16 := sqrt + 1; store rad64Fast = rad16 << 48 into slot 15 (3 limbs)
  obtain ⟨s22, r22, hpc22, hm22, hx15_22, hr22⟩ := step_addi_nat_ex (idx := 2283) (rd := .x15) (off := 1) (by decide) hpc21 dec_2283 hx15_21 (by decide) (by decide) (by decide)
  have hregs22 : FPRegs elay.toFPLayout s22 := FPRegs.of_sregs (fun reg hmem => hr22 reg (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs21
  obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2284) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc22 hregs22.hx18 hregs22.hx22 dec_2284 dec_2285 dec_2286
  have hx15_23 : s23.getReg .x15 = BitVec.ofNat 64 (fpRad16Fast rem D_r) := (hr23 .x15 (by decide)).trans hx15_22
  have hrad16_lt64 : fpRad16Fast rem D_r < 2 ^ 64 := lt_of_le_of_lt hfast.2.2.2.1 (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx28_24, hr24⟩ := step_slli_mod_ex (idx := 2287) (sh := 48) (by decide) hpc23 dec_2287 hx15_23 rfl (by decide) hrad16_lt64 (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx29_25, hr25⟩ := step_srli_nat_ex (idx := 2288) (sh := 16) (by decide) hpc24 dec_2288
    ((hr24 .x15 (by decide)).trans hx15_23) rfl (by decide) hrad16_lt64 (by decide)
  have hx10_25 : s25.getReg .x10 = BitVec.ofNat 64 (elay.slot 15) := (hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans hx10_23)
  obtain ⟨s26, r26, hpc26, hwr26, hfr26, hr26⟩ := step_sd_ex (idx := 2289) (addr := elay.slot 15) (by decide) hpc25 dec_2289
    (by rw [hx10_25, sext12_zero, BitVec.add_zero]) hs15_w0.1 hs15_w0.2.1 hs15_w0.2.2
  obtain ⟨s27, r27, hpc27, hwr27, hfr27, hr27⟩ := step_sd_ex (idx := 2290) (addr := elay.slot 15 + 8) (by decide) hpc26 dec_2290
    (by rw [(hr26 .x10).trans hx10_25, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hs15_w1.1 hs15_w1.2.1 hs15_w1.2.2
  obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (idx := 2291) (addr := elay.slot 15 + 16) (by decide) hpc27 dec_2291
    (by rw [(hr27 .x10).trans ((hr26 .x10).trans hx10_25), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hs15_w2.1 hs15_w2.2.1 hs15_w2.2.2
  have hregs28 : FPRegs elay.toFPLayout s28 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr28 reg).trans ((hr27 reg).trans ((hr26 reg).trans ((hr25 reg hne.2.2).trans ((hr24 reg hne.2.1).trans (hr23 reg hne.1)))))) hregs22
  have hm25_s : s25.mem = s.mem := hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans hm20_s))))
  have hmem28_s : MemExcept s s28 (EnumScratchMod elay) := fun addr ha hnot => by
    have hne : addr ≠ elay.slot 15 ∧ addr ≠ elay.slot 15 + 8 ∧ addr ≠ elay.slot 15 + 16 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro heq; apply hnot; unfold EnumScratchMod InRange; exact Or.inr (Or.inr (Or.inr ⟨by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at heq ⊢; omega, by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at heq ⊢; omega⟩)))
    rw [hfr28 addr ha hne.2.2, hfr27 addr ha hne.2.1, hfr26 addr ha hne.1, rdW_of_mem_eq hm25_s]
  have hs15_val : getS s28 (elay.slot 15) 3 = fpRad64Fast rem D_r := by
    have hlt15 := hs15_3.lt_pow64
    have hw0 : rdW s28 (elay.slot 15) = BitVec.ofNat 64 ((fpRad16Fast rem D_r * 2 ^ 48) % 2 ^ 64) := by
      rw [hfr28 _ (by omega) (by omega), hfr27 _ (by omega) (by omega), hwr26, hr25 .x28 (by decide), hx28_24]
    have hw1 : rdW s28 (elay.slot 15 + 8) = BitVec.ofNat 64 (fpRad16Fast rem D_r / 2 ^ 16) := by
      rw [hfr28 _ (by omega) (by omega), hwr27, hr26 .x29, hx29_25]
    have hw2 : rdW s28 (elay.slot 15 + 16) = 0#64 := by rw [hwr28, hr27 .x0, hr26 .x0, getReg_x0]
    have hU : getU s28 (elay.slot 15) 3 = fpRad16Fast rem D_r * 2 ^ 48 := by
      unfold getU
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        mul_zero, add_zero, pow_zero, Nat.mul_one]
      rw [hw0, hw1, show elay.slot 15 + 8 * 2 = elay.slot 15 + 16 by omega, hw2]
      simp only [BitVec.toNat_ofNat, Nat.mod_mod, Nat.zero_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrad16_lt64), zero_mul, add_zero]
      have hdm := Nat.div_add_mod (fpRad16Fast rem D_r) (2 ^ 16)
      have hmod16 : (fpRad16Fast rem D_r * 2 ^ 48) % 2 ^ 64 = (fpRad16Fast rem D_r % 2 ^ 16) * 2 ^ 48 := by
        rw [show (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 by decide, Nat.mul_mod_mul_right]
      rw [hmod16]; nlinarith only [hdm]
    unfold getS; rw [hU]
    have hlt191 : fpRad16Fast rem D_r * 2 ^ 48 < 2 ^ (64 * 3 - 1) := by have := hfast.2.2.2.1; omega
    rw [if_pos hlt191]; unfold fpRad64Fast; push_cast; rfl
  have hr_p1 := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
    ((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11))
  have hr_p2 := (r12.thenDo r13).thenDo (((((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo
    (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
    (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20))
  have hr_p3 := (r21.thenDo (GuardedRunsLe.of_exact r22)).thenDo
    (((((r23.thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
      (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28))
  exact ⟨s28, ((hr_p1.thenDo hr_p2).thenDo hr_p3).mono (by omega) (by omega), hpc28, hregs28, hmem28_s, hs15_val⟩

/-! ## Section 4: `run_en128_iv_fast` (`2222..2351 → 2352`) -/

/-- Part 2 of `en128_fresh` (`2222..2351 → 2352`): computes `hiArr[r] = fpHiFast` & `xArr[r] = fpLoFast`
as 2-limb signed `int128` entries in `≤ cyEn128FreshIv` (`1,164`) cycles! -/
theorem run_en128_iv_fast {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {rem D_r sj : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hD_lt : D_r < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r)
    (hsj64_bnd : |fpSj64 FP_P sj| < 2 ^ 189)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_iv))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hD_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEn128FreshIv cyEn128FreshIv ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨
        InRange addr (elay.hiAddr r) (elay.hiAddr r + 16) ∨
        InRange addr (elay.xAddr r) (elay.xAddr r + 16)) ∧
      getS sf (elay.hiAddr r) 2 = fpHiFast FP_P D_r rem sj ∧
      getS sf (elay.xAddr r) 2 = fpLoFast FP_P D_r rem sj := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hta3_ok : BufOk regions (elay.slot 0) 3 true :=
    (elay.slot_ok (idx := 0) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)
  have htse3_ok : BufOk regions (elay.slot 14) 3 true :=
    (elay.slot_ok (idx := 14) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)
  have htsf3_ok : BufOk regions (elay.slot 15) 3 true :=
    (elay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)
  have htone3_ok : BufOk regions (elay.slot 20) 3 false :=
    ((elay.slot_ok (idx := 20) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)).toRead
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hsj3_ok : BufOk regions (elay.sjAddr r + 504) 3 false := by
    have h := (hsj_ok.sub (off := 63) (n := 3) (by decide)).toRead
    simpa [show 8 * 63 = 504 by decide] using h
  have hhi_ok := elay.hiAddr_ok (r := r) (by omega)
  have hx_ok := elay.xAddr_ok (r := r) (by omega)
  have hhi_w0 := hhi_ok.word (show 0 < 2 by decide)
  have hhi_w1 := hhi_ok.word (show 1 < 2 by decide)
  have hx_w0 := hx_ok.word (show 0 < 2 by decide)
  have hx_w1 := hx_ok.word (show 1 < 2 by decide)
  have hta_w1 := hta3_ok.toRead.word (show 1 < 3 by decide)
  have hta_w2 := hta3_ok.toRead.word (show 2 < 3 by decide)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q ≤ elay.hiBase ∧
      elay.hiBase + 16 * FP_MAX_Q ≤ elay.sjBase := by
    refine ⟨rfl, ?_, ?_⟩
    · simp only [EnumLayout.hiBase, EnumLayout.bestXBase]; omega
    · simp only [EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase]; omega
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  have hfast := fpFast_range_bounds hD_ge hrem_pos hrem_lt
  have hrad_nn : 0 ≤ fpRad64Fast rem D_r := by unfold fpRad64Fast fpRad16Fast; positivity
  -- Step 1: run_en128_rad64_fast (2222..2291 -> 2292)
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, htsf1⟩ :=
    run_en128_rad64_fast elay hrq hab hq_le hD_ge hD_lt hrem_pos hrem_lt hpc hregs hptrs hcur hrem_mem hD_mem
  clear hD_lt
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem1.mono fun _ h => Or.inl h)
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hsj1 : getS s1 (elay.sjAddr r) FP_L_W = sj := by
    rw [hmem1.getS_eq hsj_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
      rcases h with h|h|h|h <;> omega), hsj_mem]
  have htone1 : getS s1 (elay.slot 20) 3 = 1 := by
    have h1 : getS s1 (elay.slot 20) FP_L_W = 1 :=
      (hmem1.getS_eq (elay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h; rcases h with h|h|h|h <;> omega)).trans htone
    exact getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (by rw [h1]; decide) (by rw [h1]; decide) |>.trans h1
  -- Step 2: 2292..2308: bi_copy(slot 14, sjAddr r + 504, 3); bi_neg(slot 14, slot 14, 3)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (idx := 2292) (addr := elay.sb + 240) (by decide) hpc1 dec_2292
    (by rw [hregs1.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_2.trans hptrs1.heb
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 2293) (addr := elay.eb + 24) (by decide) hpc2 dec_2293
    (by rw [hx5_2v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 2294) (by decide) hpc3 dec_2294
    (by rw [hx6_3, rdW_of_mem_eq hm2, hcur1]) ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hregs1.hx18)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (idx := 2295) (addr := elay.eb + 120) (by decide) hpc4 dec_2295
    (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2v), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_add_nat_ex (idx := 2296) (by decide) hpc5 dec_2296
    (by rw [hx11_5, rdW_of_mem_eq (hm4.trans (hm3.trans hm2)), hptrs1.hpsj]) ((hr5 .x6 (by decide)).trans hx6_4) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_addi_nat_ex (idx := 2297) (rd := .x11) (off := 504) (by decide) hpc6 dec_2297 hx11_6 (by decide) (by decide) (by decide)
  have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 reg hne.2.2).trans ((hr6 reg hne.2.2).trans ((hr5 reg hne.2.2).trans ((hr4 reg hne.2.1).trans ((hr3 reg hne.2.1).trans (hr2 reg hne.1)))))) hregs1
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2298) (slot := 14) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2298 dec_2299 dec_2300
  obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (idx := 2301) (rd := .x12) (rd_nat := 3) (by decide) hpc8 dec_2301 (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (idx := 2302) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc9 dec_2302
    (pc_jal_bwd (idx := 2302) (off := 2088340) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm10_1 : s10.mem = s1.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2)))))))
  have hregs10 : FPRegs elay.toFPLayout s10 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr10 reg hne.1).trans ((hr9 reg hne.2.2).trans (hr8 reg hne.2.1))) hregs7
  obtain ⟨s11, r11, hpc11, hreg11, hmem11, hcp11, _⟩ := run_bi_copy htse3_ok hsj3_ok
    (Or.inr (Or.inl (by simp only [EnumLayout.sjAddr, FPLayout.slot] at hge_eb hord ⊢; omega)))
    (by decide) (by omega) hpc10 hx1_10
    ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))
    (by rw [hr10 .x11 (by decide), hr9 .x11 (by decide), hr8 .x11 (by decide), hx11_7]; rfl)
    ((hr10 .x12 (by decide)).trans hx12_9)
  have htse_11 : getS s11 (elay.slot 14) 3 = fpSj64 FP_P sj := by
    have hexp : 64 * 63 = FP_P - 64 := by decide
    have h189_le : (2 : Int) ^ 189 ≤ (2 : Int) ^ (64 * 3 - 1) := pow_le_pow_right₀ (by decide) (by decide)
    have hlo : -(2 : Int) ^ 189 < sj / (2 : Int) ^ (64 * 63) := by
      rw [hexp]; exact (abs_lt.mp hsj64_bnd).1
    have hhi : sj / (2 : Int) ^ (64 * 63) < (2 : Int) ^ 189 := by
      rw [hexp]; exact (abs_lt.mp hsj64_bnd).2
    have h1 := getS_slice_ediv (s := s10) (s' := s11) (dst := elay.slot 14) (src := elay.sjAddr r)
      (shift := 63) (L := FP_L_W) (Ld := 3) (by decide) (by decide)
      (by intro j hj; simpa [show 8 * 63 = 504 by decide] using rdW_eq_of_getU_eq hcp11 j hj)
      (by rw [getS_of_mem_eq hm10_1, hsj1]; linarith only [hlo, h189_le])
      (by rw [getS_of_mem_eq hm10_1, hsj1]; linarith only [hhi, h189_le])
    rw [h1, getS_of_mem_eq hm10_1, hsj1, hexp]; rfl
  have hregs11 := fpRegs_of_leaf_fr hreg11 hregs10
  obtain ⟨s12, r12, hpc12, hm12, hx10_12, hr12⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2303) (slot := 14) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc11 hregs11.hx18 hregs11.hx22 dec_2303 dec_2304 dec_2305
  obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_addi_nat_ex (idx := 2306) (rd := .x11) (off := 0) (by decide) hpc12 dec_2306 hx10_12 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_13
  obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_li_nat_ex (idx := 2307) (rd := .x12) (rd_nat := 3) (by decide) hpc13 dec_2307 (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (idx := 2308) (target := lbl_bi_neg) (rd := .x1) (by decide) hpc14 dec_2308
    (pc_jal_bwd (idx := 2308) (off := 2088396) (target := 119) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm15_11 : s15.mem = s11.mem := hm15.trans (hm14.trans (hm13.trans hm12))
  have hregs15 : FPRegs elay.toFPLayout s15 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr15 reg hne.1).trans ((hr14 reg hne.2.2.2).trans ((hr13 reg hne.2.2.1).trans (hr12 reg hne.2.1)))) hregs11
  obtain ⟨s16, r16, hpc16, hreg16, hmem16, hneg16⟩ := run_bi_neg htse3_ok htse3_ok.toRead (Or.inl rfl)
    (by decide) (by omega) hpc15 hx1_15
    ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans hx10_12)))
    ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans hx11_13))
    ((hr15 .x12 (by decide)).trans hx12_14)
  have htse_16 : getS s16 (elay.slot 14) 3 = -fpSj64 FP_P sj := by
    have h189_lt : (2 : Int) ^ 189 < (2 : Int) ^ (64 * 3 - 1) := pow_lt_pow_right₀ (by decide) (by decide)
    have h1 := getS_neg_eq (by decide) hneg16 (by rw [getS_of_mem_eq hm15_11, htse_11]; have := (abs_lt.mp hsj64_bnd).1; linarith only [this, h189_lt])
    rw [h1, getS_of_mem_eq hm15_11, htse_11]
  have hregs16 := fpRegs_of_leaf_fr hreg16 hregs15
  have hmem16_1 : MemExcept s1 s16 (fun addr => InRange addr (elay.slot 14) (elay.slot 14 + 24)) :=
    ((MemExcept.of_mem_eq hm10_1 _).trans (MemExcept.of_memOnlyIn_range hmem11)).trans
      ((MemExcept.of_mem_eq hm15_11 _).trans (MemExcept.of_memOnlyIn_range hmem16))
  have hmem16_s : MemExcept s s16 (EnumScratchMod elay) :=
    hmem1.trans (hmem16_1.mono fun addr h => Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
      by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩)))
  have htsf_16 : getS s16 (elay.slot 15) 3 = fpRad64Fast rem D_r :=
    (hmem16_1.getS_eq htsf3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htsf1
  have hptrs16 : EnumPtrs elay a b s16 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem16_s.mono fun _ h => Or.inl h)
  have hcur16 : rdW s16 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem16_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  -- Step 3: 2309..2326: bi_add(slot 0, slot 14, slot 15, 3); store words 1..2 into hiAddr r
  obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_addi_nat_ex (idx := 2309) (rd := .x10) (off := 0) (by decide) hpc16 dec_2309 hregs16.hx22 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_17
  obtain ⟨s18, r18, hpc18, hm18, hx11_18, hr18⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2310) (slot := 14) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc17 ((hr17 .x18 (by decide)).trans hregs16.hx18) ((hr17 .x22 (by decide)).trans hregs16.hx22)
    dec_2310 dec_2311 dec_2312
  obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2313) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc18
    ((hr18 .x18 (by decide)).trans ((hr17 .x18 (by decide)).trans hregs16.hx18))
    ((hr18 .x22 (by decide)).trans ((hr17 .x22 (by decide)).trans hregs16.hx22)) dec_2313 dec_2314 dec_2315
  obtain ⟨s20, r20, hpc20, hm20, hx13_20, hr20⟩ := step_li_nat_ex (idx := 2316) (rd := .x13) (rd_nat := 3) (by decide) hpc19 dec_2316 (by decide) (by decide) (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx1_21, hr21⟩ := step_jal_ex (idx := 2317) (target := lbl_bi_add) (rd := .x1) (by decide) hpc20 dec_2317
    (pc_jal_bwd (idx := 2317) (off := 2088416) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm21_16 : s21.mem = s16.mem := hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))
  have hregs21 : FPRegs elay.toFPLayout s21 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr21 reg hne.1).trans ((hr20 reg hne.2.2.2.2).trans ((hr19 reg hne.2.2.2.1).trans ((hr18 reg hne.2.2.1).trans (hr17 reg hne.2.1))))) hregs16
  obtain ⟨s22, r22, hpc22, hreg22, hmem22, hadd22⟩ := run_bi_add hta3_ok htse3_ok.toRead htsf3_ok.toRead
    (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W]))) (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W])))
    (by decide) (by omega) hpc21 hx1_21
    (by rw [hr21 .x10 (by decide), hr20 .x10 (by decide), hr19 .x10 (by decide), hr18 .x10 (by decide), hx10_17]; rfl)
    ((hr21 .x11 (by decide)).trans ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans hx11_18)))
    ((hr21 .x12 (by decide)).trans ((hr20 .x12 (by decide)).trans hx12_19))
    ((hr21 .x13 (by decide)).trans hx13_20)
  have h190_lt_191 : (2 : Int) ^ 190 + 2 < (2 : Int) ^ (64 * 3 - 1) := by
    have h2 : (2 : Int) ^ (64 * 3 - 1) = (2 : Int) ^ 190 + (2 : Int) ^ 190 := by
      rw [show (64 * 3 - 1 : Nat) = 190 + 1 by decide, pow_succ]; ring
    have hpos : (2 : Int) < (2 : Int) ^ 190 := by
      have : (2 : Int) ^ 1 < (2 : Int) ^ 190 := pow_lt_pow_right₀ (by decide) (by decide)
      simpa using this
    linarith only [h2, hpos]
  have hhi_sum_bnd : -(2 ^ 190 : Int) < -fpSj64 FP_P sj + fpRad64Fast rem D_r ∧
      -fpSj64 FP_P sj + fpRad64Fast rem D_r < 2 ^ 190 := by
    have h1 := abs_lt.mp hsj64_bnd; have h2 := hfast.2.2.2.2
    have hpow : (2 : Int) ^ 189 + (2 : Int) ^ 73 ≤ (2 : Int) ^ 190 := by
      have h73 : (2 : Int) ^ 73 ≤ (2 : Int) ^ 189 := pow_le_pow_right₀ (by decide) (by decide)
      have h190 : (2 : Int) ^ 190 = (2 : Int) ^ 189 + (2 : Int) ^ 189 := by rw [show (190 : Nat) = 189 + 1 by decide, pow_succ]; ring
      linarith only [h73, h190]
    constructor <;> linarith only [h1.1, h1.2, h2, hrad_nn, hpow]
  have hta_22 : getS s22 (elay.slot 0) 3 = -fpSj64 FP_P sj + fpRad64Fast rem D_r := by
    have h1 := getS_add_of_bi_add (by decide) hadd22
      (by rw [getS_of_mem_eq hm21_16, htse_16, getS_of_mem_eq hm21_16, htsf_16]; linarith only [hhi_sum_bnd.1, h190_lt_191])
      (by rw [getS_of_mem_eq hm21_16, htse_16, getS_of_mem_eq hm21_16, htsf_16]; linarith only [hhi_sum_bnd.2, h190_lt_191])
    rw [h1, getS_of_mem_eq hm21_16, htse_16, getS_of_mem_eq hm21_16, htsf_16]
  have hregs22 := fpRegs_of_leaf_fr hreg22 hregs21
  have hmem22_16 : MemExcept s16 s22 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 24)) :=
    (MemExcept.of_mem_eq hm21_16 _).trans (MemExcept.of_memOnlyIn_range hmem22)
  have hmem22_s : MemExcept s s22 (EnumScratchMod elay) :=
    hmem16_s.trans (hmem22_16.mono fun addr h => Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
      by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩)))
  have hptrs22 : EnumPtrs elay a b s22 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem22_s.mono fun _ h => Or.inl h)
  have hcur22 : rdW s22 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem22_16 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by unfold InRange at h; simp [FPLayout.slot] at h hge_eb; omega), hcur16]
  obtain ⟨s23, r23, hpc23, hm23, hx28_23, hr23⟩ := step_ld_ex (idx := 2318) (addr := elay.slot 0 + 8) (by decide) hpc22 dec_2318
    (by rw [hregs22.hx22, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hta_w1.1 hta_w1.2.1 hta_w1.2.2 (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx29_24, hr24⟩ := step_ld_ex (idx := 2319) (addr := elay.slot 0 + 16) (by decide) hpc23 dec_2319
    (by rw [(hr23 .x22 (by decide)).trans hregs22.hx22, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hta_w2.1 hta_w2.2.1 hta_w2.2.2 (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx5_25, hr25⟩ := step_ld_ex (idx := 2320) (addr := elay.sb + 240) (by decide) hpc24 dec_2320
    (by rw [(hr24 .x21 (by decide)).trans ((hr23 .x21 (by decide)).trans hregs22.hx21),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_25v : s25.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_25, rdW_of_mem_eq (hm24.trans hm23), hptrs22.heb]
  obtain ⟨s26, r26, hpc26, hm26, hx6_26, hr26⟩ := step_ld_ex (idx := 2321) (addr := elay.eb + 24) (by decide) hpc25 dec_2321
    (by rw [hx5_25v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_slli4_nat_ex (idx := 2322) (by decide) hpc26 dec_2322
    (by rw [hx6_26, rdW_of_mem_eq (hm25.trans (hm24.trans hm23)), hcur22]) (by omega) (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx7_28, hr28⟩ := step_ld_ex (idx := 2323) (addr := elay.eb + 80) (by decide) hpc27 dec_2323
    (by rw [(hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans hx5_25v), show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_add_nat_ex (idx := 2324) (by decide) hpc28 dec_2324
    (by rw [hx7_28, rdW_of_mem_eq (hm27.trans (hm26.trans (hm25.trans (hm24.trans hm23)))), hptrs22.hphi])
    ((hr28 .x6 (by decide)).trans hx6_27) (by decide)
  obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (idx := 2325) (addr := elay.hiAddr r) (by decide) hpc29 dec_2325
    (by rw [hx7_29, sext12_zero, BitVec.add_zero]; rfl) hhi_w0.1 hhi_w0.2.1 hhi_w0.2.2
  obtain ⟨s31, r31, hpc31, hwr31, hfr31, hr31⟩ := step_sd_ex (idx := 2326) (addr := elay.hiAddr r + 8) (by decide) hpc30 dec_2326
    (by rw [(hr30 .x7).trans hx7_29, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hhi_w1.1 hhi_w1.2.1 hhi_w1.2.2
  have hm29_22 : s29.mem = s22.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans hm23)))))
  have hregs31 : FPRegs elay.toFPLayout s31 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr31 reg).trans ((hr30 reg).trans ((hr29 reg hne.2.2.1).trans ((hr28 reg hne.2.2.1).trans ((hr27 reg hne.2.1).trans
      ((hr26 reg hne.2.1).trans ((hr25 reg hne.1).trans ((hr24 reg hne.2.2.2.2).trans (hr23 reg hne.2.2.2.1))))))))) hregs22
  have hmem31_22 : MemExcept s22 s31 (fun addr => InRange addr (elay.hiAddr r) (elay.hiAddr r + 16)) := fun addr ha hnot => by
    rw [hfr31 addr ha (fun heq => hnot ⟨by omega, by omega⟩), hfr30 addr ha (fun heq => hnot ⟨by omega, by omega⟩), rdW_of_mem_eq hm29_22]
  have hhi_31 : getS s31 (elay.hiAddr r) 2 = fpHiFast FP_P D_r rem sj := by
    have hdiv_bnd : -(2 ^ 127 : Int) ≤ getS s22 (elay.slot 0) 3 / (2 : Int) ^ 64 ∧
        getS s22 (elay.slot 0) 3 / (2 : Int) ^ 64 < 2 ^ 127 := by
      rw [hta_22]
      have h64_pos : (0 : Int) < (2 : Int) ^ 64 := by decide
      have hprod : (2 : Int) ^ 64 * (2 : Int) ^ 127 = (2 : Int) ^ 191 := by rw [← pow_add]
      have h190_191 : (2 : Int) ^ 190 < (2 : Int) ^ 191 := pow_lt_pow_right₀ (by decide) (by decide)
      refine ⟨Int.le_ediv_of_mul_le h64_pos ?_, Int.ediv_lt_of_lt_mul h64_pos ?_⟩
      · have : -((2 : Int) ^ 127) * (2 : Int) ^ 64 = -((2 : Int) ^ 191) := by linarith only [hprod]
        linarith only [hhi_sum_bnd.1, h190_191, this]
      · linarith only [hhi_sum_bnd.2, h190_191, hprod]
    have h1 := getS_word12_eq_ediv64 (s := s22) (s' := s31) (dst := elay.hiAddr r) (src := elay.slot 0)
      (by rw [hfr31 _ (by have := hhi_ok.lt_pow64; omega) (by omega), hwr30,
              hr29 .x28 (by decide), hr28 .x28 (by decide), hr27 .x28 (by decide), hr26 .x28 (by decide), hr25 .x28 (by decide), hr24 .x28 (by decide), hx28_23])
      (by rw [hwr31, hr30 .x29, hr29 .x29 (by decide), hr28 .x29 (by decide), hr27 .x29 (by decide), hr26 .x29 (by decide), hr25 .x29 (by decide), hx29_24, rdW_of_mem_eq hm23])
      hdiv_bnd.1 hdiv_bnd.2
    rw [h1, hta_22]; rfl
  -- Step 4: 2327..2351: bi_sub(slot 0, slot 14, slot 15, 3); bi_sub(slot 0, slot 0, slot 20, 3); store words 1..2 into xAddr r
  have htse_31 : getS s31 (elay.slot 14) 3 = -fpSj64 FP_P sj :=
    (hmem31_22.getS_eq htse3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, FPLayout.slot] at h hge_eb hord; omega)).trans
      ((hmem22_16.getS_eq htse3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htse_16)
  have htsf_31 : getS s31 (elay.slot 15) 3 = fpRad64Fast rem D_r :=
    (hmem31_22.getS_eq htsf3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, FPLayout.slot] at h hge_eb hord; omega)).trans
      ((hmem22_16.getS_eq htsf3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htsf_16)
  have htone_31 : getS s31 (elay.slot 20) 3 = 1 :=
    (hmem31_22.getS_eq htone3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, FPLayout.slot] at h hge_eb hord; omega)).trans
      ((hmem22_16.getS_eq htone3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans
        ((hmem16_1.getS_eq htone3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htone1))
  obtain ⟨s32, r32, hpc32, hm32, hx10_32, hr32⟩ := step_addi_nat_ex (idx := 2327) (rd := .x10) (off := 0) (by decide) hpc31 dec_2327 hregs31.hx22 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_32
  obtain ⟨s33, r33, hpc33, hm33, hx11_33, hr33⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2328) (slot := 14) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc32 ((hr32 .x18 (by decide)).trans hregs31.hx18) ((hr32 .x22 (by decide)).trans hregs31.hx22)
    dec_2328 dec_2329 dec_2330
  obtain ⟨s34, r34, hpc34, hm34, hx12_34, hr34⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2331) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc33
    ((hr33 .x18 (by decide)).trans ((hr32 .x18 (by decide)).trans hregs31.hx18))
    ((hr33 .x22 (by decide)).trans ((hr32 .x22 (by decide)).trans hregs31.hx22)) dec_2331 dec_2332 dec_2333
  obtain ⟨s35, r35, hpc35, hm35, hx13_35, hr35⟩ := step_li_nat_ex (idx := 2334) (rd := .x13) (rd_nat := 3) (by decide) hpc34 dec_2334 (by decide) (by decide) (by decide)
  obtain ⟨s36, r36, hpc36, hm36, hx1_36, hr36⟩ := step_jal_ex (idx := 2335) (target := lbl_bi_sub) (rd := .x1) (by decide) hpc35 dec_2335
    (pc_jal_bwd (idx := 2335) (off := 2088416) (target := 151) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm36_31 : s36.mem = s31.mem := hm36.trans (hm35.trans (hm34.trans (hm33.trans hm32)))
  have hregs36 : FPRegs elay.toFPLayout s36 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr36 reg hne.1).trans ((hr35 reg hne.2.2.2.2).trans ((hr34 reg hne.2.2.2.1).trans ((hr33 reg hne.2.2.1).trans (hr32 reg hne.2.1))))) hregs31
  obtain ⟨s37, r37, hpc37, hreg37, hmem37, hsub37⟩ := run_bi_sub hta3_ok htse3_ok.toRead htsf3_ok.toRead
    (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W]))) (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W])))
    (by decide) (by omega) hpc36 hx1_36
    (by rw [hr36 .x10 (by decide), hr35 .x10 (by decide), hr34 .x10 (by decide), hr33 .x10 (by decide), hx10_32]; rfl)
    ((hr36 .x11 (by decide)).trans ((hr35 .x11 (by decide)).trans ((hr34 .x11 (by decide)).trans hx11_33)))
    ((hr36 .x12 (by decide)).trans ((hr35 .x12 (by decide)).trans hx12_34))
    ((hr36 .x13 (by decide)).trans hx13_35)
  have hlo_bnd1 : -(2 ^ 190 : Int) < -fpSj64 FP_P sj - fpRad64Fast rem D_r ∧
      -fpSj64 FP_P sj - fpRad64Fast rem D_r < 2 ^ 190 := by
    have h1 := abs_lt.mp hsj64_bnd; have h2 := hfast.2.2.2.2
    have hpow : (2 : Int) ^ 189 + (2 : Int) ^ 73 ≤ (2 : Int) ^ 190 := by
      have h73 : (2 : Int) ^ 73 ≤ (2 : Int) ^ 189 := pow_le_pow_right₀ (by decide) (by decide)
      have h190 : (2 : Int) ^ 190 = (2 : Int) ^ 189 + (2 : Int) ^ 189 := by rw [show (190 : Nat) = 189 + 1 by decide, pow_succ]; ring
      linarith only [h73, h190]
    constructor <;> linarith only [h1.1, h1.2, h2, hrad_nn, hpow]
  have hta_37 : getS s37 (elay.slot 0) 3 = -fpSj64 FP_P sj - fpRad64Fast rem D_r := by
    have h1 := getS_sub_of_mod (by decide) hsub37
      (by rw [getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]; linarith only [hlo_bnd1.1, h190_lt_191])
      (by rw [getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]; linarith only [hlo_bnd1.2, h190_lt_191])
    rw [h1, getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]
  have hregs37 := fpRegs_of_leaf_fr hreg37 hregs36
  have hmem37_31 : MemExcept s31 s37 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 24)) :=
    (MemExcept.of_mem_eq hm36_31 _).trans (MemExcept.of_memOnlyIn_range hmem37)
  have htone_37 : getS s37 (elay.slot 20) 3 = 1 :=
    (hmem37_31.getS_eq htone3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htone_31
  obtain ⟨s38, r38, hpc38, hm38, hx10_38, hr38⟩ := step_addi_nat_ex (idx := 2336) (rd := .x10) (off := 0) (by decide) hpc37 dec_2336 hregs37.hx22 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_38
  obtain ⟨s39, r39, hpc39, hm39, hx11_39, hr39⟩ := step_addi_nat_ex (idx := 2337) (rd := .x11) (off := 0) (by decide) hpc38 dec_2337 ((hr38 .x22 (by decide)).trans hregs37.hx22) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_39
  obtain ⟨s40, r40, hpc40, hm40, hx12_40, hr40⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2338) (slot := 20) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc39
    ((hr39 .x18 (by decide)).trans ((hr38 .x18 (by decide)).trans hregs37.hx18))
    ((hr39 .x22 (by decide)).trans ((hr38 .x22 (by decide)).trans hregs37.hx22)) dec_2338 dec_2339 dec_2340
  obtain ⟨s41, r41, hpc41, hm41, hx13_41, hr41⟩ := step_li_nat_ex (idx := 2341) (rd := .x13) (rd_nat := 3) (by decide) hpc40 dec_2341 (by decide) (by decide) (by decide)
  obtain ⟨s42, r42, hpc42, hm42, hx1_42, hr42⟩ := step_jal_ex (idx := 2342) (target := lbl_bi_sub) (rd := .x1) (by decide) hpc41 dec_2342
    (pc_jal_bwd (idx := 2342) (off := 2088388) (target := 151) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm42_37 : s42.mem = s37.mem := hm42.trans (hm41.trans (hm40.trans (hm39.trans hm38)))
  have hregs42 : FPRegs elay.toFPLayout s42 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr42 reg hne.1).trans ((hr41 reg hne.2.2.2.2).trans ((hr40 reg hne.2.2.2.1).trans ((hr39 reg hne.2.2.1).trans (hr38 reg hne.2.1))))) hregs37
  obtain ⟨s43, r43, hpc43, hreg43, hmem43, hsub43⟩ := run_bi_sub hta3_ok hta3_ok.toRead htone3_ok
    (Or.inl rfl) (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W])))
    (by decide) (by omega) hpc42 hx1_42
    (by rw [hr42 .x10 (by decide), hr41 .x10 (by decide), hr40 .x10 (by decide), hr39 .x10 (by decide), hx10_38]; rfl)
    (by rw [hr42 .x11 (by decide), hr41 .x11 (by decide), hr40 .x11 (by decide), hx11_39]; rfl)
    ((hr42 .x12 (by decide)).trans ((hr41 .x12 (by decide)).trans hx12_40))
    ((hr42 .x13 (by decide)).trans hx13_41)
  have hta_43 : getS s43 (elay.slot 0) 3 = -fpSj64 FP_P sj - fpRad64Fast rem D_r - 1 := by
    have h1 := getS_sub_of_mod (by decide) hsub43
      (by rw [getS_of_mem_eq hm42_37, hta_37, getS_of_mem_eq hm42_37, htone_37]; linarith only [hlo_bnd1.1, h190_lt_191])
      (by rw [getS_of_mem_eq hm42_37, hta_37, getS_of_mem_eq hm42_37, htone_37]; linarith only [hlo_bnd1.2, h190_lt_191])
    rw [h1, getS_of_mem_eq hm42_37, hta_37, getS_of_mem_eq hm42_37, htone_37]
  have hregs43 := fpRegs_of_leaf_fr hreg43 hregs42
  have hmem43_31 : MemExcept s31 s43 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 24)) :=
    hmem37_31.trans ((MemExcept.of_mem_eq hm42_37 _).trans (MemExcept.of_memOnlyIn_range hmem43))
  have hmem43_s : MemExcept s s43 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.hiAddr r) (elay.hiAddr r + 16)) :=
    ((hmem22_s.mono fun _ h => Or.inl h).trans (hmem31_22.mono fun _ h => Or.inr h)).trans
      (hmem43_31.mono fun addr h => Or.inl (Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
        by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩))))
  have hptrs43 : EnumPtrs elay a b s43 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem43_s.mono fun addr h => by
    rcases h with h | h
    · exact Or.inl h
    · unfold InRange at h; simp [EnumLayout.hiAddr] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
  have hcur43 : rdW s43 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem43_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
      rcases h with (h|h|h|h)|h <;> omega), hcur]
  -- 2343..2351: load words 1..2 of slot 0 and store into xAddr r
  obtain ⟨s44, r44, hpc44, hm44, hx28_44, hr44⟩ := step_ld_ex (idx := 2343) (addr := elay.slot 0 + 8) (by decide) hpc43 dec_2343
    (by rw [hregs43.hx22, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hta_w1.1 hta_w1.2.1 hta_w1.2.2 (by decide)
  obtain ⟨s45, r45, hpc45, hm45, hx29_45, hr45⟩ := step_ld_ex (idx := 2344) (addr := elay.slot 0 + 16) (by decide) hpc44 dec_2344
    (by rw [(hr44 .x22 (by decide)).trans hregs43.hx22, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hta_w2.1 hta_w2.2.1 hta_w2.2.2 (by decide)
  obtain ⟨s46, r46, hpc46, hm46, hx5_46, hr46⟩ := step_ld_ex (idx := 2345) (addr := elay.sb + 240) (by decide) hpc45 dec_2345
    (by rw [(hr45 .x21 (by decide)).trans ((hr44 .x21 (by decide)).trans hregs43.hx21),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_46v : s46.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_46, rdW_of_mem_eq (hm45.trans hm44), hptrs43.heb]
  obtain ⟨s47, r47, hpc47, hm47, hx6_47, hr47⟩ := step_ld_ex (idx := 2346) (addr := elay.eb + 24) (by decide) hpc46 dec_2346
    (by rw [hx5_46v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s48, r48, hpc48, hm48, hx6_48, hr48⟩ := step_slli4_nat_ex (idx := 2347) (by decide) hpc47 dec_2347
    (by rw [hx6_47, rdW_of_mem_eq (hm46.trans (hm45.trans hm44)), hcur43]) (by omega) (by decide)
  obtain ⟨s49, r49, hpc49, hm49, hx7_49, hr49⟩ := step_ld_ex (idx := 2348) (addr := elay.eb + 64) (by decide) hpc48 dec_2348
    (by rw [(hr48 .x5 (by decide)).trans ((hr47 .x5 (by decide)).trans hx5_46v), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s50, r50, hpc50, hm50, hx7_50, hr50⟩ := step_add_nat_ex (idx := 2349) (by decide) hpc49 dec_2349
    (by rw [hx7_49, rdW_of_mem_eq (hm48.trans (hm47.trans (hm46.trans (hm45.trans hm44)))), hptrs43.hpx])
    ((hr49 .x6 (by decide)).trans hx6_48) (by decide)
  obtain ⟨s51, r51, hpc51, hwr51, hfr51, hr51⟩ := step_sd_ex (idx := 2350) (addr := elay.xAddr r) (by decide) hpc50 dec_2350
    (by rw [hx7_50, sext12_zero, BitVec.add_zero]; rfl) hx_w0.1 hx_w0.2.1 hx_w0.2.2
  obtain ⟨s52, r52, hpc52, hwr52, hfr52, hr52⟩ := step_sd_ex (idx := 2351) (addr := elay.xAddr r + 8) (by decide) hpc51 dec_2351
    (by rw [(hr51 .x7).trans hx7_50, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hx_w1.1 hx_w1.2.1 hx_w1.2.2
  have hm50_43 : s50.mem = s43.mem := hm50.trans (hm49.trans (hm48.trans (hm47.trans (hm46.trans (hm45.trans hm44)))))
  have hregs52 : FPRegs elay.toFPLayout s52 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr52 reg).trans ((hr51 reg).trans ((hr50 reg hne.2.2.1).trans ((hr49 reg hne.2.2.1).trans ((hr48 reg hne.2.1).trans
      ((hr47 reg hne.2.1).trans ((hr46 reg hne.1).trans ((hr45 reg hne.2.2.2.2).trans (hr44 reg hne.2.2.2.1))))))))) hregs43
  have hmem52_43 : MemExcept s43 s52 (fun addr => InRange addr (elay.xAddr r) (elay.xAddr r + 16)) := fun addr ha hnot => by
    rw [hfr52 addr ha (fun heq => hnot ⟨by omega, by omega⟩), hfr51 addr ha (fun heq => hnot ⟨by omega, by omega⟩), rdW_of_mem_eq hm50_43]
  have hmem52_s : MemExcept s s52 (fun addr => EnumScratchMod elay addr ∨
      InRange addr (elay.hiAddr r) (elay.hiAddr r + 16) ∨ InRange addr (elay.xAddr r) (elay.xAddr r + 16)) :=
    (hmem43_s.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inl h))).trans (hmem52_43.mono fun _ h => Or.inr (Or.inr h))
  have hhi_52 : getS s52 (elay.hiAddr r) 2 = fpHiFast FP_P D_r rem sj :=
    (hmem52_43.getS_eq hhi_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr, EnumLayout.hiAddr] at h hord; omega)).trans
      ((hmem43_31.getS_eq hhi_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, FPLayout.slot] at h hge_eb hord; omega)).trans hhi_31)
  have hx_52 : getS s52 (elay.xAddr r) 2 = fpLoFast FP_P D_r rem sj := by
    have hdiv_bnd : -(2 ^ 127 : Int) ≤ getS s43 (elay.slot 0) 3 / (2 : Int) ^ 64 ∧
        getS s43 (elay.slot 0) 3 / (2 : Int) ^ 64 < 2 ^ 127 := by
      rw [hta_43]
      have h64_pos : (0 : Int) < (2 : Int) ^ 64 := by decide
      have hprod : (2 : Int) ^ 64 * (2 : Int) ^ 127 = (2 : Int) ^ 191 := by rw [← pow_add]
      have h191_eq : (2 : Int) ^ (64 * 3 - 1) = (2 : Int) ^ 191 := rfl
      refine ⟨Int.le_ediv_of_mul_le h64_pos ?_, Int.ediv_lt_of_lt_mul h64_pos ?_⟩
      · have : -((2 : Int) ^ 127) * (2 : Int) ^ 64 = -((2 : Int) ^ 191) := by linarith only [hprod]
        linarith only [hlo_bnd1.1, h190_lt_191, h191_eq, this]
      · linarith only [hlo_bnd1.2, h190_lt_191, h191_eq, hprod]
    have h1 := getS_word12_eq_ediv64 (s := s43) (s' := s52) (dst := elay.xAddr r) (src := elay.slot 0)
      (by rw [hfr52 _ (by have := hx_ok.lt_pow64; omega) (by omega), hwr51,
              hr50 .x28 (by decide), hr49 .x28 (by decide), hr48 .x28 (by decide), hr47 .x28 (by decide), hr46 .x28 (by decide), hr45 .x28 (by decide), hx28_44])
      (by rw [hwr52, hr51 .x29, hr50 .x29 (by decide), hr49 .x29 (by decide), hr48 .x29 (by decide), hr47 .x29 (by decide), hr46 .x29 (by decide), hx29_45, rdW_of_mem_eq hm44])
      hdiv_bnd.1 hdiv_bnd.2
    rw [h1, hta_43]; rfl
  have hr_p2 := ((((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo
    (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo r11).thenDo
    ((((r12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16)
  have hr_p3 := (((((GuardedRunsLe.of_exact r17).thenDo r18).thenDo r19).thenDo (GuardedRunsLe.of_exact r20)).thenDo
    ((GuardedRunsLe.of_exact r21).thenDo r22)).thenDo
    ((((((((GuardedRunsLe.of_exact r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
      (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo ((GuardedRunsLe.of_exact r30).thenDo (GuardedRunsLe.of_exact r31)))
  have hr_p4 := ((((((GuardedRunsLe.of_exact r32).thenDo r33).thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo
    ((GuardedRunsLe.of_exact r36).thenDo r37)).thenDo
    (((((GuardedRunsLe.of_exact r38).thenDo (GuardedRunsLe.of_exact r39)).thenDo r40).thenDo (GuardedRunsLe.of_exact r41)).thenDo
      ((GuardedRunsLe.of_exact r42).thenDo r43))).thenDo
    ((((((((GuardedRunsLe.of_exact r44).thenDo (GuardedRunsLe.of_exact r45)).thenDo (GuardedRunsLe.of_exact r46)).thenDo
      (GuardedRunsLe.of_exact r47)).thenDo (GuardedRunsLe.of_exact r48)).thenDo (GuardedRunsLe.of_exact r49)).thenDo
      (GuardedRunsLe.of_exact r50)).thenDo ((GuardedRunsLe.of_exact r51).thenDo (GuardedRunsLe.of_exact r52)))
  exact ⟨s52, (((r1.thenDo hr_p2).thenDo hr_p3).thenDo hr_p4).mono (by unfold cyEn128FreshIv; omega) (by unfold cyEn128FreshIv; omega),
    hpc52, hregs52, hmem52_s, hhi_52, hx_52⟩

end HermiteSVP.Gen

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

namespace HermiteSVP.Gen.Compact

open HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Section 1: Cycle Budgets & Bit-Manipulation Helpers -/

def cyEn128SjStep : Nat := 40 + cyBiAddmul128 FP_L_W

def cyEn128FreshSj (q : Nat) : Nat := 35 + (3 + 6 * FP_L_W) + q * cyEn128SjStep

def cyEn128FreshIv : Nat := 600 + 6 * FP_L_W

private theorem fpRegs_of_leaf_fr {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r (by
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsNotLeafTemp])) hr

private theorem rdW_of_getS_nonneg {s : State} {ptr L j : Nat} {v : Int}
    (hnn : 0 ≤ v) (hj : j < L) (hv : getS s ptr L = v) :
    rdW s (ptr + 8 * j) = BitVec.ofNat 64 ((v.toNat / 2 ^ (64 * j)) % 2 ^ 64) ∧
    (rdW s (ptr + 8 * j)).toNat = (v.toNat / 2 ^ (64 * j)) % 2 ^ 64 := by
  have hU_eq : getU s ptr L = v.toNat := by
    unfold getS at hv; dsimp only at hv
    split_ifs at hv with h
    · omega
    · have := getU_lt_pow64 s ptr L; omega
  have hsp1 := getU_split s ptr j (L - j)
  rw [Nat.add_sub_of_le (le_of_lt hj)] at hsp1
  have hdiv : getU s (ptr + 8 * j) (L - j) = v.toNat / 2 ^ (64 * j) := by
    have hlt := getU_lt_pow64 s ptr j
    have h1 : v.toNat = getU s ptr j + 2 ^ (64 * j) * getU s (ptr + 8 * j) (L - j) := by rw [← hU_eq, hsp1]
    rw [h1, mul_comm (2 ^ (64 * j)), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
  have hsp2 := getU_split s (ptr + 8 * j) 1 (L - j - 1)
  rw [show 1 + (L - j - 1) = L - j by omega] at hsp2
  have h1 : getU s (ptr + 8 * j) 1 = (rdW s (ptr + 8 * j)).toNat := by
    unfold getU; simp
  have hmod : (rdW s (ptr + 8 * j)).toNat = (v.toNat / 2 ^ (64 * j)) % 2 ^ 64 := by
    have hlt := (rdW s (ptr + 8 * j)).isLt
    rw [← hdiv, hsp2, h1, show 64 * 1 = 64 by decide, mul_comm (2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  refine ⟨?_, hmod⟩
  apply BitVec.eq_of_toNat_eq
  rw [hmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

private theorem nat_lor_mul_pow2_eq_add : ∀ (sh b a : Nat), a < 2 ^ sh → (b * 2 ^ sh) ||| a = b * 2 ^ sh + a
  | 0, b, a, ha => by
      have ha0 : a = 0 := by omega
      subst ha0; simp
  | sh + 1, b, a, ha => by
      have ih := nat_lor_mul_pow2_eq_add sh b (a / 2) (by rw [Nat.pow_succ] at ha; omega)
      have hmul : b * 2 ^ (sh + 1) = 2 * (b * 2 ^ sh) := by rw [Nat.pow_succ]; ring
      have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
      rw [hmul, ha_eq]
      have hstep : ∀ (x y r : Nat), r < 2 → (2 * x) ||| (2 * y + r) = 2 * (x ||| y) + r := fun x y r hr => by
        apply Nat.eq_of_testBit_eq; intro i
        cases i with
        | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
          have h1 : (2 * x) % 2 = 0 := by omega
          have h2 : (2 * y + r) % 2 = r := by omega
          have h3 : (2 * (x ||| y) + r) % 2 = r := by omega
          rw [h1, h2, h3]; simp
        | succ k =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
              show (2 * x) / 2 = x by omega, show (2 * y + r) / 2 = y by omega,
              show (2 * (x ||| y) + r) / 2 = x ||| y by omega, Nat.testBit_or]
      rw [hstep (b * 2 ^ sh) (a / 2) (a % 2) (by omega), ih]; ring

private theorem pc_branch_bwd {idx off target : Nat} (hidx : idx < 2 ^ 40) (hlo : 4096 ≤ off) (hhi : off < 8192)
    (ht : 4096 + 4 * target + (8192 - off) = 4096 + 4 * idx) :
    BitVec.ofNat 64 (4096 + 4 * idx) + signExtend13 (BitVec.ofNat 13 off) =
      BitVec.ofNat 64 (4096 + 4 * target) := by
  have hse : (signExtend13 (BitVec.ofNat 13 off)).toNat = 2 ^ 64 - (8192 - off) := by
    have hmsb : (BitVec.ofNat 13 off).msb = true := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    simp only [signExtend13, BitVec.toNat_signExtend, hmsb, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hse, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hidx64 : 4096 + 4 * idx < 2 ^ 64 := by omega
  have ht64 : 4096 + 4 * target < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hidx64, Nat.mod_eq_of_lt ht64]
  have hsum : 4096 + 4 * idx + (2 ^ 64 - (8192 - off)) = 4096 + 4 * target + 2 ^ 64 := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht64]

private theorem bv64_or_shift_add {a b sh : Nat} (hsh : sh < 64)
    (ha : a < 2 ^ sh) (hb : b * 2 ^ sh < 2 ^ 64) :
    (BitVec.ofNat 64 (b * 2 ^ sh) ||| BitVec.ofNat 64 a) = BitVec.ofNat 64 (b * 2 ^ sh + a) := by
  have hsum : b * 2 ^ sh + a < 2 ^ 64 := by
    have hpow : 2 ^ sh ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hpow
    have hbq : b < q := by nlinarith
    nlinarith
  have ha64 : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hsh)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hsum]
  exact nat_lor_mul_pow2_eq_add sh b a ha

private theorem bv64_or_comm_shift_add {a b sh : Nat} (hsh : sh < 64)
    (ha : a < 2 ^ sh) (hb : b * 2 ^ sh < 2 ^ 64) :
    (BitVec.ofNat 64 a ||| BitVec.ofNat 64 (b * 2 ^ sh)) = BitVec.ofNat 64 (b * 2 ^ sh + a) := by
  rw [BitVec.or_comm]; exact bv64_or_shift_add hsh ha hb

private theorem bv64_add_sext12_neg8 {a : Nat} (ha : 8 ≤ a) :
    BitVec.ofNat 64 a + signExtend12 (4088 : BitVec 12) = BitVec.ofNat 64 (a - 8) := by
  have hsext : signExtend12 (4088 : BitVec 12) = BitVec.ofInt 64 (-8) := by decide
  rw [hsext]
  have h1 : BitVec.ofNat 64 (a - 8) + BitVec.ofNat 64 8 = BitVec.ofNat 64 a := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel ha]
  have h2 : BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 := by decide
  rw [← h1, BitVec.add_assoc, h2, BitVec.add_zero]

private theorem step_slli_mod_ex {regions : MemoryRegions} {s : State} {idx a sh : Nat}
    {rd rs1 : Reg} {shbv : BitVec 6}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SLLI rd rs1 shbv)))
    (hrs1 : s.getReg rs1 = BitVec.ofNat 64 a)
    (hsh : shbv = BitVec.ofNat 6 sh) (hsh_lt : sh < 64) (ha : a < 2 ^ 64) (hrd : rd ≠ .x0) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) ∧ s'.mem = s.mem ∧
      s'.getReg rd = BitVec.ofNat 64 ((a * 2 ^ sh) % 2 ^ 64) ∧ (∀ r, r ≠ rd → s'.getReg r = s.getReg r) := by
  have hval : BitVec.ofNat 64 a <<< shbv.toNat = BitVec.ofNat 64 ((a * 2 ^ sh) % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, hsh, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsh_lt, Nat.mod_eq_of_lt ha, Nat.shiftLeft_eq, Nat.mod_mod]
  have h := step_alu_ex (regions := regions) (s := s) (idx := idx) (rd := rd)
    (val := BitVec.ofNat 64 ((a * 2 ^ sh) % 2 ^ 64))
    hidx hpc hdec rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hrs1, hval]) hrd
  simpa only [instructionCycles] using h

/-! ## Section 2: `run_en128_sj_lp` (`2193..2221`) & `run_en128_fresh_sj` (`2182..2221 → 2222`) -/

private theorem run_en128_sj_lp {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL)
    (MU : Nat → Nat → Int) (x : Nat → Int) {a b r : Nat}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hx_bnd : ∀ u, r + 1 ≤ u → u < b - a → -(2 ^ 127 : Int) < x u)
    (hacc_bnd : ∀ t, r + 1 ≤ t → t < b - a →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) :
    ∀ (rem t : Nat) (s : State),
      r + 1 ≤ t → t + rem = b - a →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_sj_lp) →
      FPRegs elay.toFPLayout s →
      EnumPtrs elay a b s →
      rdW s (elay.eb + 24) = BitVec.ofNat 64 r →
      rdW s (elay.eb + 32) = BitVec.ofNat 64 t →
      (∀ u, r + 1 ≤ u → u < b - a → getS s (elay.xAddr u) 2 = x u) →
      (∀ u, r + 1 ≤ u → u < b - a → getS s (elay.muAddr (a + u) (a + r)) FP_L_MU = MU (a + u) (a + r)) →
      getS s (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r) →
      ∃ sf : State, GuardedRunsLe regions s sf (4 + rem * cyEn128SjStep) (4 + rem * cyEn128SjStep) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_iv) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
          InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
        getS sf (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (b - a), x u * MU (a + u) (a + r) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he32r := elay.ehdr_ok.toRead.word (show 4 < 16 by decide)
  have he32w := elay.ehdr_ok.word (show 4 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hlt_eb := elay.ehdr_ok.lt_pow64
  have hlt_sb := elay.hdr_ok.lt_pow64
  have hkN := elay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
    simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
      FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q ≤ elay.sjBase ∧
      elay.sjBase + r * (8 * FP_L_W) = elay.sjAddr r := by
    refine ⟨rfl, ?_, rfl⟩
    simp only [EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase]; omega
  intro rem
  induction rem with
  | zero =>
    intro t s ht_ge ht_eq hpc hregs hptrs hcur ht_mem _ _ hsj_mem
    have ht_b : t = b - a := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2193) (addr := elay.sb + 240) (by decide) hpc dec_2193
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2194) (addr := elay.eb + 32) (by decide) hpc1 dec_2194
      (by rw [hx5_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) he32r.1 he32r.2.1 he32r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2195) (addr := elay.eb + 48) (by decide) hpc2 dec_2195
      (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he48.1 he48.2.1 he48.2.2 (by decide)
    have hbge : ¬ BitVec.slt (s3.getReg .x28) (s3.getReg .x29) := by
      have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
      rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, ht_mem, hx29_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq,
          bv64_slt_of_nat_lt63_sd (by omega) (by omega)]
      omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2196) (target := lbl_en128_iv) (by decide) hpc3 dec_2196
      (Or.inl ⟨hbge, pc_branch_fwd (idx := 2196) (off := 104) (target := 2222) (by decide) (by decide)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
    refine ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hregs4, MemExcept.of_mem_eq hm4_s _, ?_⟩
    rw [getS_of_mem_eq hm4_s, hsj_mem, ht_b]
  | succ rem' ih =>
    intro t s ht_ge ht_eq hpc hregs hptrs hcur ht_mem hx_mem hmu_mem hsj_mem
    have ht_lt : t < b - a := by omega
    have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2193) (addr := elay.sb + 240) (by decide) hpc dec_2193
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 2194) (addr := elay.eb + 32) (by decide) hpc1 dec_2194
      (by rw [hx5_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) he32r.1 he32r.2.1 he32r.2.2 (by decide)
    have hx28_2v : s2.getReg .x28 = BitVec.ofNat 64 t := by rw [hx28_2, rdW_of_mem_eq hm1, ht_mem]
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 2195) (addr := elay.eb + 48) (by decide) hpc2 dec_2195
      (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he48.1 he48.2.1 he48.2.2 (by decide)
    have hlt_t : BitVec.slt (s3.getReg .x28) (s3.getReg .x29) = true := by
      rw [hr3 .x28 (by decide), hx28_2v, hx29_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq,
          bv64_slt_of_nat_lt63_sd (by omega) (by omega)]; exact ht_lt
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (idx := 2196) (target := 2197) (by decide) hpc3 dec_2196 (Or.inr ⟨hlt_t, rfl⟩)
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr4 .x5).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v))
    have hx28_4 : s4.getReg .x28 = BitVec.ofNat 64 t := (hr4 .x28).trans ((hr3 .x28 (by decide)).trans hx28_2v)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
    -- 2197..2200: x10 = sjAddr r
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (idx := 2197) (addr := elay.eb + 24) (by decide) hpc4 dec_2197
      (by rw [hx5_4, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
    have hx6_5v : s5.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_5, rdW_of_mem_eq hm4_s, hcur]
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_mul_nat_ex (idx := 2198) (by decide) hpc5 dec_2198 hx6_5v ((hr5 .x18 (by decide)).trans hregs4.hx18) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_ld_ex (idx := 2199) (addr := elay.eb + 120) (by decide) hpc6 dec_2199
      (by rw [(hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
      he120.1 he120.2.1 he120.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (idx := 2200) (by decide) hpc7 dec_2200
      (by rw [hx10_7, rdW_of_mem_eq (hm6.trans (hm5.trans hm4_s)), hptrs.hpsj]) ((hr7 .x7 (by decide)).trans hx7_6) (by decide)
    -- 2201..2210: x11 = muAddr (a+t) (a+r)
    have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4)))
    have hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 r :=
      (hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5v))
    have hx28_8 : s8.getReg .x28 = BitVec.ofNat 64 t :=
      (hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans ((hr6 .x28 (by decide)).trans ((hr5 .x28 (by decide)).trans hx28_4)))
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s)))
    have hregs8 : FPRegs elay.toFPLayout s8 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 reg hne.2.2).trans ((hr7 reg hne.2.2).trans ((hr6 reg hne.2.1).trans (hr5 reg hne.1)))) hregs4
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_ld_ex (idx := 2201) (addr := elay.eb + 8) (by decide) hpc8 dec_2201
      (by rw [hx5_8, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2 (by decide)
    have hx7_9v : s9.getReg .x7 = BitVec.ofNat 64 a := by rw [hx7_9, rdW_of_mem_eq hm8_s, hptrs.ha]
    obtain ⟨s10, r10, hpc10, hm10, hx30_10, hr10⟩ := step_add_nat_ex (idx := 2202) (by decide) hpc9 dec_2202 hx7_9v ((hr9 .x28 (by decide)).trans hx28_8) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx31_11, hr11⟩ := step_add_nat_ex (idx := 2203) (by decide) hpc10 dec_2203
      ((hr10 .x7 (by decide)).trans hx7_9v) ((hr10 .x6 (by decide)).trans ((hr9 .x6 (by decide)).trans hx6_8)) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx14_12, hr12⟩ := step_addi_neg1_ex (idx := 2204) (by decide) hpc11 dec_2204
      ((hr11 .x30 (by decide)).trans hx30_10) (by omega) (by omega) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx14_13, hr13⟩ := step_mul_nat_ex (idx := 2205) (by decide) hpc12 dec_2205
      ((hr12 .x30 (by decide)).trans ((hr11 .x30 (by decide)).trans hx30_10)) hx14_12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx14_14, hr14⟩ := step_srli1_nat_ex (idx := 2206) (by decide) hpc13 dec_2206 hx14_13
      (by have : (a + t) * (a + t - 1) ≤ k * k := Nat.mul_le_mul (by omega) (by omega); nlinarith) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx14_15, hr15⟩ := step_add_nat_ex (idx := 2207) (by decide) hpc14 dec_2207 hx14_14
      ((hr14 .x31 (by decide)).trans ((hr13 .x31 (by decide)).trans ((hr12 .x31 (by decide)).trans hx31_11))) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx11_16, hr16⟩ := step_li_nat_ex (idx := 2208) (rd := .x11) (rd_nat := 8 * FP_L_MU) (by decide) hpc15 dec_2208 (by decide) (by decide) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx14_17, hr17⟩ := step_mul_nat_ex (idx := 2209) (by decide) hpc16 dec_2209 ((hr16 .x14 (by decide)).trans hx14_15) hx11_16 (by decide)
    have hregs17 : FPRegs elay.toFPLayout s17 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x14 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr17 reg hne.2.2.1).trans ((hr16 reg hne.2.1).trans ((hr15 reg hne.2.2.1).trans ((hr14 reg hne.2.2.1).trans
        ((hr13 reg hne.2.2.1).trans ((hr12 reg hne.2.2.1).trans ((hr11 reg hne.2.2.2.2).trans ((hr10 reg hne.2.2.2.1).trans (hr9 reg hne.1))))))))) hregs8
    obtain ⟨s18, r18, hpc18, hm18, hx11_18, hr18⟩ := step_add_nat_ex (idx := 2210) (by decide) hpc17 dec_2210 hregs17.hx26 hx14_17 (by decide)
    have hkeep18 : ∀ reg, reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x14 → reg ≠ .x30 → reg ≠ .x31 → s18.getReg reg = s8.getReg reg := fun reg h7 h11 h14 h30 h31 =>
      (hr18 reg h11).trans ((hr17 reg h14).trans ((hr16 reg h11).trans ((hr15 reg h14).trans ((hr14 reg h14).trans
        ((hr13 reg h14).trans ((hr12 reg h14).trans ((hr11 reg h31).trans ((hr10 reg h30).trans (hr9 reg h7)))))))))
    have hm18_s : s18.mem = s.mem :=
      hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s)))))))))
    -- 2211..2216: x12 = xAddr t, x13 = FP_L_MU, x14 = FP_L_W, JAL lbl_bi_addmul_i128
    obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_ld_ex (idx := 2211) (addr := elay.eb + 64) (by decide) hpc18 dec_2211
      (by rw [hkeep18 .x5 (by decide) (by decide) (by decide) (by decide) (by decide), hx5_8,
              show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he64.1 he64.2.1 he64.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx14_20, hr20⟩ := step_slli4_nat_ex (idx := 2212) (by decide) hpc19 dec_2212
      ((hr19 .x28 (by decide)).trans ((hkeep18 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx28_8)) (by omega) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_add_nat_ex (idx := 2213) (by decide) hpc20 dec_2213
      ((hr20 .x12 (by decide)).trans (by rw [hx12_19, rdW_of_mem_eq hm18_s, hptrs.hpx])) hx14_20 (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_li_nat_ex (idx := 2214) (rd := .x13) (rd_nat := FP_L_MU) (by decide) hpc21 dec_2214 (by decide) (by decide) (by decide)
    obtain ⟨s23, r23, hpc23, hm23, hx14_23, hr23⟩ := step_addi_nat_ex (idx := 2215) (rd := .x14) (off := 0) (by decide) hpc22 dec_2215
      ((hr22 .x9 (by decide)).trans ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans hregs17.hx9)))))
      (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx14_23
    obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (idx := 2216) (target := lbl_bi_addmul_i128) (rd := .x1) (by decide) hpc23 dec_2216
      (pc_jal_bwd (idx := 2216) (off := 2096128) (target := 1960) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm24_s : s24.mem = s.mem := hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18_s)))))
    have hregs24 : FPRegs elay.toFPLayout s24 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 reg hne.1).trans ((hr23 reg hne.2.2.2.2).trans ((hr22 reg hne.2.2.2.1).trans ((hr21 reg hne.2.2.1).trans
        ((hr20 reg hne.2.2.2.2).trans ((hr19 reg hne.2.2.1).trans (hr18 reg hne.2.1))))))) hregs17
    have hmu_ok := elay.muAddr_ok (a := a + t) (b := a + r) (by omega) (by omega)
    have hxt_ok := elay.xAddr_ok (r := t) (by omega)
    have hmu_lt_eb : elay.muAddr (a + t) (a + r) + 8 * FP_L_MU ≤ elay.eb := by
      have hm_lt := elay.muTriIdx_lt (a := a + t) (b := a + r) (by omega) (by omega)
      have h1 : (elay.muTriIdx (a + t) (a + r) + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU :=
        Nat.mul_le_mul_right FP_L_MU hm_lt
      have h2 : (elay.muTriIdx (a + t) (a + r) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := by
        have := Nat.mul_le_mul_left 8 h1; linarith
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; rw [Nat.add_mul, Nat.one_mul] at h2; linarith
    have hmu_ge_s20 : elay.slot 20 + 8 * FP_L_W ≤ elay.muAddr (a + t) (a + r) := by
      simp only [FPLayout.muAddr]; omega
    obtain ⟨s25, r25, hpc25, hregs25, hmem25, hsj25⟩ := run_bi_addmul_i128 elay.toFPLayout
      hsj_ok hmu_ok.toRead hxt_ok.toRead (by decide) (by decide) (by decide) (by decide)
      (Or.inr (by simp only [FPLayout.slot, FP_L_W] at hge_eb ⊢; omega))
      (Or.inr (by simp only [FPLayout.slot, FP_L_W] at hge_eb ⊢; omega))
      (Or.inr (by simp only [FPLayout.slot, FP_L_W] at hmu_ge_s20 ⊢; omega))
      (Or.inr (by simp only [FPLayout.slot, FP_L_W] at hmu_ge_s20 ⊢; omega))
      (Or.inr (by omega)) (hx_bnd t ht_ge ht_lt) (hacc_bnd t ht_ge ht_lt) (by omega)
      hpc24 hregs24 hx1_24
      (by rw [hr24 .x10 (by decide), hr23 .x10 (by decide), hr22 .x10 (by decide), hr21 .x10 (by decide),
              hr20 .x10 (by decide), hr19 .x10 (by decide), hkeep18 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), hx10_8]; rfl)
      (by rw [hr24 .x11 (by decide), hr23 .x11 (by decide), hr22 .x11 (by decide), hr21 .x11 (by decide),
              hr20 .x11 (by decide), hr19 .x11 (by decide), hx11_18]; rfl)
      (by rw [hr24 .x12 (by decide), hr23 .x12 (by decide), hr22 .x12 (by decide), hx12_21]; rfl)
      ((hr24 .x13 (by decide)).trans ((hr23 .x13 (by decide)).trans hx13_22))
      ((hr24 .x14 (by decide)).trans hx14_23)
      (by rw [getS_of_mem_eq hm24_s, hsj_mem])
      (by rw [getS_of_mem_eq hm24_s, hmu_mem t ht_ge ht_lt])
      (by rw [getS_of_mem_eq hm24_s, hx_mem t ht_ge ht_lt])
    have hmem25_s : MemExcept s s25 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm24_s _).trans (hmem25.mono fun addr h => by
        rcases h with h | h | h
        · exact Or.inr h
        · unfold InRange at h; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega, by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩)))
        · unfold InRange at h; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega, by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩))))
    have hdisj25_eb : ∀ off < 128, ¬ (EnumScratchMod elay (elay.eb + off) ∨ InRange (elay.eb + off) (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
      fun off hoff h => by
        unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with (h|h|h|h)|h <;> omega
    have hdisj25_s240 : ¬ (EnumScratchMod elay (elay.sb + 240) ∨ InRange (elay.sb + 240) (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) := fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega
    -- 2217..2221: cur_t := t + 1; JAL lbl_en128_sj_lp
    obtain ⟨s26, r26, hpc26, hm26, hx5_26, hr26⟩ := step_ld_ex (idx := 2217) (addr := elay.sb + 240) (by decide) hpc25 dec_2217
      (by rw [hregs25.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_26v : s26.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_26, hmem25_s _ (by omega) hdisj25_s240, hptrs.heb]
    obtain ⟨s27, r27, hpc27, hm27, hx28_27, hr27⟩ := step_ld_ex (idx := 2218) (addr := elay.eb + 32) (by decide) hpc26 dec_2218
      (by rw [hx5_26v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) he32r.1 he32r.2.1 he32r.2.2 (by decide)
    obtain ⟨s28, r28, hpc28, hm28, hx28_28, hr28⟩ := step_addi_nat_ex (idx := 2219) (rd := .x28) (off := 1) (by decide) hpc27 dec_2219
      (by rw [hx28_27, rdW_of_mem_eq hm26, hmem25_s _ (by omega) (hdisj25_eb 32 (by decide)), ht_mem]) (by decide) (by decide) (by decide)
    obtain ⟨s29, r29, hpc29, hwr29, hfr29, hr29⟩ := step_sd_ex (idx := 2220) (addr := elay.eb + 32) (by decide) hpc28 dec_2220
      (by rw [(hr28 .x5 (by decide)).trans ((hr27 .x5 (by decide)).trans hx5_26v), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      he32w.1 he32w.2.1 he32w.2.2
    obtain ⟨s30, r30, hpc30, hm30, hr30⟩ := step_j_ex (idx := 2221) (target := lbl_en128_sj_lp) (by decide) hpc29 dec_2221
      (pc_jal_bwd (idx := 2221) (off := 2097040) (target := 2193) (by decide) (by decide) (by decide) (by decide))
    have hregs30 : FPRegs elay.toFPLayout s30 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr30 reg).trans ((hr29 reg).trans ((hr28 reg hne.2).trans ((hr27 reg hne.2).trans (hr26 reg hne.1))))) hregs25
    have hmem30_25 : MemExcept s25 s30 (fun addr => addr = elay.eb + 32) := fun addr ha hne => by
      rw [rdW_of_mem_eq hm30, hfr29 addr ha hne, rdW_of_mem_eq (hm28.trans (hm27.trans hm26))]
    have hmem30_s : MemExcept s s30 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
        InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
      (hmem25_s.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr h))).trans (hmem30_25.mono fun _ h => Or.inr (Or.inl h))
    have hptrs30 : EnumPtrs elay a b s30 :=
      enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem30_s.mono fun addr h => by
        rcases h with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega,
             by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
    have hsj30 : getS s30 (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (t + 1), x u * MU (a + u) (a + r) := by
      rw [Finset.sum_Ico_succ_top ht_ge]
      rw [hmem30_25.getS_eq hsj_ok.lt_pow64 (fun w hw h => by omega), hsj25]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hsjf⟩ := ih (t + 1) s30 (by omega) (by omega) hpc30 hregs30 hptrs30
      (by
        rw [hmem30_s (elay.eb + 24) (by omega) (by
          rintro (h | h | h)
          · exact hdisj25_eb 24 (by decide) (Or.inl h)
          · omega
          · exact hdisj25_eb 24 (by decide) (Or.inr h)), hcur])
      (by rw [rdW_of_mem_eq hm30, hwr29, hx28_28])
      (fun u hu1 hu2 => by
        have hok := elay.xAddr_ok (r := u) (by omega)
        rw [hmem30_s.getS_eq hok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hx_mem u hu1 hu2])
      (fun u hu1 hu2 => by
        have hok := elay.muAddr_ok (a := a + u) (b := a + r) (by omega) (by omega)
        have hmu_lt := elay.muTriIdx_lt (a := a + u) (b := a + r) (by omega) (by omega)
        have hlt_eb_u : elay.muAddr (a + u) (a + r) + 8 * FP_L_MU ≤ elay.eb := by
          have h1 : (elay.muTriIdx (a + u) (a + r) + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU := Nat.mul_le_mul_right FP_L_MU hmu_lt
          have h2 : (elay.muTriIdx (a + u) (a + r) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := by
            have := Nat.mul_le_mul_left 8 h1; linarith
          simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; rw [Nat.add_mul, Nat.one_mul] at h2; linarith
        rw [hmem30_s.getS_eq hok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hge_mu hlt_eb_u hord
          rcases h with (h|h|h|h)|h|h <;> omega), hmu_mem u hu1 hu2])
      hsj30
    have hr_a := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hr_b := ((((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)
    have hr_c := (((((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
      (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
      (GuardedRunsLe.of_exact r24)).thenDo r25
    have hr_d := ((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)
    have hmul_cy : (rem' + 1) * cyEn128SjStep = rem' * cyEn128SjStep + cyEn128SjStep := by ring
    refine ⟨sf, (((((hr_a.thenDo hr_b).thenDo hr_c).thenDo hr_d).thenDo rf).mono
        (by unfold cyEn128SjStep at hmul_cy ⊢; omega) (by unfold cyEn128SjStep at hmul_cy ⊢; omega)),
      hpcf, hregsf, hmem30_s.trans hmemf, hsjf⟩

/-- Part 1 of `en128_fresh` (`2182..2221 → 2222`): computes `sjArr[r] = ∑_{u=r+1}^{q-1} x[u] * MU (a+u) (a+r)`. -/
theorem run_en128_fresh_sj {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL)
    (MU : Nat → Nat → Int) (x : Nat → Int) {a b r : Nat} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hx_bnd : ∀ u, r + 1 ≤ u → u < b - a → -(2 ^ 127 : Int) < x u)
    (hacc_bnd : ∀ t, r + 1 ≤ t → t < b - a →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hx_mem : ∀ u, r + 1 ≤ u → u < b - a → getS s (elay.xAddr u) 2 = x u)
    (hmu_mem : ∀ u, r + 1 ≤ u → u < b - a → getS s (elay.muAddr (a + u) (a + r)) FP_L_MU = MU (a + u) (a + r)) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128FreshSj (b - a)) (cyEn128FreshSj (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_iv) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
        InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) ∧
      getS sf (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (b - a), x u * MU (a + u) (a + r) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he32w := elay.ehdr_ok.word (show 4 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hlt_eb := elay.ehdr_ok.lt_pow64
  have hlt_sb := elay.hdr_ok.lt_pow64
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q ≤ elay.sjBase ∧
      elay.sjBase + r * (8 * FP_L_W) = elay.sjAddr r := by
    refine ⟨rfl, ?_, rfl⟩
    simp only [EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase]; omega
  -- 2182..2188: bi_zero(sjAddr r, FP_L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2182) (addr := elay.sb + 240) (by decide) hpc dec_2182
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2183) (addr := elay.eb + 24) (by decide) hpc1 dec_2183
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_mul_nat_ex (idx := 2184) (by decide) hpc2 dec_2184
    (by rw [hx6_2, rdW_of_mem_eq hm1, hcur]) ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_ld_ex (idx := 2185) (addr := elay.eb + 120) (by decide) hpc3 dec_2185
    (by rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 2186) (by decide) hpc4 dec_2186
    (by rw [hx10_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpsj]) ((hr4 .x7 (by decide)).trans hx7_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_addi_nat_ex (idx := 2187) (rd := .x11) (off := 0) (by decide) hpc5 dec_2187
    ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hregs.hx9)))))
    (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_6
  obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_jal_ex (idx := 2188) (target := lbl_bi_zero) (rd := .x1) (by decide) hpc6 dec_2188
    (pc_jal_bwd (idx := 2188) (off := 2088764) (target := 91) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm7_s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 reg hne.1).trans ((hr6 reg hne.2.2.2.2.2).trans ((hr5 reg hne.2.2.2.2.1).trans ((hr4 reg hne.2.2.2.2.1).trans
      ((hr3 reg hne.2.2.2.1).trans ((hr2 reg hne.2.2.1).trans (hr1 reg hne.2.1))))))) hregs
  obtain ⟨s8, r8, hpc8, hreg8, hmem8, hz8⟩ := run_bi_zero hsj_ok (by decide) (by omega) hpc7 hx1_7
    (by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hx10_5]; rfl) ((hr7 .x11 (by decide)).trans hx11_6)
  have hregs8 := fpRegs_of_leaf_fr hreg8 hregs7
  have hmem8_s : MemExcept s s8 (fun addr => InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm7_s _).trans (MemExcept.of_memOnlyIn_range hmem8)
  -- 2189..2192: eb[32] := r + 1
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (idx := 2189) (addr := elay.sb + 240) (by decide) hpc8 dec_2189
    (by rw [hregs8.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_9v : s9.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_9, hmem8_s _ (by omega) (fun h => by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h hge_eb; omega), hptrs.heb]
  have hcur8 : rdW s8 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem8_s _ (by omega) (fun h => by unfold InRange at h; omega), hcur]
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_ld_ex (idx := 2190) (addr := elay.eb + 24) (by decide) hpc9 dec_2190
    (by rw [hx5_9v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_addi_nat_ex (idx := 2191) (rd := .x6) (off := 1) (by decide) hpc10 dec_2191
    (by rw [hx6_10, rdW_of_mem_eq hm9, hcur8]) (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (idx := 2192) (addr := elay.eb + 32) (by decide) hpc11 dec_2192
    (by rw [(hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans hx5_9v), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
    he32w.1 he32w.2.1 he32w.2.2
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 reg).trans ((hr11 reg hne.2).trans ((hr10 reg hne.2).trans (hr9 reg hne.1)))) hregs8
  have hmem12_8 : MemExcept s8 s12 (fun addr => addr = elay.eb + 32) := fun addr ha hne => by
    rw [hfr12 addr ha hne, rdW_of_mem_eq (hm11.trans (hm10.trans hm9))]
  have hmem12_s : MemExcept s s12 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 32 ∨
      InRange addr (elay.sjAddr r) (elay.sjAddr r + 8 * FP_L_W)) :=
    (hmem8_s.mono fun _ h => Or.inr (Or.inr h)).trans (hmem12_8.mono fun _ h => Or.inr (Or.inl h))
  have hptrs12 : EnumPtrs elay a b s12 :=
    enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem12_s.mono fun addr h => by
      rcases h with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega,
           by unfold InRange at h; simp only [EnumLayout.sjAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
  have hsj12 : getS s12 (elay.sjAddr r) FP_L_W = ∑ u ∈ Finset.Ico (r + 1) (r + 1), x u * MU (a + u) (a + r) := by
    simp only [Finset.Ico_self, Finset.sum_empty]
    have hU0 : getU s12 (elay.sjAddr r) FP_L_W = 0 := by
      rw [hmem12_8.getU_eq hsj_ok.lt_pow64 (fun w hw h => by omega), hz8]
    unfold getS; rw [hU0]; simp
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hsjf⟩ := run_en128_sj_lp elay MU x hrq hab hq_le hx_bnd hacc_bnd
    (b - a - (r + 1)) (r + 1) s12 le_rfl (by omega) hpc12 hregs12 hptrs12
    (by rw [hmem12_8 (elay.eb + 24) (by omega) (by omega), hcur8])
    (hwr12.trans hx6_11)
    (fun u hu1 hu2 => by
      have hok := elay.xAddr_ok (r := u) (by omega)
      rw [hmem12_s.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
        rcases h with (h|h|h|h)|h|h <;> omega), hx_mem u hu1 hu2])
    (fun u hu1 hu2 => by
      have hok := elay.muAddr_ok (a := a + u) (b := a + r) (by omega) (by omega)
      have hmu_lt := elay.muTriIdx_lt (a := a + u) (b := a + r) (by omega) (by omega)
      have hlt_eb_u : elay.muAddr (a + u) (a + r) + 8 * FP_L_MU ≤ elay.eb := by
        have h1 : (elay.muTriIdx (a + u) (a + r) + 1) * FP_L_MU ≤ (k * (k - 1) / 2) * FP_L_MU := Nat.mul_le_mul_right FP_L_MU hmu_lt
        have h2 : (elay.muTriIdx (a + u) (a + r) + 1) * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := by
          have := Nat.mul_le_mul_left 8 h1; linarith
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; rw [Nat.add_mul, Nat.one_mul] at h2; linarith
      have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
        simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
          FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      rw [hmem12_s.getS_eq hok.lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h; simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hge_mu hlt_eb_u hord
        rcases h with (h|h|h|h)|h|h <;> omega), hmu_mem u hu1 hu2])
    hsj12
  have hr_pre := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo
    ((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)))
  have hle_mul : (b - a - (r + 1)) * cyEn128SjStep ≤ (b - a) * cyEn128SjStep := Nat.mul_le_mul_right _ (by omega)
  exact ⟨sf, (hr_pre.thenDo rf).mono (by unfold cyEn128FreshSj; omega) (by unfold cyEn128FreshSj; omega),
    hpcf, hregsf, hmem12_s.trans hmemf, hsjf⟩

/-! ## Section 3: Fast Top-Word Radius (`2222..2291 → 2292`) -/

private theorem run_iv_scan {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {D_r : Int}
    (hrq : r < b - a) (hab : b ≤ k)
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hD_lt : D_r < (2 : Int) ^ (64 * (FP_L_W - 1))) :
    ∀ (steps : Nat) (s : State),
      fpTopLimb D_r + steps < FP_L_W →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_scan) →
      FPRegs elay.toFPLayout s →
      s.getReg .x10 = BitVec.ofNat 64 (elay.dAddr (a + r)) →
      s.getReg .x11 = BitVec.ofNat 64 (elay.remAddr (r + 1)) →
      s.getReg .x6 = BitVec.ofNat 64 (fpTopLimb D_r + steps) →
      getS s (elay.dAddr (a + r)) FP_L_W = D_r →
      ∃ sf : State, GuardedRunsLe regions s sf (4 + 6 * steps) (4 + 6 * steps) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_found) ∧
        sf.mem = s.mem ∧
        FPRegs elay.toFPLayout sf ∧
        sf.getReg .x6 = BitVec.ofNat 64 (fpTopLimb D_r) ∧
        sf.getReg .x7 = BitVec.ofNat 64 (8 * fpTopLimb D_r) ∧
        sf.getReg .x10 = BitVec.ofNat 64 (elay.dAddr (a + r)) ∧
        sf.getReg .x11 = BitVec.ofNat 64 (elay.remAddr (r + 1)) ∧
        sf.getReg .x12 = BitVec.ofNat 64 (elay.dAddr (a + r) + 8 * fpTopLimb D_r) ∧
        sf.getReg .x28 = BitVec.ofNat 64 (D_r.toNat / 2 ^ (64 * fpTopLimb D_r)) := by
  clear hD_lt
  have hD_nn : 0 ≤ D_r := le_trans (by decide : (0 : Int) ≤ (2 : Int) ^ 64) hD_ge
  have hW_lt20 : FP_L_W < 2 ^ 20 := by decide
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hspec := fpTopLimb_spec hD_ge
  set w := fpTopLimb D_r
  intro steps
  induction steps with
  | zero =>
    intro s hw_lt hpc hregs hx10 hx11 hx6 hD_mem
    simp only [Nat.add_zero] at hw_lt hx6
    have hw_ok := hd_ok.toRead.word hw_lt
    have hDw_lt : D_r.toNat / 2 ^ (64 * w) < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show 64 * w + 64 = 64 * (w + 1) by ring]; exact hspec.2.2)
    have hDw_pos : 0 < D_r.toNat / 2 ^ (64 * w) := Nat.div_pos hspec.2.1 (by positivity)
    have hrd_w : rdW s (elay.dAddr (a + r) + 8 * w) = BitVec.ofNat 64 (D_r.toNat / 2 ^ (64 * w)) := by
      have h1 := (rdW_of_getS_nonneg hD_nn hw_lt hD_mem).1
      rwa [Nat.mod_eq_of_lt hDw_lt] at h1
    have hrd_ne : rdW s (elay.dAddr (a + r) + 8 * w) ≠ 0#64 := by
      intro h0
      have htn := congrArg BitVec.toNat (hrd_w.symm.trans h0)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hDw_lt, show (0#64).toNat = 0 from rfl] at htn
      omega
    obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_slli3_nat_ex (idx := 2233) (by decide) hpc dec_2233 hx6 (by omega) (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx12_2, hr2⟩ := step_add_nat_ex (idx := 2234) (by decide) hpc1 dec_2234 ((hr1 .x10 (by decide)).trans hx10) hx7_1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_ld_ex (idx := 2235) (addr := elay.dAddr (a + r) + 8 * w) (by decide) hpc2 dec_2235
      (by rw [hx12_2, sext12_zero, BitVec.add_zero]) hw_ok.1 hw_ok.2.1 hw_ok.2.2 (by decide)
    have hx28_3v : s3.getReg .x28 = BitVec.ofNat 64 (D_r.toNat / 2 ^ (64 * w)) := by
      rw [hx28_3, rdW_of_mem_eq (hm2.trans hm1), hrd_w]
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 2236) (target := lbl_iv_found) (by decide) hpc3 dec_2236
      (Or.inl ⟨by rw [hx28_3, rdW_of_mem_eq (hm2.trans hm1), getReg_x0]; exact hrd_ne,
        pc_branch_fwd (idx := 2236) (off := 12) (target := 2239) (by decide) (by decide)⟩)
    have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x12 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
    refine ⟨s4, ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).mono (by omega) (by omega),
      hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), hregs4,
      (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6))),
      (hr4 .x7).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans hx7_1)),
      (hr4 .x10).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))),
      (hr4 .x11).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))),
      (hr4 .x12).trans ((hr3 .x12 (by decide)).trans hx12_2),
      (hr4 .x28).trans hx28_3v⟩
  | succ st ih =>
    intro s hj_lt hpc hregs hx10 hx11 hx6 hD_mem
    have hj_ok := hd_ok.toRead.word hj_lt
    have hrd_0 : rdW s (elay.dAddr (a + r) + 8 * (w + (st + 1))) = 0#64 := by
      have h1 := (rdW_of_getS_nonneg hD_nn hj_lt hD_mem).1
      have hpow : 2 ^ (64 * (w + 1)) ≤ 2 ^ (64 * (w + (st + 1))) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv0 : D_r.toNat / 2 ^ (64 * (w + (st + 1))) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hspec.2.2 hpow)
      rw [hdiv0] at h1; simpa using h1
    obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_slli3_nat_ex (idx := 2233) (by decide) hpc dec_2233 hx6 (by omega) (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx12_2, hr2⟩ := step_add_nat_ex (idx := 2234) (by decide) hpc1 dec_2234 ((hr1 .x10 (by decide)).trans hx10) hx7_1 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx28_3, hr3⟩ := step_ld_ex (idx := 2235) (addr := elay.dAddr (a + r) + 8 * (w + (st + 1))) (by decide) hpc2 dec_2235
      (by rw [hx12_2, sext12_zero, BitVec.add_zero]) hj_ok.1 hj_ok.2.1 hj_ok.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 2236) (target := 2237) (by decide) hpc3 dec_2236
      (Or.inr ⟨by rw [hx28_3, rdW_of_mem_eq (hm2.trans hm1), hrd_0, getReg_x0], rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_addi_neg1_ex (idx := 2237) (by decide) hpc4 dec_2237
      ((hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6 (by decide)).trans hx6))))
      (by omega) (by omega) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_j_ex (idx := 2238) (target := lbl_iv_scan) (by decide) hpc5 dec_2238
      (pc_jal_bwd (idx := 2238) (off := 2097132) (target := 2233) (by decide) (by decide) (by decide) (by decide))
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x12 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg).trans ((hr5 reg hne.1).trans ((hr4 reg).trans ((hr3 reg hne.2.2.2).trans ((hr2 reg hne.2.2.1).trans (hr1 reg hne.2.1)))))) hregs
    obtain ⟨sf, rf, hpcf, hmf, hregsf, hxf6, hxf7, hxf10, hxf11, hxf12, hxf28⟩ := ih s6 (by omega) hpc6 hregs6
      ((hr6 .x10).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))))))
      ((hr6 .x11).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))))))
      (by rw [hr6 .x6, hx6_5, show w + (st + 1) - 1 = w + st by omega])
      (by rw [getS_of_mem_eq hm6_s, hD_mem])
    have hr_step := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
    exact ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans hm6_s, hregsf, hxf6, hxf7, hxf10, hxf11, hxf12, hxf28⟩

private theorem div_comb_hi32 (n w : Nat) :
    n / 2 ^ (64 * (w + 1)) * 2 ^ 32 + ((n / 2 ^ (64 * w)) % 2 ^ 64) / 2 ^ 32 =
    n / 2 ^ (64 * w + 32) := by
  have h1 : 2 ^ (64 * (w + 1)) = 2 ^ (64 * w) * 2 ^ 64 := by rw [← Nat.pow_add, Nat.mul_add, Nat.mul_one]
  have h2 : 2 ^ (64 * w + 32) = 2 ^ (64 * w) * 2 ^ 32 := by rw [Nat.pow_add]
  rw [h1, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  set q := n / 2 ^ (64 * w)
  have hdm := Nat.div_add_mod q (2 ^ 64)
  have hmod_lt := Nat.mod_lt q (by decide : 0 < 2 ^ 64)
  have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  omega

private theorem div_comb_low16 (n w : Nat) (hw1 : 1 ≤ w) :
    n / 2 ^ (64 * w) * 2 ^ 16 + ((n / 2 ^ (64 * (w - 1))) % 2 ^ 64) / 2 ^ 48 =
    n / 2 ^ (64 * w - 16) := by
  have h1 : 2 ^ (64 * w) = 2 ^ (64 * (w - 1)) * 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have h2 : 2 ^ (64 * w - 16) = 2 ^ (64 * (w - 1)) * 2 ^ 48 := by rw [← Nat.pow_add]; congr 1; omega
  rw [h1, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  set q := n / 2 ^ (64 * (w - 1))
  have hdm := Nat.div_add_mod q (2 ^ 64)
  have hmod_lt := Nat.mod_lt q (by decide : 0 < 2 ^ 64)
  have h64 : 2 ^ 64 = 2 ^ 48 * 2 ^ 16 := by decide
  omega

private theorem run_iv_norm {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {D_r rem : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hD_lt : D_r < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_found))
    (hregs : FPRegs elay.toFPLayout s)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 (8 * fpTopLimb D_r))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (elay.remAddr (r + 1)))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (elay.dAddr (a + r) + 8 * fpTopLimb D_r))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (D_r.toNat / 2 ^ (64 * fpTopLimb D_r)))
    (hD_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem) :
    ∃ sf : State, GuardedRunsLe regions s sf 25 25 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_div) ∧
      sf.mem = s.mem ∧
      FPRegs elay.toFPLayout sf ∧
      sf.getReg .x12 = BitVec.ofNat 64 (fpDLoFast D_r) ∧
      sf.getReg .x13 = BitVec.ofNat 64 (fpRHiFast rem D_r) := by
  have hspec := fpTopLimb_spec hD_ge
  have hw_le := fpTopLimb_lt hD_ge hD_lt
  clear hD_lt
  have hD_nn : 0 ≤ D_r := le_trans (by decide : (0 : Int) ≤ (2 : Int) ^ 64) hD_ge
  set w := fpTopLimb D_r
  set Dw := D_r.toNat / 2 ^ (64 * w)
  have hw1 : 1 ≤ w := hspec.1
  have hw_lt : w < FP_L_W := by omega
  have hwm1_lt : w - 1 < FP_L_W := by omega
  have hwp1_lt : w + 1 < FP_L_W := by omega
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hrem_ok := elay.remAddr_ok (r := r + 1) (by omega)
  have hDw_lt : Dw < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show 64 * w + 64 = 64 * (w + 1) by ring]; exact hspec.2.2)
  have hd_ge8 : 8 ≤ elay.dAddr (a + r) + 8 * w := by omega
  have hd_sub8 : elay.dAddr (a + r) + 8 * w - 8 = elay.dAddr (a + r) + 8 * (w - 1) := by omega
  have hr_ge8 : 8 ≤ elay.remAddr (r + 1) + 8 * w := by omega
  have hr_sub8 : elay.remAddr (r + 1) + 8 * w - 8 = elay.remAddr (r + 1) + 8 * (w - 1) := by omega
  have hr_add8 : elay.remAddr (r + 1) + 8 * w + 8 = elay.remAddr (r + 1) + 8 * (w + 1) := by omega
  have hrd_D_m1 := (rdW_of_getS_nonneg hD_nn hwm1_lt hD_mem).1
  have hrd_R_w := (rdW_of_getS_nonneg hrem_pos.le hw_lt hrem_mem).1
  have hrd_R_m1 := (rdW_of_getS_nonneg hrem_pos.le hwm1_lt hrem_mem).1
  have hrd_R_p1 := (rdW_of_getS_nonneg hrem_pos.le hwp1_lt hrem_mem).1
  -- 2239..2243: load D_{w-1}, rem_w, rem_{w-1}, rem_{w+1}
  have hd_m1_ok := hd_ok.toRead.word hwm1_lt
  have hr_w_ok := hrem_ok.toRead.word hw_lt
  have hr_m1_ok := hrem_ok.toRead.word hwm1_lt
  have hr_p1_ok := hrem_ok.toRead.word hwp1_lt
  obtain ⟨s1, r1, hpc1, hm1, hx29_1, hr1⟩ := step_ld_ex (idx := 2239) (addr := elay.dAddr (a + r) + 8 * (w - 1)) (by decide) hpc dec_2239
    (by rw [hx12, bv64_add_sext12_neg8 hd_ge8, hd_sub8]) hd_m1_ok.1 hd_m1_ok.2.1 hd_m1_ok.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx13_2, hr2⟩ := step_add_nat_ex (idx := 2240) (by decide) hpc1 dec_2240
    ((hr1 .x11 (by decide)).trans hx11) ((hr1 .x7 (by decide)).trans hx7) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_ld_ex (idx := 2241) (addr := elay.remAddr (r + 1) + 8 * w) (by decide) hpc2 dec_2241
    (by rw [hx13_2, sext12_zero, BitVec.add_zero]) hr_w_ok.1 hr_w_ok.2.1 hr_w_ok.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_ld_ex (idx := 2242) (addr := elay.remAddr (r + 1) + 8 * (w - 1)) (by decide) hpc3 dec_2242
    (by rw [(hr3 .x13 (by decide)).trans hx13_2, bv64_add_sext12_neg8 hr_ge8, hr_sub8]) hr_m1_ok.1 hr_m1_ok.2.1 hr_m1_ok.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ := step_ld_ex (idx := 2243) (addr := elay.remAddr (r + 1) + 8 * (w + 1)) (by decide) hpc4 dec_2243
    (by rw [(hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans hx13_2),
            show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide), hr_add8])
    hr_p1_ok.1 hr_p1_ok.2.1 hr_p1_ok.2.2 (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hregs5 : FPRegs elay.toFPLayout s5 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr5 reg hne.2.1).trans ((hr4 reg hne.2.2.2.2).trans ((hr3 reg hne.2.2.2.1).trans ((hr2 reg hne.1).trans (hr1 reg hne.2.2.1))))) hregs
  have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 Dw :=
    (hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28 (by decide)).trans hx28))))
  have hx29_5 : s5.getReg .x29 = BitVec.ofNat 64 ((D_r.toNat / 2 ^ (64 * (w - 1))) % 2 ^ 64) := by
    rw [hr5 .x29 (by decide), hr4 .x29 (by decide), hr3 .x29 (by decide), hr2 .x29 (by decide), hx29_1, hrd_D_m1]
  have hx30_5 : s5.getReg .x30 = BitVec.ofNat 64 ((rem.toNat / 2 ^ (64 * w)) % 2 ^ 64) := by
    rw [hr5 .x30 (by decide), hr4 .x30 (by decide), hx30_3, rdW_of_mem_eq (hm2.trans hm1), hrd_R_w]
  have hx31_5 : s5.getReg .x31 = BitVec.ofNat 64 ((rem.toNat / 2 ^ (64 * (w - 1))) % 2 ^ 64) := by
    rw [hr5 .x31 (by decide), hx31_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hrd_R_m1]
  have hx14_5v : s5.getReg .x14 = BitVec.ofNat 64 ((rem.toNat / 2 ^ (64 * (w + 1))) % 2 ^ 64) := by
    rw [hx14_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hrd_R_p1]
  have hr_pre := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
  have hrem_nat_lt : rem.toNat < 2 ^ 14 * D_r.toNat := by
    have hI : (rem.toNat : Int) < ((2 ^ 14 * D_r.toNat : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hrem_pos.le, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg hD_nn]
      exact hrem_lt
    exact Int.ofNat_lt.mp hI
  -- 2244: SRLI x15, x28, 48
  obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ := step_srli_nat_ex (regions := regions) (idx := 2244) (sh := 48) (by decide) hpc5 dec_2244 hx28_5 rfl (by decide) hDw_lt (by decide)
  by_cases h48 : 2 ^ 48 ≤ Dw
  · -- Case 3: Dw >= 2^48 -> lbl_iv_c48 (2265..2269)
    have hshift : fpNormShift D_r = 64 * w + 32 := by
      unfold fpNormShift fpNormCase; change 64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else _) - 16 = 64 * w + 32; rw [if_pos h48]; omega
    have hne48 : BitVec.ofNat 64 (Dw / 2 ^ 48) ≠ 0#64 := by
      intro h0; have htn := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; simp at htn; omega
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (idx := 2245) (target := lbl_iv_c48) (by decide) hpc6 dec_2245
      (Or.inl ⟨by rw [hx15_6, getReg_x0]; exact hne48, pc_branch_fwd (idx := 2245) (off := 80) (target := 2265) (by decide) (by decide)⟩)
    obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_srli_nat_ex (idx := 2265) (sh := 32) (by decide) hpc7 dec_2265
      ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5)) rfl (by decide) hDw_lt (by decide)
    have hrem_p1_lt : rem.toNat / 2 ^ (64 * (w + 1)) < 2 ^ 14 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith only [hrem_nat_lt, hspec.2.2]
    have hx14_7 : s7.getReg .x14 = BitVec.ofNat 64 (rem.toNat / 2 ^ (64 * (w + 1))) := by
      rw [hr7 .x14, hr6 .x14 (by decide), hx14_5v, Nat.mod_eq_of_lt (lt_trans hrem_p1_lt (by decide))]
    obtain ⟨s9, r9, hpc9, hm9, hx15_9, hr9⟩ := step_slli_nat_ex (idx := 2266) (sh := 32) (by decide) hpc8 dec_2266
      ((hr8 .x14 (by decide)).trans hx14_7) rfl (by decide) (by omega) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ := step_srli_nat_ex (idx := 2267) (sh := 32) (by decide) hpc9 dec_2267
      ((hr9 .x30 (by decide)).trans ((hr8 .x30 (by decide)).trans ((hr7 .x30).trans ((hr6 .x30 (by decide)).trans hx30_5))))
      rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_or_bv_ex (idx := 2268) (by decide) hpc10 dec_2268 hx13_10 ((hr10 .x15 (by decide)).trans hx15_9) (by decide)
    have hrw_div_lt : ((rem.toNat / 2 ^ (64 * w)) % 2 ^ 64) / 2 ^ 32 < 2 ^ 32 := by
      have := Nat.mod_lt (rem.toNat / 2 ^ (64 * w)) (by decide : 0 < 2 ^ 64); omega
    have hrem_div_eq : rem.toNat / 2 ^ (64 * (w + 1)) * 2 ^ 32 + ((rem.toNat / 2 ^ (64 * w)) % 2 ^ 64) / 2 ^ 32 =
        rem.toNat / 2 ^ (64 * w + 32) := div_comb_hi32 rem.toNat w
    have hx13_11v : s11.getReg .x13 = BitVec.ofNat 64 (rem.toNat / 2 ^ (64 * w + 32)) := by
      rw [hx13_11, bv64_or_comm_shift_add (by decide) hrw_div_lt (by omega), hrem_div_eq]
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_addi_nat_ex (idx := 2269) (rd := .x13) (off := 1) (by decide) hpc11 dec_2269 hx13_11v (by decide) (by decide) (by decide)
    have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x15 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 reg hne.2.1).trans ((hr11 reg hne.2.1).trans ((hr10 reg hne.2.1).trans ((hr9 reg hne.2.2).trans
        ((hr8 reg hne.1).trans ((hr7 reg).trans (hr6 reg hne.2.2))))))) hregs5
    have hd_eq : fpDLoFast D_r = Dw / 2 ^ 32 := by
      unfold fpDLoFast; rw [hshift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hr_eq : fpRHiFast rem D_r = rem.toNat / 2 ^ (64 * w + 32) + 1 := by unfold fpRHiFast; rw [hshift]
    have hr_tail := ((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
    refine ⟨s12, (hr_pre.thenDo hr_tail).mono (by omega) (by omega), hpc12,
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))))), hregs12,
      by rw [hr12 .x12 (by decide), hr11 .x12 (by decide), hr10 .x12 (by decide), hr9 .x12 (by decide), hx12_8, hd_eq],
      by rw [hx13_12, hr_eq]⟩
  · -- Dw < 2^48
    have hdiv48_0 : BitVec.ofNat 64 (Dw / 2 ^ 48) = 0#64 := by
      rw [Nat.div_eq_of_lt (by omega)]
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (idx := 2245) (target := 2246) (by decide) hpc6 dec_2245
      (Or.inr ⟨by rw [hx15_6, hdiv48_0, getReg_x0], rfl⟩)
    obtain ⟨s8, r8, hpc8, hm8, hx15_8, hr8⟩ := step_srli_nat_ex (idx := 2246) (sh := 32) (by decide) hpc7 dec_2246
      ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5)) rfl (by decide) hDw_lt (by decide)
    have hrem_w_lt : rem.toNat / 2 ^ (64 * w) < 2 ^ 62 := by
      have hD_lt48 : D_r.toNat < 2 ^ 48 * 2 ^ (64 * w) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega : Dw < 2 ^ 48)
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith only [hrem_nat_lt, hD_lt48]
    have hx30_8 : s8.getReg .x30 = BitVec.ofNat 64 (rem.toNat / 2 ^ (64 * w)) := by
      rw [hr8 .x30 (by decide), hr7 .x30, hr6 .x30 (by decide), hx30_5, Nat.mod_eq_of_lt (lt_trans hrem_w_lt (by decide))]
    by_cases h32 : 2 ^ 32 ≤ Dw
    · -- Case 2: 2^32 <= Dw < 2^48 -> lbl_iv_c32 (2261..2264)
      have hshift : fpNormShift D_r = 64 * w + 16 := by
        unfold fpNormShift fpNormCase; change 64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else if 2 ^ 32 ≤ Dw then 2 else _) - 16 = 64 * w + 16
        rw [if_neg h48, if_pos h32]; omega
      have hne32 : BitVec.ofNat 64 (Dw / 2 ^ 32) ≠ 0#64 := by
        intro h0; have htn := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; simp at htn; omega
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bne_ex (idx := 2247) (target := lbl_iv_c32) (by decide) hpc8 dec_2247
        (Or.inl ⟨by rw [hx15_8, getReg_x0]; exact hne32, pc_branch_fwd (idx := 2247) (off := 56) (target := 2261) (by decide) (by decide)⟩)
      obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_srli_nat_ex (idx := 2261) (sh := 16) (by decide) hpc9 dec_2261
        ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5)))) rfl (by decide) hDw_lt (by decide)
      obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_srli_nat_ex (idx := 2262) (sh := 16) (by decide) hpc10 dec_2262
        ((hr10 .x30 (by decide)).trans ((hr9 .x30).trans hx30_8)) rfl (by decide) (lt_trans hrem_w_lt (by decide)) (by decide)
      obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_addi_nat_ex (idx := 2263) (rd := .x13) (off := 1) (by decide) hpc11 dec_2263 hx13_11 (by decide) (by decide) (by decide)
      obtain ⟨s13, r13, hpc13, hm13, hr13⟩ := step_j_ex (idx := 2264) (target := lbl_iv_div) (by decide) hpc12 dec_2264
        (pc_jal_fwd (idx := 2264) (off := 24) (target := 2270) (by decide) (by decide))
      have hregs13 : FPRegs elay.toFPLayout s13 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x15 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr13 reg).trans ((hr12 reg hne.2.1).trans ((hr11 reg hne.2.1).trans ((hr10 reg hne.1).trans
          ((hr9 reg).trans ((hr8 reg hne.2.2).trans ((hr7 reg).trans (hr6 reg hne.2.2)))))))) hregs5
      have hd_eq : fpDLoFast D_r = Dw / 2 ^ 16 := by unfold fpDLoFast; rw [hshift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hr_eq : fpRHiFast rem D_r = (rem.toNat / 2 ^ (64 * w)) / 2 ^ 16 + 1 := by
        unfold fpRHiFast; rw [hshift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hr_tail := (((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
        (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)
      refine ⟨s13, (hr_pre.thenDo hr_tail).mono (by omega) (by omega), hpc13,
        hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s))))))), hregs13,
        by rw [hr13 .x12, hr12 .x12 (by decide), hr11 .x12 (by decide), hx12_10, hd_eq],
        by rw [hr13 .x13, hx13_12, hr_eq]⟩
    · -- Dw < 2^32
      have hdiv32_0 : BitVec.ofNat 64 (Dw / 2 ^ 32) = 0#64 := by rw [Nat.div_eq_of_lt (by omega)]
      obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_bne_ex (idx := 2247) (target := 2248) (by decide) hpc8 dec_2247
        (Or.inr ⟨by rw [hx15_8, hdiv32_0, getReg_x0], rfl⟩)
      obtain ⟨s10, r10, hpc10, hm10, hx15_10, hr10⟩ := step_srli_nat_ex (idx := 2248) (sh := 16) (by decide) hpc9 dec_2248
        ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5)))) rfl (by decide) hDw_lt (by decide)
      by_cases h16 : 2 ^ 16 ≤ Dw
      · -- Case 1: 2^16 <= Dw < 2^32 -> lbl_iv_c16 (2258..2260)
        have hshift : fpNormShift D_r = 64 * w := by
          unfold fpNormShift fpNormCase
          change 64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else if 2 ^ 32 ≤ Dw then 2 else if 2 ^ 16 ≤ Dw then 1 else 0) - 16 = 64 * w
          rw [if_neg h48, if_neg h32, if_pos h16]; omega
        have hne16 : BitVec.ofNat 64 (Dw / 2 ^ 16) ≠ 0#64 := by
          intro h0; have htn := congrArg BitVec.toNat h0
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn; simp at htn; omega
        obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_bne_ex (idx := 2249) (target := lbl_iv_c16) (by decide) hpc10 dec_2249
          (Or.inl ⟨by rw [hx15_10, getReg_x0]; exact hne16, pc_branch_fwd (idx := 2249) (off := 36) (target := 2258) (by decide) (by decide)⟩)
        obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_addi_nat_ex (idx := 2258) (rd := .x12) (off := 0) (by decide) hpc11 dec_2258
          ((hr11 .x28).trans ((hr10 .x28 (by decide)).trans ((hr9 .x28).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28).trans ((hr6 .x28 (by decide)).trans hx28_5))))))
          (by decide) (by decide) (by decide)
        rw [Nat.add_zero] at hx12_12
        obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_addi_nat_ex (idx := 2259) (rd := .x13) (off := 1) (by decide) hpc12 dec_2259
          ((hr12 .x30 (by decide)).trans ((hr11 .x30).trans ((hr10 .x30 (by decide)).trans ((hr9 .x30).trans hx30_8)))) (by decide) (by decide) (by decide)
        obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_j_ex (idx := 2260) (target := lbl_iv_div) (by decide) hpc13 dec_2260
          (pc_jal_fwd (idx := 2260) (off := 40) (target := 2270) (by decide) (by decide))
        have hregs14 : FPRegs elay.toFPLayout s14 := FPRegs.of_sregs (fun reg hmem => by
          have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x15 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr14 reg).trans ((hr13 reg hne.2.1).trans ((hr12 reg hne.1).trans ((hr11 reg).trans ((hr10 reg hne.2.2).trans
            ((hr9 reg).trans ((hr8 reg hne.2.2).trans ((hr7 reg).trans (hr6 reg hne.2.2))))))))) hregs5
        have hd_eq : fpDLoFast D_r = Dw := by unfold fpDLoFast; rw [hshift]
        have hr_eq : fpRHiFast rem D_r = rem.toNat / 2 ^ (64 * w) + 1 := by unfold fpRHiFast; rw [hshift]
        have hr_tail := ((((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
          (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
          (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
        refine ⟨s14, (hr_pre.thenDo hr_tail).mono (by omega) (by omega), hpc14,
          hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))))))), hregs14,
          by rw [hr14 .x12, hr13 .x12 (by decide), hx12_12, hd_eq],
          by rw [hr14 .x13, hx13_13, hr_eq]⟩
      · -- Case 0: 1 <= Dw < 2^16 -> 2250..2257
        have hshift : fpNormShift D_r = 64 * w - 16 := by
          unfold fpNormShift fpNormCase
          change 64 * w + 16 * (if 2 ^ 48 ≤ Dw then 3 else if 2 ^ 32 ≤ Dw then 2 else if 2 ^ 16 ≤ Dw then 1 else 0) - 16 = 64 * w - 16
          rw [if_neg h48, if_neg h32, if_neg h16]; omega
        have hdiv16_0 : BitVec.ofNat 64 (Dw / 2 ^ 16) = 0#64 := by rw [Nat.div_eq_of_lt (by omega)]
        obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_bne_ex (idx := 2249) (target := 2250) (by decide) hpc10 dec_2249
          (Or.inr ⟨by rw [hx15_10, hdiv16_0, getReg_x0], rfl⟩)
        have hkeep11 : ∀ reg, reg ≠ .x15 → s11.getReg reg = s5.getReg reg := fun reg h15 =>
          (hr11 reg).trans ((hr10 reg h15).trans ((hr9 reg).trans ((hr8 reg h15).trans ((hr7 reg).trans (hr6 reg h15)))))
        obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_slli_nat_ex (idx := 2250) (sh := 16) (by decide) hpc11 dec_2250
          ((hkeep11 .x28 (by decide)).trans hx28_5) rfl (by decide) (by omega) (by decide)
        obtain ⟨s13, r13, hpc13, hm13, hx15_13, hr13⟩ := step_srli_nat_ex (idx := 2251) (sh := 48) (by decide) hpc12 dec_2251
          ((hr12 .x29 (by decide)).trans ((hkeep11 .x29 (by decide)).trans hx29_5)) rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide)
        obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_or_bv_ex (idx := 2252) (by decide) hpc13 dec_2252
          ((hr13 .x12 (by decide)).trans hx12_12) hx15_13 (by decide)
        have hrem_w_lt30 : rem.toNat / 2 ^ (64 * w) < 2 ^ 30 := by
          have hD_lt16 : D_r.toNat < 2 ^ 16 * 2 ^ (64 * w) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega : Dw < 2 ^ 16)
          rw [Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith only [hrem_nat_lt, hD_lt16]
        obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_slli_nat_ex (idx := 2253) (sh := 16) (by decide) hpc14 dec_2253
          ((hr14 .x30 (by decide)).trans ((hr13 .x30 (by decide)).trans ((hr12 .x30 (by decide)).trans ((hkeep11 .x30 (by decide)).trans
            (by rw [hx30_5, Nat.mod_eq_of_lt (lt_trans hrem_w_lt30 (by decide))]))))) rfl (by decide) (by omega) (by decide)
        obtain ⟨s16, r16, hpc16, hm16, hx15_16, hr16⟩ := step_srli_nat_ex (idx := 2254) (sh := 48) (by decide) hpc15 dec_2254
          ((hr15 .x31 (by decide)).trans ((hr14 .x31 (by decide)).trans ((hr13 .x31 (by decide)).trans ((hr12 .x31 (by decide)).trans ((hkeep11 .x31 (by decide)).trans hx31_5)))))
          rfl (by decide) (Nat.mod_lt _ (by decide)) (by decide)
        obtain ⟨s17, r17, hpc17, hm17, hx13_17, hr17⟩ := step_or_bv_ex (idx := 2255) (by decide) hpc16 dec_2255
          ((hr16 .x13 (by decide)).trans hx13_15) hx15_16 (by decide)
        have hcomb_eq : ∀ n : Nat, n / 2 ^ (64 * w) * 2 ^ 16 + ((n / 2 ^ (64 * (w - 1))) % 2 ^ 64) / 2 ^ 48 =
            n / 2 ^ (64 * w - 16) := fun n => div_comb_low16 n w hw1
        have hx12_14v : s14.getReg .x12 = BitVec.ofNat 64 (fpDLoFast D_r) := by
          have hmod_lt := Nat.mod_lt (D_r.toNat / 2 ^ (64 * (w - 1))) (by decide : 0 < 2 ^ 64)
          rw [hx12_14, bv64_or_shift_add (by decide) (by omega) (by omega), hcomb_eq D_r.toNat]
          unfold fpDLoFast; rw [hshift]
        have hx13_17v : s17.getReg .x13 = BitVec.ofNat 64 (rem.toNat / 2 ^ (64 * w - 16)) := by
          have hmod_lt := Nat.mod_lt (rem.toNat / 2 ^ (64 * (w - 1))) (by decide : 0 < 2 ^ 64)
          rw [hx13_17, bv64_or_shift_add (by decide) (by omega) (by omega), hcomb_eq rem.toNat]
        obtain ⟨s18, r18, hpc18, hm18, hx13_18, hr18⟩ := step_addi_nat_ex (idx := 2256) (rd := .x13) (off := 1) (by decide) hpc17 dec_2256 hx13_17v (by decide) (by decide) (by decide)
        obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (idx := 2257) (target := lbl_iv_div) (by decide) hpc18 dec_2257
          (pc_jal_fwd (idx := 2257) (off := 52) (target := 2270) (by decide) (by decide))
        have hregs19 : FPRegs elay.toFPLayout s19 := FPRegs.of_sregs (fun reg hmem => by
          have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x15 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr19 reg).trans ((hr18 reg hne.2.1).trans ((hr17 reg hne.2.1).trans ((hr16 reg hne.2.2).trans
            ((hr15 reg hne.2.1).trans ((hr14 reg hne.1).trans ((hr13 reg hne.2.2).trans ((hr12 reg hne.1).trans (hkeep11 reg hne.2.2))))))))) hregs5
        have hr_eq : fpRHiFast rem D_r = rem.toNat / 2 ^ (64 * w - 16) + 1 := by unfold fpRHiFast; rw [hshift]
        have hr_tail1 := ((((((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo
          (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
        have hr_tail2 : GuardedRunsLe regions s12 s19 _ _ := ((((((GuardedRunsLe.of_exact r13).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
          (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
        refine ⟨s19, ((hr_pre.thenDo hr_tail1).thenDo hr_tail2).mono (by omega) (by omega), hpc19,
          hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans
            (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s))))))))))))), hregs19,
          by rw [hr19 .x12, hr18 .x12 (by decide), hr17 .x12 (by decide), hr16 .x12 (by decide), hr15 .x12 (by decide), hx12_14v],
          by rw [hr19 .x13, hx13_18, hr_eq]⟩

private theorem run_iv_sq_lp {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {q32 : Nat} (hq32_lt : q32 < 2 ^ 47) :
    ∀ (j acc : Nat) (s : State),
      acc + 2 ^ (j + 1) ≤ 2 ^ 24 →
      acc * acc ≤ q32 →
      q32 < (acc + 2 ^ (j + 1)) * (acc + 2 ^ (j + 1)) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_iv_sq_lp) →
      FPRegs elay.toFPLayout s →
      s.getReg .x14 = BitVec.ofNat 64 q32 →
      s.getReg .x15 = BitVec.ofNat 64 acc →
      s.getReg .x16 = BitVec.ofNat 64 (2 ^ j) →
      ∃ sf : State, GuardedRunsLe regions s sf (7 * (j + 1)) (7 * (j + 1)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 2283) ∧
        sf.mem = s.mem ∧
        FPRegs elay.toFPLayout sf ∧
        sf.getReg .x15 = BitVec.ofNat 64 (Nat.sqrt q32) := by
  intro j
  induction j with
  | zero =>
    intro acc s hle hlo hhi hpc hregs hx14 hx15 hx16
    have ht_lt : acc + 1 < 2 ^ 24 := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx17_1, hr1⟩ := step_add_nat_ex (regions := regions) (idx := 2277) (by decide) hpc dec_2277 hx15 hx16 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_mul_nat_ex (regions := regions) (idx := 2278) (by decide) hpc1 dec_2278 hx17_1 hx17_1 (by decide)
    have hsq_lt64 : (acc + 1) * (acc + 1) < 2 ^ 64 := by nlinarith
    have hq_lt64 : q32 < 2 ^ 64 := lt_trans hq32_lt (by decide)
    have hult_iff : BitVec.ult (s2.getReg .x14) (s2.getReg .x28) = true ↔ q32 < (acc + 1) * (acc + 1) := by
      rw [hr2 .x14 (by decide), hr1 .x14 (by decide), hx14, hx28_2]
      simp only [pow_zero]
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hq_lt64, Nat.mod_eq_of_lt hsq_lt64]
    by_cases hlt : q32 < (acc + 1) * (acc + 1)
    · have hsqrt : acc = Nat.sqrt q32 :=
        le_antisymm (Nat.le_sqrt.mpr hlo) (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [pow_two] using hlt)))
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 2279) (target := lbl_iv_sq_skip) (by decide) hpc2 dec_2279
        (Or.inl ⟨hult_iff.mpr hlt, pc_branch_fwd (idx := 2279) (off := 8) (target := 2281) (by decide) (by decide)⟩)
      obtain ⟨s4, r4, hpc4, hm4, hx16_4, hr4⟩ := step_srli_nat_ex (idx := 2281) (sh := 1) (by decide) hpc3 dec_2281
        ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16))) rfl (by decide) (by decide) (by decide)
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bne_ex (idx := 2282) (target := 2283) (by decide) hpc4 dec_2282
        (Or.inr ⟨by rw [hx16_4, getReg_x0]; rfl, rfl⟩)
      have hregs5 : FPRegs elay.toFPLayout s5 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 reg).trans ((hr4 reg hne.1).trans ((hr3 reg).trans ((hr2 reg hne.2.2).trans (hr1 reg hne.2.1))))) hregs
      refine ⟨s5, (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega),
        hpc5, hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), hregs5,
        by rw [hr5 .x15, hr4 .x15 (by decide), hr3 .x15, hr2 .x15 (by decide), hr1 .x15 (by decide), hx15, hsqrt]⟩
    · have hge : (acc + 1) * (acc + 1) ≤ q32 := Nat.le_of_not_lt hlt
      have hsqrt : acc + 1 = Nat.sqrt q32 :=
        le_antisymm (Nat.le_sqrt.mpr hge) (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by simpa [pow_two, Nat.add_assoc] using hhi)))
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 2279) (target := 2280) (by decide) hpc2 dec_2279
        (Or.inr ⟨Bool.eq_false_iff.mpr (mt hult_iff.mp hlt), rfl⟩)
      obtain ⟨s4, r4, hpc4, hm4, hx15_4, hr4⟩ := step_addi_nat_ex (idx := 2280) (rd := .x15) (off := 0) (by decide) hpc3 dec_2280
        ((hr3 .x17).trans ((hr2 .x17 (by decide)).trans hx17_1)) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx15_4
      obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ := step_srli_nat_ex (idx := 2281) (sh := 1) (by decide) hpc4 dec_2281
        ((hr4 .x16 (by decide)).trans ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16))))
        rfl (by decide) (by decide) (by decide)
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (idx := 2282) (target := 2283) (by decide) hpc5 dec_2282
        (Or.inr ⟨by rw [hx16_5, getReg_x0]; rfl, rfl⟩)
      have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr6 reg).trans ((hr5 reg hne.2.1).trans ((hr4 reg hne.1).trans ((hr3 reg).trans ((hr2 reg hne.2.2.2).trans (hr1 reg hne.2.2.1)))))) hregs
      refine ⟨s6, ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
          (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).mono (by omega) (by omega),
        hpc6, hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hregs6,
        by rw [hr6 .x15, hr5 .x15 (by decide), hx15_4, show 2 ^ 0 = 1 by decide, hsqrt]⟩
  | succ j' ih =>
    intro acc s hle hlo hhi hpc hregs hx14 hx15 hx16
    have hpow_step : 2 ^ (j' + 1 + 1) = 2 ^ (j' + 1) + 2 ^ (j' + 1) := by rw [Nat.pow_succ]; omega
    have hpow_le24 : 2 ^ (j' + 1) ≤ 2 ^ 24 := by omega
    have hpow_j_lt64 : 2 ^ (j' + 1) < 2 ^ 64 := lt_of_le_of_lt hpow_le24 (by decide)
    have hacc_lt24 : acc < 2 ^ 24 := by nlinarith only [hlo, hq32_lt]
    have ht_lt25 : acc + 2 ^ (j' + 1) ≤ 2 ^ 25 := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx17_1, hr1⟩ := step_add_nat_ex (regions := regions) (idx := 2277) (by decide) hpc dec_2277 hx15 hx16 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_mul_nat_ex (regions := regions) (idx := 2278) (by decide) hpc1 dec_2278 hx17_1 hx17_1 (by decide)
    have hsq_lt64 : (acc + 2 ^ (j' + 1)) * (acc + 2 ^ (j' + 1)) < 2 ^ 64 :=
      lt_of_le_of_lt (Nat.mul_le_mul ht_lt25 ht_lt25) (by decide)
    have hq_lt64 : q32 < 2 ^ 64 := lt_trans hq32_lt (by decide)
    have hult_iff : BitVec.ult (s2.getReg .x14) (s2.getReg .x28) = true ↔ q32 < (acc + 2 ^ (j' + 1)) * (acc + 2 ^ (j' + 1)) := by
      rw [hr2 .x14 (by decide), hr1 .x14 (by decide), hx14, hx28_2, BitVec.ult_iff_toNat_lt,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt64, Nat.mod_eq_of_lt hsq_lt64]
    have hdiv2_eq : 2 ^ (j' + 1) / 2 ^ 1 = 2 ^ j' := by rw [Nat.pow_succ, pow_one, Nat.mul_div_cancel _ (by decide)]
    have hdiv2_ne : BitVec.ofNat 64 (2 ^ j') ≠ 0#64 := by
      intro h0; have htn := congrArg BitVec.toNat h0
      have hlt64 : 2 ^ j' < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ j')) hpow_j_lt64
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, show (0#64).toNat = 0 from rfl] at htn
      have hpos : 0 < 2 ^ j' := by positivity
      omega
    by_cases hlt : q32 < (acc + 2 ^ (j' + 1)) * (acc + 2 ^ (j' + 1))
    · obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 2279) (target := lbl_iv_sq_skip) (by decide) hpc2 dec_2279
        (Or.inl ⟨hult_iff.mpr hlt, pc_branch_fwd (idx := 2279) (off := 8) (target := 2281) (by decide) (by decide)⟩)
      obtain ⟨s4, r4, hpc4, hm4, hx16_4, hr4⟩ := step_srli_nat_ex (idx := 2281) (sh := 1) (by decide) hpc3 dec_2281
        ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16))) rfl (by decide) hpow_j_lt64 (by decide)
      rw [hdiv2_eq] at hx16_4
      obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bne_ex (idx := 2282) (target := lbl_iv_sq_lp) (by decide) hpc4 dec_2282
        (Or.inl ⟨by rw [hx16_4, getReg_x0]; exact hdiv2_ne, pc_branch_bwd (idx := 2282) (off := 8172) (target := 2277) (by decide) (by decide) (by decide) (by decide)⟩)
      have hregs5 : FPRegs elay.toFPLayout s5 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 reg).trans ((hr4 reg hne.1).trans ((hr3 reg).trans ((hr2 reg hne.2.2).trans (hr1 reg hne.2.1))))) hregs
      obtain ⟨sf, rf, hpcf, hmf, hregsf, hxf15⟩ := ih acc s5 (by omega) hlo hlt hpc5 hregs5
        ((hr5 .x14).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14)))))
        ((hr5 .x15).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15)))))
        ((hr5 .x16).trans hx16_4)
      have hr_step := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
      exact ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hregsf, hxf15⟩
    · have hge : (acc + 2 ^ (j' + 1)) * (acc + 2 ^ (j' + 1)) ≤ q32 := Nat.le_of_not_lt hlt
      obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_bltu_ex (idx := 2279) (target := 2280) (by decide) hpc2 dec_2279
        (Or.inr ⟨Bool.eq_false_iff.mpr (mt hult_iff.mp hlt), rfl⟩)
      obtain ⟨s4, r4, hpc4, hm4, hx15_4, hr4⟩ := step_addi_nat_ex (idx := 2280) (rd := .x15) (off := 0) (by decide) hpc3 dec_2280
        ((hr3 .x17).trans ((hr2 .x17 (by decide)).trans hx17_1)) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx15_4
      obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ := step_srli_nat_ex (idx := 2281) (sh := 1) (by decide) hpc4 dec_2281
        ((hr4 .x16 (by decide)).trans ((hr3 .x16).trans ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16))))
        rfl (by decide) hpow_j_lt64 (by decide)
      rw [hdiv2_eq] at hx16_5
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_bne_ex (idx := 2282) (target := lbl_iv_sq_lp) (by decide) hpc5 dec_2282
        (Or.inl ⟨by rw [hx16_5, getReg_x0]; exact hdiv2_ne, pc_branch_bwd (idx := 2282) (off := 8172) (target := 2277) (by decide) (by decide) (by decide) (by decide)⟩)
      have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x15 ∧ reg ≠ .x16 ∧ reg ≠ .x17 ∧ reg ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr6 reg).trans ((hr5 reg hne.2.1).trans ((hr4 reg hne.1).trans ((hr3 reg).trans ((hr2 reg hne.2.2.2).trans (hr1 reg hne.2.2.1)))))) hregs
      obtain ⟨sf, rf, hpcf, hmf, hregsf, hxf15⟩ := ih (acc + 2 ^ (j' + 1)) s6 (by omega) hge (by simpa [hpow_step, Nat.add_assoc] using hhi) hpc6 hregs6
        ((hr6 .x14).trans ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14).trans ((hr2 .x14 (by decide)).trans ((hr1 .x14 (by decide)).trans hx14))))))
        ((hr6 .x15).trans ((hr5 .x15 (by decide)).trans hx15_4))
        ((hr6 .x16).trans hx16_5)
      have hr_step := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)
      exact ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hmf.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), hregsf, hxf15⟩

/-- Part 2a of `en128_fresh` (`2222..2291 → 2292`): computes 3-limb `slot 15 = fpRad64Fast rem D_r` in `≤ 250 + 6 * FP_L_W` cycles! -/
private theorem run_en128_rad64_fast {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {rem D_r : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hD_lt : D_r < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_iv))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hD_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r) :
    ∃ sf : State, GuardedRunsLe regions s sf (250 + 6 * FP_L_W) (250 + 6 * FP_L_W) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2292) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 15) 3 = fpRad64Fast rem D_r := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have hs15_3 : BufOk regions (elay.slot 15) 3 true :=
    (elay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)
  have hs15_w0 := hs15_3.word (show 0 < 3 by decide)
  have hs15_w1 := hs15_3.word (show 1 < 3 by decide)
  have hs15_w2 := hs15_3.word (show 2 < 3 by decide)
  -- 2222..2232: x10 = dAddr(a+r), x11 = remAddr(r+1), x6 = FP_L_W - 1
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2222) (addr := elay.sb + 240) (by decide) hpc dec_2222
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2223) (addr := elay.eb + 24) (by decide) hpc1 dec_2223
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_2, rdW_of_mem_eq hm1, hcur]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2224) (addr := elay.eb + 8) (by decide) hpc2 dec_2224
    (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_add_nat_ex (idx := 2225) (by decide) hpc3 dec_2225
    (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.ha]) ((hr3 .x6 (by decide)).trans hx6_2v) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_mul_nat_ex (idx := 2226) (by decide) hpc4 dec_2226 hx10_4
    ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (idx := 2227) (by decide) hpc5 dec_2227
    ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans ((hr3 .x23 (by decide)).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans hregs.hx23)))))
    hx10_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_addi_nat_ex (idx := 2228) (rd := .x11) (off := 1) (by decide) hpc6 dec_2228
    ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2v)))) (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_mul_nat_ex (idx := 2229) (by decide) hpc7 dec_2229 hx11_7
    ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans
      ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))))) (by decide)
  have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans
      ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v))))))
  obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_ld_ex (idx := 2230) (addr := elay.eb + 96) (by decide) hpc8 dec_2230
    (by rw [hx5_8, show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)]) he96.1 he96.2.1 he96.2.2 (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (idx := 2231) (by decide) hpc9 dec_2231
    (by rw [hx7_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))), hptrs.hprem])
    ((hr9 .x11 (by decide)).trans hx11_8) (by decide)
  have hregs10 : FPRegs elay.toFPLayout s10 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr10 reg hne.2.2.2.2).trans ((hr9 reg hne.2.2.1).trans ((hr8 reg hne.2.2.2.2).trans ((hr7 reg hne.2.2.2.2).trans
      ((hr6 reg hne.2.2.2.1).trans ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans
        ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))))))) hregs
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_addi_neg1_ex (idx := 2232) (by decide) hpc10 dec_2232 hregs10.hx9 (by decide) (by decide) (by decide)
  have hm11_s : s11.mem = s.mem := hm11.trans (hm10.trans hm9_s)
  have hregs11 : FPRegs elay.toFPLayout s11 := FPRegs.of_sregs (fun reg hmem => hr11 reg (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs10
  have hw_le := fpTopLimb_lt hD_ge hD_lt
  have hw_sub : fpTopLimb D_r + (FP_L_W - 1 - fpTopLimb D_r) = FP_L_W - 1 := by
    have : fpTopLimb D_r ≤ FP_L_W - 1 := by omega
    omega
  -- 2233..2238: iv_scan
  obtain ⟨s12, r12, hpc12, hm12, hregs12, _, hx7_12, _, hx11_12, hx12_12, hx28_12⟩ :=
    run_iv_scan elay hrq hab hD_ge hD_lt (FP_L_W - 1 - fpTopLimb D_r) s11 (by rw [hw_sub]; decide) hpc11 hregs11
      (by rw [hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hx10_6]; rfl)
      (by rw [hr11 .x11 (by decide), hx11_10]; rfl)
      (by rw [hx6_11, hw_sub])
      (by rw [getS_of_mem_eq hm11_s, hD_mem])
  -- 2239..2269: iv_norm
  obtain ⟨s13, r13, hpc13, hm13, hregs13, hx12_13, hx13_13⟩ :=
    run_iv_norm elay hrq hab hq_le hD_ge hD_lt hrem_pos hrem_lt hpc12 hregs12 hx7_12 hx11_12 hx12_12 hx28_12
      (by rw [getS_of_mem_eq (hm12.trans hm11_s), hD_mem]) (by rw [getS_of_mem_eq (hm12.trans hm11_s), hrem_mem])
  have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
  -- 2270..2276: lbl_iv_div
  have hd_bnds := fpDLoFast_bounds hD_ge
  have hfast := fpFast_range_bounds hD_ge hrem_pos hrem_lt
  obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_slli_nat_ex (idx := 2270) (sh := 16) (by decide) hpc13 dec_2270 hx13_13 rfl (by decide) (by omega) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx14_15, hr15⟩ := step_divu_nat_ex (idx := 2271) (by decide) hpc14 dec_2271 hx13_14 ((hr14 .x12 (by decide)).trans hx12_13)
    (by omega) (by omega) (by omega) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx14_16, hr16⟩ := step_addi_nat_ex (idx := 2272) (rd := .x14) (off := 1) (by decide) hpc15 dec_2272 hx14_15 (by decide) (by decide) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx14_17, hr17⟩ := step_slli_nat_ex (idx := 2273) (sh := 16) (by decide) hpc16 dec_2273 hx14_16 rfl (by decide)
    (by unfold fpQ16Fast at hfast; omega) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx15_18, hr18⟩ := step_li_nat_ex (idx := 2274) (rd := .x15) (rd_nat := 0) (by decide) hpc17 dec_2274 (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx16_19, hr19⟩ := step_li_nat_ex (idx := 2275) (rd := .x16) (rd_nat := 1) (by decide) hpc18 dec_2275 (by decide) (by decide) (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx16_20, hr20⟩ := step_slli_nat_ex (idx := 2276) (sh := 23) (by decide) hpc19 dec_2276 hx16_19 rfl (by decide) (by decide) (by decide)
  have hregs20 : FPRegs elay.toFPLayout s20 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr20 reg hne.2.2.2).trans ((hr19 reg hne.2.2.2).trans ((hr18 reg hne.2.2.1).trans ((hr17 reg hne.2.1).trans
      ((hr16 reg hne.2.1).trans ((hr15 reg hne.2.1).trans (hr14 reg hne.1))))))) hregs13
  have hm20_s : s20.mem = s.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_s))))))
  -- 2277..2282: 24-step binary isqrt64
  obtain ⟨s21, r21, hpc21, hm21, hregs21, hx15_21⟩ := run_iv_sq_lp elay (q32 := fpQ32Fast rem D_r) hfast.2.2.1 23 0 s20
    (by decide) (by omega) (by have := hfast.2.2.1; omega) hpc20 hregs20
    ((hr20 .x14 (by decide)).trans ((hr19 .x14 (by decide)).trans ((hr18 .x14 (by decide)).trans hx14_17)))
    ((hr20 .x15 (by decide)).trans ((hr19 .x15 (by decide)).trans hx15_18))
    (by simpa using hx16_20)
  -- 2283..2291: rad16 := sqrt + 1; store rad64Fast = rad16 << 48 into slot 15 (3 limbs)
  obtain ⟨s22, r22, hpc22, hm22, hx15_22, hr22⟩ := step_addi_nat_ex (idx := 2283) (rd := .x15) (off := 1) (by decide) hpc21 dec_2283 hx15_21 (by decide) (by decide) (by decide)
  have hregs22 : FPRegs elay.toFPLayout s22 := FPRegs.of_sregs (fun reg hmem => hr22 reg (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs21
  obtain ⟨s23, r23, hpc23, hm23, hx10_23, hr23⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2284) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc22 hregs22.hx18 hregs22.hx22 dec_2284 dec_2285 dec_2286
  have hx15_23 : s23.getReg .x15 = BitVec.ofNat 64 (fpRad16Fast rem D_r) := (hr23 .x15 (by decide)).trans hx15_22
  have hrad16_lt64 : fpRad16Fast rem D_r < 2 ^ 64 := lt_of_le_of_lt hfast.2.2.2.1 (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx28_24, hr24⟩ := step_slli_mod_ex (idx := 2287) (sh := 48) (by decide) hpc23 dec_2287 hx15_23 rfl (by decide) hrad16_lt64 (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx29_25, hr25⟩ := step_srli_nat_ex (idx := 2288) (sh := 16) (by decide) hpc24 dec_2288
    ((hr24 .x15 (by decide)).trans hx15_23) rfl (by decide) hrad16_lt64 (by decide)
  have hx10_25 : s25.getReg .x10 = BitVec.ofNat 64 (elay.slot 15) := (hr25 .x10 (by decide)).trans ((hr24 .x10 (by decide)).trans hx10_23)
  obtain ⟨s26, r26, hpc26, hwr26, hfr26, hr26⟩ := step_sd_ex (idx := 2289) (addr := elay.slot 15) (by decide) hpc25 dec_2289
    (by rw [hx10_25, sext12_zero, BitVec.add_zero]) hs15_w0.1 hs15_w0.2.1 hs15_w0.2.2
  obtain ⟨s27, r27, hpc27, hwr27, hfr27, hr27⟩ := step_sd_ex (idx := 2290) (addr := elay.slot 15 + 8) (by decide) hpc26 dec_2290
    (by rw [(hr26 .x10).trans hx10_25, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hs15_w1.1 hs15_w1.2.1 hs15_w1.2.2
  obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (idx := 2291) (addr := elay.slot 15 + 16) (by decide) hpc27 dec_2291
    (by rw [(hr27 .x10).trans ((hr26 .x10).trans hx10_25), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hs15_w2.1 hs15_w2.2.1 hs15_w2.2.2
  have hregs28 : FPRegs elay.toFPLayout s28 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr28 reg).trans ((hr27 reg).trans ((hr26 reg).trans ((hr25 reg hne.2.2).trans ((hr24 reg hne.2.1).trans (hr23 reg hne.1)))))) hregs22
  have hm25_s : s25.mem = s.mem := hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans hm20_s))))
  have hmem28_s : MemExcept s s28 (EnumScratchMod elay) := fun addr ha hnot => by
    have hne : addr ≠ elay.slot 15 ∧ addr ≠ elay.slot 15 + 8 ∧ addr ≠ elay.slot 15 + 16 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro heq; apply hnot; unfold EnumScratchMod InRange; exact Or.inr (Or.inr (Or.inr ⟨by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at heq ⊢; omega, by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at heq ⊢; omega⟩)))
    rw [hfr28 addr ha hne.2.2, hfr27 addr ha hne.2.1, hfr26 addr ha hne.1, rdW_of_mem_eq hm25_s]
  have hs15_val : getS s28 (elay.slot 15) 3 = fpRad64Fast rem D_r := by
    have hlt15 := hs15_3.lt_pow64
    have hw0 : rdW s28 (elay.slot 15) = BitVec.ofNat 64 ((fpRad16Fast rem D_r * 2 ^ 48) % 2 ^ 64) := by
      rw [hfr28 _ (by omega) (by omega), hfr27 _ (by omega) (by omega), hwr26, hr25 .x28 (by decide), hx28_24]
    have hw1 : rdW s28 (elay.slot 15 + 8) = BitVec.ofNat 64 (fpRad16Fast rem D_r / 2 ^ 16) := by
      rw [hfr28 _ (by omega) (by omega), hwr27, hr26 .x29, hx29_25]
    have hw2 : rdW s28 (elay.slot 15 + 16) = 0#64 := by rw [hwr28, hr27 .x0, hr26 .x0, getReg_x0]
    have hU : getU s28 (elay.slot 15) 3 = fpRad16Fast rem D_r * 2 ^ 48 := by
      unfold getU
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        mul_zero, add_zero, pow_zero, Nat.mul_one]
      rw [hw0, hw1, show elay.slot 15 + 8 * 2 = elay.slot 15 + 16 by omega, hw2]
      simp only [BitVec.toNat_ofNat, Nat.mod_mod, Nat.zero_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hrad16_lt64), zero_mul, add_zero]
      have hdm := Nat.div_add_mod (fpRad16Fast rem D_r) (2 ^ 16)
      have hmod16 : (fpRad16Fast rem D_r * 2 ^ 48) % 2 ^ 64 = (fpRad16Fast rem D_r % 2 ^ 16) * 2 ^ 48 := by
        rw [show (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 by decide, Nat.mul_mod_mul_right]
      rw [hmod16]; nlinarith only [hdm]
    unfold getS; rw [hU]
    have hlt191 : fpRad16Fast rem D_r * 2 ^ 48 < 2 ^ (64 * 3 - 1) := by have := hfast.2.2.2.1; omega
    rw [if_pos hlt191]; unfold fpRad64Fast; push_cast; rfl
  have hr_p1 := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
    ((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11))
  have hr_p2 := (r12.thenDo r13).thenDo (((((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo
    (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
    (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20))
  have hr_p3 := (r21.thenDo (GuardedRunsLe.of_exact r22)).thenDo
    (((((r23.thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
      (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28))
  exact ⟨s28, ((hr_p1.thenDo hr_p2).thenDo hr_p3).mono (by omega) (by omega), hpc28, hregs28, hmem28_s, hs15_val⟩

/-! ## Section 4: `run_en128_iv_fast` (`2222..2351 → 2352`) -/

/-- Part 2 of `en128_fresh` (`2222..2351 → 2352`): computes `hiArr[r] = fpHiFast` & `xArr[r] = fpLoFast`
as 2-limb signed `int128` entries in `≤ cyEn128FreshIv` (`1,164`) cycles! -/
theorem run_en128_iv_fast {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {rem D_r sj : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hD_ge : (2 : Int) ^ 64 ≤ D_r) (hD_lt : D_r < (2 : Int) ^ (64 * (FP_L_W - 1)))
    (hrem_pos : 0 < rem) (hrem_lt : rem < 2 ^ 14 * D_r)
    (hsj64_bnd : |fpSj64 FP_P sj| < 2 ^ 189)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_iv))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hD_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEn128FreshIv cyEn128FreshIv ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨
        InRange addr (elay.hiAddr r) (elay.hiAddr r + 16) ∨
        InRange addr (elay.xAddr r) (elay.xAddr r + 16)) ∧
      getS sf (elay.hiAddr r) 2 = fpHiFast FP_P D_r rem sj ∧
      getS sf (elay.xAddr r) 2 = fpLoFast FP_P D_r rem sj := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hta3_ok : BufOk regions (elay.slot 0) 3 true :=
    (elay.slot_ok (idx := 0) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)
  have htse3_ok : BufOk regions (elay.slot 14) 3 true :=
    (elay.slot_ok (idx := 14) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)
  have htsf3_ok : BufOk regions (elay.slot 15) 3 true :=
    (elay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)
  have htone3_ok : BufOk regions (elay.slot 20) 3 false :=
    ((elay.slot_ok (idx := 20) (w := 1) (by decide)).sub (off := 0) (n := 3) (by decide)).toRead
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hsj3_ok : BufOk regions (elay.sjAddr r + 504) 3 false := by
    have h := (hsj_ok.sub (off := 63) (n := 3) (by decide)).toRead
    simpa [show 8 * 63 = 504 by decide] using h
  have hhi_ok := elay.hiAddr_ok (r := r) (by omega)
  have hx_ok := elay.xAddr_ok (r := r) (by omega)
  have hhi_w0 := hhi_ok.word (show 0 < 2 by decide)
  have hhi_w1 := hhi_ok.word (show 1 < 2 by decide)
  have hx_w0 := hx_ok.word (show 0 < 2 by decide)
  have hx_w1 := hx_ok.word (show 1 < 2 by decide)
  have hta_w1 := hta3_ok.toRead.word (show 1 < 3 by decide)
  have hta_w2 := hta3_ok.toRead.word (show 2 < 3 by decide)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q ≤ elay.hiBase ∧
      elay.hiBase + 16 * FP_MAX_Q ≤ elay.sjBase := by
    refine ⟨rfl, ?_, ?_⟩
    · simp only [EnumLayout.hiBase, EnumLayout.bestXBase]; omega
    · simp only [EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase]; omega
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  have hfast := fpFast_range_bounds hD_ge hrem_pos hrem_lt
  have hrad_nn : 0 ≤ fpRad64Fast rem D_r := by unfold fpRad64Fast fpRad16Fast; positivity
  -- Step 1: run_en128_rad64_fast (2222..2291 -> 2292)
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, htsf1⟩ :=
    run_en128_rad64_fast elay hrq hab hq_le hD_ge hD_lt hrem_pos hrem_lt hpc hregs hptrs hcur hrem_mem hD_mem
  clear hD_lt
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem1.mono fun _ h => Or.inl h)
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hsj1 : getS s1 (elay.sjAddr r) FP_L_W = sj := by
    rw [hmem1.getS_eq hsj_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
      rcases h with h|h|h|h <;> omega), hsj_mem]
  have htone1 : getS s1 (elay.slot 20) 3 = 1 := by
    have h1 : getS s1 (elay.slot 20) FP_L_W = 1 :=
      (hmem1.getS_eq (elay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h; rcases h with h|h|h|h <;> omega)).trans htone
    exact getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (by rw [h1]; decide) (by rw [h1]; decide) |>.trans h1
  -- Step 2: 2292..2308: bi_copy(slot 14, sjAddr r + 504, 3); bi_neg(slot 14, slot 14, 3)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (idx := 2292) (addr := elay.sb + 240) (by decide) hpc1 dec_2292
    (by rw [hregs1.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_2.trans hptrs1.heb
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 2293) (addr := elay.eb + 24) (by decide) hpc2 dec_2293
    (by rw [hx5_2v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 2294) (by decide) hpc3 dec_2294
    (by rw [hx6_3, rdW_of_mem_eq hm2, hcur1]) ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hregs1.hx18)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (idx := 2295) (addr := elay.eb + 120) (by decide) hpc4 dec_2295
    (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2v), show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_add_nat_ex (idx := 2296) (by decide) hpc5 dec_2296
    (by rw [hx11_5, rdW_of_mem_eq (hm4.trans (hm3.trans hm2)), hptrs1.hpsj]) ((hr5 .x6 (by decide)).trans hx6_4) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_addi_nat_ex (idx := 2297) (rd := .x11) (off := 504) (by decide) hpc6 dec_2297 hx11_6 (by decide) (by decide) (by decide)
  have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 reg hne.2.2).trans ((hr6 reg hne.2.2).trans ((hr5 reg hne.2.2).trans ((hr4 reg hne.2.1).trans ((hr3 reg hne.2.1).trans (hr2 reg hne.1)))))) hregs1
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2298) (slot := 14) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2298 dec_2299 dec_2300
  obtain ⟨s9, r9, hpc9, hm9, hx12_9, hr9⟩ := step_li_nat_ex (idx := 2301) (rd := .x12) (rd_nat := 3) (by decide) hpc8 dec_2301 (by decide) (by decide) (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx1_10, hr10⟩ := step_jal_ex (idx := 2302) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc9 dec_2302
    (pc_jal_bwd (idx := 2302) (off := 2088340) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm10_1 : s10.mem = s1.mem := hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2)))))))
  have hregs10 : FPRegs elay.toFPLayout s10 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr10 reg hne.1).trans ((hr9 reg hne.2.2).trans (hr8 reg hne.2.1))) hregs7
  obtain ⟨s11, r11, hpc11, hreg11, hmem11, hcp11, _⟩ := run_bi_copy htse3_ok hsj3_ok
    (Or.inr (Or.inl (by simp only [EnumLayout.sjAddr, FPLayout.slot] at hge_eb hord ⊢; omega)))
    (by decide) (by omega) hpc10 hx1_10
    ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))
    (by rw [hr10 .x11 (by decide), hr9 .x11 (by decide), hr8 .x11 (by decide), hx11_7]; rfl)
    ((hr10 .x12 (by decide)).trans hx12_9)
  have htse_11 : getS s11 (elay.slot 14) 3 = fpSj64 FP_P sj := by
    have hexp : 64 * 63 = FP_P - 64 := by decide
    have h189_le : (2 : Int) ^ 189 ≤ (2 : Int) ^ (64 * 3 - 1) := pow_le_pow_right₀ (by decide) (by decide)
    have hlo : -(2 : Int) ^ 189 < sj / (2 : Int) ^ (64 * 63) := by
      rw [hexp]; exact (abs_lt.mp hsj64_bnd).1
    have hhi : sj / (2 : Int) ^ (64 * 63) < (2 : Int) ^ 189 := by
      rw [hexp]; exact (abs_lt.mp hsj64_bnd).2
    have h1 := getS_slice_ediv (s := s10) (s' := s11) (dst := elay.slot 14) (src := elay.sjAddr r)
      (shift := 63) (L := FP_L_W) (Ld := 3) (by decide) (by decide)
      (by intro j hj; simpa [show 8 * 63 = 504 by decide] using rdW_eq_of_getU_eq hcp11 j hj)
      (by rw [getS_of_mem_eq hm10_1, hsj1]; linarith only [hlo, h189_le])
      (by rw [getS_of_mem_eq hm10_1, hsj1]; linarith only [hhi, h189_le])
    rw [h1, getS_of_mem_eq hm10_1, hsj1, hexp]; rfl
  have hregs11 := fpRegs_of_leaf_fr hreg11 hregs10
  obtain ⟨s12, r12, hpc12, hm12, hx10_12, hr12⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2303) (slot := 14) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc11 hregs11.hx18 hregs11.hx22 dec_2303 dec_2304 dec_2305
  obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_addi_nat_ex (idx := 2306) (rd := .x11) (off := 0) (by decide) hpc12 dec_2306 hx10_12 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_13
  obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_li_nat_ex (idx := 2307) (rd := .x12) (rd_nat := 3) (by decide) hpc13 dec_2307 (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (idx := 2308) (target := lbl_bi_neg) (rd := .x1) (by decide) hpc14 dec_2308
    (pc_jal_bwd (idx := 2308) (off := 2088396) (target := 119) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm15_11 : s15.mem = s11.mem := hm15.trans (hm14.trans (hm13.trans hm12))
  have hregs15 : FPRegs elay.toFPLayout s15 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr15 reg hne.1).trans ((hr14 reg hne.2.2.2).trans ((hr13 reg hne.2.2.1).trans (hr12 reg hne.2.1)))) hregs11
  obtain ⟨s16, r16, hpc16, hreg16, hmem16, hneg16⟩ := run_bi_neg htse3_ok htse3_ok.toRead (Or.inl rfl)
    (by decide) (by omega) hpc15 hx1_15
    ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans hx10_12)))
    ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans hx11_13))
    ((hr15 .x12 (by decide)).trans hx12_14)
  have htse_16 : getS s16 (elay.slot 14) 3 = -fpSj64 FP_P sj := by
    have h189_lt : (2 : Int) ^ 189 < (2 : Int) ^ (64 * 3 - 1) := pow_lt_pow_right₀ (by decide) (by decide)
    have h1 := getS_neg_eq (by decide) hneg16 (by rw [getS_of_mem_eq hm15_11, htse_11]; have := (abs_lt.mp hsj64_bnd).1; linarith only [this, h189_lt])
    rw [h1, getS_of_mem_eq hm15_11, htse_11]
  have hregs16 := fpRegs_of_leaf_fr hreg16 hregs15
  have hmem16_1 : MemExcept s1 s16 (fun addr => InRange addr (elay.slot 14) (elay.slot 14 + 24)) :=
    ((MemExcept.of_mem_eq hm10_1 _).trans (MemExcept.of_memOnlyIn_range hmem11)).trans
      ((MemExcept.of_mem_eq hm15_11 _).trans (MemExcept.of_memOnlyIn_range hmem16))
  have hmem16_s : MemExcept s s16 (EnumScratchMod elay) :=
    hmem1.trans (hmem16_1.mono fun addr h => Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
      by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩)))
  have htsf_16 : getS s16 (elay.slot 15) 3 = fpRad64Fast rem D_r :=
    (hmem16_1.getS_eq htsf3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htsf1
  have hptrs16 : EnumPtrs elay a b s16 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem16_s.mono fun _ h => Or.inl h)
  have hcur16 : rdW s16 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem16_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  -- Step 3: 2309..2326: bi_add(slot 0, slot 14, slot 15, 3); store words 1..2 into hiAddr r
  obtain ⟨s17, r17, hpc17, hm17, hx10_17, hr17⟩ := step_addi_nat_ex (idx := 2309) (rd := .x10) (off := 0) (by decide) hpc16 dec_2309 hregs16.hx22 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_17
  obtain ⟨s18, r18, hpc18, hm18, hx11_18, hr18⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2310) (slot := 14) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc17 ((hr17 .x18 (by decide)).trans hregs16.hx18) ((hr17 .x22 (by decide)).trans hregs16.hx22)
    dec_2310 dec_2311 dec_2312
  obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2313) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc18
    ((hr18 .x18 (by decide)).trans ((hr17 .x18 (by decide)).trans hregs16.hx18))
    ((hr18 .x22 (by decide)).trans ((hr17 .x22 (by decide)).trans hregs16.hx22)) dec_2313 dec_2314 dec_2315
  obtain ⟨s20, r20, hpc20, hm20, hx13_20, hr20⟩ := step_li_nat_ex (idx := 2316) (rd := .x13) (rd_nat := 3) (by decide) hpc19 dec_2316 (by decide) (by decide) (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx1_21, hr21⟩ := step_jal_ex (idx := 2317) (target := lbl_bi_add) (rd := .x1) (by decide) hpc20 dec_2317
    (pc_jal_bwd (idx := 2317) (off := 2088416) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm21_16 : s21.mem = s16.mem := hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))
  have hregs21 : FPRegs elay.toFPLayout s21 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr21 reg hne.1).trans ((hr20 reg hne.2.2.2.2).trans ((hr19 reg hne.2.2.2.1).trans ((hr18 reg hne.2.2.1).trans (hr17 reg hne.2.1))))) hregs16
  obtain ⟨s22, r22, hpc22, hreg22, hmem22, hadd22⟩ := run_bi_add hta3_ok htse3_ok.toRead htsf3_ok.toRead
    (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W]))) (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W])))
    (by decide) (by omega) hpc21 hx1_21
    (by rw [hr21 .x10 (by decide), hr20 .x10 (by decide), hr19 .x10 (by decide), hr18 .x10 (by decide), hx10_17]; rfl)
    ((hr21 .x11 (by decide)).trans ((hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans hx11_18)))
    ((hr21 .x12 (by decide)).trans ((hr20 .x12 (by decide)).trans hx12_19))
    ((hr21 .x13 (by decide)).trans hx13_20)
  have h190_lt_191 : (2 : Int) ^ 190 + 2 < (2 : Int) ^ (64 * 3 - 1) := by
    have h2 : (2 : Int) ^ (64 * 3 - 1) = (2 : Int) ^ 190 + (2 : Int) ^ 190 := by
      rw [show (64 * 3 - 1 : Nat) = 190 + 1 by decide, pow_succ]; ring
    have hpos : (2 : Int) < (2 : Int) ^ 190 := by
      have : (2 : Int) ^ 1 < (2 : Int) ^ 190 := pow_lt_pow_right₀ (by decide) (by decide)
      simpa using this
    linarith only [h2, hpos]
  have hhi_sum_bnd : -(2 ^ 190 : Int) < -fpSj64 FP_P sj + fpRad64Fast rem D_r ∧
      -fpSj64 FP_P sj + fpRad64Fast rem D_r < 2 ^ 190 := by
    have h1 := abs_lt.mp hsj64_bnd; have h2 := hfast.2.2.2.2
    have hpow : (2 : Int) ^ 189 + (2 : Int) ^ 73 ≤ (2 : Int) ^ 190 := by
      have h73 : (2 : Int) ^ 73 ≤ (2 : Int) ^ 189 := pow_le_pow_right₀ (by decide) (by decide)
      have h190 : (2 : Int) ^ 190 = (2 : Int) ^ 189 + (2 : Int) ^ 189 := by rw [show (190 : Nat) = 189 + 1 by decide, pow_succ]; ring
      linarith only [h73, h190]
    constructor <;> linarith only [h1.1, h1.2, h2, hrad_nn, hpow]
  have hta_22 : getS s22 (elay.slot 0) 3 = -fpSj64 FP_P sj + fpRad64Fast rem D_r := by
    have h1 := getS_add_of_bi_add (by decide) hadd22
      (by rw [getS_of_mem_eq hm21_16, htse_16, getS_of_mem_eq hm21_16, htsf_16]; linarith only [hhi_sum_bnd.1, h190_lt_191])
      (by rw [getS_of_mem_eq hm21_16, htse_16, getS_of_mem_eq hm21_16, htsf_16]; linarith only [hhi_sum_bnd.2, h190_lt_191])
    rw [h1, getS_of_mem_eq hm21_16, htse_16, getS_of_mem_eq hm21_16, htsf_16]
  have hregs22 := fpRegs_of_leaf_fr hreg22 hregs21
  have hmem22_16 : MemExcept s16 s22 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 24)) :=
    (MemExcept.of_mem_eq hm21_16 _).trans (MemExcept.of_memOnlyIn_range hmem22)
  have hmem22_s : MemExcept s s22 (EnumScratchMod elay) :=
    hmem16_s.trans (hmem22_16.mono fun addr h => Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
      by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩)))
  have hptrs22 : EnumPtrs elay a b s22 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem22_s.mono fun _ h => Or.inl h)
  have hcur22 : rdW s22 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem22_16 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by unfold InRange at h; simp [FPLayout.slot] at h hge_eb; omega), hcur16]
  obtain ⟨s23, r23, hpc23, hm23, hx28_23, hr23⟩ := step_ld_ex (idx := 2318) (addr := elay.slot 0 + 8) (by decide) hpc22 dec_2318
    (by rw [hregs22.hx22, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hta_w1.1 hta_w1.2.1 hta_w1.2.2 (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx29_24, hr24⟩ := step_ld_ex (idx := 2319) (addr := elay.slot 0 + 16) (by decide) hpc23 dec_2319
    (by rw [(hr23 .x22 (by decide)).trans hregs22.hx22, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hta_w2.1 hta_w2.2.1 hta_w2.2.2 (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx5_25, hr25⟩ := step_ld_ex (idx := 2320) (addr := elay.sb + 240) (by decide) hpc24 dec_2320
    (by rw [(hr24 .x21 (by decide)).trans ((hr23 .x21 (by decide)).trans hregs22.hx21),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_25v : s25.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_25, rdW_of_mem_eq (hm24.trans hm23), hptrs22.heb]
  obtain ⟨s26, r26, hpc26, hm26, hx6_26, hr26⟩ := step_ld_ex (idx := 2321) (addr := elay.eb + 24) (by decide) hpc25 dec_2321
    (by rw [hx5_25v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_slli4_nat_ex (idx := 2322) (by decide) hpc26 dec_2322
    (by rw [hx6_26, rdW_of_mem_eq (hm25.trans (hm24.trans hm23)), hcur22]) (by omega) (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx7_28, hr28⟩ := step_ld_ex (idx := 2323) (addr := elay.eb + 80) (by decide) hpc27 dec_2323
    (by rw [(hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans hx5_25v), show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_add_nat_ex (idx := 2324) (by decide) hpc28 dec_2324
    (by rw [hx7_28, rdW_of_mem_eq (hm27.trans (hm26.trans (hm25.trans (hm24.trans hm23)))), hptrs22.hphi])
    ((hr28 .x6 (by decide)).trans hx6_27) (by decide)
  obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (idx := 2325) (addr := elay.hiAddr r) (by decide) hpc29 dec_2325
    (by rw [hx7_29, sext12_zero, BitVec.add_zero]; rfl) hhi_w0.1 hhi_w0.2.1 hhi_w0.2.2
  obtain ⟨s31, r31, hpc31, hwr31, hfr31, hr31⟩ := step_sd_ex (idx := 2326) (addr := elay.hiAddr r + 8) (by decide) hpc30 dec_2326
    (by rw [(hr30 .x7).trans hx7_29, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hhi_w1.1 hhi_w1.2.1 hhi_w1.2.2
  have hm29_22 : s29.mem = s22.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans (hm24.trans hm23)))))
  have hregs31 : FPRegs elay.toFPLayout s31 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr31 reg).trans ((hr30 reg).trans ((hr29 reg hne.2.2.1).trans ((hr28 reg hne.2.2.1).trans ((hr27 reg hne.2.1).trans
      ((hr26 reg hne.2.1).trans ((hr25 reg hne.1).trans ((hr24 reg hne.2.2.2.2).trans (hr23 reg hne.2.2.2.1))))))))) hregs22
  have hmem31_22 : MemExcept s22 s31 (fun addr => InRange addr (elay.hiAddr r) (elay.hiAddr r + 16)) := fun addr ha hnot => by
    rw [hfr31 addr ha (fun heq => hnot ⟨by omega, by omega⟩), hfr30 addr ha (fun heq => hnot ⟨by omega, by omega⟩), rdW_of_mem_eq hm29_22]
  have hhi_31 : getS s31 (elay.hiAddr r) 2 = fpHiFast FP_P D_r rem sj := by
    have hdiv_bnd : -(2 ^ 127 : Int) ≤ getS s22 (elay.slot 0) 3 / (2 : Int) ^ 64 ∧
        getS s22 (elay.slot 0) 3 / (2 : Int) ^ 64 < 2 ^ 127 := by
      rw [hta_22]
      have h64_pos : (0 : Int) < (2 : Int) ^ 64 := by decide
      have hprod : (2 : Int) ^ 64 * (2 : Int) ^ 127 = (2 : Int) ^ 191 := by rw [← pow_add]
      have h190_191 : (2 : Int) ^ 190 < (2 : Int) ^ 191 := pow_lt_pow_right₀ (by decide) (by decide)
      refine ⟨Int.le_ediv_of_mul_le h64_pos ?_, Int.ediv_lt_of_lt_mul h64_pos ?_⟩
      · have : -((2 : Int) ^ 127) * (2 : Int) ^ 64 = -((2 : Int) ^ 191) := by linarith only [hprod]
        linarith only [hhi_sum_bnd.1, h190_191, this]
      · linarith only [hhi_sum_bnd.2, h190_191, hprod]
    have h1 := getS_word12_eq_ediv64 (s := s22) (s' := s31) (dst := elay.hiAddr r) (src := elay.slot 0)
      (by rw [hfr31 _ (by have := hhi_ok.lt_pow64; omega) (by omega), hwr30,
              hr29 .x28 (by decide), hr28 .x28 (by decide), hr27 .x28 (by decide), hr26 .x28 (by decide), hr25 .x28 (by decide), hr24 .x28 (by decide), hx28_23])
      (by rw [hwr31, hr30 .x29, hr29 .x29 (by decide), hr28 .x29 (by decide), hr27 .x29 (by decide), hr26 .x29 (by decide), hr25 .x29 (by decide), hx29_24, rdW_of_mem_eq hm23])
      hdiv_bnd.1 hdiv_bnd.2
    rw [h1, hta_22]; rfl
  -- Step 4: 2327..2351: bi_sub(slot 0, slot 14, slot 15, 3); bi_sub(slot 0, slot 0, slot 20, 3); store words 1..2 into xAddr r
  have htse_31 : getS s31 (elay.slot 14) 3 = -fpSj64 FP_P sj :=
    (hmem31_22.getS_eq htse3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, FPLayout.slot] at h hge_eb hord; omega)).trans
      ((hmem22_16.getS_eq htse3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htse_16)
  have htsf_31 : getS s31 (elay.slot 15) 3 = fpRad64Fast rem D_r :=
    (hmem31_22.getS_eq htsf3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, FPLayout.slot] at h hge_eb hord; omega)).trans
      ((hmem22_16.getS_eq htsf3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htsf_16)
  have htone_31 : getS s31 (elay.slot 20) 3 = 1 :=
    (hmem31_22.getS_eq htone3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, FPLayout.slot] at h hge_eb hord; omega)).trans
      ((hmem22_16.getS_eq htone3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans
        ((hmem16_1.getS_eq htone3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htone1))
  obtain ⟨s32, r32, hpc32, hm32, hx10_32, hr32⟩ := step_addi_nat_ex (idx := 2327) (rd := .x10) (off := 0) (by decide) hpc31 dec_2327 hregs31.hx22 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_32
  obtain ⟨s33, r33, hpc33, hm33, hx11_33, hr33⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2328) (slot := 14) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc32 ((hr32 .x18 (by decide)).trans hregs31.hx18) ((hr32 .x22 (by decide)).trans hregs31.hx22)
    dec_2328 dec_2329 dec_2330
  obtain ⟨s34, r34, hpc34, hm34, hx12_34, hr34⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2331) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc33
    ((hr33 .x18 (by decide)).trans ((hr32 .x18 (by decide)).trans hregs31.hx18))
    ((hr33 .x22 (by decide)).trans ((hr32 .x22 (by decide)).trans hregs31.hx22)) dec_2331 dec_2332 dec_2333
  obtain ⟨s35, r35, hpc35, hm35, hx13_35, hr35⟩ := step_li_nat_ex (idx := 2334) (rd := .x13) (rd_nat := 3) (by decide) hpc34 dec_2334 (by decide) (by decide) (by decide)
  obtain ⟨s36, r36, hpc36, hm36, hx1_36, hr36⟩ := step_jal_ex (idx := 2335) (target := lbl_bi_sub) (rd := .x1) (by decide) hpc35 dec_2335
    (pc_jal_bwd (idx := 2335) (off := 2088416) (target := 151) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm36_31 : s36.mem = s31.mem := hm36.trans (hm35.trans (hm34.trans (hm33.trans hm32)))
  have hregs36 : FPRegs elay.toFPLayout s36 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr36 reg hne.1).trans ((hr35 reg hne.2.2.2.2).trans ((hr34 reg hne.2.2.2.1).trans ((hr33 reg hne.2.2.1).trans (hr32 reg hne.2.1))))) hregs31
  obtain ⟨s37, r37, hpc37, hreg37, hmem37, hsub37⟩ := run_bi_sub hta3_ok htse3_ok.toRead htsf3_ok.toRead
    (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W]))) (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W])))
    (by decide) (by omega) hpc36 hx1_36
    (by rw [hr36 .x10 (by decide), hr35 .x10 (by decide), hr34 .x10 (by decide), hr33 .x10 (by decide), hx10_32]; rfl)
    ((hr36 .x11 (by decide)).trans ((hr35 .x11 (by decide)).trans ((hr34 .x11 (by decide)).trans hx11_33)))
    ((hr36 .x12 (by decide)).trans ((hr35 .x12 (by decide)).trans hx12_34))
    ((hr36 .x13 (by decide)).trans hx13_35)
  have hlo_bnd1 : -(2 ^ 190 : Int) < -fpSj64 FP_P sj - fpRad64Fast rem D_r ∧
      -fpSj64 FP_P sj - fpRad64Fast rem D_r < 2 ^ 190 := by
    have h1 := abs_lt.mp hsj64_bnd; have h2 := hfast.2.2.2.2
    have hpow : (2 : Int) ^ 189 + (2 : Int) ^ 73 ≤ (2 : Int) ^ 190 := by
      have h73 : (2 : Int) ^ 73 ≤ (2 : Int) ^ 189 := pow_le_pow_right₀ (by decide) (by decide)
      have h190 : (2 : Int) ^ 190 = (2 : Int) ^ 189 + (2 : Int) ^ 189 := by rw [show (190 : Nat) = 189 + 1 by decide, pow_succ]; ring
      linarith only [h73, h190]
    constructor <;> linarith only [h1.1, h1.2, h2, hrad_nn, hpow]
  have hta_37 : getS s37 (elay.slot 0) 3 = -fpSj64 FP_P sj - fpRad64Fast rem D_r := by
    have h1 := getS_sub_of_mod (by decide) hsub37
      (by rw [getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]; linarith only [hlo_bnd1.1, h190_lt_191])
      (by rw [getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]; linarith only [hlo_bnd1.2, h190_lt_191])
    rw [h1, getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]
  have hregs37 := fpRegs_of_leaf_fr hreg37 hregs36
  have hmem37_31 : MemExcept s31 s37 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 24)) :=
    (MemExcept.of_mem_eq hm36_31 _).trans (MemExcept.of_memOnlyIn_range hmem37)
  have htone_37 : getS s37 (elay.slot 20) 3 = 1 :=
    (hmem37_31.getS_eq htone3_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot, FP_L_W] at h; omega)).trans htone_31
  obtain ⟨s38, r38, hpc38, hm38, hx10_38, hr38⟩ := step_addi_nat_ex (idx := 2336) (rd := .x10) (off := 0) (by decide) hpc37 dec_2336 hregs37.hx22 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx10_38
  obtain ⟨s39, r39, hpc39, hm39, hx11_39, hr39⟩ := step_addi_nat_ex (idx := 2337) (rd := .x11) (off := 0) (by decide) hpc38 dec_2337 ((hr38 .x22 (by decide)).trans hregs37.hx22) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_39
  obtain ⟨s40, r40, hpc40, hm40, hx12_40, hr40⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2338) (slot := 20) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc39
    ((hr39 .x18 (by decide)).trans ((hr38 .x18 (by decide)).trans hregs37.hx18))
    ((hr39 .x22 (by decide)).trans ((hr38 .x22 (by decide)).trans hregs37.hx22)) dec_2338 dec_2339 dec_2340
  obtain ⟨s41, r41, hpc41, hm41, hx13_41, hr41⟩ := step_li_nat_ex (idx := 2341) (rd := .x13) (rd_nat := 3) (by decide) hpc40 dec_2341 (by decide) (by decide) (by decide)
  obtain ⟨s42, r42, hpc42, hm42, hx1_42, hr42⟩ := step_jal_ex (idx := 2342) (target := lbl_bi_sub) (rd := .x1) (by decide) hpc41 dec_2342
    (pc_jal_bwd (idx := 2342) (off := 2088388) (target := 151) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm42_37 : s42.mem = s37.mem := hm42.trans (hm41.trans (hm40.trans (hm39.trans hm38)))
  have hregs42 : FPRegs elay.toFPLayout s42 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr42 reg hne.1).trans ((hr41 reg hne.2.2.2.2).trans ((hr40 reg hne.2.2.2.1).trans ((hr39 reg hne.2.2.1).trans (hr38 reg hne.2.1))))) hregs37
  obtain ⟨s43, r43, hpc43, hreg43, hmem43, hsub43⟩ := run_bi_sub hta3_ok hta3_ok.toRead htone3_ok
    (Or.inl rfl) (Or.inr (Or.inl (by simp [FPLayout.slot, FP_L_W])))
    (by decide) (by omega) hpc42 hx1_42
    (by rw [hr42 .x10 (by decide), hr41 .x10 (by decide), hr40 .x10 (by decide), hr39 .x10 (by decide), hx10_38]; rfl)
    (by rw [hr42 .x11 (by decide), hr41 .x11 (by decide), hr40 .x11 (by decide), hx11_39]; rfl)
    ((hr42 .x12 (by decide)).trans ((hr41 .x12 (by decide)).trans hx12_40))
    ((hr42 .x13 (by decide)).trans hx13_41)
  have hta_43 : getS s43 (elay.slot 0) 3 = -fpSj64 FP_P sj - fpRad64Fast rem D_r - 1 := by
    have h1 := getS_sub_of_mod (by decide) hsub43
      (by rw [getS_of_mem_eq hm42_37, hta_37, getS_of_mem_eq hm42_37, htone_37]; linarith only [hlo_bnd1.1, h190_lt_191])
      (by rw [getS_of_mem_eq hm42_37, hta_37, getS_of_mem_eq hm42_37, htone_37]; linarith only [hlo_bnd1.2, h190_lt_191])
    rw [h1, getS_of_mem_eq hm42_37, hta_37, getS_of_mem_eq hm42_37, htone_37]
  have hregs43 := fpRegs_of_leaf_fr hreg43 hregs42
  have hmem43_31 : MemExcept s31 s43 (fun addr => InRange addr (elay.slot 0) (elay.slot 0 + 24)) :=
    hmem37_31.trans ((MemExcept.of_mem_eq hm42_37 _).trans (MemExcept.of_memOnlyIn_range hmem43))
  have hmem43_s : MemExcept s s43 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.hiAddr r) (elay.hiAddr r + 16)) :=
    ((hmem22_s.mono fun _ h => Or.inl h).trans (hmem31_22.mono fun _ h => Or.inr h)).trans
      (hmem43_31.mono fun addr h => Or.inl (Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
        by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩))))
  have hptrs43 : EnumPtrs elay a b s43 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem43_s.mono fun addr h => by
    rcases h with h | h
    · exact Or.inl h
    · unfold InRange at h; simp [EnumLayout.hiAddr] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
  have hcur43 : rdW s43 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem43_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
      rcases h with (h|h|h|h)|h <;> omega), hcur]
  -- 2343..2351: load words 1..2 of slot 0 and store into xAddr r
  obtain ⟨s44, r44, hpc44, hm44, hx28_44, hr44⟩ := step_ld_ex (idx := 2343) (addr := elay.slot 0 + 8) (by decide) hpc43 dec_2343
    (by rw [hregs43.hx22, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hta_w1.1 hta_w1.2.1 hta_w1.2.2 (by decide)
  obtain ⟨s45, r45, hpc45, hm45, hx29_45, hr45⟩ := step_ld_ex (idx := 2344) (addr := elay.slot 0 + 16) (by decide) hpc44 dec_2344
    (by rw [(hr44 .x22 (by decide)).trans hregs43.hx22, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hta_w2.1 hta_w2.2.1 hta_w2.2.2 (by decide)
  obtain ⟨s46, r46, hpc46, hm46, hx5_46, hr46⟩ := step_ld_ex (idx := 2345) (addr := elay.sb + 240) (by decide) hpc45 dec_2345
    (by rw [(hr45 .x21 (by decide)).trans ((hr44 .x21 (by decide)).trans hregs43.hx21),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_46v : s46.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_46, rdW_of_mem_eq (hm45.trans hm44), hptrs43.heb]
  obtain ⟨s47, r47, hpc47, hm47, hx6_47, hr47⟩ := step_ld_ex (idx := 2346) (addr := elay.eb + 24) (by decide) hpc46 dec_2346
    (by rw [hx5_46v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s48, r48, hpc48, hm48, hx6_48, hr48⟩ := step_slli4_nat_ex (idx := 2347) (by decide) hpc47 dec_2347
    (by rw [hx6_47, rdW_of_mem_eq (hm46.trans (hm45.trans hm44)), hcur43]) (by omega) (by decide)
  obtain ⟨s49, r49, hpc49, hm49, hx7_49, hr49⟩ := step_ld_ex (idx := 2348) (addr := elay.eb + 64) (by decide) hpc48 dec_2348
    (by rw [(hr48 .x5 (by decide)).trans ((hr47 .x5 (by decide)).trans hx5_46v), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s50, r50, hpc50, hm50, hx7_50, hr50⟩ := step_add_nat_ex (idx := 2349) (by decide) hpc49 dec_2349
    (by rw [hx7_49, rdW_of_mem_eq (hm48.trans (hm47.trans (hm46.trans (hm45.trans hm44)))), hptrs43.hpx])
    ((hr49 .x6 (by decide)).trans hx6_48) (by decide)
  obtain ⟨s51, r51, hpc51, hwr51, hfr51, hr51⟩ := step_sd_ex (idx := 2350) (addr := elay.xAddr r) (by decide) hpc50 dec_2350
    (by rw [hx7_50, sext12_zero, BitVec.add_zero]; rfl) hx_w0.1 hx_w0.2.1 hx_w0.2.2
  obtain ⟨s52, r52, hpc52, hwr52, hfr52, hr52⟩ := step_sd_ex (idx := 2351) (addr := elay.xAddr r + 8) (by decide) hpc51 dec_2351
    (by rw [(hr51 .x7).trans hx7_50, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl) hx_w1.1 hx_w1.2.1 hx_w1.2.2
  have hm50_43 : s50.mem = s43.mem := hm50.trans (hm49.trans (hm48.trans (hm47.trans (hm46.trans (hm45.trans hm44)))))
  have hregs52 : FPRegs elay.toFPLayout s52 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr52 reg).trans ((hr51 reg).trans ((hr50 reg hne.2.2.1).trans ((hr49 reg hne.2.2.1).trans ((hr48 reg hne.2.1).trans
      ((hr47 reg hne.2.1).trans ((hr46 reg hne.1).trans ((hr45 reg hne.2.2.2.2).trans (hr44 reg hne.2.2.2.1))))))))) hregs43
  have hmem52_43 : MemExcept s43 s52 (fun addr => InRange addr (elay.xAddr r) (elay.xAddr r + 16)) := fun addr ha hnot => by
    rw [hfr52 addr ha (fun heq => hnot ⟨by omega, by omega⟩), hfr51 addr ha (fun heq => hnot ⟨by omega, by omega⟩), rdW_of_mem_eq hm50_43]
  have hmem52_s : MemExcept s s52 (fun addr => EnumScratchMod elay addr ∨
      InRange addr (elay.hiAddr r) (elay.hiAddr r + 16) ∨ InRange addr (elay.xAddr r) (elay.xAddr r + 16)) :=
    (hmem43_s.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inl h))).trans (hmem52_43.mono fun _ h => Or.inr (Or.inr h))
  have hhi_52 : getS s52 (elay.hiAddr r) 2 = fpHiFast FP_P D_r rem sj :=
    (hmem52_43.getS_eq hhi_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr, EnumLayout.hiAddr] at h hord; omega)).trans
      ((hmem43_31.getS_eq hhi_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, FPLayout.slot] at h hge_eb hord; omega)).trans hhi_31)
  have hx_52 : getS s52 (elay.xAddr r) 2 = fpLoFast FP_P D_r rem sj := by
    have hdiv_bnd : -(2 ^ 127 : Int) ≤ getS s43 (elay.slot 0) 3 / (2 : Int) ^ 64 ∧
        getS s43 (elay.slot 0) 3 / (2 : Int) ^ 64 < 2 ^ 127 := by
      rw [hta_43]
      have h64_pos : (0 : Int) < (2 : Int) ^ 64 := by decide
      have hprod : (2 : Int) ^ 64 * (2 : Int) ^ 127 = (2 : Int) ^ 191 := by rw [← pow_add]
      have h191_eq : (2 : Int) ^ (64 * 3 - 1) = (2 : Int) ^ 191 := rfl
      refine ⟨Int.le_ediv_of_mul_le h64_pos ?_, Int.ediv_lt_of_lt_mul h64_pos ?_⟩
      · have : -((2 : Int) ^ 127) * (2 : Int) ^ 64 = -((2 : Int) ^ 191) := by linarith only [hprod]
        linarith only [hlo_bnd1.1, h190_lt_191, h191_eq, this]
      · linarith only [hlo_bnd1.2, h190_lt_191, h191_eq, hprod]
    have h1 := getS_word12_eq_ediv64 (s := s43) (s' := s52) (dst := elay.xAddr r) (src := elay.slot 0)
      (by rw [hfr52 _ (by have := hx_ok.lt_pow64; omega) (by omega), hwr51,
              hr50 .x28 (by decide), hr49 .x28 (by decide), hr48 .x28 (by decide), hr47 .x28 (by decide), hr46 .x28 (by decide), hr45 .x28 (by decide), hx28_44])
      (by rw [hwr52, hr51 .x29, hr50 .x29 (by decide), hr49 .x29 (by decide), hr48 .x29 (by decide), hr47 .x29 (by decide), hr46 .x29 (by decide), hx29_45, rdW_of_mem_eq hm44])
      hdiv_bnd.1 hdiv_bnd.2
    rw [h1, hta_43]; rfl
  have hr_p2 := ((((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo r8).thenDo
    (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo r11).thenDo
    ((((r12.thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16)
  have hr_p3 := (((((GuardedRunsLe.of_exact r17).thenDo r18).thenDo r19).thenDo (GuardedRunsLe.of_exact r20)).thenDo
    ((GuardedRunsLe.of_exact r21).thenDo r22)).thenDo
    ((((((((GuardedRunsLe.of_exact r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
      (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
      (GuardedRunsLe.of_exact r29)).thenDo ((GuardedRunsLe.of_exact r30).thenDo (GuardedRunsLe.of_exact r31)))
  have hr_p4 := ((((((GuardedRunsLe.of_exact r32).thenDo r33).thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo
    ((GuardedRunsLe.of_exact r36).thenDo r37)).thenDo
    (((((GuardedRunsLe.of_exact r38).thenDo (GuardedRunsLe.of_exact r39)).thenDo r40).thenDo (GuardedRunsLe.of_exact r41)).thenDo
      ((GuardedRunsLe.of_exact r42).thenDo r43))).thenDo
    ((((((((GuardedRunsLe.of_exact r44).thenDo (GuardedRunsLe.of_exact r45)).thenDo (GuardedRunsLe.of_exact r46)).thenDo
      (GuardedRunsLe.of_exact r47)).thenDo (GuardedRunsLe.of_exact r48)).thenDo (GuardedRunsLe.of_exact r49)).thenDo
      (GuardedRunsLe.of_exact r50)).thenDo ((GuardedRunsLe.of_exact r51).thenDo (GuardedRunsLe.of_exact r52)))
  exact ⟨s52, (((r1.thenDo hr_p2).thenDo hr_p3).thenDo hr_p4).mono (by unfold cyEn128FreshIv; omega) (by unfold cyEn128FreshIv; omega),
    hpc52, hregs52, hmem52_s, hhi_52, hx_52⟩

end HermiteSVP.Gen.Compact
