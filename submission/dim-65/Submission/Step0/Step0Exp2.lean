import Submission.Step0.FPTSq65
import Submission.Step0.Step0Log2

set_option autoImplicit false

namespace Submission.Step0

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

private theorem exp2_pcAt_jl_small {a src tgt : Nat} (ha : a = src) (hsrc : src < 2 ^ 17) (htgt : tgt < 2 ^ 17) :
    pcAt a + signExtend21 (relJalOff src tgt) = pcAt tgt := by
  rw [ha]
  simpa only [Nat.zero_add] using
    pcAt_add_signExtend21_rel (base := 0) (fromIdx := src) (toIdx := tgt) (by omega) (by omega)

-- =====================================================================
-- Section 3: Pure Bounds & Relocatable `biExp2Frac32Code` (44 instrs)
-- =====================================================================

private theorem root2Pow_lt_pow64 {j : Nat} (hj : 1 ≤ j) : root2Pow j < 2 ^ 64 := by
  have h1 : ((root2Pow j : ℝ) / ((2 ^ 63 : Nat) : ℝ)) ^ (2 ^ j) ≤ 2 := root2Pow_pow_le_two j
  by_contra hge
  have hge64 : 2 ^ 64 ≤ root2Pow j := Nat.le_of_not_lt hge
  have h2_ge : (2 : ℝ) ≤ (root2Pow j : ℝ) / ((2 ^ 63 : Nat) : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by positivity))]
    have hnat : 2 * 2 ^ 63 ≤ root2Pow j := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact hge64
    have hR : ((2 * 2 ^ 63 : Nat) : ℝ) ≤ (root2Pow j : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hR
  have hpow_ge : (2 : ℝ) ^ (2 ^ j) ≤ ((root2Pow j : ℝ) / ((2 ^ 63 : Nat) : ℝ)) ^ (2 ^ j) :=
    pow_le_pow_left₀ (by norm_num) h2_ge (2 ^ j)
  have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ j) := by
    have h2j : 2 ≤ 2 ^ j := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hj; simpa only [Nat.pow_one] using this
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h2j
    norm_num at this; exact this
  linarith

private theorem exp2Frac32Loop_lt_pow64 {F k : Nat} (hF : F < 2 ^ 32) (hk : k ≤ 30) :
    exp2Frac32Loop F k (2 ^ 63) < 2 ^ 64 := by
  -- Prove by induction using the exact rational/real bound `exp2Frac32Loop F k (2^63) / 2^63 ≤ 2^((F/2^(32-k))/2^k) < 2`
  have hle : ((exp2Frac32Loop F k (2 ^ 63) : ℝ) / ((2 ^ 63 : Nat) : ℝ)) ≤
      (2 : ℝ) ^ (((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k) := by
    induction k with
    | zero =>
      unfold exp2Frac32Loop
      rw [div_self (Nat.cast_ne_zero.mpr (by positivity))]
      exact (Real.rpow_zero 2).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity))
    | succ k ih =>
      unfold exp2Frac32Loop; dsimp only
      have ihk := ih (by omega)
      have hq : F / 2 ^ (32 - (k + 1)) = 2 * (F / 2 ^ (32 - k)) + (F / 2 ^ (32 - (k + 1))) % 2 := by
        have h2 : 2 ^ (32 - k) = 2 ^ (32 - (k + 1)) * 2 := by
          rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Nat.pow_succ]
        rw [h2, ← Nat.div_div_eq_div_mul]; have := Nat.div_add_mod (F / 2 ^ (32 - (k + 1))) 2; omega
      have hpos63 : (0 : ℝ) < ((2 ^ 63 : Nat) : ℝ) := Nat.cast_pos.mpr (by positivity)
      split_ifs with hbit
      · have hmd : (((exp2Frac32Loop F k (2 ^ 63) * root2Pow (k + 1)) / 2 ^ 63 : Nat) : ℝ) / ((2 ^ 63 : Nat) : ℝ) ≤
            ((exp2Frac32Loop F k (2 ^ 63) : ℝ) / ((2 ^ 63 : Nat) : ℝ)) *
              ((root2Pow (k + 1) : ℝ) / ((2 ^ 63 : Nat) : ℝ)) := by
          have hnat := Nat.div_mul_le_self (exp2Frac32Loop F k (2 ^ 63) * root2Pow (k + 1)) (2 ^ 63)
          have hR : (((exp2Frac32Loop F k (2 ^ 63) * root2Pow (k + 1) / 2 ^ 63) * 2 ^ 63 : Nat) : ℝ) ≤
              ((exp2Frac32Loop F k (2 ^ 63) * root2Pow (k + 1) : Nat) : ℝ) := Nat.cast_le.mpr hnat
          rw [Nat.cast_mul, Nat.cast_mul] at hR
          rw [div_mul_div_comm, div_le_div_iff₀ hpos63 (mul_pos hpos63 hpos63)]
          nlinarith [hpos63]
        have hm := mul_le_mul ihk (root2Pow_le_rpow (k + 1))
          (div_nonneg (Nat.cast_nonneg _) hpos63.le) (by positivity)
        refine (hmd.trans hm).trans_eq ?_
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
        have hqR : ((F / 2 ^ (32 - (k + 1)) : Nat) : ℝ) = 2 * ((F / 2 ^ (32 - k) : Nat) : ℝ) + 1 := by
          rw [hq, hbit]; push_cast; ring
        rw [hqR, pow_succ]; field_simp
      · have hbit0 : (F / 2 ^ (32 - (k + 1))) % 2 = 0 := by omega
        refine ihk.trans_eq ?_; congr 1
        have hqR : ((F / 2 ^ (32 - (k + 1)) : Nat) : ℝ) = 2 * ((F / 2 ^ (32 - k) : Nat) : ℝ) := by
          rw [hq, hbit0, Nat.add_zero]; push_cast; ring
        rw [hqR, pow_succ]; field_simp
  have hlt_exp : (((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k) < 1 := by
    rw [div_lt_one (pow_pos (by norm_num) k)]
    have hdiv_lt : F / 2 ^ (32 - k) < 2 ^ k := by
      have hp : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add, show k + (32 - k) = 32 by omega]
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr (hp ▸ hF)
    have hR := Nat.cast_lt (α := ℝ).mpr hdiv_lt
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hR
  have hlt2 : ((exp2Frac32Loop F k (2 ^ 63) : ℝ) / ((2 ^ 63 : Nat) : ℝ)) < 2 := by
    calc _ ≤ (2 : ℝ) ^ (((F / 2 ^ (32 - k) : Nat) : ℝ) / (2 : ℝ) ^ k) := hle
      _ < (2 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt_exp
      _ = 2 := Real.rpow_one 2
  have hpos63 : (0 : ℝ) < ((2 ^ 63 : Nat) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hR : (exp2Frac32Loop F k (2 ^ 63) : ℝ) < 2 * ((2 ^ 63 : Nat) : ℝ) := (div_lt_iff₀ hpos63).mp hlt2
  have hR' : (exp2Frac32Loop F k (2 ^ 63) : ℝ) < ((2 ^ 64 : Nat) : ℝ) := by
    have h64 : ((2 ^ 64 : Nat) : ℝ) = 2 * ((2 ^ 63 : Nat) : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) (show 2 ^ 64 = 2 * 2 ^ 63 by rw [Nat.pow_succ, Nat.mul_comm])
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using this
    rwa [h64]
  exact Nat.cast_lt.mp hR'

/-- Relocatable 44-instruction `biExp2Frac32Code`: computes `x10 = BitVec.ofNat 64 (exp2Frac32 F)`
for any `F < 2^32` using `B.bIsqrt` (`L = 1`). Preserves ALL `IsCalleeSaved`, writes ONLY inside
`[work, work + 80)` (`10` words: `work[0..5]` save, `work[6..7]` `res`, `work[8..9]` `rem`)!
Args: `x10 = F`, `x11 = work`, `ra = pcAt ret`. -/
def biExp2Frac32Code (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  [ .base (.SD   .x11 .x1  (0 : BitVec 12))          -- 0:  work[0] = ra
  , .base (.SD   .x11 .x18 (8 : BitVec 12))          -- 1:  work[1] = x18
  , .base (.SD   .x11 .x19 (16 : BitVec 12))         -- 2:  work[2] = x19
  , .base (.SD   .x11 .x20 (24 : BitVec 12))         -- 3:  work[3] = x20
  , .base (.SD   .x11 .x21 (32 : BitVec 12))         -- 4:  work[4] = x21
  , .base (.SD   .x11 .x22 (40 : BitVec 12))         -- 5:  work[5] = x22
  , .base (.ADDI .x18 .x11 (0 : BitVec 12))          -- 6:  x18 = work
  , .base (.ADDI .x19 .x10 (0 : BitVec 12))          -- 7:  x19 = F
  , .base (.ADDI .x20 .x0  (1 : BitVec 12))          -- 8:  1
  , .base (.SLLI .x20 .x20 (63 : BitVec 6))          -- 9:  acc = 2^63
  , .base (.ADDI .x21 .x0  (0 : BitVec 12))          -- 10: j = 0
  , .base (.SD   .x18 .x0  (64 : BitVec 12))         -- 11: rem[0] = 0
  , .base (.SD   .x18 .x20 (72 : BitVec 12))         -- 12: rem[1] = 2^63  (rem = 2^127)
  , .base (.ADDI .x22 .x0  (30 : BitVec 12))         -- 13: limit = 30
  -- Loop j = 0 .. 29 (14..35)
  , .base (.BGEU .x21 .x22 (relBranchOff 14 36))     -- 14: if j >= 30 goto 36
  , .base (.ADDI .x10 .x18 (48 : BitVec 12))         -- 15: res = work + 48
  , .base (.ADDI .x11 .x18 (64 : BitVec 12))         -- 16: rem = work + 64
  , .base (.ADDI .x12 .x0  (1 : BitVec 12))          -- 17: L = 1
  , .base (.JAL  .x1  (relJalOff (myBase + 18) B.bIsqrt)) -- 18: biIsqrt(res, rem, 1)
  , .base (.LD   .x5  .x18 (48 : BitVec 12))         -- 19: r = root2Pow (j + 1)
  , .base (.ADDI .x6  .x0  (31 : BitVec 12))         -- 20: 31
  , .base (.SUB  .x6  .x6  .x21)                     -- 21: sh = 31 - j
  , .base (.SRL  .x7  .x19 .x6)                      -- 22: F >>> sh
  , .base (.ANDI .x7  .x7  (1 : BitVec 12))          -- 23: bit = (F / 2^(31 - j)) % 2
  , .base (.BEQ  .x7  .x0  (relBranchOff 24 30))     -- 24: if bit == 0 goto 30
  , .base (.MULHU .x6 .x20 .x5)                      -- 25: hi = (acc * r) / 2^64 (2 cyc)
  , .base (.MUL  .x7  .x20 .x5)                      -- 26: lo = (acc * r) mod 2^64 (2 cyc)
  , .base (.SLLI .x6  .x6  (1 : BitVec 6))           -- 27: 2 * hi
  , .base (.SRLI .x7  .x7  (63 : BitVec 6))          -- 28: lo >>> 63
  , .base (.ADD  .x20 .x6  .x7)                      -- 29: acc = (acc * r) / 2^63
  , .base (.SLLI .x6  .x5  (63 : BitVec 6))          -- 30: r << 63
  , .base (.SRLI .x7  .x5  (1 : BitVec 6))           -- 31: r >>> 1
  , .base (.SD   .x18 .x6  (64 : BitVec 12))         -- 32: rem[0] = r << 63
  , .base (.SD   .x18 .x7  (72 : BitVec 12))         -- 33: rem[1] = r >>> 1
  , .base (.ADDI .x21 .x21 (1 : BitVec 12))          -- 34: j++
  , .base (.JAL  .x0  (relJalOff 35 14))             -- 35: goto 14
  -- Epilogue (36..43)
  , .base (.ADDI .x10 .x20 (0 : BitVec 12))          -- 36: x10 = acc
  , .base (.LD   .x1  .x18 (0 : BitVec 12))          -- 37: ra
  , .base (.LD   .x22 .x18 (40 : BitVec 12))         -- 38: x22
  , .base (.LD   .x21 .x18 (32 : BitVec 12))         -- 39: x21
  , .base (.LD   .x20 .x18 (24 : BitVec 12))         -- 40: x20
  , .base (.LD   .x19 .x18 (16 : BitVec 12))         -- 41: x19
  , .base (.LD   .x18 .x18 (8 : BitVec 12))          -- 42: x18
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 43: ret
  ]

theorem biExp2Frac32Code_length (myBase : Nat) (B : Step0LeafBases) :
    (biExp2Frac32Code myBase B).length = 44 := rfl

theorem biExp2Frac32Code_encodable {myBase : Nat} {B : Step0LeafBases}
    (hmy : myBase + 44 < 2 ^ 17) (hB : B.bIsqrt < 2 ^ 17) :
    (biExp2Frac32Code myBase B).all isEncodable = true := by
  unfold biExp2Frac32Code
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, isEncodable, encodeInstr?,
      relBranchOff_even, relJalOff_even]
  repeat (first | exact rfl | constructor)

private theorem exp2Frac32_loop_step {regions : MemoryRegions} {image : Image}
    {myBase work F j : Nat} {B : Step0LeafBases} {s : State}
    (hslice : SliceAt image myBase (biExp2Frac32Code myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 44 < 2 ^ 17)
    (hwork : BufOk regions image work 10 true)
    (hF : F < 2 ^ 32) (hj : j < 30)
    (hpc : s.pc = pcAt (myBase + 14))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 work)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 F)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (exp2Frac32Loop F j (2 ^ 63)))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 j)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 30)
    (hrem : getU s (work + 64) 2 = root2Pow j * 2 ^ 63) :
    ∃ s' : State, GuardedRunsLe regions image s s' 6600 6600 ∧
      s'.pc = pcAt (myBase + 14) ∧
      MemOnlyIn s s' (work + 48) (work + 80) ∧
      s'.getReg .x18 = BitVec.ofNat 64 work ∧
      s'.getReg .x19 = BitVec.ofNat 64 F ∧
      s'.getReg .x20 = BitVec.ofNat 64 (exp2Frac32Loop F (j + 1) (2 ^ 63)) ∧
      s'.getReg .x21 = BitVec.ofNat 64 (j + 1) ∧
      s'.getReg .x22 = BitVec.ofNat 64 30 ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
        s'.getReg r = s.getReg r) ∧
      getU s' (work + 64) 2 = root2Pow (j + 1) * 2 ^ 63 := by
  have hlt_j : (s.getReg .x21).toNat < (s.getReg .x22).toNat := by
    rw [hx21, hx22, bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]; exact hj
  obtain ⟨t1, r1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [biExp2Frac32Code_length]; decide) hpc) hpc hlt_j
  obtain ⟨t2, r2, hpct2, hmt2, hx10_2, hrt2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by rw [biExp2Frac32Code_length]; decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, r3, hpct3, hmt3, hx11_3, hrt3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by rw [biExp2Frac32Code_length]; decide) hpct2) hpct2 (by decide)
  obtain ⟨t4, r4, hpct4, hmt4, hx12_4, hrt4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by rw [biExp2Frac32Code_length]; decide) hpct3) hpct3 (by decide)
  obtain ⟨t5, r5, hpct5, hmt5, hx1_5, hrt5⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by rw [biExp2Frac32Code_length]; decide) hpct4) hpct4
      (exp2_pcAt_jl_small (by omega) (by omega) hB.hbIsq) (by decide)
  have hres_buf : BufOk regions image (work + 48) 2 true := by
    have h := hwork.sub (off := 6) (n := 2) (by decide)
    rwa [show work + 8 * 6 = work + 48 by omega] at h
  have hrem_buf : BufOk regions image (work + 64) 2 true := by
    have h := hwork.sub (off := 8) (n := 2) (by decide)
    rwa [show work + 8 * 8 = work + 64 by omega] at h
  have hm5 : t5.mem = s.mem := hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1)))
  have h10_5 : t5.getReg .x10 = BitVec.ofNat 64 (work + 48) := by
    rw [hrt5 .x10 (by decide), hrt4 .x10 (by decide), hrt3 .x10 (by decide), hx10_2, hrt1 .x18, hx18,
        show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add]
  have h11_5 : t5.getReg .x11 = BitVec.ofNat 64 (work + 64) := by
    rw [hrt5 .x11 (by decide), hrt4 .x11 (by decide), hx11_3, hrt2 .x18 (by decide), hrt1 .x18, hx18,
        show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide, bv64_add]
  have h12_5 : t5.getReg .x12 = BitVec.ofNat 64 1 := by
    rw [hrt5 .x12 (by decide), hx12_4, sext12_one]
  have hcs5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t5.getReg r = s.getReg r := fun r hr h1 =>
    (hrt5 r h1).trans
      ((hrt4 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hrt3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hrt2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            (hrt1 r))))
  obtain ⟨t6, r6, hpct6, hcs6, hme6, _, hres6, _⟩ :=
    biIsqrt_spec (L := 1) (ret := myBase + 19) hB.hIsqrt hres_buf hrem_buf (Or.inl (by omega)) (by decide) (by decide)
      (ret_lt_pow64_of_small (by omega)) hpct5 (by rw [hx1_5, show myBase + 18 + 1 = myBase + 19 by omega])
      h10_5 h11_5 h12_5
  have hr_eq : (rdW t6 (work + 48)).toNat = root2Pow (j + 1) := by
    have h1 : getU t6 (work + 48) 1 = (rdW t6 (work + 48)).toNat := by
      rw [getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    have h2 : getU t5 (work + 64) 2 = root2Pow j * 2 ^ 63 := by
      rw [← hrem]; exact getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hm5]
    rw [← h1, hres6, h2]; rfl
  have hr_val : rdW t6 (work + 48) = BitVec.ofNat 64 (root2Pow (j + 1)) := by
    rw [← hr_eq]; exact (BitVec.eq_of_toNat_eq (bv64_toNat_eq (rdW t6 (work + 48)).isLt)).symm
  -- Load r and test bit `31 - j` of F (19..24)
  have h18_6 : t6.getReg .x18 = BitVec.ofNat 64 work := (hcs6 .x18 (by decide)).trans ((hcs5 .x18 (by decide) (by decide)).trans hx18)
  have h19_6 : t6.getReg .x19 = BitVec.ofNat 64 F := (hcs6 .x19 (by decide)).trans ((hcs5 .x19 (by decide) (by decide)).trans hx19)
  have h20_6 : t6.getReg .x20 = BitVec.ofNat 64 (exp2Frac32Loop F j (2 ^ 63)) :=
    (hcs6 .x20 (by decide)).trans ((hcs5 .x20 (by decide) (by decide)).trans hx20)
  have h21_6 : t6.getReg .x21 = BitVec.ofNat 64 j := (hcs6 .x21 (by decide)).trans ((hcs5 .x21 (by decide) (by decide)).trans hx21)
  have h22_6 : t6.getReg .x22 = BitVec.ofNat 64 30 := (hcs6 .x22 (by decide)).trans ((hcs5 .x22 (by decide) (by decide)).trans hx22)
  have ha48 : t6.getReg .x18 + signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 6) := by
    rw [h18_6, show signExtend12 (48 : BitVec 12) = BitVec.ofNat 64 48 by decide, bv64_add]
  obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by rw [biExp2Frac32Code_length]; decide) hpct6) hpct6
      hwork.toRead (by decide) ha48 (by decide)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx6_u2, hru2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by rw [biExp2Frac32Code_length]; decide) hpcu1) hpcu1 (by decide)
  obtain ⟨u3, ru3, hpcu3, hmu3, hx6_u3, hru3⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by rw [biExp2Frac32Code_length]; decide) hpcu2) hpcu2 (by decide)
  obtain ⟨u4, ru4, hpcu4, hmu4, hx7_u4, hru4⟩ :=
    step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by rw [biExp2Frac32Code_length]; decide) hpcu3) hpcu3 (by decide)
  obtain ⟨u5, ru5, hpcu5, hmu5, hx7_u5, hru5⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by rw [biExp2Frac32Code_length]; decide) hpcu4) hpcu4 (by decide)
  have h5_u5 : u5.getReg .x5 = BitVec.ofNat 64 (root2Pow (j + 1)) := by
    rw [hru5 .x5 (by decide), hru4 .x5 (by decide), hru3 .x5 (by decide), hru2 .x5 (by decide), hx5_u1]
    exact hr_val
  have h6_u3 : u3.getReg .x6 = BitVec.ofNat 64 (31 - j) := by
    rw [hx6_u3, hx6_u2, show signExtend12 (31 : BitVec 12) = BitVec.ofNat 64 31 by decide,
        hru2 .x21 (by decide), hru1 .x21 (by decide), h21_6]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv64_toNat_eq (by omega : j < 2 ^ 64), bv64_toNat_eq (by decide : 31 < 2 ^ 64),
        bv64_toNat_eq (by omega : 31 - j < 2 ^ 64)]
    omega
  have h7_u5 : u5.getReg .x7 = BitVec.ofNat 64 ((F / 2 ^ (32 - (j + 1))) % 2) := by
    rw [hx7_u5, hx7_u4, hru3 .x19 (by decide), hru2 .x19 (by decide), hru1 .x19 (by decide), h19_6,
        h6_u3, bv64_andi1_eq_mod2, bv64_srl_toNat_eq (BitVec.ofNat 64 F) (by omega),
        bv64_toNat_eq (by omega), show 32 - (j + 1) = 31 - j by omega]
  have hcs_u5 : ∀ r, IsCalleeSaved r → u5.getReg r = t6.getReg r := fun r hr =>
    (hru5 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hru4 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        ((hru3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hru2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            (hru1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)))))
  -- Conditional multiply (24..29) to reach idx 30
  have hto30 : ∃ v : State, GuardedRunsLe regions image u5 v 6 8 ∧
      v.pc = pcAt (myBase + 30) ∧ v.mem = u5.mem ∧
      v.getReg .x5 = BitVec.ofNat 64 (root2Pow (j + 1)) ∧
      v.getReg .x20 = BitVec.ofNat 64 (exp2Frac32Loop F (j + 1) (2 ^ 63)) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x20 → v.getReg r = t6.getReg r) := by
    by_cases hbit : (F / 2 ^ (32 - (j + 1))) % 2 = 1
    · have hnz : u5.getReg .x7 ≠ u5.getReg .x0 := by
        rw [h7_u5, hbit, getReg_x0]; decide
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [biExp2Frac32Code_length]; decide) hpcu5) hpcu5 hnz
      obtain ⟨v2, rv2, hpcv2, hmv2, hx6_v2, hrv2⟩ :=
        step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by rw [biExp2Frac32Code_length]; decide) hpcv1) hpcv1 (by decide)
      obtain ⟨v3, rv3, hpcv3, hmv3, hx7_v3, hrv3⟩ :=
        step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by rw [biExp2Frac32Code_length]; decide) hpcv2) hpcv2 (by decide)
      obtain ⟨v4, rv4, hpcv4, hmv4, hx6_v4, hrv4⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by rw [biExp2Frac32Code_length]; decide) hpcv3) hpcv3 (by decide)
      obtain ⟨v5, rv5, hpcv5, hmv5, hx7_v5, hrv5⟩ :=
        step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by rw [biExp2Frac32Code_length]; decide) hpcv4) hpcv4 (by decide)
      obtain ⟨v6, rv6, hpcv6, hmv6, hx20_v6, hrv6⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by rw [biExp2Frac32Code_length]; decide) hpcv5) hpcv5 (by decide)
      set accV := BitVec.ofNat 64 (exp2Frac32Loop F j (2 ^ 63))
      set rV := BitVec.ofNat 64 (root2Pow (j + 1))
      have hacc_lt := exp2Frac32Loop_lt_pow64 hF (by omega : j ≤ 30)
      have hr_lt := root2Pow_lt_pow64 (j := j + 1) (by omega)
      have hnext_lt : (exp2Frac32Loop F j (2 ^ 63) * root2Pow (j + 1)) / 2 ^ 63 < 2 ^ 64 := by
        have h := exp2Frac32Loop_lt_pow64 hF (show j + 1 ≤ 30 by omega)
        unfold exp2Frac32Loop at h; dsimp only at h; rwa [if_pos hbit] at h
      have hdiv63 := mul_lo_hi_div63 accV rV
      rw [bv64_toNat_eq hacc_lt, bv64_toNat_eq hr_lt] at hdiv63
      have h20_v6 : v6.getReg .x20 = BitVec.ofNat 64 (exp2Frac32Loop F (j + 1) (2 ^ 63)) := by
        have h6_v2 : v2.getReg .x6 = rv64_mulhu accV rV := by
          rw [hx6_v2, hrv1 .x20, hcs_u5 .x20 (by decide), h20_6, hrv1 .x5, h5_u5]
        have h7_v3 : v3.getReg .x7 = accV * rV := by
          rw [hx7_v3, hrv2 .x20 (by decide), hrv1 .x20, hcs_u5 .x20 (by decide), h20_6,
              hrv2 .x5 (by decide), hrv1 .x5, h5_u5]
        have hhi_lt : (rv64_mulhu accV rV).toNat < 2 ^ 63 := by omega
        have h6_v4 : v4.getReg .x6 = BitVec.ofNat 64 (2 * (rv64_mulhu accV rV).toNat) := by
          rw [hx6_v4, hrv3 .x6 (by decide), h6_v2]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_shiftLeft, show (1 : BitVec 6).toNat = 1 from rfl, Nat.shiftLeft_eq,
              show 2 ^ 1 = 2 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
        have h7_v5 : v5.getReg .x7 = (accV * rV) >>> (63 : BitVec 6).toNat := by
          rw [hx7_v5, hrv4 .x7 (by decide), h7_v3]
        have hstep_eq : exp2Frac32Loop F (j + 1) (2 ^ 63) =
            (exp2Frac32Loop F j (2 ^ 63) * root2Pow (j + 1)) / 2 ^ 63 := by
          conv_lhs => unfold exp2Frac32Loop
          simp only [hbit, ↓reduceIte]
        rw [hx20_v6, hrv5 .x6 (by decide), h6_v4, h7_v5, hstep_eq, hdiv63]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, bv64_toNat_eq (by omega),
            Nat.mod_eq_of_lt (by omega), bv64_toNat_eq (by omega)]
      have rv := ((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5).thenDo rv6
      refine ⟨v6, (GuardedRunsLe.of_exact rv).mono (by omega) (by omega),
        hpcv6, hmv6.trans (hmv5.trans (hmv4.trans (hmv3.trans (hmv2.trans hmv1)))),
        (hrv6 .x5 (by decide)).trans ((hrv5 .x5 (by decide)).trans ((hrv4 .x5 (by decide)).trans
          ((hrv3 .x5 (by decide)).trans ((hrv2 .x5 (by decide)).trans ((hrv1 .x5).trans h5_u5))))),
        h20_v6,
        fun r hr hne20 => (hrv6 r hne20).trans
          ((hrv5 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hrv4 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
              ((hrv3 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                ((hrv2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                  ((hrv1 r).trans (hcs_u5 r hr))))))⟩
    · have hbit0 : (F / 2 ^ (32 - (j + 1))) % 2 = 0 := by omega
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by rw [biExp2Frac32Code_length]; decide) hpcu5) hpcu5
          (by rw [h7_u5, hbit0, getReg_x0]) (log2_pcAt_br myBase (by omega) (by decide) (by decide))
      have hstep_eq : exp2Frac32Loop F (j + 1) (2 ^ 63) = exp2Frac32Loop F j (2 ^ 63) := by
        conv_lhs => unfold exp2Frac32Loop
        simp only [hbit, ↓reduceIte]
      exact ⟨v1, (GuardedRunsLe.of_exact rv1).mono (by omega) (by omega), hpcv1, hmv1,
        (hrv1 .x5).trans h5_u5,
        by rw [hrv1 .x20, hcs_u5 .x20 (by decide), h20_6, hstep_eq],
        fun r hr _ => (hrv1 r).trans (hcs_u5 r hr)⟩
  obtain ⟨v, rv, hpcv, hmv, hx5v, hx20v, hcsv⟩ := hto30
  -- Prepare next rem = r * 2^63 and loop back (30..35)
  obtain ⟨w1, rw1, hpcw1, hmw1, hx6_w1, hrw1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by rw [biExp2Frac32Code_length]; decide) hpcv) hpcv (by decide)
  obtain ⟨w2, rw2, hpcw2, hmw2, hx7_w2, hrw2⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by rw [biExp2Frac32Code_length]; decide) hpcw1) hpcw1 (by decide)
  have ha64 : w2.getReg .x18 + signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 8) := by
    rw [hrw2 .x18 (by decide), hrw1 .x18 (by decide), hcsv .x18 (by decide) (by decide), h18_6,
        show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide, bv64_add]
  obtain ⟨w3, rw3, hpcw3, hwr3, hfr3, hrw3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by rw [biExp2Frac32Code_length]; decide) hpcw2) hpcw2
      hwork (by decide) ha64
  have ha72 : w3.getReg .x18 + signExtend12 (72 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 9) := by
    rw [hrw3 .x18, hrw2 .x18 (by decide), hrw1 .x18 (by decide), hcsv .x18 (by decide) (by decide), h18_6,
        show signExtend12 (72 : BitVec 12) = BitVec.ofNat 64 72 by decide, bv64_add]
  obtain ⟨w4, rw4, hpcw4, hwr4, hfr4, hrw4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by rw [biExp2Frac32Code_length]; decide) hpcw3) hpcw3
      hwork (by decide) ha72
  obtain ⟨w5, rw5, hpcw5, hmw5, hx21_w5, hrw5⟩ :=
    step_addi_nat_ex (regions := regions) (off := 1) (fetch_of_slice hslice (k := 34) (by rw [biExp2Frac32Code_length]; decide) hpcw4) hpcw4
      (by decide)
      ((hrw4 .x21).trans ((hrw3 .x21).trans ((hrw2 .x21 (by decide)).trans
        ((hrw1 .x21 (by decide)).trans ((hcsv .x21 (by decide) (by decide)).trans h21_6)))))
      (by decide)
  obtain ⟨sf, rw6, hpcf, hmf, hrf⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by rw [biExp2Frac32Code_length]; decide) hpcw5) hpcw5
      (log2_pcAt_jl myBase (by omega) (by decide) (by decide))
  have hrem_sf : getU sf (work + 64) 2 = root2Pow (j + 1) * 2 ^ 63 := by
    rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
        show work + 64 + 8 * 0 = work + 8 * 8 by omega, show work + 64 + 8 * 1 = work + 8 * 9 by omega]
    have h0 : rdW sf (work + 8 * 8) = BitVec.ofNat 64 (root2Pow (j + 1)) <<< (63 : BitVec 6).toNat := by
      have : rdW sf (work + 8 * 8) = rdW w4 (work + 8 * 8) := by unfold rdW MachineState.getMem; rw [hmf, hmw5]
      rw [this, hfr4 (work + 8 * 8) (by have := hwork.lt_pow64; omega) (by omega), hwr3,
          hrw2 .x6 (by decide), hx6_w1, hx5v]
    have h1 : rdW sf (work + 8 * 9) = BitVec.ofNat 64 (root2Pow (j + 1)) >>> (1 : BitVec 6).toNat := by
      have : rdW sf (work + 8 * 9) = rdW w4 (work + 8 * 9) := by unfold rdW MachineState.getMem; rw [hmf, hmw5]
      rw [this, hwr4, hrw3 .x7, hx7_w2, hrw1 .x5 (by decide), hx5v]
    rw [h0, h1]
    set rv := root2Pow (j + 1)
    have hrv_lt := root2Pow_lt_pow64 (j := j + 1) (by omega)
    have hlo : (BitVec.ofNat 64 rv <<< (63 : BitVec 6).toNat).toNat = (rv % 2) * 2 ^ 63 := by
      rw [BitVec.toNat_shiftLeft, bv64_toNat_eq hrv_lt, show (63 : BitVec 6).toNat = 63 from rfl,
          Nat.shiftLeft_eq]
      have hmul : rv * 2 ^ 63 = (rv / 2) * 2 ^ 64 + (rv % 2) * 2 ^ 63 := by omega
      rw [hmul, Nat.mul_comm (rv / 2) (2 ^ 64), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hhi : (BitVec.ofNat 64 rv >>> (1 : BitVec 6).toNat).toNat = rv / 2 := by
      rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hrv_lt, show (1 : BitVec 6).toNat = 1 from rfl,
          Nat.shiftRight_eq_div_pow]
    rw [hlo, hhi]
    have h64 : 2 ^ (64 * 1) = 2 * 2 ^ 63 := by rw [Nat.mul_one, Nat.pow_succ, Nat.mul_comm]
    rw [h64]; have := Nat.div_add_mod rv 2; nlinarith
  have hmem_sf : MemOnlyIn s sf (work + 48) (work + 80) := fun a ha hdisj => by
    have : rdW sf a = rdW w4 a := by unfold rdW MachineState.getMem; rw [hmf, hmw5]
    rw [this, hfr4 a ha (by omega), hfr3 a ha (by omega)]
    have : rdW w2 a = rdW t6 a := by
      unfold rdW MachineState.getMem; rw [hmw2, hmw1, hmv, hmu5, hmu4, hmu3, hmu2, hmu1]
    rw [this, hme6.rdW_eq ha (by unfold InRange; omega)]
    unfold rdW MachineState.getMem; rw [hm5]
  have rpre := (GuardedRunsLe.of_exact ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5)).thenDo r6
  have rmid := (GuardedRunsLe.of_exact ((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5)).thenDo rv
  have rpost := GuardedRunsLe.of_exact (((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5).thenDo rw6)
  refine ⟨sf, ((rpre.thenDo rmid).thenDo rpost).mono (by omega) (by omega), hpcf, hmem_sf,
    (hrf .x18).trans ((hrw5 .x18 (by decide)).trans ((hrw4 .x18).trans ((hrw3 .x18).trans
      ((hrw2 .x18 (by decide)).trans ((hrw1 .x18 (by decide)).trans ((hcsv .x18 (by decide) (by decide)).trans h18_6)))))),
    (hrf .x19).trans ((hrw5 .x19 (by decide)).trans ((hrw4 .x19).trans ((hrw3 .x19).trans
      ((hrw2 .x19 (by decide)).trans ((hrw1 .x19 (by decide)).trans ((hcsv .x19 (by decide) (by decide)).trans h19_6)))))),
    (hrf .x20).trans ((hrw5 .x20 (by decide)).trans ((hrw4 .x20).trans ((hrw3 .x20).trans
      ((hrw2 .x20 (by decide)).trans ((hrw1 .x20 (by decide)).trans hx20v))))),
    (hrf .x21).trans hx21_w5,
    (hrf .x22).trans ((hrw5 .x22 (by decide)).trans ((hrw4 .x22).trans ((hrw3 .x22).trans
      ((hrw2 .x22 (by decide)).trans ((hrw1 .x22 (by decide)).trans ((hcsv .x22 (by decide) (by decide)).trans h22_6)))))),
    fun r hr h1 h18 h19 h20 h21 h22 =>
      (hrf r).trans ((hrw5 r h21).trans ((hrw4 r).trans ((hrw3 r).trans
        ((hrw2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          ((hrw1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
            ((hcsv r hr h20).trans ((hcs6 r hr).trans (hcs5 r hr h1)))))))),
    hrem_sf⟩

/-- **Headline Verified `biExp2Frac32Code` Specification:**
Computes exact `exp2Frac32 F` in `x10` for any `F < 2^32`, preserving ALL `IsCalleeSaved`
and writing ONLY inside `[work, work + 80)`, in `≤ 200000` cycles! -/
theorem biExp2Frac32_spec {regions : MemoryRegions} {image : Image}
    {myBase work F ret : Nat} {B : Step0LeafBases} {s0 : State}
    (hslice : SliceAt image myBase (biExp2Frac32Code myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 44 < 2 ^ 17)
    (hwork : BufOk regions image work 10 true)
    (hF : F < 2 ^ 32) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 F)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 work) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf 200000 200000 ∧
      sf.pc = pcAt ret ∧
      MemOnlyIn s0 sf work (work + 80) ∧
      sf.getReg .x10 = BitVec.ofNat 64 (exp2Frac32 F) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hpc0 : s0.pc = pcAt (myBase + 0) := hpc
  -- Prologue: save ra, x18..x22 at work[0..5] (0..5)
  have ha0 : s0.getReg .x11 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 0) := by
    rw [sext12_zero, BitVec.add_zero, hx11, Nat.mul_zero, Nat.add_zero]
  obtain ⟨p1, rp1, hpcp1, hwp1, hfp1, hrp1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [biExp2Frac32Code_length]; decide) hpc0) hpc0 hwork (by decide) ha0
  have ha1 : p1.getReg .x11 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 1) := by
    rw [hrp1 .x11, hx11, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
  obtain ⟨p2, rp2, hpcp2, hwp2, hfp2, hrp2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [biExp2Frac32Code_length]; decide) hpcp1) hpcp1 hwork (by decide) ha1
  have ha2 : p2.getReg .x11 + signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 2) := by
    rw [hrp2 .x11, hrp1 .x11, hx11, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]
  obtain ⟨p3, rp3, hpcp3, hwp3, hfp3, hrp3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [biExp2Frac32Code_length]; decide) hpcp2) hpcp2 hwork (by decide) ha2
  have ha3 : p3.getReg .x11 + signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 3) := by
    rw [hrp3 .x11, hrp2 .x11, hrp1 .x11, hx11, show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add]
  obtain ⟨p4, rp4, hpcp4, hwp4, hfp4, hrp4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by rw [biExp2Frac32Code_length]; decide) hpcp3) hpcp3 hwork (by decide) ha3
  have ha4 : p4.getReg .x11 + signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 4) := by
    rw [hrp4 .x11, hrp3 .x11, hrp2 .x11, hrp1 .x11, hx11, show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]
  obtain ⟨p5, rp5, hpcp5, hwp5, hfp5, hrp5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by rw [biExp2Frac32Code_length]; decide) hpcp4) hpcp4 hwork (by decide) ha4
  have ha5 : p5.getReg .x11 + signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 5) := by
    rw [hrp5 .x11, hrp4 .x11, hrp3 .x11, hrp2 .x11, hrp1 .x11, hx11, show signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 40 by decide, bv64_add]
  obtain ⟨p6, rp6, hpcp6, hwp6, hfp6, hrp6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by rw [biExp2Frac32Code_length]; decide) hpcp5) hpcp5 hwork (by decide) ha5
  have hr_p6 : ∀ r, p6.getReg r = s0.getReg r := fun r =>
    (hrp6 r).trans ((hrp5 r).trans ((hrp4 r).trans ((hrp3 r).trans ((hrp2 r).trans (hrp1 r)))))
  -- Setup x18..x22 and rem = 2^127 (6..13)
  obtain ⟨q1, rq1, hpcq1, hmq1, hx18_q1, hrq1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by rw [biExp2Frac32Code_length]; decide) hpcp6) hpcp6 (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx19_q2, hrq2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by rw [biExp2Frac32Code_length]; decide) hpcq1) hpcq1 (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx20_q3, hrq3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by rw [biExp2Frac32Code_length]; decide) hpcq2) hpcq2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx20_q4, hrq4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [biExp2Frac32Code_length]; decide) hpcq3) hpcq3 (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx21_q5, hrq5⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [biExp2Frac32Code_length]; decide) hpcq4) hpcq4 (by decide)
  have h18_q5 : q5.getReg .x18 = BitVec.ofNat 64 work :=
    (hrq5 .x18 (by decide)).trans ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans
      ((hrq2 .x18 (by decide)).trans (hx18_q1.trans ((hr_p6 .x11).trans hx11)))))
  have h20_q5 : q5.getReg .x20 = BitVec.ofNat 64 (2 ^ 63) := by
    rw [hrq5 .x20 (by decide), hx20_q4, hx20_q3, sext12_one]; decide
  have ha8 : q5.getReg .x18 + signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 8) := by
    rw [h18_q5, show signExtend12 (64 : BitVec 12) = BitVec.ofNat 64 64 by decide, bv64_add]
  obtain ⟨q6, rq6, hpcq6, hwrq6, hfrq6, hrq6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [biExp2Frac32Code_length]; decide) hpcq5) hpcq5 hwork (by decide) ha8
  have ha9 : q6.getReg .x18 + signExtend12 (72 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 9) := by
    rw [hrq6 .x18, h18_q5, show signExtend12 (72 : BitVec 12) = BitVec.ofNat 64 72 by decide, bv64_add]
  obtain ⟨q7, rq7, hpcq7, hwrq7, hfrq7, hrq7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [biExp2Frac32Code_length]; decide) hpcq6) hpcq6 hwork (by decide) ha9
  obtain ⟨q8, rq8, hpcq8, hmq8, hx22_q8, hrq8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [biExp2Frac32Code_length]; decide) hpcq7) hpcq7 (by decide)
  have hrem_q8 : getU q8 (work + 64) 2 = root2Pow 0 * 2 ^ 63 := by
    rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
        show work + 64 + 8 * 0 = work + 8 * 8 by omega, show work + 64 + 8 * 1 = work + 8 * 9 by omega]
    have h0 : rdW q8 (work + 8 * 8) = 0#64 := by
      have : rdW q8 (work + 8 * 8) = rdW q7 (work + 8 * 8) := by unfold rdW MachineState.getMem; rw [hmq8]
      rw [this, hfrq7 (work + 8 * 8) (by have := hwork.lt_pow64; omega) (by omega), hwrq6, getReg_x0]
    have h1 : rdW q8 (work + 8 * 9) = BitVec.ofNat 64 (2 ^ 63) := by
      have : rdW q8 (work + 8 * 9) = rdW q7 (work + 8 * 9) := by unfold rdW MachineState.getMem; rw [hmq8]
      rw [this, hwrq7, hrq6 .x20, h20_q5]
    rw [h0, h1, show (0#64).toNat = 0 from rfl, bv64_toNat_eq (by decide)]; unfold root2Pow; decide
  -- Loop j = 0 .. 30
  have hloop : ∀ j ≤ 30,
      ∃ sj : State, GuardedRunsLe regions image q8 sj (6600 * j) (6600 * j) ∧
        sj.pc = pcAt (myBase + 14) ∧ MemOnlyIn q8 sj (work + 48) (work + 80) ∧
        sj.getReg .x18 = BitVec.ofNat 64 work ∧ sj.getReg .x19 = BitVec.ofNat 64 F ∧
        sj.getReg .x20 = BitVec.ofNat 64 (exp2Frac32Loop F j (2 ^ 63)) ∧
        sj.getReg .x21 = BitVec.ofNat 64 j ∧ sj.getReg .x22 = BitVec.ofNat 64 30 ∧
        (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 →
          sj.getReg r = s0.getReg r) ∧
        getU sj (work + 64) 2 = root2Pow j * 2 ^ 63 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨q8, GuardedRunsLe.zero _ _ _, hpcq8, MemOnlyIn.refl _ _ _,
        (hrq8 .x18 (by decide)).trans ((hrq7 .x18).trans ((hrq6 .x18).trans h18_q5)),
        (hrq8 .x19 (by decide)).trans ((hrq7 .x19).trans ((hrq6 .x19).trans
          ((hrq5 .x19 (by decide)).trans ((hrq4 .x19 (by decide)).trans ((hrq3 .x19 (by decide)).trans
            (hx19_q2.trans ((hrq1 .x10 (by decide)).trans ((hr_p6 .x10).trans hx10)))))))),
        (hrq8 .x20 (by decide)).trans ((hrq7 .x20).trans ((hrq6 .x20).trans h20_q5)),
        (hrq8 .x21 (by decide)).trans ((hrq7 .x21).trans ((hrq6 .x21).trans (hx21_q5.trans sext12_zero))),
        hx22_q8.trans (by decide),
        fun r hr _ h18 h19 h20 h21 h22 => (hrq8 r h22).trans ((hrq7 r).trans ((hrq6 r).trans
          ((hrq5 r h21).trans ((hrq4 r h20).trans ((hrq3 r h20).trans
            ((hrq2 r h19).trans ((hrq1 r h18).trans (hr_p6 r)))))))),
        hrem_q8⟩
    | succ j ih =>
      intro hj
      obtain ⟨sj, rj, hpcsj, hmsj, h18j, h19j, h20j, h21j, h22j, hcsj, hremj⟩ := ih (by omega)
      obtain ⟨sj1, rstep, hpcsj1, hmsj1, h18j1, h19j1, h20j1, h21j1, h22j1, hcsj1, hremj1⟩ :=
        exp2Frac32_loop_step hslice hB hmy hwork hF (by omega) hpcsj h18j h19j h20j h21j h22j hremj
      exact ⟨sj1, (rj.thenDo rstep).mono (by omega) (by omega), hpcsj1, hmsj.trans hmsj1,
        h18j1, h19j1, h20j1, h21j1, h22j1,
        fun r hr h1 h18 h19 h20 h21 h22 => (hcsj1 r hr h1 h18 h19 h20 h21 h22).trans (hcsj r hr h1 h18 h19 h20 h21 h22),
        hremj1⟩
  obtain ⟨sl, rloop, hpcsl, hmsl, h18l, _, h20l, h21l, h22l, hcsl, _⟩ := hloop 30 le_rfl
  -- Exit loop + epilogue (14 → 36..43)
  have hge30 : (sl.getReg .x22).toNat ≤ (sl.getReg .x21).toNat := by rw [h21l, h22l]
  obtain ⟨e0, re0, hpce0, hme0, hre0⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [biExp2Frac32Code_length]; decide) hpcsl) hpcsl hge30
      (log2_pcAt_br myBase (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, hpce1, hme1, hx10_e1, hre1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by rw [biExp2Frac32Code_length]; decide) hpce0) hpce0 (by decide)
  have h18_e1 : e1.getReg .x18 = BitVec.ofNat 64 work := (hre1 .x18 (by decide)).trans ((hre0 .x18).trans h18l)
  have he0 : e1.getReg .x18 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 0) := by
    rw [sext12_zero, BitVec.add_zero, h18_e1, Nat.mul_zero, Nat.add_zero]
  obtain ⟨e2, re2, hpce2, hme2, hx1_e2, hre2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by rw [biExp2Frac32Code_length]; decide) hpce1) hpce1 hwork.toRead (by decide) he0 (by decide)
  have he5 : e2.getReg .x18 + signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 5) := by
    rw [hre2 .x18 (by decide), h18_e1, show signExtend12 (40 : BitVec 12) = BitVec.ofNat 64 40 by decide, bv64_add]
  obtain ⟨e3, re3, hpce3, hme3, hx22_e3, hre3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by rw [biExp2Frac32Code_length]; decide) hpce2) hpce2 hwork.toRead (by decide) he5 (by decide)
  have he4 : e3.getReg .x18 + signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 4) := by
    rw [hre3 .x18 (by decide), hre2 .x18 (by decide), h18_e1, show signExtend12 (32 : BitVec 12) = BitVec.ofNat 64 32 by decide, bv64_add]
  obtain ⟨e4, re4, hpce4, hme4, hx21_e4, hre4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by rw [biExp2Frac32Code_length]; decide) hpce3) hpce3 hwork.toRead (by decide) he4 (by decide)
  have he3 : e4.getReg .x18 + signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 3) := by
    rw [hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), h18_e1,
        show signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 by decide, bv64_add]
  obtain ⟨e5, re5, hpce5, hme5, hx20_e5, hre5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by rw [biExp2Frac32Code_length]; decide) hpce4) hpce4 hwork.toRead (by decide) he3 (by decide)
  have he2 : e5.getReg .x18 + signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 2) := by
    rw [hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide), hre2 .x18 (by decide), h18_e1,
        show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]
  obtain ⟨e6, re6, hpce6, hme6, hx19_e6, hre6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by rw [biExp2Frac32Code_length]; decide) hpce5) hpce5 hwork.toRead (by decide) he2 (by decide)
  have he1 : e6.getReg .x18 + signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 (work + 8 * 1) := by
    rw [hre6 .x18 (by decide), hre5 .x18 (by decide), hre4 .x18 (by decide), hre3 .x18 (by decide),
        hre2 .x18 (by decide), h18_e1, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]
  obtain ⟨e7, re7, hpce7, hme7, hx18_e7, hre7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by rw [biExp2Frac32Code_length]; decide) hpce6) hpce6 hwork.toRead (by decide) he1 (by decide)
  have hsave_eq : ∀ i < 6, rdW sl (work + 8 * i) = rdW p6 (work + 8 * i) := fun i hi => by
    rw [hmsl (work + 8 * i) (by have := hwork.lt_pow64; omega) (by omega)]
    have : rdW q8 (work + 8 * i) = rdW q7 (work + 8 * i) := by unfold rdW MachineState.getMem; rw [hmq8]
    rw [this, hfrq7 (work + 8 * i) (by have := hwork.lt_pow64; omega) (by omega),
        hfrq6 (work + 8 * i) (by have := hwork.lt_pow64; omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hmq5, hmq4, hmq3, hmq2, hmq1]
  have hsaved0 : rdW p6 (work + 8 * 0) = pcAt ret := by
    rw [hfp6 (work + 8 * 0) (by have := hwork.lt_pow64; omega) (by omega),
        hfp5 (work + 8 * 0) (by have := hwork.lt_pow64; omega) (by omega),
        hfp4 (work + 8 * 0) (by have := hwork.lt_pow64; omega) (by omega),
        hfp3 (work + 8 * 0) (by have := hwork.lt_pow64; omega) (by omega),
        hfp2 (work + 8 * 0) (by have := hwork.lt_pow64; omega) (by omega), hwp1, hra]
  have hsaved1 : rdW p6 (work + 8 * 1) = s0.getReg .x18 := by
    rw [hfp6 (work + 8 * 1) (by have := hwork.lt_pow64; omega) (by omega),
        hfp5 (work + 8 * 1) (by have := hwork.lt_pow64; omega) (by omega),
        hfp4 (work + 8 * 1) (by have := hwork.lt_pow64; omega) (by omega),
        hfp3 (work + 8 * 1) (by have := hwork.lt_pow64; omega) (by omega), hwp2, hrp1 .x18]
  have hsaved2 : rdW p6 (work + 8 * 2) = s0.getReg .x19 := by
    rw [hfp6 (work + 8 * 2) (by have := hwork.lt_pow64; omega) (by omega),
        hfp5 (work + 8 * 2) (by have := hwork.lt_pow64; omega) (by omega),
        hfp4 (work + 8 * 2) (by have := hwork.lt_pow64; omega) (by omega), hwp3, hrp2 .x19, hrp1 .x19]
  have hsaved3 : rdW p6 (work + 8 * 3) = s0.getReg .x20 := by
    rw [hfp6 (work + 8 * 3) (by have := hwork.lt_pow64; omega) (by omega),
        hfp5 (work + 8 * 3) (by have := hwork.lt_pow64; omega) (by omega), hwp4, hrp3 .x20, hrp2 .x20, hrp1 .x20]
  have hsaved4 : rdW p6 (work + 8 * 4) = s0.getReg .x21 := by
    rw [hfp6 (work + 8 * 4) (by have := hwork.lt_pow64; omega) (by omega), hwp5, hrp4 .x21, hrp3 .x21, hrp2 .x21, hrp1 .x21]
  have hsaved5 : rdW p6 (work + 8 * 5) = s0.getReg .x22 := by
    rw [hwp6, hrp5 .x22, hrp4 .x22, hrp3 .x22, hrp2 .x22, hrp1 .x22]
  have hx1_e7 : e7.getReg .x1 = pcAt ret := by
    rw [hre7 .x1 (by decide), hre6 .x1 (by decide), hre5 .x1 (by decide), hre4 .x1 (by decide),
        hre3 .x1 (by decide), hx1_e2]
    have : rdW e1 (work + 8 * 0) = rdW sl (work + 8 * 0) := by unfold rdW MachineState.getMem; rw [hme1, hme0]
    rw [this, hsave_eq 0 (by decide), hsaved0]
  obtain ⟨sf, re8, hpcf, hmf, hrf⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by rw [biExp2Frac32Code_length]; decide) hpce7) hpce7 hx1_e7 hret
  have hmem_sf : MemOnlyIn s0 sf work (work + 80) := fun a ha hdisj => by
    have : rdW sf a = rdW sl a := by
      unfold rdW MachineState.getMem; rw [hmf, hme7, hme6, hme5, hme4, hme3, hme2, hme1, hme0]
    rw [this, hmsl a ha (by omega)]
    have : rdW q8 a = rdW q7 a := by unfold rdW MachineState.getMem; rw [hmq8]
    rw [this, hfrq7 a ha (by omega), hfrq6 a ha (by omega)]
    have : rdW q5 a = rdW p6 a := by unfold rdW MachineState.getMem; rw [hmq5, hmq4, hmq3, hmq2, hmq1]
    rw [this, hfp6 a ha (by omega), hfp5 a ha (by omega), hfp4 a ha (by omega),
        hfp3 a ha (by omega), hfp2 a ha (by omega), hfp1 a ha (by omega)]
  have hcs_sf : ∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r := fun r hr => by
    have hme_all : ∀ k < 6, rdW e6 (work + 8 * k) = rdW p6 (work + 8 * k) ∧
        rdW e5 (work + 8 * k) = rdW p6 (work + 8 * k) ∧ rdW e4 (work + 8 * k) = rdW p6 (work + 8 * k) ∧
        rdW e3 (work + 8 * k) = rdW p6 (work + 8 * k) ∧ rdW e2 (work + 8 * k) = rdW p6 (work + 8 * k) :=
      fun k hk => by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold rdW MachineState.getMem; simp only [hme6, hme5, hme4, hme3, hme2, hme1, hme0]; exact hsave_eq k hk)
    by_cases h1 : r = .x1
    · subst h1; rw [hrf .x1, hx1_e7, hra]
    · by_cases h18 : r = .x18
      · subst h18; rw [hrf .x18, hx18_e7, (hme_all 1 (by decide)).1, hsaved1]
      · by_cases h19 : r = .x19
        · subst h19; rw [hrf .x19, hre7 .x19 (by decide), hx19_e6, (hme_all 2 (by decide)).2.1, hsaved2]
        · by_cases h20 : r = .x20
          · subst h20; rw [hrf .x20, hre7 .x20 (by decide), hre6 .x20 (by decide), hx20_e5, (hme_all 3 (by decide)).2.2.1, hsaved3]
          · by_cases h21 : r = .x21
            · subst h21; rw [hrf .x21, hre7 .x21 (by decide), hre6 .x21 (by decide), hre5 .x21 (by decide),
                hx21_e4, (hme_all 4 (by decide)).2.2.2.1, hsaved4]
            · by_cases h22 : r = .x22
              · subst h22; rw [hrf .x22, hre7 .x22 (by decide), hre6 .x22 (by decide), hre5 .x22 (by decide),
                  hre4 .x22 (by decide), hx22_e3, (hme_all 5 (by decide)).2.2.2.2, hsaved5]
              · exact (hrf r).trans ((hre7 r h18).trans ((hre6 r h19).trans ((hre5 r h20).trans
                  ((hre4 r h21).trans ((hre3 r h22).trans ((hre2 r h1).trans
                    ((hre1 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
                      ((hre0 r).trans (hcsl r hr h1 h18 h19 h20 h21 h22)))))))))
  have rpro := (((((rp1.thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo
    (((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8)
  have repi := (((((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5).thenDo re6).thenDo re7).thenDo re8
  exact ⟨sf, (((GuardedRunsLe.of_exact rpro).thenDo rloop).thenDo (GuardedRunsLe.of_exact repi)).mono
      (by omega) (by omega),
    hpcf, hmem_sf,
    (hrf .x10).trans ((hre7 .x10 (by decide)).trans ((hre6 .x10 (by decide)).trans
      ((hre5 .x10 (by decide)).trans ((hre4 .x10 (by decide)).trans ((hre3 .x10 (by decide)).trans
        ((hre2 .x10 (by decide)).trans (hx10_e1.trans ((hre0 .x20).trans h20l)))))))),
    hcs_sf⟩

end Submission.Step0
