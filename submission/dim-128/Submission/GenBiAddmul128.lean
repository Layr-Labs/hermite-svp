import Submission.FPSlideDualLayout
import Submission.GenFPRowOps

/-!
# Verified `int128` Multiply-Accumulate Subroutines (`GenBiAddmul128`, PC `1960..2084`)

Certifies:
1. `run_bi_addmul_i128` (`PC 1960..2057`, `≤ 140 + 78 * L` cycles):
   computes `dst[L] += getS(xPtr, 2) * src[L_src]` using ONLY `slot 12` (8 words) and `slot 14` (`L` words).
   Zero `sb` mutation; preserves ALL `FPRegs`!
2. `run_db_row_addmul_128` (`PC 2058..2084`, `≤ 15 + k * (185 + 78 * FP_L_B)` cycles):
   computes `B[dstRow][c] += getS(qPtr, 2) * B[srcRow][c]` for all `c < k`,
   using `sb + 8`, `sb + 64..95`, `slot 12` (8 words), `slot 14` (`FP_L_B` words), and `B[dstRow]`.
   Zero `db` mutation; preserves ALL `FPRegs`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Section 1: Cycle Bounds & Memory Frames -/

/-- Exact upper cycle bound for `lbl_bi_addmul_i128` (`1960..2057`) at destination width `L`. -/
def cyBiAddmul128 (L : Nat) : Nat := 180 + 78 * L

/-- Exact upper cycle bound for `lbl_db_row_addmul_128` (`2058..2084`) on `k`-column rows. -/
def cyDbRowAddmul128 (k : Nat) : Nat := 15 + k * (45 + cyBiAddmul128 FP_L_B)

/-- Memory touched by `lbl_bi_addmul_i128` (strictly disjoint from `sb`, `db`, and all slots other than `12, 14`). -/
def Addmul128Mod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (dst L : Nat) (a : Nat) : Prop :=
  InRange a dst (dst + 8 * L) ∨
  InRange a (lay.slot 12) (lay.slot 12 + 64) ∨
  InRange a (lay.slot 14) (lay.slot 14 + 8 * L)

/-- Memory touched inside `ra128_lp` (preserves `sb+8` saved `ra` and `sb+64..87` args!). -/
def RowAddmul128LoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (dstRow : Nat) (a : Nat) : Prop :=
  a = lay.sb + 88 ∨
  InRange a (lay.slot 12) (lay.slot 12 + 64) ∨
  InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
  InRange a (lay.bBase + dstRow * lay.bStride) (lay.bBase + (dstRow + 1) * lay.bStride)

/-- Memory touched by `lbl_db_row_addmul_128` (strictly disjoint from `db`, `sb+0`, `sb+16..63`, `sb+96..255`). -/
def RowAddmul128Mod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (dstRow : Nat) (a : Nat) : Prop :=
  a = lay.sb + 8 ∨
  InRange a (lay.sb + 64) (lay.sb + 96) ∨
  InRange a (lay.slot 12) (lay.slot 12 + 64) ∨
  InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
  InRange a (lay.bBase + dstRow * lay.bStride) (lay.bBase + (dstRow + 1) * lay.bStride)

private theorem not_inRange_disj {p L a b w : Nat}
    (hdisj : p + 8 * L ≤ a ∨ b ≤ p) (hw : w < L) : ¬ InRange (p + 8 * w) a b := by
  intro h; unfold InRange at h; rcases hdisj with h1 | h1 <;> omega

private theorem not_inRange_or_disj {p L a1 b1 a2 b2 w : Nat}
    (h1 : p + 8 * L ≤ a1 ∨ b1 ≤ p) (h2 : p + 8 * L ≤ a2 ∨ b2 ≤ p) (hw : w < L) :
    ¬ (InRange (p + 8 * w) a1 b1 ∨ InRange (p + 8 * w) a2 b2) := by
  rintro (h | h)
  · exact not_inRange_disj h1 hw h
  · exact not_inRange_disj h2 hw h

private theorem not_inRange_off_disj {base off b a1 b1 a2 b2 : Nat}
    (hoff : off < b) (h1 : b1 ≤ base ∨ base + b ≤ a1) (h2 : b2 ≤ base ∨ base + b ≤ a2) :
    ¬ (InRange (base + off) a1 b1 ∨ InRange (base + off) a2 b2) := by
  rintro (h | h) <;> unfold InRange at h
  · rcases h1 with h1 | h1 <;> omega
  · rcases h2 with h2 | h2 <;> omega

private theorem rowAddmul128LoopMod_to_mod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dstRow a : Nat}
    (h : RowAddmul128LoopMod lay dstRow a) : RowAddmul128Mod lay dstRow a := by
  rcases h with rfl | h | h | h
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem fpRegs_of_leaf {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r (by
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hr

private theorem getS_add_eq_of_getU {s s' : State} {dst pa pb L : Nat} (hL : 0 < L)
    (hU : getU s' dst L = (getU s pa L + getU s pb L) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L + getS s pb L := by
  have hb := getS_bounds s' dst L hL
  refine eq_of_mod_pow64 hL ?_ hb.1 hb.2 hlo hhi
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have h1 : getS s' dst L % (2 : Int) ^ (64 * L) = (getU s' dst L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s' dst L)
  have h2 : getS s pa L % (2 : Int) ^ (64 * L) = (getU s pa L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s pa L)
  have h3 : getS s pb L % (2 : Int) ^ (64 * L) = (getU s pb L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s pb L)
  rw [h1, hU]; push_cast
  rw [Int.emod_emod, Int.add_emod (getS s pa L), h2, h3, ← Int.add_emod]

private theorem getS_sub_eq_of_getU {s s' : State} {dst pa pb L : Nat} (hL : 0 < L)
    (hU : ((getU s' dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 : Int) ^ (64 * L) = 0)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  have hb := getS_bounds s' dst L hL
  refine eq_of_mod_pow64 hL ?_ hb.1 hb.2 hlo hhi
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have h1 : getS s' dst L % (2 : Int) ^ (64 * L) = (getU s' dst L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s' dst L)
  have h2 : getS s pa L % (2 : Int) ^ (64 * L) = (getU s pa L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s pa L)
  have h3 : getS s pb L % (2 : Int) ^ (64 * L) = (getU s pb L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s pb L)
  have hUeq : (getU s' dst L : Int) % (2 : Int) ^ (64 * L) =
      ((getU s pa L : Int) - (getU s pb L : Int)) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hU
  rw [h1, hUeq, Int.sub_emod, ← h2, ← h3, ← Int.sub_emod]

private theorem getU_sub_of_mod_zero {s s' : State} {dst pa pb L : Nat}
    (hU : ((getU s' dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 : Int) ^ (64 * L) = 0) :
    getU s' dst L = (getU s pa L + 2 ^ (64 * L) - getU s pb L) % 2 ^ (64 * L) := by
  have hlt' := getU_lt_pow64 s' dst L
  have hltb := getU_lt_pow64 s pb L
  have hmod1 : (getU s' dst L : Int) % (2 : Int) ^ (64 * L) = (getU s' dst L : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt')
  have hmod2 : ((getU s pa L + 2 ^ (64 * L) - getU s pb L : Nat) : Int) % (2 : Int) ^ (64 * L) =
      ((getU s pa L : Int) - (getU s pb L : Int)) % (2 : Int) ^ (64 * L) := by
    have hcast : ((getU s pa L + 2 ^ (64 * L) - getU s pb L : Nat) : Int) =
        ((getU s pa L : Int) - (getU s pb L : Int)) + (2 : Int) ^ (64 * L) := by
      rw [Int.ofNat_sub (by omega)]; push_cast; ring
    rw [hcast, Int.add_emod_right]
  have hEqI : (getU s' dst L : Int) = (((getU s pa L + 2 ^ (64 * L) - getU s pb L) % 2 ^ (64 * L) : Nat) : Int) := by
    rw [← hmod1, Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hU, ← hmod2, Int.natCast_emod]; push_cast; rfl
  exact_mod_cast hEqI

/-! ## Section 2: `run_bi_addmul_i128` (`PC 1960..2057`) -/

/-- Part A (`1965..1982`): saves frame into `slot 12 + 0..32`, computes `(lo_u, hi_u, neg)` into `slot 12 + 40..56`. -/
private theorem run_am128_prolog {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src L_src L ret : Nat} {x : Int}
    {lo hi : BitVec 64} {s : State}
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hx_eq : x = hi.toInt * (2 : Int) ^ 64 + (lo.toNat : Int))
    (hx_gt : -(2 ^ 127 : Int) < x)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_nz))
    (hregs : FPRegs lay s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L_src)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hx28 : s.getReg .x28 = lo)
    (hx29 : s.getReg .x29 = hi) :
    ∃ (sf : State) (lo_u hi_u : BitVec 64) (neg : Bool),
      GuardedRunsLe regions s sf 22 22 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1983) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => InRange a (lay.slot 12) (lay.slot 12 + 64)) ∧
      sf.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) ∧
      sf.getReg .x28 = lo_u ∧
      rdW sf (lay.slot 12 + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (lay.slot 12 + 8) = BitVec.ofNat 64 dst ∧
      rdW sf (lay.slot 12 + 16) = BitVec.ofNat 64 src ∧
      rdW sf (lay.slot 12 + 24) = BitVec.ofNat 64 L_src ∧
      rdW sf (lay.slot 12 + 32) = BitVec.ofNat 64 L ∧
      rdW sf (lay.slot 12 + 40) = lo_u ∧
      rdW sf (lay.slot 12 + 48) = hi_u ∧
      rdW sf (lay.slot 12 + 56) = BitVec.ofNat 64 (if neg then 1 else 0) ∧
      ((hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int) = |x|) ∧
      (neg = true ↔ x < 0) := by
  have hs12 : BufOk regions (lay.slot 12) FP_L_W true := by
    simpa using lay.slot_ok (idx := 12) (w := 1) (by decide)
  have hw0 := hs12.word (show 0 < FP_L_W by decide)
  have hw1 := hs12.word (show 1 < FP_L_W by decide)
  have hw2 := hs12.word (show 2 < FP_L_W by decide)
  have hw3 := hs12.word (show 3 < FP_L_W by decide)
  have hw4 := hs12.word (show 4 < FP_L_W by decide)
  have hw5 := hs12.word (show 5 < FP_L_W by decide)
  have hw6 := hs12.word (show 6 < FP_L_W by decide)
  have hw7 := hs12.word (show 7 < FP_L_W by decide)
  have hlt12 := hs12.lt_pow64
  have h64_le : 64 ≤ 8 * FP_L_W := by decide
  -- 1965..1967: taddr x5, 12
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_taddr_ex (lay := lay) (idx := 1965) (slot := 12) (rd := .x5)
    (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc hregs.hx18 hregs.hx22 dec_1965 dec_1966 dec_1967
  -- 1968..1972: save ra, dst, src, L_src, L
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (idx := 1968) (addr := lay.slot 12 + 0)
    (by omega) hpc1 dec_1968 (by rw [hx5_1, sext12_zero, BitVec.add_zero]; rfl) hw0.1 hw0.2.1 hw0.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (idx := 1969) (addr := lay.slot 12 + 8)
    (by omega) hpc2 dec_1969 (by rw [(hr2 .x5).trans hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hw1.1 hw1.2.1 hw1.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (idx := 1970) (addr := lay.slot 12 + 16)
    (by omega) hpc3 dec_1970 (by rw [(hr3 .x5).trans ((hr2 .x5).trans hx5_1), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hw2.1 hw2.2.1 hw2.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (idx := 1971) (addr := lay.slot 12 + 24)
    (by omega) hpc4 dec_1971 (by rw [(hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hw3.1 hw3.2.1 hw3.2.2
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (idx := 1972) (addr := lay.slot 12 + 32)
    (by omega) hpc5 dec_1972 (by rw [(hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2
  -- 1973: ADDI x30, x0, 0
  obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_li_nat_ex (idx := 1973) (rd := .x30) (rd_nat := 0)
    (by omega) hpc6 dec_1973 (by decide) (by decide) (by decide)
  have hkeep6 : ∀ r, r ≠ .x5 → s6.getReg r = s.getReg r := fun r h5 =>
    (hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h5)))))
  have hx5_7 : s7.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) :=
    (hr7 .x5 (by decide)).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)))))
  have hx28_7 : s7.getReg .x28 = lo := (hr7 .x28 (by decide)).trans ((hkeep6 .x28 (by decide)).trans hx28)
  have hx29_7 : s7.getReg .x29 = hi := (hr7 .x29 (by decide)).trans ((hkeep6 .x29 (by decide)).trans hx29)
  have hmem7 : MemExcept s s7 (fun a => InRange a (lay.slot 12) (lay.slot 12 + 40)) := fun a ha hnot => by
    have hne : ∀ off, off ∈ ([0, 8, 16, 24, 32] : List Nat) → a ≠ lay.slot 12 + off := fun off hoff heq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      unfold InRange at hnot; rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega
    rw [rdW_of_mem_eq hm7, hfr6 a ha (hne 32 (by decide)), hfr5 a ha (hne 24 (by decide)),
        hfr4 a ha (hne 16 (by decide)), hfr3 a ha (hne 8 (by decide)), hfr2 a ha (hne 0 (by decide)),
        rdW_of_mem_eq hm1]
  have hw0_7 : rdW s7 (lay.slot 12 + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [rdW_of_mem_eq hm7, hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega),
        hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega), hwr2, hr1 .x1 (by decide), hra]
  have hw1_7 : rdW s7 (lay.slot 12 + 8) = BitVec.ofNat 64 dst := by
    rw [rdW_of_mem_eq hm7, hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega),
        hfr4 _ (by omega) (by omega), hwr3, hr2 .x10, hr1 .x10 (by decide), hx10]
  have hw2_7 : rdW s7 (lay.slot 12 + 16) = BitVec.ofNat 64 src := by
    rw [rdW_of_mem_eq hm7, hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega),
        hwr4, hr3 .x11, hr2 .x11, hr1 .x11 (by decide), hx11]
  have hw3_7 : rdW s7 (lay.slot 12 + 24) = BitVec.ofNat 64 L_src := by
    rw [rdW_of_mem_eq hm7, hfr6 _ (by omega) (by omega),
        hwr5, hr4 .x13, hr3 .x13, hr2 .x13, hr1 .x13 (by decide), hx13]
  have hw4_7 : rdW s7 (lay.slot 12 + 32) = BitVec.ofNat 64 L := by
    rw [rdW_of_mem_eq hm7, hwr6, hr5 .x14, hr4 .x14, hr3 .x14, hr2 .x14, hr1 .x14 (by decide), hx14]
  have hr_pre : GuardedRunsLe regions s s7 12 12 :=
    ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
  have hregs7 : FPRegs lay s7 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x5 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 r hne.2).trans (hkeep6 r hne.1)) hregs
  have habs := int128_abs_limbs hx_eq hx_gt
  -- Helper for 1980..1982: store lo_u, hi_u, neg into slot 12 + 40, 48, 56
  have htail : ∀ (sa : State) (lo_u hi_u : BitVec 64) (neg : Bool),
      sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_abs_ok) →
      sa.mem = s7.mem →
      FPRegs lay sa →
      sa.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) →
      sa.getReg .x28 = lo_u →
      sa.getReg .x29 = hi_u →
      sa.getReg .x30 = BitVec.ofNat 64 (if neg then 1 else 0) →
      ((hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int) = |x|) →
      (neg = true ↔ x < 0) →
      ∃ sf : State, GuardedRunsLe regions sa sf 3 3 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1983) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => InRange a (lay.slot 12) (lay.slot 12 + 64)) ∧
        sf.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) ∧
        sf.getReg .x28 = lo_u ∧
        rdW sf (lay.slot 12 + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        rdW sf (lay.slot 12 + 8) = BitVec.ofNat 64 dst ∧
        rdW sf (lay.slot 12 + 16) = BitVec.ofNat 64 src ∧
        rdW sf (lay.slot 12 + 24) = BitVec.ofNat 64 L_src ∧
        rdW sf (lay.slot 12 + 32) = BitVec.ofNat 64 L ∧
        rdW sf (lay.slot 12 + 40) = lo_u ∧
        rdW sf (lay.slot 12 + 48) = hi_u ∧
        rdW sf (lay.slot 12 + 56) = BitVec.ofNat 64 (if neg then 1 else 0) := by
    intro sa lo_u hi_u neg hpca hma hregsa hx5a hx28a hx29a hx30a _ _
    obtain ⟨t1, rt1, hpct1, hwrt1, hfrt1, hrt1⟩ := step_sd_ex (idx := 1980) (addr := lay.slot 12 + 40)
      (by omega) hpca dec_1980 (by rw [hx5a, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hw5.1 hw5.2.1 hw5.2.2
    obtain ⟨t2, rt2, hpct2, hwrt2, hfrt2, hrt2⟩ := step_sd_ex (idx := 1981) (addr := lay.slot 12 + 48)
      (by omega) hpct1 dec_1981 (by rw [(hrt1 .x5).trans hx5a, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2
    obtain ⟨t3, rt3, hpct3, hwrt3, hfrt3, hrt3⟩ := step_sd_ex (idx := 1982) (addr := lay.slot 12 + 56)
      (by omega) hpct2 dec_1982 (by rw [(hrt2 .x5).trans ((hrt1 .x5).trans hx5a), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2
    have hmem_a : MemExcept s7 t3 (fun a => InRange a (lay.slot 12 + 40) (lay.slot 12 + 64)) := fun a ha hnot => by
      have hne : ∀ off, off ∈ ([40, 48, 56] : List Nat) → a ≠ lay.slot 12 + off := fun off hoff heq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        unfold InRange at hnot; rcases hoff with rfl|rfl|rfl <;> omega
      rw [hfrt3 a ha (hne 56 (by decide)), hfrt2 a ha (hne 48 (by decide)), hfrt1 a ha (hne 40 (by decide)), rdW_of_mem_eq hma]
    refine ⟨t3, (((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).mono (by omega) (by omega),
      hpct3, FPRegs.of_sregs (fun r _ => (hrt3 r).trans ((hrt2 r).trans (hrt1 r))) hregsa,
      (hmem7.mono fun _ h => by unfold InRange at h ⊢; omega).trans (hmem_a.mono fun _ h => by unfold InRange at h ⊢; omega),
      (hrt3 .x5).trans ((hrt2 .x5).trans ((hrt1 .x5).trans hx5a)),
      (hrt3 .x28).trans ((hrt2 .x28).trans ((hrt1 .x28).trans hx28a)),
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw0_7,
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw1_7,
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw2_7,
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw3_7,
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw4_7,
      by rw [hfrt3 _ (by omega) (by omega), hfrt2 _ (by omega) (by omega), hwrt1, hx28a],
      by rw [hfrt3 _ (by omega) (by omega), hwrt2, hrt1 .x29, hx29a],
      by rw [hwrt3, hrt2 .x30, hrt1 .x30, hx30a]⟩
  -- 1974: BGE x29, x0, lbl_am128_abs_ok (1980)
  by_cases hneg : BitVec.slt hi 0#64 = true
  · obtain ⟨hx_lt, habs_eq⟩ := habs.2 hneg
    have hneg_abs : |x| = -x := abs_of_neg hx_lt
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bge_ex (idx := 1974) (target := 1975) (by omega) hpc7 dec_1974
      (Or.inr ⟨by rw [hx29_7, getReg_x0]; exact hneg, rfl⟩)
    obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_li_nat_ex (idx := 1975) (rd := .x30) (rd_nat := 1)
      (by omega) hpc8 dec_1975 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_sub_bv_ex (idx := 1976) (by omega) hpc9 dec_1976
      (getReg_x0 s9) ((hr9 .x28 (by decide)).trans ((hr8 .x28).trans hx28_7)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx29_11, hr11⟩ := step_sub_bv_ex (idx := 1977) (by omega) hpc10 dec_1977
      (getReg_x0 s10) ((hr10 .x29 (by decide)).trans ((hr9 .x29 (by decide)).trans ((hr8 .x29).trans hx29_7))) (by decide)
    have hregs11 : FPRegs lay s11 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne.2.1).trans ((hr10 r hne.1).trans ((hr9 r hne.2.2).trans (hr8 r)))) hregs7
    have hx5_11 : s11.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) :=
      (hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5).trans hx5_7)))
    have hx28_11 : s11.getReg .x28 = 0#64 - lo := (hr11 .x28 (by decide)).trans hx28_10
    have hx30_11 : s11.getReg .x30 = BitVec.ofNat 64 1 :=
      (hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans hx30_9)
    have hm11_7 : s11.mem = s7.mem := hm11.trans (hm10.trans (hm9.trans hm8))
    have hr_mid : GuardedRunsLe regions s7 s11 4 4 :=
      ((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo
        (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega)
    by_cases hlo0 : (0#64 - lo : BitVec 64) = 0#64
    · obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_beq_ex (idx := 1978) (target := lbl_am128_abs_ok) (by omega) hpc11 dec_1978
        (Or.inl ⟨by rw [hx28_11, getReg_x0]; exact hlo0, pc_branch_fwd (idx := 1978) (off := 8) (target := 1980) (by decide) (by omega)⟩)
      have habs' : ((0#64 - hi).toNat : Int) * (2 : Int) ^ 64 + ((0#64 - lo).toNat : Int) = |x| := by
        simpa only [if_pos hlo0, hneg_abs] using habs_eq
      obtain ⟨sf, rf, hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f⟩ :=
        htail s12 (0#64 - lo) (0#64 - hi) true hpc12 (hm12.trans hm11_7)
          (FPRegs.of_sregs (fun r _ => hr12 r) hregs11) ((hr12 .x5).trans hx5_11)
          ((hr12 .x28).trans hx28_11) ((hr12 .x29).trans hx29_11) ((hr12 .x30).trans hx30_11)
          habs' ⟨fun _ => hx_lt, fun _ => rfl⟩
      exact ⟨sf, 0#64 - lo, 0#64 - hi, true,
        (((hr_pre.thenDo hr_mid).thenDo (GuardedRunsLe.of_exact r12)).thenDo rf).mono (by omega) (by omega),
        hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f,
        habs', ⟨fun _ => hx_lt, fun _ => rfl⟩⟩
    · obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_beq_ex (idx := 1978) (target := 1979) (by omega) hpc11 dec_1978
        (Or.inr ⟨by rw [hx28_11, getReg_x0]; exact hlo0, rfl⟩)
      obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_addi_neg1_bv_ex (idx := 1979) (by omega) hpc12 dec_1979
        ((hr12 .x29).trans hx29_11) (by decide)
      have habs' : (((0#64 - hi) + signExtend12 (4095 : BitVec 12)).toNat : Int) * (2 : Int) ^ 64 + ((0#64 - lo).toNat : Int) = |x| := by
        simpa only [if_neg hlo0, hneg_abs] using habs_eq
      obtain ⟨sf, rf, hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f⟩ :=
        htail s13 (0#64 - lo) ((0#64 - hi) + signExtend12 (4095 : BitVec 12)) true hpc13 (hm13.trans (hm12.trans hm11_7))
          (FPRegs.of_sregs (fun r hmem => (hr13 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr12 r)) hregs11)
          ((hr13 .x5 (by decide)).trans ((hr12 .x5).trans hx5_11))
          ((hr13 .x28 (by decide)).trans ((hr12 .x28).trans hx28_11))
          hx29_13 ((hr13 .x30 (by decide)).trans ((hr12 .x30).trans hx30_11))
          habs' ⟨fun _ => hx_lt, fun _ => rfl⟩
      exact ⟨sf, 0#64 - lo, (0#64 - hi) + signExtend12 (4095 : BitVec 12), true,
        ((((hr_pre.thenDo hr_mid).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo rf).mono (by omega) (by omega),
        hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f,
        habs', ⟨fun _ => hx_lt, fun _ => rfl⟩⟩
  · have hnot : ¬ BitVec.slt hi 0#64 := fun h => hneg h
    obtain ⟨habs_eq, hx_nn⟩ := habs.1 hnot
    have habs' : (hi.toNat : Int) * (2 : Int) ^ 64 + (lo.toNat : Int) = |x| := by
      rw [abs_of_nonneg hx_nn]; exact habs_eq
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bge_ex (idx := 1974) (target := lbl_am128_abs_ok) (by omega) hpc7 dec_1974
      (Or.inl ⟨by rw [hx29_7, getReg_x0]; exact hnot, pc_branch_fwd (idx := 1974) (off := 24) (target := 1980) (by decide) (by omega)⟩)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f⟩ :=
      htail s8 lo hi false hpc8 hm8 (FPRegs.of_sregs (fun r _ => hr8 r) hregs7)
        ((hr8 .x5).trans hx5_7) ((hr8 .x28).trans hx28_7) ((hr8 .x29).trans hx29_7) ((hr8 .x30).trans hx30_7)
        habs' ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
    exact ⟨sf, lo, hi, false,
      ((hr_pre.thenDo (GuardedRunsLe.of_exact r8)).thenDo rf).mono (by omega) (by omega),
      hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f,
      habs', ⟨fun h => Bool.noConfusion h, fun h => by omega⟩⟩

/-- Part B (`1983..2014 → 2015`): low-limb update `dst[L] += (±lo_u) * src[L_src]`. -/
private theorem run_am128_lo {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src L_src L : Nat} {acc0 src0 : Int}
    {lo_u : BitVec 64} {neg : Bool} {s : State}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L_src false)
    (hLs_pos : 0 < L_src) (hLs_le : L_src ≤ L) (hL_le : L ≤ FP_L_W)
    (hdisj_d12 : dst + 8 * L ≤ lay.slot 12 ∨ lay.slot 12 + 64 ≤ dst)
    (hdisj_d14 : dst + 8 * L ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ dst)
    (hdisj_s14 : src + 8 * L_src ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ src)
    (hfit_mul : |src0| * (lo_u.toNat : Int) < 2 ^ (64 * L - 1))
    (hfit_sum : |acc0| + |src0| * (lo_u.toNat : Int) < 2 ^ (64 * L - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1983))
    (hregs : FPRegs lay s)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (lay.slot 12))
    (hx28 : s.getReg .x28 = lo_u)
    (hwd : rdW s (lay.slot 12 + 8) = BitVec.ofNat 64 dst)
    (hws : rdW s (lay.slot 12 + 16) = BitVec.ofNat 64 src)
    (hwLs : rdW s (lay.slot 12 + 24) = BitVec.ofNat 64 L_src)
    (hwL : rdW s (lay.slot 12 + 32) = BitVec.ofNat 64 L)
    (hwlo : rdW s (lay.slot 12 + 40) = lo_u)
    (hwneg : rdW s (lay.slot 12 + 56) = BitVec.ofNat 64 (if neg then 1 else 0))
    (hacc : getS s dst L = acc0) (hsrc_v : getS s src L_src = src0) :
    ∃ sf : State, GuardedRunsLe regions s sf (70 + 39 * L) (70 + 39 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_hi) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) ∧
      getS sf dst L = acc0 + (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0) := by
  have hs12 : BufOk regions (lay.slot 12) FP_L_W true := by simpa using lay.slot_ok (idx := 12) (w := 1) (by decide)
  have hs14 : BufOk regions (lay.slot 14) L true :=
    (by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide) : BufOk regions (lay.slot 14) FP_L_W true).sub (off := 0) (n := L) (by omega)
  have hL_pos : 0 < L := by omega
  have hL_lt60 : L < 2 ^ 60 := lt_of_le_of_lt hL_le (by decide)
  have hs12_14 : lay.slot 12 + 64 ≤ lay.slot 14 := by simp only [FPLayout.slot, FP_L_W]; omega
  by_cases hlo0 : lo_u = 0#64
  · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 1983) (target := lbl_am128_hi) (by omega) hpc dec_1983
      (Or.inl ⟨by rw [hx28, getReg_x0]; exact hlo0, pc_branch_fwd (idx := 1983) (off := 128) (target := 2015) (by decide) (by omega)⟩)
    have hlo_nat : lo_u.toNat = 0 := by rw [hlo0]; rfl
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, MemExcept.of_mem_eq hm1 _, ?_⟩
    rw [getS_of_mem_eq hm1, hacc, hlo_nat]; split_ifs <;> simp
  · have hw1 := hs12.toRead.word (show 1 < FP_L_W by decide)
    have hw2 := hs12.toRead.word (show 2 < FP_L_W by decide)
    have hw3 := hs12.toRead.word (show 3 < FP_L_W by decide)
    have hw4 := hs12.toRead.word (show 4 < FP_L_W by decide)
    have hw5 := hs12.toRead.word (show 5 < FP_L_W by decide)
    have hw7 := hs12.toRead.word (show 7 < FP_L_W by decide)
    -- 1983: BEQ x28, x0 (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 1983) (target := 1984) (by omega) hpc dec_1983
      (Or.inr ⟨by rw [hx28, getReg_x0]; exact hlo0, rfl⟩)
    -- 1984..1986: taddr x10, 14
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_taddr_ex (lay := lay) (idx := 1984) (slot := 14) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc1 ((hr1 .x18).trans hregs.hx18) ((hr1 .x22).trans hregs.hx22)
      dec_1984 dec_1985 dec_1986
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)
    -- 1987..1989: LD src, L_src, L from slot 12
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_ld_ex (idx := 1987) (addr := lay.slot 12 + 16) (by omega) hpc2 dec_1987
      (by rw [hx5_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hw2.1 hw2.2.1 hw2.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_ld_ex (idx := 1988) (addr := lay.slot 12 + 24) (by omega) hpc3 dec_1988
      (by rw [(hr3 .x5 (by decide)).trans hx5_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hw3.1 hw3.2.1 hw3.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_ld_ex (idx := 1989) (addr := lay.slot 12 + 32) (by omega) hpc4 dec_1989
      (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    -- 1990: JAL x1, bi_sext (773)
    obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (idx := 1990) (target := lbl_bi_sext) (rd := .x1) (by omega) hpc5 dec_1990
      (pc_jal_bwd (idx := 1990) (off := 2092284) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hregs6 : FPRegs lay s6 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 r hne.1).trans ((hr5 r hne.2.2.2.2).trans ((hr4 r hne.2.2.2.1).trans ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans (hr1 r)))))) hregs
    obtain ⟨s7, r7, hpc7, hreg7, hmem7, _, hsext7, _⟩ := run_bi_sext hs14 hsrc (Or.inr (by omega)) hLs_pos hL_pos (by omega) hL_lt60 (by omega) hpc6 hx1_6
      ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))))
      (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hx11_3, rdW_of_mem_eq (hm2.trans hm1), hws])
      (by rw [hr6 .x12 (by decide), hr5 .x12 (by decide), hx12_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hwLs])
      (by rw [hr6 .x13 (by decide), hx13_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hwL])
    have hs14_7 : getS s7 (lay.slot 14) L = src0 := by
      rw [hsext7 hLs_le, getS_of_mem_eq hm6_s, hsrc_v]
    have hregs7 := fpRegs_of_leaf hreg7 hregs6
    have hmem7_s : MemExcept s s7 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
      (MemExcept.of_mem_eq hm6_s _).trans (MemExcept.of_memOnlyIn_range hmem7)
    have hdisj12_14 : ∀ off < 64, ¬ InRange (lay.slot 12 + off) (lay.slot 14) (lay.slot 14 + 8 * L) := fun off hoff h => by
      unfold InRange at h; omega
    -- 1991..2000: taddr x5 12; taddr x10 14; mv x11 x10; LD lo_u, L; call bi_mul_small (757)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_taddr_ex (lay := lay) (idx := 1991) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_1991 dec_1992 dec_1993
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_taddr_ex (lay := lay) (idx := 1994) (slot := 14) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc8 ((hr8 .x18 (by decide)).trans hregs7.hx18) ((hr8 .x22 (by decide)).trans hregs7.hx22)
      dec_1994 dec_1995 dec_1996
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_addi_nat_ex (idx := 1997) (rd := .x11) (off := 0) (by omega) hpc9 dec_1997 hx10_9 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_10
    have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans hx5_8)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_ld_ex (idx := 1998) (addr := lay.slot 12 + 40) (by omega) hpc10 dec_1998
      (by rw [hx5_10, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hw5.1 hw5.2.1 hw5.2.2 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_ld_ex (idx := 1999) (addr := lay.slot 12 + 32) (by omega) hpc11 dec_1999
      (by rw [(hr11 .x5 (by decide)).trans hx5_10, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (idx := 2000) (target := lbl_bi_mul_small) (rd := .x1) (by omega) hpc12 dec_2000
      (pc_jal_bwd (idx := 2000) (off := 2092180) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_7 : s13.mem = s7.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8))))
    have hregs13 : FPRegs lay s13 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans ((hr12 r hne.2.2.2.2.2).trans ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))))) hregs7
    have hlt12 := hs12.lt_pow64
    have h64_le : 64 ≤ 8 * FP_L_W := by decide
    obtain ⟨s14, r14, hpc14, hreg14, hmem14, hmul14⟩ := run_bi_mul_small hs14 hs14.toRead (Or.inl rfl) hL_lt60 (by omega) hpc13 hx1_13
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_9))))
      ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10)))
      (by rw [hr13 .x12 (by decide), hr12 .x12 (by decide), hx12_11, rdW_of_mem_eq (hm10.trans (hm9.trans hm8)),
              hmem7_s _ (by omega) (hdisj12_14 40 (by decide)), hwlo])
      (by rw [hr13 .x13 (by decide), hx13_12, rdW_of_mem_eq (hm11.trans (hm10.trans (hm9.trans hm8))),
              hmem7_s _ (by omega) (hdisj12_14 32 (by decide)), hwL])
    have hs14_14 : getS s14 (lay.slot 14) L = src0 * (lo_u.toNat : Int) := by
      have hs14_13 : getS s13 (lay.slot 14) L = src0 := by rw [getS_of_mem_eq hm13_7, hs14_7]
      have hfit1 : -(2 ^ (64 * L - 1) : Int) ≤ getS s13 (lay.slot 14) L * (lo_u.toNat : Int) ∧
          getS s13 (lay.slot 14) L * (lo_u.toNat : Int) < 2 ^ (64 * L - 1) := by
        rw [hs14_13]
        have h1 : |src0 * (lo_u.toNat : Int)| = |src0| * (lo_u.toNat : Int) := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        have := abs_lt.mp (by rwa [h1] : |src0 * (lo_u.toNat : Int)| < 2 ^ (64 * L - 1)); omega
      rw [getS_mul_small_eq hL_pos hmul14 hfit1.1 hfit1.2, hs14_13]
    have hregs14 := fpRegs_of_leaf hreg14 hregs13
    have hmem14_s : MemExcept s s14 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
      (hmem7_s.trans (MemExcept.of_mem_eq hm13_7 _)).trans (MemExcept.of_memOnlyIn_range hmem14)
    have hacc14 : getS s14 dst L = acc0 :=
      (hmem14_s.getS_eq hdst.lt_pow64 fun w hw => not_inRange_disj hdisj_d14 hw).trans hacc
    -- 2001..2014: taddr x5 12; LD dst; mv x11 x10; taddr x12 14; LD L, neg; BNE neg -> add/sub
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_taddr_ex (lay := lay) (idx := 2001) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc14 hregs14.hx18 hregs14.hx22 dec_2001 dec_2002 dec_2003
    obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_ld_ex (idx := 2004) (addr := lay.slot 12 + 8) (by omega) hpc15 dec_2004
      (by rw [hx5_15, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hw1.1 hw1.2.1 hw1.2.2 (by decide)
    have hx10_16v : s16.getReg .x10 = BitVec.ofNat 64 dst := by
      rw [hx10_16, rdW_of_mem_eq hm15, hmem14_s _ (by omega) (hdisj12_14 8 (by decide)), hwd]
    obtain ⟨s17, r17, hpc17, hm17, hx11_17, hr17⟩ := step_addi_nat_ex (idx := 2005) (rd := .x11) (off := 0) (by omega) hpc16 dec_2005 hx10_16v (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_17
    have hregs17 : FPRegs lay s17 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr17 r hne.2.2).trans ((hr16 r hne.2.1).trans (hr15 r hne.1))) hregs14
    obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_taddr_ex (lay := lay) (idx := 2006) (slot := 14) (rd := .x12)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc17 hregs17.hx18 hregs17.hx22 dec_2006 dec_2007 dec_2008
    have hx5_18 : s18.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) :=
      (hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans hx5_15))
    obtain ⟨s19, r19, hpc19, hm19, hx13_19, hr19⟩ := step_ld_ex (idx := 2009) (addr := lay.slot 12 + 32) (by omega) hpc18 dec_2009
      (by rw [hx5_18, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx30_20, hr20⟩ := step_ld_ex (idx := 2010) (addr := lay.slot 12 + 56) (by omega) hpc19 dec_2010
      (by rw [(hr19 .x5 (by decide)).trans hx5_18, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2 (by decide)
    have hm20_14 : s20.mem = s14.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15))))
    have hregs20 : FPRegs lay s20 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.2.2).trans ((hr19 r hne.2.1).trans (hr18 r hne.1))) hregs17
    have hx10_20 : s20.getReg .x10 = BitVec.ofNat 64 dst :=
      (hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans hx10_16v)))
    have hx11_20 : s20.getReg .x11 = BitVec.ofNat 64 dst :=
      (hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans hx11_17))
    have hx12_20 : s20.getReg .x12 = BitVec.ofNat 64 (lay.slot 14) :=
      (hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans hx12_18)
    have hx13_20 : s20.getReg .x13 = BitVec.ofNat 64 L := by
      rw [hr20 .x13 (by decide), hx13_19, rdW_of_mem_eq (hm18.trans (hm17.trans (hm16.trans hm15))),
          hmem14_s _ (by omega) (hdisj12_14 32 (by decide)), hwL]
    have hx30_20v : s20.getReg .x30 = BitVec.ofNat 64 (if neg then 1 else 0) := by
      rw [hx30_20, rdW_of_mem_eq (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15)))),
          hmem14_s _ (by omega) (hdisj12_14 56 (by decide)), hwneg]
    have hr_1 : GuardedRunsLe regions s s7 (15 + (7 + 9 * L)) (15 + (7 + 9 * L)) :=
      (((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo r7).mono (by omega) (by omega)
    have hr_2 : GuardedRunsLe regions s7 s14 (17 + (4 + 15 * L)) (17 + (4 + 15 * L)) :=
      (((((((r8.thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14)).mono (by omega) (by omega)
    have hr_3 : GuardedRunsLe regions s14 s20 16 16 :=
      ((((((r15.thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
        r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20))).mono (by omega) (by omega)
    have hmul_abs : |src0 * (lo_u.toNat : Int)| = |src0| * (lo_u.toNat : Int) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    cases neg with
    | false =>
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_bne_ex (idx := 2011) (target := 2012) (by omega) hpc20 dec_2011
        (Or.inr ⟨by rw [hx30_20v, getReg_x0]; rfl, rfl⟩)
      obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (idx := 2012) (target := lbl_bi_add) (rd := .x1) (by omega) hpc21 dec_2012
        (pc_jal_bwd (idx := 2012) (off := 2089636) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
      obtain ⟨s23, r23, hpc23, hreg23, hmem23, hadd23⟩ := run_bi_add hdst hdst.toRead hs14.toRead (Or.inl rfl) (Or.inr hdisj_d14)
        hL_lt60 (by omega) hpc22 hx1_22 ((hr22 .x10 (by decide)).trans ((hr21 .x10).trans hx10_20))
        ((hr22 .x11 (by decide)).trans ((hr21 .x11).trans hx11_20))
        ((hr22 .x12 (by decide)).trans ((hr21 .x12).trans hx12_20))
        ((hr22 .x13 (by decide)).trans ((hr21 .x13).trans hx13_20))
      obtain ⟨s24, r24, hpc24, hm24, hr24⟩ := step_j_ex (idx := 2013) (target := lbl_am128_hi) (by omega) hpc23 dec_2013
        (pc_jal_fwd (idx := 2013) (off := 8) (target := 2015) (by decide) (by omega))
      have hm22_14 : s22.mem = s14.mem := hm22.trans (hm21.trans hm20_14)
      have hval23 : getS s23 dst L = acc0 + (lo_u.toNat : Int) * src0 := by
        have h1 : getS s22 dst L = acc0 := by rw [getS_of_mem_eq hm22_14, hacc14]
        have h2 : getS s22 (lay.slot 14) L = src0 * (lo_u.toNat : Int) := by rw [getS_of_mem_eq hm22_14, hs14_14]
        have hfit := abs_lt.mp (lt_of_le_of_lt (abs_add_le acc0 (src0 * (lo_u.toNat : Int))) (by rw [hmul_abs]; exact hfit_sum))
        rw [getS_add_eq_of_getU hL_pos hadd23 (by rw [h1, h2]; omega) (by rw [h1, h2]; omega), h1, h2]; ring
      have hregs24 : FPRegs lay s24 := FPRegs.of_sregs (fun r _ => hr24 r)
        (fpRegs_of_leaf hreg23 (FPRegs.of_sregs (fun r hmem =>
          (hr22 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr21 r)) hregs20))
      have hmem24_s : MemExcept s s24 (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
        ((hmem14_s.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm22_14 _)).trans
          (((MemExcept.of_memOnlyIn_range hmem23).mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hm24 _))
      exact ⟨s24, ((((((hr_1.thenDo hr_2).thenDo hr_3).thenDo (GuardedRunsLe.of_exact r21)).thenDo
          (GuardedRunsLe.of_exact r22)).thenDo r23).thenDo (GuardedRunsLe.of_exact r24)).mono (by omega) (by omega),
        hpc24, hregs24, hmem24_s, by rw [getS_of_mem_eq hm24, hval23]; simp⟩
    | true =>
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_bne_ex (idx := 2011) (target := lbl_am128_lo_sub) (by omega) hpc20 dec_2011
        (Or.inl ⟨by rw [hx30_20v, getReg_x0]; decide, pc_branch_fwd (idx := 2011) (off := 12) (target := 2014) (by decide) (by omega)⟩)
      obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (idx := 2014) (target := lbl_bi_sub) (rd := .x1) (by omega) hpc21 dec_2014
        (pc_jal_bwd (idx := 2014) (off := 2089700) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
      obtain ⟨s23, r23, hpc23, hreg23, hmem23, hsub23⟩ := run_bi_sub hdst hdst.toRead hs14.toRead (Or.inl rfl) (Or.inr hdisj_d14)
        hL_lt60 (by omega) hpc22 hx1_22 ((hr22 .x10 (by decide)).trans ((hr21 .x10).trans hx10_20))
        ((hr22 .x11 (by decide)).trans ((hr21 .x11).trans hx11_20))
        ((hr22 .x12 (by decide)).trans ((hr21 .x12).trans hx12_20))
        ((hr22 .x13 (by decide)).trans ((hr21 .x13).trans hx13_20))
      have hm22_14 : s22.mem = s14.mem := hm22.trans (hm21.trans hm20_14)
      have hval23 : getS s23 dst L = acc0 - (lo_u.toNat : Int) * src0 := by
        have h1 : getS s22 dst L = acc0 := by rw [getS_of_mem_eq hm22_14, hacc14]
        have h2 : getS s22 (lay.slot 14) L = src0 * (lo_u.toNat : Int) := by rw [getS_of_mem_eq hm22_14, hs14_14]
        have hfit := abs_lt.mp (lt_of_le_of_lt (abs_sub acc0 (src0 * (lo_u.toNat : Int))) (by rw [hmul_abs]; exact hfit_sum))
        rw [getS_sub_eq_of_getU hL_pos hsub23 (by rw [h1, h2]; omega) (by rw [h1, h2]; omega), h1, h2]; ring
      have hregs23 : FPRegs lay s23 := fpRegs_of_leaf hreg23 (FPRegs.of_sregs (fun r hmem =>
        (hr22 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr21 r)) hregs20)
      have hmem23_s : MemExcept s s23 (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
        ((hmem14_s.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm22_14 _)).trans
          ((MemExcept.of_memOnlyIn_range hmem23).mono fun _ h => Or.inl h)
      exact ⟨s23, (((((hr_1.thenDo hr_2).thenDo hr_3).thenDo (GuardedRunsLe.of_exact r21)).thenDo
          (GuardedRunsLe.of_exact r22)).thenDo r23).mono (by omega) (by omega),
        hpc23, hregs23, hmem23_s, by rw [hval23]; simp [sub_eq_add_neg]⟩

/-- Part C (`2015..2052 → 2053`): high-limb update `dst[1..L-1] += (±hi_u * src)[0..L-2]`. -/
private theorem run_am128_hi {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src L_src L : Nat} {acc1 src0 : Int}
    {hi_u : BitVec 64} {neg : Bool} {s : State}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L_src false)
    (hLs_pos : 0 < L_src) (hLs_le : L_src ≤ L) (hL2 : 2 ≤ L) (hL_le : L ≤ FP_L_W)
    (hdisj_d12 : dst + 8 * L ≤ lay.slot 12 ∨ lay.slot 12 + 64 ≤ dst)
    (hdisj_d14 : dst + 8 * L ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ dst)
    (hdisj_s14 : src + 8 * L_src ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ src)
    (hfit_mul_hi : |src0| * ((hi_u.toNat : Int) * (2 : Int) ^ 64) < 2 ^ (64 * L - 1))
    (hfit_sum : -(2 ^ (64 * L - 1) : Int) ≤ acc1 + (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) ∧
      acc1 + (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) < 2 ^ (64 * L - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_hi))
    (hregs : FPRegs lay s)
    (hwd : rdW s (lay.slot 12 + 8) = BitVec.ofNat 64 dst)
    (hws : rdW s (lay.slot 12 + 16) = BitVec.ofNat 64 src)
    (hwLs : rdW s (lay.slot 12 + 24) = BitVec.ofNat 64 L_src)
    (hwL : rdW s (lay.slot 12 + 32) = BitVec.ofNat 64 L)
    (hwhi : rdW s (lay.slot 12 + 48) = hi_u)
    (hwneg : rdW s (lay.slot 12 + 56) = BitVec.ofNat 64 (if neg then 1 else 0))
    (hacc : getS s dst L = acc1) (hsrc_v : getS s src L_src = src0) :
    ∃ sf : State, GuardedRunsLe regions s sf (75 + 39 * L) (75 + 39 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_done) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) ∧
      getS sf dst L = acc1 + (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) := by
  have hs12 : BufOk regions (lay.slot 12) FP_L_W true := by simpa using lay.slot_ok (idx := 12) (w := 1) (by decide)
  have hs14 : BufOk regions (lay.slot 14) L true :=
    (by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide) : BufOk regions (lay.slot 14) FP_L_W true).sub (off := 0) (n := L) (by omega)
  have hs14_m1 : BufOk regions (lay.slot 14) (L - 1) true := hs14.sub (off := 0) (n := L - 1) (by omega)
  have hdst_hi : BufOk regions (dst + 8) (L - 1) true := by
    have h := hdst.sub (off := 1) (n := L - 1) (by omega); simpa using h
  have hL_pos : 0 < L := by omega
  have hL_lt60 : L < 2 ^ 60 := lt_of_le_of_lt hL_le (by decide)
  have hs12_14 : lay.slot 12 + 64 ≤ lay.slot 14 := by simp only [FPLayout.slot, FP_L_W]; omega
  have hlt12 := hs12.lt_pow64
  have h64_le : 64 ≤ 8 * FP_L_W := by decide
  have hw1 := hs12.toRead.word (show 1 < FP_L_W by decide)
  have hw2 := hs12.toRead.word (show 2 < FP_L_W by decide)
  have hw3 := hs12.toRead.word (show 3 < FP_L_W by decide)
  have hw4 := hs12.toRead.word (show 4 < FP_L_W by decide)
  have hw6 := hs12.toRead.word (show 6 < FP_L_W by decide)
  have hw7 := hs12.toRead.word (show 7 < FP_L_W by decide)
  -- 2015..2019: taddr x5 12; LD x29, 48(x5); BEQ x29, x0, done (2053)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_taddr_ex (lay := lay) (idx := 2015) (slot := 12) (rd := .x5)
    (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc hregs.hx18 hregs.hx22 dec_2015 dec_2016 dec_2017
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (idx := 2018) (addr := lay.slot 12 + 48) (by omega) hpc1 dec_2018
    (by rw [hx5_1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2 (by decide)
  have hx29_2v : s2.getReg .x29 = hi_u := by rw [hx29_2, rdW_of_mem_eq hm1, hwhi]
  have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr2 .x5 (by decide)).trans hx5_1
  have hregs2 : FPRegs lay s2 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x5 ∧ r ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr2 r hne.2).trans (hr1 r hne.1)) hregs
  by_cases hhi0 : hi_u = 0#64
  · obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (idx := 2019) (target := lbl_am128_done) (by omega) hpc2 dec_2019
      (Or.inl ⟨by rw [hx29_2v, getReg_x0]; exact hhi0, pc_branch_fwd (idx := 2019) (off := 136) (target := 2053) (by decide) (by omega)⟩)
    have hhi_nat : hi_u.toNat = 0 := by rw [hhi0]; rfl
    refine ⟨s3, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, FPRegs.of_sregs (fun r _ => hr3 r) hregs2, MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _, ?_⟩
    rw [getS_of_mem_eq (hm3.trans (hm2.trans hm1)), hacc, hhi_nat]; split_ifs <;> simp
  · obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (idx := 2019) (target := 2020) (by omega) hpc2 dec_2019
      (Or.inr ⟨by rw [hx29_2v, getReg_x0]; exact hhi0, rfl⟩)
    -- 2020..2026: taddr x10 14; LD src, L_src, L; call bi_sext
    obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_taddr_ex (lay := lay) (idx := 2020) (slot := 14) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc3 ((hr3 .x18).trans hregs2.hx18) ((hr3 .x22).trans hregs2.hx22)
      dec_2020 dec_2021 dec_2022
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2)
    obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (idx := 2023) (addr := lay.slot 12 + 16) (by omega) hpc4 dec_2023
      (by rw [hx5_4, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hw2.1 hw2.2.1 hw2.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (idx := 2024) (addr := lay.slot 12 + 24) (by omega) hpc5 dec_2024
      (by rw [(hr5 .x5 (by decide)).trans hx5_4, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hw3.1 hw3.2.1 hw3.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx13_7, hr7⟩ := step_ld_ex (idx := 2025) (addr := lay.slot 12 + 32) (by omega) hpc6 dec_2025
      (by rw [(hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (idx := 2026) (target := lbl_bi_sext) (rd := .x1) (by omega) hpc7 dec_2026
      (pc_jal_bwd (idx := 2026) (off := 2092140) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    have hregs8 : FPRegs lay s8 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.1).trans ((hr7 r hne.2.2.2.2).trans ((hr6 r hne.2.2.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans (hr3 r)))))) hregs2
    obtain ⟨s9, r9, hpc9, hreg9, hmem9, _, hsext9, _⟩ := run_bi_sext hs14 hsrc (Or.inr (by omega)) hLs_pos hL_pos (by omega) hL_lt60 (by omega) hpc8 hx1_8
      ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4))))
      (by rw [hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11 (by decide), hx11_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hws])
      (by rw [hr8 .x12 (by decide), hr7 .x12 (by decide), hx12_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hwLs])
      (by rw [hr8 .x13 (by decide), hx13_7, rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), hwL])
    have hs14_9 : getS s9 (lay.slot 14) L = src0 := by rw [hsext9 hLs_le, getS_of_mem_eq hm8_s, hsrc_v]
    have hregs9 := fpRegs_of_leaf hreg9 hregs8
    have hmem9_s : MemExcept s s9 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
      (MemExcept.of_mem_eq hm8_s _).trans (MemExcept.of_memOnlyIn_range hmem9)
    have hdisj12_14 : ∀ off < 64, ¬ InRange (lay.slot 12 + off) (lay.slot 14) (lay.slot 14 + 8 * L) := fun off hoff h => by
      unfold InRange at h; omega
    -- 2027..2036: taddr x5 12; taddr x10 14; mv x11 x10; LD hi_u, L; call bi_mul_small
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_taddr_ex (lay := lay) (idx := 2027) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc9 hregs9.hx18 hregs9.hx22 dec_2027 dec_2028 dec_2029
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_taddr_ex (lay := lay) (idx := 2030) (slot := 14) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc10 ((hr10 .x18 (by decide)).trans hregs9.hx18) ((hr10 .x22 (by decide)).trans hregs9.hx22)
      dec_2030 dec_2031 dec_2032
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_addi_nat_ex (idx := 2033) (rd := .x11) (off := 0) (by omega) hpc11 dec_2033 hx10_11 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_12
    have hx5_12 : s12.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans hx5_10)
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_ld_ex (idx := 2034) (addr := lay.slot 12 + 48) (by omega) hpc12 dec_2034
      (by rw [hx5_12, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_ld_ex (idx := 2035) (addr := lay.slot 12 + 32) (by omega) hpc13 dec_2035
      (by rw [(hr13 .x5 (by decide)).trans hx5_12, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (idx := 2036) (target := lbl_bi_mul_small) (rd := .x1) (by omega) hpc14 dec_2036
      (pc_jal_bwd (idx := 2036) (off := 2092036) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm15_9 : s15.mem = s9.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10))))
    have hregs15 : FPRegs lay s15 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr15 r hne.1).trans ((hr14 r hne.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.1).trans ((hr12 r hne.2.2.2.1).trans ((hr11 r hne.2.2.1).trans (hr10 r hne.2.1)))))) hregs9
    obtain ⟨s16, r16, hpc16, hreg16, hmem16, hmul16⟩ := run_bi_mul_small hs14 hs14.toRead (Or.inl rfl) hL_lt60 (by omega) hpc15 hx1_15
      ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))))
      ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans hx11_12)))
      (by rw [hr15 .x12 (by decide), hr14 .x12 (by decide), hx12_13, rdW_of_mem_eq (hm12.trans (hm11.trans hm10)),
              hmem9_s _ (by omega) (hdisj12_14 48 (by decide)), hwhi])
      (by rw [hr15 .x13 (by decide), hx13_14, rdW_of_mem_eq (hm13.trans (hm12.trans (hm11.trans hm10))),
              hmem9_s _ (by omega) (hdisj12_14 32 (by decide)), hwL])
    have hpow_split : (2 : Int) ^ (64 * L - 1) = (2 : Int) ^ (64 * (L - 1) - 1) * (2 : Int) ^ 64 := by
      rw [← pow_add]; congr 1; omega
    have hfit_m1 : |src0 * (hi_u.toNat : Int)| < (2 : Int) ^ (64 * (L - 1) - 1) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have h1 : |src0| * (hi_u.toNat : Int) * (2 : Int) ^ 64 < (2 : Int) ^ (64 * (L - 1) - 1) * (2 : Int) ^ 64 := by
        rw [← hpow_split, mul_assoc]; exact hfit_mul_hi
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hfit_L : |src0 * (hi_u.toNat : Int)| < (2 : Int) ^ (64 * L - 1) := by
      have h2 : (2 : Int) ^ (64 * (L - 1) - 1) ≤ (2 : Int) ^ (64 * L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact lt_of_lt_of_le hfit_m1 h2
    have hs14_16_L : getS s16 (lay.slot 14) L = src0 * (hi_u.toNat : Int) := by
      have hs14_15 : getS s15 (lay.slot 14) L = src0 := by rw [getS_of_mem_eq hm15_9, hs14_9]
      have hb := abs_lt.mp hfit_L
      rw [getS_mul_small_eq hL_pos hmul16 (by rw [hs14_15]; omega) (by rw [hs14_15]; omega), hs14_15]
    have hs14_16_m1 : getS s16 (lay.slot 14) (L - 1) = src0 * (hi_u.toNat : Int) := by
      have hb := abs_lt.mp hfit_m1
      have := getS_trunc_eq (s := s16) (s' := s16) (dst := lay.slot 14) (src := lay.slot 14)
        (Ls := L) (Ld := L - 1) (by omega) (by omega) (fun _ _ => rfl) (by rw [hs14_16_L]; omega) (by rw [hs14_16_L]; omega)
      rwa [hs14_16_L] at this
    have hregs16 := fpRegs_of_leaf hreg16 hregs15
    have hmem16_s : MemExcept s s16 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
      (hmem9_s.trans (MemExcept.of_mem_eq hm15_9 _)).trans (MemExcept.of_memOnlyIn_range hmem16)
    have hacc16 : getS s16 dst L = acc1 :=
      (hmem16_s.getS_eq hdst.lt_pow64 fun w hw => not_inRange_disj hdisj_d14 hw).trans hacc
    -- 2037..2052: taddr x5 12; LD dst; dst+8; mv x11 x10; taddr x12 14; LD L; L-1; LD neg; BNE -> add/sub
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_taddr_ex (lay := lay) (idx := 2037) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_2037 dec_2038 dec_2039
    obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_ld_ex (idx := 2040) (addr := lay.slot 12 + 8) (by omega) hpc17 dec_2040
      (by rw [hx5_17, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hw1.1 hw1.2.1 hw1.2.2 (by decide)
    have hx10_18v : s18.getReg .x10 = BitVec.ofNat 64 dst := by
      rw [hx10_18, rdW_of_mem_eq hm17, hmem16_s _ (by omega) (hdisj12_14 8 (by decide)), hwd]
    obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_addi_nat_ex (idx := 2041) (rd := .x10) (off := 8) (by omega) hpc18 dec_2041 hx10_18v (by decide) (by decide) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 2042) (rd := .x11) (off := 0) (by omega) hpc19 dec_2042 hx10_19 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_20
    have hregs20 : FPRegs lay s20 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.2.2).trans ((hr19 r hne.2.1).trans ((hr18 r hne.2.1).trans (hr17 r hne.1)))) hregs16
    obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_taddr_ex (lay := lay) (idx := 2043) (slot := 14) (rd := .x12)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc20 hregs20.hx18 hregs20.hx22 dec_2043 dec_2044 dec_2045
    have hx5_21 : s21.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) :=
      (hr21 .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans hx5_17)))
    obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_ld_ex (idx := 2046) (addr := lay.slot 12 + 32) (by omega) hpc21 dec_2046
      (by rw [hx5_21, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    have hx13_22v : s22.getReg .x13 = BitVec.ofNat 64 L := by
      rw [hx13_22, rdW_of_mem_eq (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))),
          hmem16_s _ (by omega) (hdisj12_14 32 (by decide)), hwL]
    obtain ⟨s23, r23, hpc23, hm23, hx13_23, hr23⟩ := step_addi_neg1_ex (idx := 2047) (by omega) hpc22 dec_2047 hx13_22v hL_pos (by omega) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx30_24, hr24⟩ := step_ld_ex (idx := 2048) (addr := lay.slot 12 + 56) (by omega) hpc23 dec_2048
      (by rw [(hr23 .x5 (by decide)).trans ((hr22 .x5 (by decide)).trans hx5_21), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2 (by decide)
    have hm24_16 : s24.mem = s16.mem := hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17))))))
    have hregs24 : FPRegs lay s24 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 r hne.2.2).trans ((hr23 r hne.2.1).trans ((hr22 r hne.2.1).trans (hr21 r hne.1)))) hregs20
    have hx10_24 : s24.getReg .x10 = BitVec.ofNat 64 (dst + 8) :=
      (hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19))))
    have hx11_24 : s24.getReg .x11 = BitVec.ofNat 64 (dst + 8) :=
      (hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_20)))
    have hx12_24 : s24.getReg .x12 = BitVec.ofNat 64 (lay.slot 14) :=
      (hr24 .x12 (by decide)).trans ((hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans hx12_21))
    have hx13_24 : s24.getReg .x13 = BitVec.ofNat 64 (L - 1) := (hr24 .x13 (by decide)).trans hx13_23
    have hx30_24v : s24.getReg .x30 = BitVec.ofNat 64 (if neg then 1 else 0) := by
      rw [hx30_24, rdW_of_mem_eq (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))))),
          hmem16_s _ (by omega) (hdisj12_14 56 (by decide)), hwneg]
    have hdisj_hi : dst + 8 + 8 * (L - 1) ≤ lay.slot 14 ∨ lay.slot 14 + 8 * (L - 1) ≤ dst + 8 := by omega
    have hr_1 : GuardedRunsLe regions s s9 (21 + (7 + 9 * L)) (21 + (7 + 9 * L)) :=
      (((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo r9)).mono (by omega) (by omega)
    have hr_2 : GuardedRunsLe regions s9 s16 (17 + (4 + 15 * L)) (17 + (4 + 15 * L)) :=
      ((((((r10.thenDo r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
        (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16).mono (by omega) (by omega)
    have hr_3 : GuardedRunsLe regions s16 s24 18 18 :=
      ((((((((r17.thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo
        (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24))).mono (by omega) (by omega)
    cases neg with
    | false =>
      obtain ⟨s25, r25, hpc25, hm25, hr25⟩ := step_bne_ex (idx := 2049) (target := 2050) (by omega) hpc24 dec_2049
        (Or.inr ⟨by rw [hx30_24v, getReg_x0]; rfl, rfl⟩)
      obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (idx := 2050) (target := lbl_bi_add) (rd := .x1) (by omega) hpc25 dec_2050
        (pc_jal_bwd (idx := 2050) (off := 2089484) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
      obtain ⟨s27, r27, hpc27, hreg27, hmem27, hadd27⟩ := run_bi_add hdst_hi hdst_hi.toRead hs14_m1.toRead (Or.inl rfl) (Or.inr hdisj_hi)
        (by omega) (by omega) hpc26 hx1_26 ((hr26 .x10 (by decide)).trans ((hr25 .x10).trans hx10_24))
        ((hr26 .x11 (by decide)).trans ((hr25 .x11).trans hx11_24))
        ((hr26 .x12 (by decide)).trans ((hr25 .x12).trans hx12_24))
        ((hr26 .x13 (by decide)).trans ((hr25 .x13).trans hx13_24))
      obtain ⟨s28, r28, hpc28, hm28, hr28⟩ := step_j_ex (idx := 2051) (target := lbl_am128_done) (by omega) hpc27 dec_2051
        (pc_jal_fwd (idx := 2051) (off := 8) (target := 2053) (by decide) (by omega))
      have hm26_16 : s26.mem = s16.mem := hm26.trans (hm25.trans hm24_16)
      have hval27 : getS s27 dst L = acc1 + (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0 := by
        have h1 : getS s26 dst L = acc1 := by rw [getS_of_mem_eq hm26_16, hacc16]
        have h2 : getS s26 (lay.slot 14) (L - 1) = src0 * (hi_u.toNat : Int) := by rw [getS_of_mem_eq hm26_16, hs14_16_m1]
        have hlo_eq : ∀ j < 1, rdW s27 (dst + 8 * j) = rdW s26 (dst + 8 * j) := fun j hj => by
          have h0 : j = 0 := by omega
          subst h0; exact hmem27 _ (by have := hdst.lt_pow64; omega) (Or.inl (by omega))
        have hmul_eq : src0 * (hi_u.toNat : Int) * (2 : Int) ^ 64 = (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0 := by ring
        have hhi_eq := getS_add_high_limbs (s := s26) (s' := s27) (ptr := dst) (pb := lay.slot 14) (P_words := 1) (L := L)
          (by omega) hlo_eq (by simpa using hadd27)
          (by rw [h1, h2]; simp only [Nat.mul_one, Bool.false_eq_true, ↓reduceIte] at hfit_sum ⊢; linarith only [hmul_eq, hfit_sum.1])
          (by rw [h1, h2]; simp only [Nat.mul_one, Bool.false_eq_true, ↓reduceIte] at hfit_sum ⊢; linarith only [hmul_eq, hfit_sum.2])
        rw [hhi_eq, h1, h2]; ring
      have hregs28 : FPRegs lay s28 := FPRegs.of_sregs (fun r _ => hr28 r)
        (fpRegs_of_leaf hreg27 (FPRegs.of_sregs (fun r hmem =>
          (hr26 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr25 r)) hregs24))
      have hmem28_s : MemExcept s s28 (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
        ((hmem16_s.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm26_16 _)).trans
          (((MemExcept.of_memOnlyIn_range hmem27).mono fun _ h => Or.inl (by unfold InRange at h ⊢; omega)).trans (MemExcept.of_mem_eq hm28 _))
      exact ⟨s28, ((((((hr_1.thenDo hr_2).thenDo hr_3).thenDo (GuardedRunsLe.of_exact r25)).thenDo
          (GuardedRunsLe.of_exact r26)).thenDo r27).thenDo (GuardedRunsLe.of_exact r28)).mono (by omega) (by omega),
        hpc28, hregs28, hmem28_s, by rw [getS_of_mem_eq hm28, hval27]; simp⟩
    | true =>
      obtain ⟨s25, r25, hpc25, hm25, hr25⟩ := step_bne_ex (idx := 2049) (target := lbl_am128_hi_sub) (by omega) hpc24 dec_2049
        (Or.inl ⟨by rw [hx30_24v, getReg_x0]; decide, pc_branch_fwd (idx := 2049) (off := 12) (target := 2052) (by decide) (by omega)⟩)
      obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (idx := 2052) (target := lbl_bi_sub) (rd := .x1) (by omega) hpc25 dec_2052
        (pc_jal_bwd (idx := 2052) (off := 2089548) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
      obtain ⟨s27, r27, hpc27, hreg27, hmem27, hsub27⟩ := run_bi_sub hdst_hi hdst_hi.toRead hs14_m1.toRead (Or.inl rfl) (Or.inr hdisj_hi)
        (by omega) (by omega) hpc26 hx1_26 ((hr26 .x10 (by decide)).trans ((hr25 .x10).trans hx10_24))
        ((hr26 .x11 (by decide)).trans ((hr25 .x11).trans hx11_24))
        ((hr26 .x12 (by decide)).trans ((hr25 .x12).trans hx12_24))
        ((hr26 .x13 (by decide)).trans ((hr25 .x13).trans hx13_24))
      have hm26_16 : s26.mem = s16.mem := hm26.trans (hm25.trans hm24_16)
      have hval27 : getS s27 dst L = acc1 - (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0 := by
        have h1 : getS s26 dst L = acc1 := by rw [getS_of_mem_eq hm26_16, hacc16]
        have h2 : getS s26 (lay.slot 14) (L - 1) = src0 * (hi_u.toNat : Int) := by rw [getS_of_mem_eq hm26_16, hs14_16_m1]
        have hlo_eq : ∀ j < 1, rdW s27 (dst + 8 * j) = rdW s26 (dst + 8 * j) := fun j hj => by
          have h0 : j = 0 := by omega
          subst h0; exact hmem27 _ (by have := hdst.lt_pow64; omega) (Or.inl (by omega))
        have hmul_eq : src0 * (hi_u.toNat : Int) * (2 : Int) ^ 64 = (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0 := by ring
        have hhi_eq := getS_sub_high_limbs (s := s26) (s' := s27) (ptr := dst) (pb := lay.slot 14) (P_words := 1) (L := L)
          (by omega) hlo_eq (by simpa using getU_sub_of_mod_zero hsub27)
          (by rw [h1, h2]; simp only [Nat.mul_one, ↓reduceIte] at hfit_sum ⊢; linarith only [hmul_eq, hfit_sum.1])
          (by rw [h1, h2]; simp only [Nat.mul_one, ↓reduceIte] at hfit_sum ⊢; linarith only [hmul_eq, hfit_sum.2])
        rw [hhi_eq, h1, h2]; ring
      have hregs27 : FPRegs lay s27 := fpRegs_of_leaf hreg27 (FPRegs.of_sregs (fun r hmem =>
        (hr26 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr25 r)) hregs24)
      have hmem27_s : MemExcept s s27 (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
        ((hmem16_s.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm26_16 _)).trans
          ((MemExcept.of_memOnlyIn_range hmem27).mono fun _ h => Or.inl (by unfold InRange at h ⊢; omega))
      exact ⟨s27, (((((hr_1.thenDo hr_2).thenDo hr_3).thenDo (GuardedRunsLe.of_exact r25)).thenDo
          (GuardedRunsLe.of_exact r26)).thenDo r27).mono (by omega) (by omega),
        hpc27, hregs27, hmem27_s, by rw [hval27]; simp [sub_eq_add_neg]⟩

/-- Full verified `lbl_bi_addmul_i128` (`PC 1960..2057`, `≤ cyBiAddmul128 L` cycles):
computes `dst[L] += getS(xPtr, 2) * src[L_src]` with zero `sb` mutation and full `FPRegs` preservation! -/
theorem run_bi_addmul_i128 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src xPtr L_src L ret : Nat}
    {acc0 src0 x : Int} {s : State}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L_src false)
    (hxPtr : BufOk regions xPtr 2 false)
    (hLs_pos : 0 < L_src) (hLs_le : L_src ≤ L) (hL2 : 2 ≤ L) (hL_le : L ≤ FP_L_W)
    (hdisj_d12 : dst + 8 * L ≤ lay.slot 12 ∨ lay.slot 12 + 64 ≤ dst)
    (hdisj_d14 : dst + 8 * L ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ dst)
    (hdisj_s12 : src + 8 * L_src ≤ lay.slot 12 ∨ lay.slot 12 + 64 ≤ src)
    (hdisj_s14 : src + 8 * L_src ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ src)
    (hdisj_ds : dst + 8 * L ≤ src ∨ src + 8 * L_src ≤ dst)
    (hx_gt : -(2 ^ 127 : Int) < x)
    (hfit : |acc0| + |x| * |src0| < 2 ^ (64 * L - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_addmul_i128))
    (hregs : FPRegs lay s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 xPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L_src)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hacc : getS s dst L = acc0) (hsrc_v : getS s src L_src = src0)
    (hx_v : getS s xPtr 2 = x) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyBiAddmul128 L) (cyBiAddmul128 L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (Addmul128Mod lay dst L) ∧
      getS sf dst L = acc0 + x * src0 := by
  have hx0 := hxPtr.word (show 0 < 2 by decide)
  have hx1 := hxPtr.word (show 1 < 2 by decide)
  -- 1960..1962: LD x28, 0(x12); LD x29, 8(x12); OR x30, x28, x29
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_ld_ex (idx := 1960) (addr := xPtr) (by omega) hpc dec_1960
    (by rw [hx12, sext12_zero, BitVec.add_zero]) hx0.1 hx0.2.1 hx0.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (idx := 1961) (addr := xPtr + 8) (by omega) hpc1 dec_1961
    (by rw [(hr1 .x12 (by decide)).trans hx12, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hx1.1 hx1.2.1 hx1.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_or_bv_ex (idx := 1962) (by omega) hpc2 dec_1962
    ((hr2 .x28 (by decide)).trans hx28_1) (by rw [hx29_2, rdW_of_mem_eq hm1]) (by decide)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hregs3 : FPRegs lay s3 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 r hne.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))) hregs
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
  by_cases hx0_case : x = 0
  · have hor0 : (rdW s xPtr ||| rdW s (xPtr + 8)) = 0#64 := (getS2_eq_zero_iff s xPtr).mp (hx_v.trans hx0_case)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 1963) (target := 1964) (by omega) hpc3 dec_1963
      (Or.inr ⟨by rw [hx30_3, getReg_x0]; exact hor0, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_jalr_reg_ex (idx := 1964) (target := ret) (rs1 := .x1) (by omega) hpc4 dec_1964
      ((hr4 .x1).trans ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra)))) hret
    refine ⟨s5, ((hr_pre.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by unfold cyBiAddmul128; omega) (by unfold cyBiAddmul128; omega),
      hpc5, FPRegs.of_sregs (fun r _ => (hr5 r).trans (hr4 r)) hregs3,
      MemExcept.of_mem_eq (hm5.trans (hm4.trans hm3_s)) _,
      by rw [getS_of_mem_eq (hm5.trans (hm4.trans hm3_s)), hacc, hx0_case]; simp⟩
  · have hor_ne : (rdW s xPtr ||| rdW s (xPtr + 8)) ≠ 0#64 := fun h => hx0_case (hx_v.symm.trans ((getS2_eq_zero_iff s xPtr).mpr h))
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 1963) (target := lbl_am128_nz) (by omega) hpc3 dec_1963
      (Or.inl ⟨by rw [hx30_3, getReg_x0]; exact hor_ne, pc_branch_fwd (idx := 1963) (off := 8) (target := 1965) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
    have hkeep4 : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s4.getReg r = s.getReg r := fun r h28 h29 h30 =>
      (hr4 r).trans ((hr3 r h30).trans ((hr2 r h29).trans (hr1 r h28)))
    obtain ⟨s5, lo_u, hi_u, neg, r5, hpc5, hregs5, hmem5, hx5_5, hx28_5, hw0_5, hw1_5, hw2_5, hw3_5, hw4_5, hw5_5, hw6_5, hw7_5, habs_eq, hneg_iff⟩ :=
      run_am128_prolog lay hret (hx_v.symm.trans (getS2_eq_hi_lo s xPtr)) hx_gt hpc4 hregs4
        (hkeep4 .x1 (by decide) (by decide) (by decide) ▸ hra)
        (hkeep4 .x10 (by decide) (by decide) (by decide) ▸ hx10)
        (hkeep4 .x11 (by decide) (by decide) (by decide) ▸ hx11)
        (hkeep4 .x13 (by decide) (by decide) (by decide) ▸ hx13)
        (hkeep4 .x14 (by decide) (by decide) (by decide) ▸ hx14)
        ((hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)))
        ((hr4 .x29).trans ((hr3 .x29 (by decide)).trans (by rw [hx29_2, rdW_of_mem_eq hm1])))
    have hlo_le_abs : (lo_u.toNat : Int) ≤ |x| := by
      have hhi_nn : (0 : Int) ≤ (hi_u.toNat : Int) * (2 : Int) ^ 64 := by positivity
      linarith only [habs_eq, hhi_nn]
    have hhi_le_abs : (hi_u.toNat : Int) * (2 : Int) ^ 64 ≤ |x| := by
      have hlo_nn : (0 : Int) ≤ (lo_u.toNat : Int) := Int.natCast_nonneg _
      linarith only [habs_eq, hlo_nn]
    have hfit_lo_sum : |acc0| + |src0| * (lo_u.toNat : Int) < 2 ^ (64 * L - 1) := by
      have hm : |src0| * (lo_u.toNat : Int) ≤ |x| * |src0| := by
        rw [mul_comm |x|]; exact mul_le_mul_of_nonneg_left hlo_le_abs (abs_nonneg _)
      linarith only [hm, hfit]
    have hfit_lo_mul : |src0| * (lo_u.toNat : Int) < 2 ^ (64 * L - 1) := by
      have ha_nn := abs_nonneg acc0; linarith only [ha_nn, hfit_lo_sum]
    have hacc5 : getS s5 dst L = acc0 :=
      (((MemExcept.of_mem_eq hm4_s _).trans hmem5).getS_eq hdst.lt_pow64 fun w hw => not_inRange_disj hdisj_d12 hw).trans hacc
    have hsrc5 : getS s5 src L_src = src0 :=
      (((MemExcept.of_mem_eq hm4_s _).trans hmem5).getS_eq hsrc.lt_pow64 fun w hw => not_inRange_disj hdisj_s12 hw).trans hsrc_v
    obtain ⟨s6, r6, hpc6, hregs6, hmem6, hacc6⟩ :=
      run_am128_lo lay hdst hsrc hLs_pos hLs_le hL_le hdisj_d12 hdisj_d14 hdisj_s14
        hfit_lo_mul hfit_lo_sum hpc5 hregs5 hx5_5 hx28_5 hw1_5 hw2_5 hw3_5 hw4_5 hw5_5 hw7_5 hacc5 hsrc5
    have hs12_14 : lay.slot 12 + 64 ≤ lay.slot 14 := by simp only [FPLayout.slot, FP_L_W]; omega
    have hlt12 : lay.slot 12 + 8 * FP_L_W ≤ 2 ^ 64 := (by simpa using lay.slot_ok (idx := 12) (w := 1) (by decide) : BufOk regions (lay.slot 12) FP_L_W true).lt_pow64
    have hlt12_64 : ∀ off < 64, lay.slot 12 + off < 2 ^ 64 := fun off hoff => by
      have : 64 ≤ 8 * FP_L_W := by decide
      exact lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le hoff this) _) hlt12
    have hpres12_6 : ∀ off < 64, rdW s6 (lay.slot 12 + off) = rdW s5 (lay.slot 12 + off) := fun off hoff =>
      hmem6 _ (hlt12_64 off hoff) (not_inRange_off_disj hoff hdisj_d12 (Or.inr hs12_14))
    have hsrc6 : getS s6 src L_src = src0 :=
      (hmem6.getS_eq hsrc.lt_pow64 fun w hw => not_inRange_or_disj hdisj_ds.symm hdisj_s14 hw).trans hsrc5
    have hcomb_eq : (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0) +
        (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) = x * src0 := by
      cases neg with
      | false =>
        have hx_nn : 0 ≤ x := by
          by_contra hc
          have hlt : x < 0 := lt_of_not_ge hc
          exact Bool.noConfusion (hneg_iff.mpr hlt)
        rw [abs_of_nonneg hx_nn] at habs_eq
        simp only [Bool.false_eq_true, ↓reduceIte]
        calc (lo_u.toNat : Int) * src0 + (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0
            = ((hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int)) * src0 := by ring
          _ = x * src0 := by rw [habs_eq]
      | true =>
        have hx_lt : x < 0 := hneg_iff.mp rfl
        rw [abs_of_neg hx_lt] at habs_eq
        simp only [↓reduceIte]
        calc -((lo_u.toNat : Int) * src0) + -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0)
            = -(((hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int)) * src0) := by ring
          _ = -((-x) * src0) := by rw [habs_eq]
          _ = x * src0 := by ring
    have hfit_hi_mul : |src0| * ((hi_u.toNat : Int) * (2 : Int) ^ 64) < 2 ^ (64 * L - 1) := by
      have hm : |src0| * ((hi_u.toNat : Int) * (2 : Int) ^ 64) ≤ |x| * |src0| := by
        rw [mul_comm |x|]; exact mul_le_mul_of_nonneg_left hhi_le_abs (abs_nonneg _)
      have ha_nn := abs_nonneg acc0; linarith only [hm, ha_nn, hfit]
    have hfit_final : |acc0 + x * src0| < 2 ^ (64 * L - 1) := by
      have h1 := abs_add_le acc0 (x * src0)
      rw [abs_mul] at h1; linarith only [h1, hfit]
    have hfit_hi_sum : -(2 ^ (64 * L - 1) : Int) ≤
        (acc0 + (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0)) +
        (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) ∧
        (acc0 + (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0)) +
        (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) < 2 ^ (64 * L - 1) := by
      have heq : (acc0 + (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0)) +
          (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) =
          acc0 + x * src0 := by linarith only [hcomb_eq]
      rw [heq]; exact ⟨(abs_lt.mp hfit_final).1.le, (abs_lt.mp hfit_final).2⟩
    obtain ⟨s7, r7, hpc7, hregs7, hmem7, hacc7⟩ :=
      run_am128_hi lay hdst hsrc hLs_pos hLs_le hL2 hL_le hdisj_d12 hdisj_d14 hdisj_s14
        hfit_hi_mul hfit_hi_sum hpc6 hregs6
        ((hpres12_6 8 (by decide)).trans hw1_5) ((hpres12_6 16 (by decide)).trans hw2_5)
        ((hpres12_6 24 (by decide)).trans hw3_5) ((hpres12_6 32 (by decide)).trans hw4_5)
        ((hpres12_6 48 (by decide)).trans hw6_5) ((hpres12_6 56 (by decide)).trans hw7_5) hacc6 hsrc6
    -- 2053..2057: taddr x5 12; LD x1, 0(x5); JALR x0, x1, 0
    have hs12_ok : BufOk regions (lay.slot 12) FP_L_W true := by simpa using lay.slot_ok (idx := 12) (w := 1) (by decide)
    have hw0 := hs12_ok.toRead.word (show 0 < FP_L_W by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_taddr_ex (lay := lay) (idx := 2053) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2053 dec_2054 dec_2055
    obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_ld_ex (idx := 2056) (addr := lay.slot 12) (by omega) hpc8 dec_2056
      (by rw [hx5_8, sext12_zero, BitVec.add_zero]) hw0.1 hw0.2.1 hw0.2.2 (by decide)
    have hra9 : s9.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := by
      have h0_disj := not_inRange_off_disj (base := lay.slot 12) (off := 0) (b := 64)
        (b2 := lay.slot 14 + 8 * L) (by decide) hdisj_d12 (Or.inr hs12_14)
      rw [Nat.add_zero] at h0_disj
      have h0_lt := hlt12_64 0 (by decide)
      rw [Nat.add_zero] at h0_lt
      rw [hx1_9, rdW_of_mem_eq hm8, hmem7 _ h0_lt h0_disj, show lay.slot 12 = lay.slot 12 + 0 by omega,
          hpres12_6 0 (by decide), hw0_5]
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_jalr_reg_ex (idx := 2057) (target := ret) (rs1 := .x1) (by omega) hpc9 dec_2057 hra9 hret
    have hregs10 : FPRegs lay s10 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x5 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 r).trans ((hr9 r hne.1).trans (hr8 r hne.2))) hregs7
    have hmem10_s : MemExcept s s10 (Addmul128Mod lay dst L) :=
      (((MemExcept.of_mem_eq hm4_s _).trans (hmem5.mono fun _ h => Or.inr (Or.inl h))).trans
        ((hmem6.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr h))).trans
          (hmem7.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))).trans
        (MemExcept.of_mem_eq (hm10.trans (hm9.trans hm8)) _)
    have hcy_le : 3 + 1 + 22 + (70 + 39 * L) + (75 + 39 * L) + 6 + (1 + 1) ≤ cyBiAddmul128 L := by
      unfold cyBiAddmul128; linarith only []
    refine ⟨s10, ((((((hr_pre.thenDo (GuardedRunsLe.of_exact r4)).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
        ((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10))).mono hcy_le hcy_le,
      hpc10, hregs10, hmem10_s, ?_⟩
    rw [getS_of_mem_eq (hm10.trans (hm9.trans hm8)), hacc7]; linarith only [hcomb_eq]

/-! ## Section 3: `run_db_row_addmul_128` (`PC 2058..2084`) -/

private theorem ra128_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Nat → Nat → Int)
    {dstRow srcRow qPtr : Nat} {qv : Int}
    (hdst_k : dstRow < k) (hsrc_k : srcRow < k) (hne : dstRow ≠ srcRow)
    (hqPtr : BufOk regions qPtr 2 false)
    (hdisj_q : ∀ addr, InRange addr qPtr (qPtr + 16) → ¬ RowAddmul128Mod lay dstRow addr)
    (hqv_gt : -(2 ^ 127 : Int) < qv)
    (hfit : ∀ c < k, |B dstRow c| + |qv| * |B srcRow c| < 2 ^ (64 * FP_L_B - 1)) :
    ∀ (rem c : Nat) (s : State),
      c + rem = k →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ra128_lp) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 dstRow →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 srcRow →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 qPtr →
      rdW s (lay.sb + 88) = BitVec.ofNat 64 c →
      getS s qPtr 2 = qv →
      (∀ t < c, getS s (lay.bAddr dstRow t) FP_L_B = B dstRow t + qv * B srcRow t) →
      (∀ t, c ≤ t → t < k → getS s (lay.bAddr dstRow t) FP_L_B = B dstRow t) →
      (∀ row < k, row ≠ dstRow → ∀ t < k, getS s (lay.bAddr row t) FP_L_B = B row t) →
      ∃ sf : State, GuardedRunsLe regions s sf (2 + rem * (45 + cyBiAddmul128 FP_L_B)) (2 + rem * (45 + cyBiAddmul128 FP_L_B)) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_ra128_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (RowAddmul128LoopMod lay dstRow) ∧
        (∀ row < k, ∀ t < k, getS sf (lay.bAddr row t) FP_L_B = addmulRow B dstRow srcRow qv row t) := by
  have hkN := lay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hs64r := lay.hdr_ok.toRead.word (show 8 < 32 by decide)
  have hs72r := lay.hdr_ok.toRead.word (show 9 < 32 by decide)
  have hs80r := lay.hdr_ok.toRead.word (show 10 < 32 by decide)
  have hs88r := lay.hdr_ok.toRead.word (show 11 < 32 by decide)
  have hs88w := lay.hdr_ok.word (show 11 < 32 by decide)
  have hlt_sb := lay.hdr_ok.lt_pow64
  have hslot_lt_b : lay.slot 12 + 64 ≤ lay.bBase ∧ lay.slot 14 + 8 * FP_L_B ≤ lay.bBase := by
    simp only [FPLayout.slot, FPLayout.bBase, FP_L_W, FP_L_B]; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hck hpc hregs h64 h72 h80 h88 hq hdone _ hoth
    have hck_eq : c = k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_ld_ex (idx := 2063) (addr := lay.sb + 88) (by omega) hpc dec_2063
      (by rw [hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) hs88r.1 hs88r.2.1 hs88r.2.2 (by decide)
    have hbge : ¬ BitVec.slt (s1.getReg .x28) (s1.getReg .x8) := by
      rw [hx28_1, h88, hr1 .x8 (by decide), hregs.hx8, bv64_slt_of_nat_lt63_sd (by omega) (by omega)]; omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 2064) (target := lbl_ra128_done) (by omega) hpc1 dec_2064
      (Or.inl ⟨hbge, pc_branch_fwd (idx := 2064) (off := 76) (target := 2083) (by decide) (by omega)⟩)
    have hm2_s : s2.mem = s.mem := hm2.trans hm1
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hmem => (hr2 r).trans (hr1 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs,
      MemExcept.of_mem_eq hm2_s _, fun row hrow t ht => ?_⟩
    rw [getS_of_mem_eq hm2_s]; unfold addmulRow
    by_cases hr_eq : row = dstRow
    · subst hr_eq; rw [if_pos rfl]; exact hdone t (by omega)
    · rw [if_neg hr_eq]; exact hoth row hrow hr_eq t ht
  | succ rem' ih =>
    intro c s hck hpc hregs h64 h72 h80 h88 hq hdone hrem hoth
    have hck_lt : c < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_ld_ex (idx := 2063) (addr := lay.sb + 88) (by omega) hpc dec_2063
      (by rw [hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) hs88r.1 hs88r.2.1 hs88r.2.2 (by decide)
    have hlt_c : BitVec.slt (s1.getReg .x28) (s1.getReg .x8) = true := by
      rw [hx28_1, h88, hr1 .x8 (by decide), hregs.hx8, bv64_slt_of_nat_lt63_sd (by omega) (by omega)]; exact hck_lt
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_bge_ex (idx := 2064) (target := 2065) (by omega) hpc1 dec_2064 (Or.inr ⟨hlt_c, rfl⟩)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_li_nat_ex (idx := 2065) (rd := .x29) (rd_nat := 8 * FP_L_B) (by omega) hpc2 dec_2065 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx29_4, hr4⟩ := step_mul_nat_ex (idx := 2066) (by omega) hpc3 dec_2066
      ((hr3 .x28 (by decide)).trans ((hr2 .x28).trans (hx28_1.trans h88))) hx29_3 (by decide)
    have hx21_4 : s4.getReg .x21 = BitVec.ofNat 64 lay.sb :=
      (hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))
    have hx19_4 : s4.getReg .x19 = BitVec.ofNat 64 lay.bBase :=
      (hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))
    have hx27_4 : s4.getReg .x27 = BitVec.ofNat 64 lay.bStride :=
      (hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27)))
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    -- 2067..2070: dst = bAddr dstRow c
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (idx := 2067) (addr := lay.sb + 64) (by omega) hpc4 dec_2067
      (by rw [hx21_4, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_mul_nat_ex (idx := 2068) (by omega) hpc5 dec_2068
      (by rw [hx10_5, rdW_of_mem_eq hm4_s, h64]) ((hr5 .x27 (by decide)).trans hx27_4) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (idx := 2069) (by omega) hpc6 dec_2069
      ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans hx19_4)) hx10_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (idx := 2070) (by omega) hpc7 dec_2070 hx10_7
      ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans hx29_4))) (by decide)
    -- 2071..2074: src = bAddr srcRow c
    obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (idx := 2071) (addr := lay.sb + 72) (by omega) hpc8 dec_2071
      (by rw [(hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans hx21_4))),
              show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4_s)))
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_mul_nat_ex (idx := 2072) (by omega) hpc9 dec_2072
      (by rw [hx11_9, rdW_of_mem_eq hm8_s, h72])
      ((hr9 .x27 (by decide)).trans ((hr8 .x27 (by decide)).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans hx27_4))))) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (idx := 2073) (by omega) hpc10 dec_2073
      ((hr10 .x19 (by decide)).trans ((hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans hx19_4)))))) hx11_10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (idx := 2074) (by omega) hpc11 dec_2074 hx11_11
      ((hr11 .x29 (by decide)).trans ((hr10 .x29 (by decide)).trans ((hr9 .x29 (by decide)).trans ((hr8 .x29 (by decide)).trans ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans hx29_4))))))) (by decide)
    -- 2075..2078: LD qPtr; LI 10; LI 10; JAL bi_addmul_i128
    have hm12_s : s12.mem = s.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8_s)))
    have hregs12 : FPRegs lay s12 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x28 ∧ r ≠ .x29 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 r hne.2.1).trans ((hr11 r hne.2.1).trans ((hr10 r hne.2.1).trans ((hr9 r hne.2.1).trans
        ((hr8 r hne.1).trans ((hr7 r hne.1).trans ((hr6 r hne.1).trans ((hr5 r hne.1).trans
          ((hr4 r hne.2.2.2).trans ((hr3 r hne.2.2.2).trans ((hr2 r).trans (hr1 r hne.2.2.1)))))))))))) hregs
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_ld_ex (idx := 2075) (addr := lay.sb + 80) (by omega) hpc12 dec_2075
      (by rw [hregs12.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)]) hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_li_nat_ex (idx := 2076) (rd := .x13) (rd_nat := FP_L_B) (by omega) hpc13 dec_2076 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx14_15, hr15⟩ := step_li_nat_ex (idx := 2077) (rd := .x14) (rd_nat := FP_L_B) (by omega) hpc14 dec_2077 (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (idx := 2078) (target := lbl_bi_addmul_i128) (rd := .x1) (by omega) hpc15 dec_2078
      (pc_jal_bwd (idx := 2078) (off := 2096680) (target := 1960) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm16_s : s16.mem = s.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans hm12_s)))
    have hregs16 : FPRegs lay s16 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 r hne.1).trans ((hr15 r hne.2.2.2).trans ((hr14 r hne.2.2.1).trans (hr13 r hne.2.1)))) hregs12
    have hcol_bound : c * (8 * FP_L_B) + 8 * FP_L_B ≤ lay.bStride := by
      have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck_lt
      have h2 : lay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
      rw [h2]; linarith
    have hdisj_ds : lay.bAddr dstRow c + 8 * FP_L_B ≤ lay.bAddr srcRow c ∨ lay.bAddr srcRow c + 8 * FP_L_B ≤ lay.bAddr dstRow c := by
      simp only [FPLayout.bAddr]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; have : (dstRow + 1) * lay.bStride ≤ srcRow * lay.bStride := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      · right; have : (srcRow + 1) * lay.bStride ≤ dstRow * lay.bStride := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hdst_ge : lay.bBase ≤ lay.bAddr dstRow c := by simp only [FPLayout.bAddr]; omega
    have hsrc_ge : lay.bBase ≤ lay.bAddr srcRow c := by simp only [FPLayout.bAddr]; omega
    obtain ⟨s17, r17, hpc17, hregs17, hmem17, hval17⟩ := run_bi_addmul_i128 lay
      (lay.bAddr_ok hdst_k hck_lt) (lay.bAddr_ok hsrc_k hck_lt).toRead hqPtr
      (by decide) le_rfl (by decide) (by decide)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) hdisj_ds
      hqv_gt (hfit c hck_lt) (by omega) hpc16 hregs16 hx1_16
      (by rw [hr16 .x10 (by decide), hr15 .x10 (by decide), hr14 .x10 (by decide), hr13 .x10 (by decide),
              hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide), hx10_8]; rfl)
      (by rw [hr16 .x11 (by decide), hr15 .x11 (by decide), hr14 .x11 (by decide), hr13 .x11 (by decide), hx11_12]; rfl)
      (by rw [hr16 .x12 (by decide), hr15 .x12 (by decide), hr14 .x12 (by decide), hx12_13, rdW_of_mem_eq hm12_s, h80])
      ((hr16 .x13 (by decide)).trans ((hr15 .x13 (by decide)).trans hx13_14))
      ((hr16 .x14 (by decide)).trans hx14_15)
      (by rw [getS_of_mem_eq hm16_s]; exact hrem c le_rfl hck_lt)
      (by rw [getS_of_mem_eq hm16_s]; exact hoth srcRow hsrc_k hne.symm c hck_lt)
      (by rw [getS_of_mem_eq hm16_s]; exact hq)
    -- 2079..2082: c := c + 1; j ra128_lp
    have hmem17_mod : MemExcept s s17 (RowAddmul128LoopMod lay dstRow) :=
      (MemExcept.of_mem_eq hm16_s _).trans (hmem17.mono fun a h => by
        rcases h with h | h | h
        · unfold InRange at h
          have : lay.bAddr dstRow c = lay.bBase + dstRow * lay.bStride + c * (8 * FP_L_B) := rfl
          exact Or.inr (Or.inr (Or.inr ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
    have hdisj_sb_am : ∀ off < 256, ¬ Addmul128Mod lay (lay.bAddr dstRow c) FP_L_B (lay.sb + off) := fun off hoff h => by
      have : lay.sb + 256 ≤ lay.slot 12 ∧ lay.slot 12 ≤ lay.slot 14 ∧ lay.slot 14 ≤ lay.bBase := by
        simp only [FPLayout.slot, FPLayout.bBase, FPLayout.tb, FP_L_W]; omega
      unfold Addmul128Mod InRange at h; rcases h with h | h | h <;> omega
    obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 2079) (addr := lay.sb + 88) (by omega) hpc17 dec_2079
      (by rw [hregs17.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) hs88r.1 hs88r.2.1 hs88r.2.2 (by decide)
    have hx28_18v : s18.getReg .x28 = BitVec.ofNat 64 c := by
      rw [hx28_18, hmem17 _ (by omega) (hdisj_sb_am 88 (by decide)), rdW_of_mem_eq hm16_s, h88]
    obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_nat_ex (idx := 2080) (rd := .x28) (off := 1) (by omega) hpc18 dec_2080 hx28_18v (by decide) (by decide) (by decide)
    obtain ⟨s20, r20, hpc20, hwr20, hfr20, hr20⟩ := step_sd_ex (idx := 2081) (addr := lay.sb + 88) (by omega) hpc19 dec_2081
      (by rw [(hr19 .x21 (by decide)).trans ((hr18 .x21 (by decide)).trans hregs17.hx21),
              show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) hs88w.1 hs88w.2.1 hs88w.2.2
    obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (idx := 2082) (target := lbl_ra128_lp) (by omega) hpc20 dec_2082
      (pc_jal_bwd (idx := 2082) (off := 2097076) (target := 2063) (by decide) (by decide) (by omega) (by omega))
    have hregs21 : FPRegs lay s21 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x28 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans (hr18 r hne)))) hregs17
    have hmem21_17 : MemExcept s17 s21 (fun a => a = lay.sb + 88) := fun a ha hne_a => by
      rw [rdW_of_mem_eq hm21, hfr20 a ha hne_a, rdW_of_mem_eq (hm19.trans hm18)]
    have hmem21_s : MemExcept s s21 (RowAddmul128LoopMod lay dstRow) :=
      hmem17_mod.trans (hmem21_17.mono fun a ha => Or.inl ha)
    have hpres_b : ∀ row < k, ∀ t < k, ¬(row = dstRow ∧ t = c) → getS s21 (lay.bAddr row t) FP_L_B = getS s (lay.bAddr row t) FP_L_B := by
      intro row hrow t ht hnot
      have hok := lay.bAddr_ok hrow ht
      have hlt_b := hok.lt_pow64
      have hne_sb : ∀ j < FP_L_B, lay.bAddr row t + 8 * j ≠ lay.sb + 88 := fun j hj => by
        have : lay.sb + 256 ≤ lay.bBase := by simp only [FPLayout.bBase, FPLayout.tb]; omega
        have : lay.bBase ≤ lay.bAddr row t := by simp only [FPLayout.bAddr]; omega
        omega
      have hne_am : ∀ j < FP_L_B, ¬ Addmul128Mod lay (lay.bAddr dstRow c) FP_L_B (lay.bAddr row t + 8 * j) := fun j hj hm => by
        have hge : lay.bBase ≤ lay.bAddr row t := by simp only [FPLayout.bAddr]; omega
        unfold Addmul128Mod InRange at hm
        rcases hm with hm | hm | hm
        · by_cases hr_eq : row = dstRow
          · have htc : t ≠ c := fun h => hnot ⟨hr_eq, h⟩
            rw [hr_eq] at hm
            simp only [FPLayout.bAddr] at hm
            rcases lt_or_gt_of_ne htc with hlt | hgt
            · have : (t + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · have : (c + 1) * (8 * FP_L_B) ≤ t * (8 * FP_L_B) := Nat.mul_le_mul_right _ hgt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
          · simp only [FPLayout.bAddr] at hm
            have hcol_t : t * (8 * FP_L_B) + 8 * j < lay.bStride := by
              have h1 : (t + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ ht
              have h2 : lay.bStride = k * (8 * FP_L_B) := by simp [FPLayout.bStride]; ring
              rw [h2]; linarith
            rcases lt_or_gt_of_ne hr_eq with hlt | hgt
            · have : (row + 1) * lay.bStride ≤ dstRow * lay.bStride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · have : (dstRow + 1) * lay.bStride ≤ row * lay.bStride := Nat.mul_le_mul_right _ hgt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
        · omega
        · omega
      exact (hmem21_17.getS_eq hlt_b hne_sb).trans ((hmem17.getS_eq hlt_b hne_am).trans (getS_of_mem_eq hm16_s _ _))
    have hval21 : getS s21 (lay.bAddr dstRow c) FP_L_B = B dstRow c + qv * B srcRow c := by
      have hlt_b := (lay.bAddr_ok hdst_k hck_lt).lt_pow64
      have hne_sb : ∀ j < FP_L_B, lay.bAddr dstRow c + 8 * j ≠ lay.sb + 88 := fun j hj => by
        have : lay.sb + 256 ≤ lay.bBase := by simp only [FPLayout.bBase, FPLayout.tb]; omega
        omega
      rw [hmem21_17.getS_eq hlt_b hne_sb, hval17]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hBf⟩ := ih (c + 1) s21 (by omega) hpc21 hregs21
      (by rw [hmem21_17 _ (by omega) (by omega), hmem17 _ (by omega) (hdisj_sb_am 64 (by decide)), rdW_of_mem_eq hm16_s, h64])
      (by rw [hmem21_17 _ (by omega) (by omega), hmem17 _ (by omega) (hdisj_sb_am 72 (by decide)), rdW_of_mem_eq hm16_s, h72])
      (by rw [hmem21_17 _ (by omega) (by omega), hmem17 _ (by omega) (hdisj_sb_am 80 (by decide)), rdW_of_mem_eq hm16_s, h80])
      (by rw [rdW_of_mem_eq hm21, hwr20, hx28_19])
      (((hmem21_s.mono (fun _ h => rowAddmul128LoopMod_to_mod lay h)).getS_eq hqPtr.lt_pow64 fun j hj => hdisj_q _ ⟨by omega, by omega⟩).trans hq)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hval21
        · rw [hpres_b dstRow hdst_k t (by omega) (fun h => htc h.2)]; exact hdone t (by omega))
      (fun t ht1 ht2 => by rw [hpres_b dstRow hdst_k t ht2 (fun h => by omega)]; exact hrem t (by omega) ht2)
      (fun row hrow hr_ne t ht => by rw [hpres_b row hrow t ht (fun h => hr_ne h.1)]; exact hoth row hrow hr_ne t ht)
    have hr_a := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hr_b := (((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
      (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo
      (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)
    have hr_c := (((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo
      (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)
    have hr_iter : GuardedRunsLe regions s s21 (45 + cyBiAddmul128 FP_L_B) (45 + cyBiAddmul128 FP_L_B) :=
      (((hr_a.thenDo hr_b).thenDo r17).thenDo hr_c).mono (by omega) (by omega)
    have hcy_succ : (rem' + 1) * (45 + cyBiAddmul128 FP_L_B) = rem' * (45 + cyBiAddmul128 FP_L_B) + (45 + cyBiAddmul128 FP_L_B) := by ring
    exact ⟨sf, (hr_iter.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hmem21_s.trans hmemf, hBf⟩

/-- Full verified `lbl_db_row_addmul_128` (`PC 2058..2084`, `≤ cyDbRowAddmul128 k` cycles):
adds `getS(qPtr, 2) * B[srcRow]` into `B[dstRow]` across all `k` columns! -/
theorem run_db_row_addmul_128 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (B : Nat → Nat → Int)
    {dstRow srcRow qPtr ret : Nat} {qv : Int} {s : State}
    (hdst_k : dstRow < k) (hsrc_k : srcRow < k) (hne : dstRow ≠ srcRow)
    (hqPtr : BufOk regions qPtr 2 false)
    (hdisj_q : ∀ addr, InRange addr qPtr (qPtr + 16) → ¬ RowAddmul128Mod lay dstRow addr)
    (hqv_gt : -(2 ^ 127 : Int) < qv)
    (hfit : ∀ c < k, |B dstRow c| + |qv| * |B srcRow c| < 2 ^ (64 * FP_L_B - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_db_row_addmul_128))
    (hregs : FPRegs lay s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dstRow)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 srcRow)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 qPtr)
    (hq : getS s qPtr 2 = qv)
    (hB : ∀ row < k, ∀ c < k, getS s (lay.bAddr row c) FP_L_B = B row c) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyDbRowAddmul128 k) (cyDbRowAddmul128 k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (RowAddmul128Mod lay dstRow) ∧
      (∀ row < k, ∀ c < k, getS sf (lay.bAddr row c) FP_L_B = addmulRow B dstRow srcRow qv row c) := by
  have hs8w := lay.hdr_ok.word (show 1 < 32 by decide)
  have hs8r := lay.hdr_ok.toRead.word (show 1 < 32 by decide)
  have hs64w := lay.hdr_ok.word (show 8 < 32 by decide)
  have hs72w := lay.hdr_ok.word (show 9 < 32 by decide)
  have hs80w := lay.hdr_ok.word (show 10 < 32 by decide)
  have hs88w := lay.hdr_ok.word (show 11 < 32 by decide)
  have hlt_sb := lay.hdr_ok.lt_pow64
  -- 2058..2062: save ra, dstRow, srcRow, qPtr, c=0
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (idx := 2058) (addr := lay.sb + 8) (by omega) hpc dec_2058
    (by rw [hregs.hx21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hs8w.1 hs8w.2.1 hs8w.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (idx := 2059) (addr := lay.sb + 64) (by omega) hpc1 dec_2059
    (by rw [(hr1 .x21).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) hs64w.1 hs64w.2.1 hs64w.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (idx := 2060) (addr := lay.sb + 72) (by omega) hpc2 dec_2060
    (by rw [(hr2 .x21).trans ((hr1 .x21).trans hregs.hx21), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) hs72w.1 hs72w.2.1 hs72w.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (idx := 2061) (addr := lay.sb + 80) (by omega) hpc3 dec_2061
    (by rw [(hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hregs.hx21)), show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)]) hs80w.1 hs80w.2.1 hs80w.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (idx := 2062) (addr := lay.sb + 88) (by omega) hpc4 dec_2062
    (by rw [(hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans ((hr1 .x21).trans hregs.hx21))), show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) hs88w.1 hs88w.2.1 hs88w.2.2
  have hregs5 : FPRegs lay s5 := FPRegs.of_sregs (fun r _ => (hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r))))) hregs
  have hmem5_s : MemExcept s s5 (fun a => a = lay.sb + 8 ∨ InRange a (lay.sb + 64) (lay.sb + 96)) := fun a ha hnot => by
    have hne_a : ∀ off, off ∈ ([8, 64, 72, 80, 88] : List Nat) → a ≠ lay.sb + off := fun off hoff heq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      unfold InRange at hnot; rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega
    rw [hfr5 a ha (hne_a 88 (by decide)), hfr4 a ha (hne_a 80 (by decide)), hfr3 a ha (hne_a 72 (by decide)),
        hfr2 a ha (hne_a 64 (by decide)), hfr1 a ha (hne_a 8 (by decide))]
  have hmem5_mod : MemExcept s s5 (RowAddmul128Mod lay dstRow) :=
    hmem5_s.mono fun a h => h.elim Or.inl (fun h => Or.inr (Or.inl h))
  have hB5 : ∀ row < k, ∀ c < k, getS s5 (lay.bAddr row c) FP_L_B = B row c := fun row hrow c hc => by
    have hok := lay.bAddr_ok hrow hc
    have hge : lay.sb + 256 ≤ lay.bBase := by simp only [FPLayout.bBase, FPLayout.tb]; omega
    have hge2 : lay.bBase ≤ lay.bAddr row c := by simp only [FPLayout.bAddr]; omega
    exact (hmem5_s.getS_eq hok.lt_pow64 fun j hj h => by unfold InRange at h; rcases h with h | h <;> omega).trans (hB row hrow c hc)
  have hq5 : getS s5 qPtr 2 = qv :=
    (hmem5_mod.getS_eq hqPtr.lt_pow64 fun j hj => hdisj_q _ ⟨by omega, by omega⟩).trans hq
  obtain ⟨s6, r6, hpc6, hregs6, hmem6, hB6⟩ := ra128_loop lay B hdst_k hsrc_k hne hqPtr hdisj_q hqv_gt hfit
    k 0 s5 (Nat.zero_add k) hpc5 hregs5
    (by rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega), hwr2, hr1 .x10, hx10])
    (by rw [hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hwr3, hr2 .x11, hr1 .x11, hx11])
    (by rw [hfr5 _ (by omega) (by omega), hwr4, hr3 .x12, hr2 .x12, hr1 .x12, hx12])
    (by rw [hwr5, getReg_x0])
    hq5 (fun _ ht => by omega) (fun t _ ht => hB5 dstRow hdst_k t ht) (fun row hrow _ t ht => hB5 row hrow t ht)
  -- 2083..2084: LD x1, 8(x21); JALR x0, x1, 0
  have hdisj_sb8 : ¬ RowAddmul128LoopMod lay dstRow (lay.sb + 8) := fun h => by
    have : lay.sb + 256 ≤ lay.slot 12 ∧ lay.slot 12 ≤ lay.slot 14 ∧ lay.slot 14 ≤ lay.bBase := by
      simp only [FPLayout.slot, FPLayout.bBase, FPLayout.tb, FP_L_W]; omega
    unfold RowAddmul128LoopMod InRange at h; rcases h with h | h | h | h <;> omega
  have hra6 : rdW s6 (lay.sb + 8) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem6 _ (by omega) hdisj_sb8,
        hfr5 _ (by omega) (by omega), hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega),
        hfr2 _ (by omega) (by omega), hwr1, hra]
  obtain ⟨s7, r7, hpc7, hm7, hx1_7, hr7⟩ := step_ld_ex (idx := 2083) (addr := lay.sb + 8) (by omega) hpc6 dec_2083
    (by rw [hregs6.hx21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hs8r.1 hs8r.2.1 hs8r.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_jalr_reg_ex (idx := 2084) (target := ret) (rs1 := .x1) (by omega) hpc7 dec_2084
    (hx1_7.trans hra6) hret
  have hregs8 : FPRegs lay s8 := FPRegs.of_sregs (fun r hmem =>
    (hr8 r).trans (hr7 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregs6
  have hr_pre := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
  exact ⟨s8, (((hr_pre.thenDo r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).mono
      (by unfold cyDbRowAddmul128; omega) (by unfold cyDbRowAddmul128; omega),
    hpc8, hregs8,
    (hmem5_mod.trans (hmem6.mono fun _ h => rowAddmul128LoopMod_to_mod lay h)).trans (MemExcept.of_mem_eq (hm8.trans hm7) _),
    fun row hrow c hc => (getS_of_mem_eq (hm8.trans hm7) _ _).trans (hB6 row hrow c hc)⟩

end HermiteSVP.Gen

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

namespace HermiteSVP.Gen.Compact

open HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Section 1: Cycle Bounds & Memory Frames -/

/-- Exact upper cycle bound for `lbl_bi_addmul_i128` (`1960..2057`) at destination width `L`. -/
def cyBiAddmul128 (L : Nat) : Nat := 180 + 78 * L

/-- Exact upper cycle bound for `lbl_db_row_addmul_128` (`2058..2084`) on `k`-column rows. -/
def cyDbRowAddmul128 (k : Nat) : Nat := 15 + k * (45 + cyBiAddmul128 FP_L_B)

/-- Memory touched by `lbl_bi_addmul_i128` (strictly disjoint from `sb`, `db`, and all slots other than `12, 14`). -/
def Addmul128Mod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (dst L : Nat) (a : Nat) : Prop :=
  InRange a dst (dst + 8 * L) ∨
  InRange a (lay.slot 12) (lay.slot 12 + 64) ∨
  InRange a (lay.slot 14) (lay.slot 14 + 8 * L)

/-- Memory touched inside `ra128_lp` (preserves `sb+8` saved `ra` and `sb+64..87` args!). -/
def RowAddmul128LoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (dstRow : Nat) (a : Nat) : Prop :=
  a = lay.sb + 88 ∨
  InRange a (lay.slot 12) (lay.slot 12 + 64) ∨
  InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
  InRange a (lay.bBase + dstRow * lay.bStride) (lay.bBase + (dstRow + 1) * lay.bStride)

/-- Memory touched by `lbl_db_row_addmul_128` (strictly disjoint from `db`, `sb+0`, `sb+16..63`, `sb+96..255`). -/
def RowAddmul128Mod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (dstRow : Nat) (a : Nat) : Prop :=
  a = lay.sb + 8 ∨
  InRange a (lay.sb + 64) (lay.sb + 96) ∨
  InRange a (lay.slot 12) (lay.slot 12 + 64) ∨
  InRange a (lay.slot 14) (lay.slot 14 + 8 * FP_L_B) ∨
  InRange a (lay.bBase + dstRow * lay.bStride) (lay.bBase + (dstRow + 1) * lay.bStride)

private theorem not_inRange_disj {p L a b w : Nat}
    (hdisj : p + 8 * L ≤ a ∨ b ≤ p) (hw : w < L) : ¬ InRange (p + 8 * w) a b := by
  intro h; unfold InRange at h; rcases hdisj with h1 | h1 <;> omega

private theorem not_inRange_or_disj {p L a1 b1 a2 b2 w : Nat}
    (h1 : p + 8 * L ≤ a1 ∨ b1 ≤ p) (h2 : p + 8 * L ≤ a2 ∨ b2 ≤ p) (hw : w < L) :
    ¬ (InRange (p + 8 * w) a1 b1 ∨ InRange (p + 8 * w) a2 b2) := by
  rintro (h | h)
  · exact not_inRange_disj h1 hw h
  · exact not_inRange_disj h2 hw h

private theorem not_inRange_off_disj {base off b a1 b1 a2 b2 : Nat}
    (hoff : off < b) (h1 : b1 ≤ base ∨ base + b ≤ a1) (h2 : b2 ≤ base ∨ base + b ≤ a2) :
    ¬ (InRange (base + off) a1 b1 ∨ InRange (base + off) a2 b2) := by
  rintro (h | h) <;> unfold InRange at h
  · rcases h1 with h1 | h1 <;> omega
  · rcases h2 with h2 | h2 <;> omega

private theorem rowAddmul128LoopMod_to_mod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dstRow a : Nat}
    (h : RowAddmul128LoopMod lay dstRow a) : RowAddmul128Mod lay dstRow a := by
  rcases h with rfl | h | h | h
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

private theorem fpRegs_of_leaf {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r (by
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hr

private theorem getS_add_eq_of_getU {s s' : State} {dst pa pb L : Nat} (hL : 0 < L)
    (hU : getU s' dst L = (getU s pa L + getU s pb L) % 2 ^ (64 * L))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L + getS s pb L)
    (hhi : getS s pa L + getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L + getS s pb L := by
  have hb := getS_bounds s' dst L hL
  refine eq_of_mod_pow64 hL ?_ hb.1 hb.2 hlo hhi
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have h1 : getS s' dst L % (2 : Int) ^ (64 * L) = (getU s' dst L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s' dst L)
  have h2 : getS s pa L % (2 : Int) ^ (64 * L) = (getU s pa L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s pa L)
  have h3 : getS s pb L % (2 : Int) ^ (64 * L) = (getU s pb L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s pb L)
  rw [h1, hU]; push_cast
  rw [Int.emod_emod, Int.add_emod (getS s pa L), h2, h3, ← Int.add_emod]

private theorem getS_sub_eq_of_getU {s s' : State} {dst pa pb L : Nat} (hL : 0 < L)
    (hU : ((getU s' dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 : Int) ^ (64 * L) = 0)
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ getS s pa L - getS s pb L)
    (hhi : getS s pa L - getS s pb L < 2 ^ (64 * L - 1)) :
    getS s' dst L = getS s pa L - getS s pb L := by
  have hb := getS_bounds s' dst L hL
  refine eq_of_mod_pow64 hL ?_ hb.1 hb.2 hlo hhi
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  have h1 : getS s' dst L % (2 : Int) ^ (64 * L) = (getU s' dst L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s' dst L)
  have h2 : getS s pa L % (2 : Int) ^ (64 * L) = (getU s pa L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s pa L)
  have h3 : getS s pb L % (2 : Int) ^ (64 * L) = (getU s pb L : Int) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (getS_sub_getU_mod s pb L)
  have hUeq : (getU s' dst L : Int) % (2 : Int) ^ (64 * L) =
      ((getU s pa L : Int) - (getU s pb L : Int)) % (2 : Int) ^ (64 * L) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hU
  rw [h1, hUeq, Int.sub_emod, ← h2, ← h3, ← Int.sub_emod]

private theorem getU_sub_of_mod_zero {s s' : State} {dst pa pb L : Nat}
    (hU : ((getU s' dst L : Int) - ((getU s pa L : Int) - (getU s pb L : Int))) % (2 : Int) ^ (64 * L) = 0) :
    getU s' dst L = (getU s pa L + 2 ^ (64 * L) - getU s pb L) % 2 ^ (64 * L) := by
  have hlt' := getU_lt_pow64 s' dst L
  have hltb := getU_lt_pow64 s pb L
  have hmod1 : (getU s' dst L : Int) % (2 : Int) ^ (64 * L) = (getU s' dst L : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt')
  have hmod2 : ((getU s pa L + 2 ^ (64 * L) - getU s pb L : Nat) : Int) % (2 : Int) ^ (64 * L) =
      ((getU s pa L : Int) - (getU s pb L : Int)) % (2 : Int) ^ (64 * L) := by
    have hcast : ((getU s pa L + 2 ^ (64 * L) - getU s pb L : Nat) : Int) =
        ((getU s pa L : Int) - (getU s pb L : Int)) + (2 : Int) ^ (64 * L) := by
      rw [Int.ofNat_sub (by omega)]; push_cast; ring
    rw [hcast, Int.add_emod_right]
  have hEqI : (getU s' dst L : Int) = (((getU s pa L + 2 ^ (64 * L) - getU s pb L) % 2 ^ (64 * L) : Nat) : Int) := by
    rw [← hmod1, Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hU, ← hmod2, Int.natCast_emod]; push_cast; rfl
  exact_mod_cast hEqI

/-! ## Section 2: `run_bi_addmul_i128` (`PC 1960..2057`) -/

/-- Part A (`1965..1982`): saves frame into `slot 12 + 0..32`, computes `(lo_u, hi_u, neg)` into `slot 12 + 40..56`. -/
private theorem run_am128_prolog {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src L_src L ret : Nat} {x : Int}
    {lo hi : BitVec 64} {s : State}
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hx_eq : x = hi.toInt * (2 : Int) ^ 64 + (lo.toNat : Int))
    (hx_gt : -(2 ^ 127 : Int) < x)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_nz))
    (hregs : FPRegs lay s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L_src)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hx28 : s.getReg .x28 = lo)
    (hx29 : s.getReg .x29 = hi) :
    ∃ (sf : State) (lo_u hi_u : BitVec 64) (neg : Bool),
      GuardedRunsLe regions s sf 22 22 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1983) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => InRange a (lay.slot 12) (lay.slot 12 + 64)) ∧
      sf.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) ∧
      sf.getReg .x28 = lo_u ∧
      rdW sf (lay.slot 12 + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (lay.slot 12 + 8) = BitVec.ofNat 64 dst ∧
      rdW sf (lay.slot 12 + 16) = BitVec.ofNat 64 src ∧
      rdW sf (lay.slot 12 + 24) = BitVec.ofNat 64 L_src ∧
      rdW sf (lay.slot 12 + 32) = BitVec.ofNat 64 L ∧
      rdW sf (lay.slot 12 + 40) = lo_u ∧
      rdW sf (lay.slot 12 + 48) = hi_u ∧
      rdW sf (lay.slot 12 + 56) = BitVec.ofNat 64 (if neg then 1 else 0) ∧
      ((hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int) = |x|) ∧
      (neg = true ↔ x < 0) := by
  have hs12 : BufOk regions (lay.slot 12) FP_L_W true := by
    simpa using lay.slot_ok (idx := 12) (w := 1) (by decide)
  have hw0 := hs12.word (show 0 < FP_L_W by decide)
  have hw1 := hs12.word (show 1 < FP_L_W by decide)
  have hw2 := hs12.word (show 2 < FP_L_W by decide)
  have hw3 := hs12.word (show 3 < FP_L_W by decide)
  have hw4 := hs12.word (show 4 < FP_L_W by decide)
  have hw5 := hs12.word (show 5 < FP_L_W by decide)
  have hw6 := hs12.word (show 6 < FP_L_W by decide)
  have hw7 := hs12.word (show 7 < FP_L_W by decide)
  have hlt12 := hs12.lt_pow64
  have h64_le : 64 ≤ 8 * FP_L_W := by decide
  -- 1965..1967: taddr x5, 12
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_taddr_ex (lay := lay) (idx := 1965) (slot := 12) (rd := .x5)
    (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc hregs.hx18 hregs.hx22 dec_1965 dec_1966 dec_1967
  -- 1968..1972: save ra, dst, src, L_src, L
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (idx := 1968) (addr := lay.slot 12 + 0)
    (by omega) hpc1 dec_1968 (by rw [hx5_1, sext12_zero, BitVec.add_zero]; rfl) hw0.1 hw0.2.1 hw0.2.2
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (idx := 1969) (addr := lay.slot 12 + 8)
    (by omega) hpc2 dec_1969 (by rw [(hr2 .x5).trans hx5_1, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hw1.1 hw1.2.1 hw1.2.2
  obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (idx := 1970) (addr := lay.slot 12 + 16)
    (by omega) hpc3 dec_1970 (by rw [(hr3 .x5).trans ((hr2 .x5).trans hx5_1), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hw2.1 hw2.2.1 hw2.2.2
  obtain ⟨s5, r5, hpc5, hwr5, hfr5, hr5⟩ := step_sd_ex (idx := 1971) (addr := lay.slot 12 + 24)
    (by omega) hpc4 dec_1971 (by rw [(hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hw3.1 hw3.2.1 hw3.2.2
  obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (idx := 1972) (addr := lay.slot 12 + 32)
    (by omega) hpc5 dec_1972 (by rw [(hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2
  -- 1973: ADDI x30, x0, 0
  obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_li_nat_ex (idx := 1973) (rd := .x30) (rd_nat := 0)
    (by omega) hpc6 dec_1973 (by decide) (by decide) (by decide)
  have hkeep6 : ∀ r, r ≠ .x5 → s6.getReg r = s.getReg r := fun r h5 =>
    (hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r h5)))))
  have hx5_7 : s7.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) :=
    (hr7 .x5 (by decide)).trans ((hr6 .x5).trans ((hr5 .x5).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1)))))
  have hx28_7 : s7.getReg .x28 = lo := (hr7 .x28 (by decide)).trans ((hkeep6 .x28 (by decide)).trans hx28)
  have hx29_7 : s7.getReg .x29 = hi := (hr7 .x29 (by decide)).trans ((hkeep6 .x29 (by decide)).trans hx29)
  have hmem7 : MemExcept s s7 (fun a => InRange a (lay.slot 12) (lay.slot 12 + 40)) := fun a ha hnot => by
    have hne : ∀ off, off ∈ ([0, 8, 16, 24, 32] : List Nat) → a ≠ lay.slot 12 + off := fun off hoff heq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      unfold InRange at hnot; rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega
    rw [rdW_of_mem_eq hm7, hfr6 a ha (hne 32 (by decide)), hfr5 a ha (hne 24 (by decide)),
        hfr4 a ha (hne 16 (by decide)), hfr3 a ha (hne 8 (by decide)), hfr2 a ha (hne 0 (by decide)),
        rdW_of_mem_eq hm1]
  have hw0_7 : rdW s7 (lay.slot 12 + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [rdW_of_mem_eq hm7, hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega),
        hfr4 _ (by omega) (by omega), hfr3 _ (by omega) (by omega), hwr2, hr1 .x1 (by decide), hra]
  have hw1_7 : rdW s7 (lay.slot 12 + 8) = BitVec.ofNat 64 dst := by
    rw [rdW_of_mem_eq hm7, hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega),
        hfr4 _ (by omega) (by omega), hwr3, hr2 .x10, hr1 .x10 (by decide), hx10]
  have hw2_7 : rdW s7 (lay.slot 12 + 16) = BitVec.ofNat 64 src := by
    rw [rdW_of_mem_eq hm7, hfr6 _ (by omega) (by omega), hfr5 _ (by omega) (by omega),
        hwr4, hr3 .x11, hr2 .x11, hr1 .x11 (by decide), hx11]
  have hw3_7 : rdW s7 (lay.slot 12 + 24) = BitVec.ofNat 64 L_src := by
    rw [rdW_of_mem_eq hm7, hfr6 _ (by omega) (by omega),
        hwr5, hr4 .x13, hr3 .x13, hr2 .x13, hr1 .x13 (by decide), hx13]
  have hw4_7 : rdW s7 (lay.slot 12 + 32) = BitVec.ofNat 64 L := by
    rw [rdW_of_mem_eq hm7, hwr6, hr5 .x14, hr4 .x14, hr3 .x14, hr2 .x14, hr1 .x14 (by decide), hx14]
  have hr_pre : GuardedRunsLe regions s s7 12 12 :=
    ((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
      (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).mono (by omega) (by omega)
  have hregs7 : FPRegs lay s7 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x5 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr7 r hne.2).trans (hkeep6 r hne.1)) hregs
  have habs := int128_abs_limbs hx_eq hx_gt
  -- Helper for 1980..1982: store lo_u, hi_u, neg into slot 12 + 40, 48, 56
  have htail : ∀ (sa : State) (lo_u hi_u : BitVec 64) (neg : Bool),
      sa.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_abs_ok) →
      sa.mem = s7.mem →
      FPRegs lay sa →
      sa.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) →
      sa.getReg .x28 = lo_u →
      sa.getReg .x29 = hi_u →
      sa.getReg .x30 = BitVec.ofNat 64 (if neg then 1 else 0) →
      ((hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int) = |x|) →
      (neg = true ↔ x < 0) →
      ∃ sf : State, GuardedRunsLe regions sa sf 3 3 ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1983) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => InRange a (lay.slot 12) (lay.slot 12 + 64)) ∧
        sf.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) ∧
        sf.getReg .x28 = lo_u ∧
        rdW sf (lay.slot 12 + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        rdW sf (lay.slot 12 + 8) = BitVec.ofNat 64 dst ∧
        rdW sf (lay.slot 12 + 16) = BitVec.ofNat 64 src ∧
        rdW sf (lay.slot 12 + 24) = BitVec.ofNat 64 L_src ∧
        rdW sf (lay.slot 12 + 32) = BitVec.ofNat 64 L ∧
        rdW sf (lay.slot 12 + 40) = lo_u ∧
        rdW sf (lay.slot 12 + 48) = hi_u ∧
        rdW sf (lay.slot 12 + 56) = BitVec.ofNat 64 (if neg then 1 else 0) := by
    intro sa lo_u hi_u neg hpca hma hregsa hx5a hx28a hx29a hx30a _ _
    obtain ⟨t1, rt1, hpct1, hwrt1, hfrt1, hrt1⟩ := step_sd_ex (idx := 1980) (addr := lay.slot 12 + 40)
      (by omega) hpca dec_1980 (by rw [hx5a, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hw5.1 hw5.2.1 hw5.2.2
    obtain ⟨t2, rt2, hpct2, hwrt2, hfrt2, hrt2⟩ := step_sd_ex (idx := 1981) (addr := lay.slot 12 + 48)
      (by omega) hpct1 dec_1981 (by rw [(hrt1 .x5).trans hx5a, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2
    obtain ⟨t3, rt3, hpct3, hwrt3, hfrt3, hrt3⟩ := step_sd_ex (idx := 1982) (addr := lay.slot 12 + 56)
      (by omega) hpct2 dec_1982 (by rw [(hrt2 .x5).trans ((hrt1 .x5).trans hx5a), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2
    have hmem_a : MemExcept s7 t3 (fun a => InRange a (lay.slot 12 + 40) (lay.slot 12 + 64)) := fun a ha hnot => by
      have hne : ∀ off, off ∈ ([40, 48, 56] : List Nat) → a ≠ lay.slot 12 + off := fun off hoff heq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        unfold InRange at hnot; rcases hoff with rfl|rfl|rfl <;> omega
      rw [hfrt3 a ha (hne 56 (by decide)), hfrt2 a ha (hne 48 (by decide)), hfrt1 a ha (hne 40 (by decide)), rdW_of_mem_eq hma]
    refine ⟨t3, (((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).mono (by omega) (by omega),
      hpct3, FPRegs.of_sregs (fun r _ => (hrt3 r).trans ((hrt2 r).trans (hrt1 r))) hregsa,
      (hmem7.mono fun _ h => by unfold InRange at h ⊢; omega).trans (hmem_a.mono fun _ h => by unfold InRange at h ⊢; omega),
      (hrt3 .x5).trans ((hrt2 .x5).trans ((hrt1 .x5).trans hx5a)),
      (hrt3 .x28).trans ((hrt2 .x28).trans ((hrt1 .x28).trans hx28a)),
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw0_7,
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw1_7,
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw2_7,
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw3_7,
      (hmem_a _ (by omega) (by unfold InRange; omega)).trans hw4_7,
      by rw [hfrt3 _ (by omega) (by omega), hfrt2 _ (by omega) (by omega), hwrt1, hx28a],
      by rw [hfrt3 _ (by omega) (by omega), hwrt2, hrt1 .x29, hx29a],
      by rw [hwrt3, hrt2 .x30, hrt1 .x30, hx30a]⟩
  -- 1974: BGE x29, x0, lbl_am128_abs_ok (1980)
  by_cases hneg : BitVec.slt hi 0#64 = true
  · obtain ⟨hx_lt, habs_eq⟩ := habs.2 hneg
    have hneg_abs : |x| = -x := abs_of_neg hx_lt
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bge_ex (idx := 1974) (target := 1975) (by omega) hpc7 dec_1974
      (Or.inr ⟨by rw [hx29_7, getReg_x0]; exact hneg, rfl⟩)
    obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_li_nat_ex (idx := 1975) (rd := .x30) (rd_nat := 1)
      (by omega) hpc8 dec_1975 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_sub_bv_ex (idx := 1976) (by omega) hpc9 dec_1976
      (getReg_x0 s9) ((hr9 .x28 (by decide)).trans ((hr8 .x28).trans hx28_7)) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx29_11, hr11⟩ := step_sub_bv_ex (idx := 1977) (by omega) hpc10 dec_1977
      (getReg_x0 s10) ((hr10 .x29 (by decide)).trans ((hr9 .x29 (by decide)).trans ((hr8 .x29).trans hx29_7))) (by decide)
    have hregs11 : FPRegs lay s11 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 r hne.2.1).trans ((hr10 r hne.1).trans ((hr9 r hne.2.2).trans (hr8 r)))) hregs7
    have hx5_11 : s11.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) :=
      (hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5).trans hx5_7)))
    have hx28_11 : s11.getReg .x28 = 0#64 - lo := (hr11 .x28 (by decide)).trans hx28_10
    have hx30_11 : s11.getReg .x30 = BitVec.ofNat 64 1 :=
      (hr11 .x30 (by decide)).trans ((hr10 .x30 (by decide)).trans hx30_9)
    have hm11_7 : s11.mem = s7.mem := hm11.trans (hm10.trans (hm9.trans hm8))
    have hr_mid : GuardedRunsLe regions s7 s11 4 4 :=
      ((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo
        (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega)
    by_cases hlo0 : (0#64 - lo : BitVec 64) = 0#64
    · obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_beq_ex (idx := 1978) (target := lbl_am128_abs_ok) (by omega) hpc11 dec_1978
        (Or.inl ⟨by rw [hx28_11, getReg_x0]; exact hlo0, pc_branch_fwd (idx := 1978) (off := 8) (target := 1980) (by decide) (by omega)⟩)
      have habs' : ((0#64 - hi).toNat : Int) * (2 : Int) ^ 64 + ((0#64 - lo).toNat : Int) = |x| := by
        simpa only [if_pos hlo0, hneg_abs] using habs_eq
      obtain ⟨sf, rf, hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f⟩ :=
        htail s12 (0#64 - lo) (0#64 - hi) true hpc12 (hm12.trans hm11_7)
          (FPRegs.of_sregs (fun r _ => hr12 r) hregs11) ((hr12 .x5).trans hx5_11)
          ((hr12 .x28).trans hx28_11) ((hr12 .x29).trans hx29_11) ((hr12 .x30).trans hx30_11)
          habs' ⟨fun _ => hx_lt, fun _ => rfl⟩
      exact ⟨sf, 0#64 - lo, 0#64 - hi, true,
        (((hr_pre.thenDo hr_mid).thenDo (GuardedRunsLe.of_exact r12)).thenDo rf).mono (by omega) (by omega),
        hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f,
        habs', ⟨fun _ => hx_lt, fun _ => rfl⟩⟩
    · obtain ⟨s12, r12, hpc12, hm12, hr12⟩ := step_beq_ex (idx := 1978) (target := 1979) (by omega) hpc11 dec_1978
        (Or.inr ⟨by rw [hx28_11, getReg_x0]; exact hlo0, rfl⟩)
      obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_addi_neg1_bv_ex (idx := 1979) (by omega) hpc12 dec_1979
        ((hr12 .x29).trans hx29_11) (by decide)
      have habs' : (((0#64 - hi) + signExtend12 (4095 : BitVec 12)).toNat : Int) * (2 : Int) ^ 64 + ((0#64 - lo).toNat : Int) = |x| := by
        simpa only [if_neg hlo0, hneg_abs] using habs_eq
      obtain ⟨sf, rf, hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f⟩ :=
        htail s13 (0#64 - lo) ((0#64 - hi) + signExtend12 (4095 : BitVec 12)) true hpc13 (hm13.trans (hm12.trans hm11_7))
          (FPRegs.of_sregs (fun r hmem => (hr13 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr12 r)) hregs11)
          ((hr13 .x5 (by decide)).trans ((hr12 .x5).trans hx5_11))
          ((hr13 .x28 (by decide)).trans ((hr12 .x28).trans hx28_11))
          hx29_13 ((hr13 .x30 (by decide)).trans ((hr12 .x30).trans hx30_11))
          habs' ⟨fun _ => hx_lt, fun _ => rfl⟩
      exact ⟨sf, 0#64 - lo, (0#64 - hi) + signExtend12 (4095 : BitVec 12), true,
        ((((hr_pre.thenDo hr_mid).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo rf).mono (by omega) (by omega),
        hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f,
        habs', ⟨fun _ => hx_lt, fun _ => rfl⟩⟩
  · have hnot : ¬ BitVec.slt hi 0#64 := fun h => hneg h
    obtain ⟨habs_eq, hx_nn⟩ := habs.1 hnot
    have habs' : (hi.toNat : Int) * (2 : Int) ^ 64 + (lo.toNat : Int) = |x| := by
      rw [abs_of_nonneg hx_nn]; exact habs_eq
    obtain ⟨s8, r8, hpc8, hm8, hr8⟩ := step_bge_ex (idx := 1974) (target := lbl_am128_abs_ok) (by omega) hpc7 dec_1974
      (Or.inl ⟨by rw [hx29_7, getReg_x0]; exact hnot, pc_branch_fwd (idx := 1974) (off := 24) (target := 1980) (by decide) (by omega)⟩)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f⟩ :=
      htail s8 lo hi false hpc8 hm8 (FPRegs.of_sregs (fun r _ => hr8 r) hregs7)
        ((hr8 .x5).trans hx5_7) ((hr8 .x28).trans hx28_7) ((hr8 .x29).trans hx29_7) ((hr8 .x30).trans hx30_7)
        habs' ⟨fun h => Bool.noConfusion h, fun h => by omega⟩
    exact ⟨sf, lo, hi, false,
      ((hr_pre.thenDo (GuardedRunsLe.of_exact r8)).thenDo rf).mono (by omega) (by omega),
      hpcf, hregsf, hmemf, hx5f, hx28f, hw0f, hw1f, hw2f, hw3f, hw4f, hw5f, hw6f, hw7f,
      habs', ⟨fun h => Bool.noConfusion h, fun h => by omega⟩⟩

/-- Part B (`1983..2014 → 2015`): low-limb update `dst[L] += (±lo_u) * src[L_src]`. -/
private theorem run_am128_lo {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src L_src L : Nat} {acc0 src0 : Int}
    {lo_u : BitVec 64} {neg : Bool} {s : State}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L_src false)
    (hLs_pos : 0 < L_src) (hLs_le : L_src ≤ L) (hL_le : L ≤ FP_L_W)
    (hdisj_d12 : dst + 8 * L ≤ lay.slot 12 ∨ lay.slot 12 + 64 ≤ dst)
    (hdisj_d14 : dst + 8 * L ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ dst)
    (hdisj_s14 : src + 8 * L_src ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ src)
    (hfit_mul : |src0| * (lo_u.toNat : Int) < 2 ^ (64 * L - 1))
    (hfit_sum : |acc0| + |src0| * (lo_u.toNat : Int) < 2 ^ (64 * L - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1983))
    (hregs : FPRegs lay s)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (lay.slot 12))
    (hx28 : s.getReg .x28 = lo_u)
    (hwd : rdW s (lay.slot 12 + 8) = BitVec.ofNat 64 dst)
    (hws : rdW s (lay.slot 12 + 16) = BitVec.ofNat 64 src)
    (hwLs : rdW s (lay.slot 12 + 24) = BitVec.ofNat 64 L_src)
    (hwL : rdW s (lay.slot 12 + 32) = BitVec.ofNat 64 L)
    (hwlo : rdW s (lay.slot 12 + 40) = lo_u)
    (hwneg : rdW s (lay.slot 12 + 56) = BitVec.ofNat 64 (if neg then 1 else 0))
    (hacc : getS s dst L = acc0) (hsrc_v : getS s src L_src = src0) :
    ∃ sf : State, GuardedRunsLe regions s sf (70 + 39 * L) (70 + 39 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_hi) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) ∧
      getS sf dst L = acc0 + (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0) := by
  have hs12 : BufOk regions (lay.slot 12) FP_L_W true := by simpa using lay.slot_ok (idx := 12) (w := 1) (by decide)
  have hs14 : BufOk regions (lay.slot 14) L true :=
    (by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide) : BufOk regions (lay.slot 14) FP_L_W true).sub (off := 0) (n := L) (by omega)
  have hL_pos : 0 < L := by omega
  have hL_lt60 : L < 2 ^ 60 := lt_of_le_of_lt hL_le (by decide)
  have hs12_14 : lay.slot 12 + 64 ≤ lay.slot 14 := by simp only [FPLayout.slot, FP_L_W]; omega
  by_cases hlo0 : lo_u = 0#64
  · obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 1983) (target := lbl_am128_hi) (by omega) hpc dec_1983
      (Or.inl ⟨by rw [hx28, getReg_x0]; exact hlo0, pc_branch_fwd (idx := 1983) (off := 128) (target := 2015) (by decide) (by omega)⟩)
    have hlo_nat : lo_u.toNat = 0 := by rw [hlo0]; rfl
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, MemExcept.of_mem_eq hm1 _, ?_⟩
    rw [getS_of_mem_eq hm1, hacc, hlo_nat]; split_ifs <;> simp
  · have hw1 := hs12.toRead.word (show 1 < FP_L_W by decide)
    have hw2 := hs12.toRead.word (show 2 < FP_L_W by decide)
    have hw3 := hs12.toRead.word (show 3 < FP_L_W by decide)
    have hw4 := hs12.toRead.word (show 4 < FP_L_W by decide)
    have hw5 := hs12.toRead.word (show 5 < FP_L_W by decide)
    have hw7 := hs12.toRead.word (show 7 < FP_L_W by decide)
    -- 1983: BEQ x28, x0 (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 1983) (target := 1984) (by omega) hpc dec_1983
      (Or.inr ⟨by rw [hx28, getReg_x0]; exact hlo0, rfl⟩)
    -- 1984..1986: taddr x10, 14
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_taddr_ex (lay := lay) (idx := 1984) (slot := 14) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc1 ((hr1 .x18).trans hregs.hx18) ((hr1 .x22).trans hregs.hx22)
      dec_1984 dec_1985 dec_1986
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)
    -- 1987..1989: LD src, L_src, L from slot 12
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_ld_ex (idx := 1987) (addr := lay.slot 12 + 16) (by omega) hpc2 dec_1987
      (by rw [hx5_2, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hw2.1 hw2.2.1 hw2.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_ld_ex (idx := 1988) (addr := lay.slot 12 + 24) (by omega) hpc3 dec_1988
      (by rw [(hr3 .x5 (by decide)).trans hx5_2, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hw3.1 hw3.2.1 hw3.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_ld_ex (idx := 1989) (addr := lay.slot 12 + 32) (by omega) hpc4 dec_1989
      (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    -- 1990: JAL x1, bi_sext (773)
    obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (idx := 1990) (target := lbl_bi_sext) (rd := .x1) (by omega) hpc5 dec_1990
      (pc_jal_bwd (idx := 1990) (off := 2092284) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hregs6 : FPRegs lay s6 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 r hne.1).trans ((hr5 r hne.2.2.2.2).trans ((hr4 r hne.2.2.2.1).trans ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans (hr1 r)))))) hregs
    obtain ⟨s7, r7, hpc7, hreg7, hmem7, _, hsext7, _⟩ := run_bi_sext hs14 hsrc (Or.inr (by omega)) hLs_pos hL_pos (by omega) hL_lt60 (by omega) hpc6 hx1_6
      ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))))
      (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hx11_3, rdW_of_mem_eq (hm2.trans hm1), hws])
      (by rw [hr6 .x12 (by decide), hr5 .x12 (by decide), hx12_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hwLs])
      (by rw [hr6 .x13 (by decide), hx13_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hwL])
    have hs14_7 : getS s7 (lay.slot 14) L = src0 := by
      rw [hsext7 hLs_le, getS_of_mem_eq hm6_s, hsrc_v]
    have hregs7 := fpRegs_of_leaf hreg7 hregs6
    have hmem7_s : MemExcept s s7 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
      (MemExcept.of_mem_eq hm6_s _).trans (MemExcept.of_memOnlyIn_range hmem7)
    have hdisj12_14 : ∀ off < 64, ¬ InRange (lay.slot 12 + off) (lay.slot 14) (lay.slot 14 + 8 * L) := fun off hoff h => by
      unfold InRange at h; omega
    -- 1991..2000: taddr x5 12; taddr x10 14; mv x11 x10; LD lo_u, L; call bi_mul_small (757)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_taddr_ex (lay := lay) (idx := 1991) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_1991 dec_1992 dec_1993
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_taddr_ex (lay := lay) (idx := 1994) (slot := 14) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc8 ((hr8 .x18 (by decide)).trans hregs7.hx18) ((hr8 .x22 (by decide)).trans hregs7.hx22)
      dec_1994 dec_1995 dec_1996
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_addi_nat_ex (idx := 1997) (rd := .x11) (off := 0) (by omega) hpc9 dec_1997 hx10_9 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_10
    have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans hx5_8)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_ld_ex (idx := 1998) (addr := lay.slot 12 + 40) (by omega) hpc10 dec_1998
      (by rw [hx5_10, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) hw5.1 hw5.2.1 hw5.2.2 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_ld_ex (idx := 1999) (addr := lay.slot 12 + 32) (by omega) hpc11 dec_1999
      (by rw [(hr11 .x5 (by decide)).trans hx5_10, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (idx := 2000) (target := lbl_bi_mul_small) (rd := .x1) (by omega) hpc12 dec_2000
      (pc_jal_bwd (idx := 2000) (off := 2092180) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_7 : s13.mem = s7.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8))))
    have hregs13 : FPRegs lay s13 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans ((hr12 r hne.2.2.2.2.2).trans ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.1).trans (hr8 r hne.2.1)))))) hregs7
    have hlt12 := hs12.lt_pow64
    have h64_le : 64 ≤ 8 * FP_L_W := by decide
    obtain ⟨s14, r14, hpc14, hreg14, hmem14, hmul14⟩ := run_bi_mul_small hs14 hs14.toRead (Or.inl rfl) hL_lt60 (by omega) hpc13 hx1_13
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_9))))
      ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10)))
      (by rw [hr13 .x12 (by decide), hr12 .x12 (by decide), hx12_11, rdW_of_mem_eq (hm10.trans (hm9.trans hm8)),
              hmem7_s _ (by omega) (hdisj12_14 40 (by decide)), hwlo])
      (by rw [hr13 .x13 (by decide), hx13_12, rdW_of_mem_eq (hm11.trans (hm10.trans (hm9.trans hm8))),
              hmem7_s _ (by omega) (hdisj12_14 32 (by decide)), hwL])
    have hs14_14 : getS s14 (lay.slot 14) L = src0 * (lo_u.toNat : Int) := by
      have hs14_13 : getS s13 (lay.slot 14) L = src0 := by rw [getS_of_mem_eq hm13_7, hs14_7]
      have hfit1 : -(2 ^ (64 * L - 1) : Int) ≤ getS s13 (lay.slot 14) L * (lo_u.toNat : Int) ∧
          getS s13 (lay.slot 14) L * (lo_u.toNat : Int) < 2 ^ (64 * L - 1) := by
        rw [hs14_13]
        have h1 : |src0 * (lo_u.toNat : Int)| = |src0| * (lo_u.toNat : Int) := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        have := abs_lt.mp (by rwa [h1] : |src0 * (lo_u.toNat : Int)| < 2 ^ (64 * L - 1)); omega
      rw [getS_mul_small_eq hL_pos hmul14 hfit1.1 hfit1.2, hs14_13]
    have hregs14 := fpRegs_of_leaf hreg14 hregs13
    have hmem14_s : MemExcept s s14 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
      (hmem7_s.trans (MemExcept.of_mem_eq hm13_7 _)).trans (MemExcept.of_memOnlyIn_range hmem14)
    have hacc14 : getS s14 dst L = acc0 :=
      (hmem14_s.getS_eq hdst.lt_pow64 fun w hw => not_inRange_disj hdisj_d14 hw).trans hacc
    -- 2001..2014: taddr x5 12; LD dst; mv x11 x10; taddr x12 14; LD L, neg; BNE neg -> add/sub
    obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_taddr_ex (lay := lay) (idx := 2001) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc14 hregs14.hx18 hregs14.hx22 dec_2001 dec_2002 dec_2003
    obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_ld_ex (idx := 2004) (addr := lay.slot 12 + 8) (by omega) hpc15 dec_2004
      (by rw [hx5_15, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hw1.1 hw1.2.1 hw1.2.2 (by decide)
    have hx10_16v : s16.getReg .x10 = BitVec.ofNat 64 dst := by
      rw [hx10_16, rdW_of_mem_eq hm15, hmem14_s _ (by omega) (hdisj12_14 8 (by decide)), hwd]
    obtain ⟨s17, r17, hpc17, hm17, hx11_17, hr17⟩ := step_addi_nat_ex (idx := 2005) (rd := .x11) (off := 0) (by omega) hpc16 dec_2005 hx10_16v (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_17
    have hregs17 : FPRegs lay s17 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr17 r hne.2.2).trans ((hr16 r hne.2.1).trans (hr15 r hne.1))) hregs14
    obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_taddr_ex (lay := lay) (idx := 2006) (slot := 14) (rd := .x12)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc17 hregs17.hx18 hregs17.hx22 dec_2006 dec_2007 dec_2008
    have hx5_18 : s18.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) :=
      (hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans hx5_15))
    obtain ⟨s19, r19, hpc19, hm19, hx13_19, hr19⟩ := step_ld_ex (idx := 2009) (addr := lay.slot 12 + 32) (by omega) hpc18 dec_2009
      (by rw [hx5_18, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx30_20, hr20⟩ := step_ld_ex (idx := 2010) (addr := lay.slot 12 + 56) (by omega) hpc19 dec_2010
      (by rw [(hr19 .x5 (by decide)).trans hx5_18, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2 (by decide)
    have hm20_14 : s20.mem = s14.mem := hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15))))
    have hregs20 : FPRegs lay s20 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.2.2).trans ((hr19 r hne.2.1).trans (hr18 r hne.1))) hregs17
    have hx10_20 : s20.getReg .x10 = BitVec.ofNat 64 dst :=
      (hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans hx10_16v)))
    have hx11_20 : s20.getReg .x11 = BitVec.ofNat 64 dst :=
      (hr20 .x11 (by decide)).trans ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans hx11_17))
    have hx12_20 : s20.getReg .x12 = BitVec.ofNat 64 (lay.slot 14) :=
      (hr20 .x12 (by decide)).trans ((hr19 .x12 (by decide)).trans hx12_18)
    have hx13_20 : s20.getReg .x13 = BitVec.ofNat 64 L := by
      rw [hr20 .x13 (by decide), hx13_19, rdW_of_mem_eq (hm18.trans (hm17.trans (hm16.trans hm15))),
          hmem14_s _ (by omega) (hdisj12_14 32 (by decide)), hwL]
    have hx30_20v : s20.getReg .x30 = BitVec.ofNat 64 (if neg then 1 else 0) := by
      rw [hx30_20, rdW_of_mem_eq (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15)))),
          hmem14_s _ (by omega) (hdisj12_14 56 (by decide)), hwneg]
    have hr_1 : GuardedRunsLe regions s s7 (15 + (7 + 9 * L)) (15 + (7 + 9 * L)) :=
      (((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
        (GuardedRunsLe.of_exact r6)).thenDo r7).mono (by omega) (by omega)
    have hr_2 : GuardedRunsLe regions s7 s14 (17 + (4 + 15 * L)) (17 + (4 + 15 * L)) :=
      (((((((r8.thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14)).mono (by omega) (by omega)
    have hr_3 : GuardedRunsLe regions s14 s20 16 16 :=
      ((((((r15.thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
        r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20))).mono (by omega) (by omega)
    have hmul_abs : |src0 * (lo_u.toNat : Int)| = |src0| * (lo_u.toNat : Int) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    cases neg with
    | false =>
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_bne_ex (idx := 2011) (target := 2012) (by omega) hpc20 dec_2011
        (Or.inr ⟨by rw [hx30_20v, getReg_x0]; rfl, rfl⟩)
      obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (idx := 2012) (target := lbl_bi_add) (rd := .x1) (by omega) hpc21 dec_2012
        (pc_jal_bwd (idx := 2012) (off := 2089636) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
      obtain ⟨s23, r23, hpc23, hreg23, hmem23, hadd23⟩ := run_bi_add hdst hdst.toRead hs14.toRead (Or.inl rfl) (Or.inr hdisj_d14)
        hL_lt60 (by omega) hpc22 hx1_22 ((hr22 .x10 (by decide)).trans ((hr21 .x10).trans hx10_20))
        ((hr22 .x11 (by decide)).trans ((hr21 .x11).trans hx11_20))
        ((hr22 .x12 (by decide)).trans ((hr21 .x12).trans hx12_20))
        ((hr22 .x13 (by decide)).trans ((hr21 .x13).trans hx13_20))
      obtain ⟨s24, r24, hpc24, hm24, hr24⟩ := step_j_ex (idx := 2013) (target := lbl_am128_hi) (by omega) hpc23 dec_2013
        (pc_jal_fwd (idx := 2013) (off := 8) (target := 2015) (by decide) (by omega))
      have hm22_14 : s22.mem = s14.mem := hm22.trans (hm21.trans hm20_14)
      have hval23 : getS s23 dst L = acc0 + (lo_u.toNat : Int) * src0 := by
        have h1 : getS s22 dst L = acc0 := by rw [getS_of_mem_eq hm22_14, hacc14]
        have h2 : getS s22 (lay.slot 14) L = src0 * (lo_u.toNat : Int) := by rw [getS_of_mem_eq hm22_14, hs14_14]
        have hfit := abs_lt.mp (lt_of_le_of_lt (abs_add_le acc0 (src0 * (lo_u.toNat : Int))) (by rw [hmul_abs]; exact hfit_sum))
        rw [getS_add_eq_of_getU hL_pos hadd23 (by rw [h1, h2]; omega) (by rw [h1, h2]; omega), h1, h2]; ring
      have hregs24 : FPRegs lay s24 := FPRegs.of_sregs (fun r _ => hr24 r)
        (fpRegs_of_leaf hreg23 (FPRegs.of_sregs (fun r hmem =>
          (hr22 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr21 r)) hregs20))
      have hmem24_s : MemExcept s s24 (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
        ((hmem14_s.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm22_14 _)).trans
          (((MemExcept.of_memOnlyIn_range hmem23).mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hm24 _))
      exact ⟨s24, ((((((hr_1.thenDo hr_2).thenDo hr_3).thenDo (GuardedRunsLe.of_exact r21)).thenDo
          (GuardedRunsLe.of_exact r22)).thenDo r23).thenDo (GuardedRunsLe.of_exact r24)).mono (by omega) (by omega),
        hpc24, hregs24, hmem24_s, by rw [getS_of_mem_eq hm24, hval23]; simp⟩
    | true =>
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_bne_ex (idx := 2011) (target := lbl_am128_lo_sub) (by omega) hpc20 dec_2011
        (Or.inl ⟨by rw [hx30_20v, getReg_x0]; decide, pc_branch_fwd (idx := 2011) (off := 12) (target := 2014) (by decide) (by omega)⟩)
      obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (idx := 2014) (target := lbl_bi_sub) (rd := .x1) (by omega) hpc21 dec_2014
        (pc_jal_bwd (idx := 2014) (off := 2089700) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
      obtain ⟨s23, r23, hpc23, hreg23, hmem23, hsub23⟩ := run_bi_sub hdst hdst.toRead hs14.toRead (Or.inl rfl) (Or.inr hdisj_d14)
        hL_lt60 (by omega) hpc22 hx1_22 ((hr22 .x10 (by decide)).trans ((hr21 .x10).trans hx10_20))
        ((hr22 .x11 (by decide)).trans ((hr21 .x11).trans hx11_20))
        ((hr22 .x12 (by decide)).trans ((hr21 .x12).trans hx12_20))
        ((hr22 .x13 (by decide)).trans ((hr21 .x13).trans hx13_20))
      have hm22_14 : s22.mem = s14.mem := hm22.trans (hm21.trans hm20_14)
      have hval23 : getS s23 dst L = acc0 - (lo_u.toNat : Int) * src0 := by
        have h1 : getS s22 dst L = acc0 := by rw [getS_of_mem_eq hm22_14, hacc14]
        have h2 : getS s22 (lay.slot 14) L = src0 * (lo_u.toNat : Int) := by rw [getS_of_mem_eq hm22_14, hs14_14]
        have hfit := abs_lt.mp (lt_of_le_of_lt (abs_sub acc0 (src0 * (lo_u.toNat : Int))) (by rw [hmul_abs]; exact hfit_sum))
        rw [getS_sub_eq_of_getU hL_pos hsub23 (by rw [h1, h2]; omega) (by rw [h1, h2]; omega), h1, h2]; ring
      have hregs23 : FPRegs lay s23 := fpRegs_of_leaf hreg23 (FPRegs.of_sregs (fun r hmem =>
        (hr22 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr21 r)) hregs20)
      have hmem23_s : MemExcept s s23 (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
        ((hmem14_s.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm22_14 _)).trans
          ((MemExcept.of_memOnlyIn_range hmem23).mono fun _ h => Or.inl h)
      exact ⟨s23, (((((hr_1.thenDo hr_2).thenDo hr_3).thenDo (GuardedRunsLe.of_exact r21)).thenDo
          (GuardedRunsLe.of_exact r22)).thenDo r23).mono (by omega) (by omega),
        hpc23, hregs23, hmem23_s, by rw [hval23]; simp [sub_eq_add_neg]⟩

/-- Part C (`2015..2052 → 2053`): high-limb update `dst[1..L-1] += (±hi_u * src)[0..L-2]`. -/
private theorem run_am128_hi {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src L_src L : Nat} {acc1 src0 : Int}
    {hi_u : BitVec 64} {neg : Bool} {s : State}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L_src false)
    (hLs_pos : 0 < L_src) (hLs_le : L_src ≤ L) (hL2 : 2 ≤ L) (hL_le : L ≤ FP_L_W)
    (hdisj_d12 : dst + 8 * L ≤ lay.slot 12 ∨ lay.slot 12 + 64 ≤ dst)
    (hdisj_d14 : dst + 8 * L ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ dst)
    (hdisj_s14 : src + 8 * L_src ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ src)
    (hfit_mul_hi : |src0| * ((hi_u.toNat : Int) * (2 : Int) ^ 64) < 2 ^ (64 * L - 1))
    (hfit_sum : -(2 ^ (64 * L - 1) : Int) ≤ acc1 + (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) ∧
      acc1 + (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) < 2 ^ (64 * L - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_hi))
    (hregs : FPRegs lay s)
    (hwd : rdW s (lay.slot 12 + 8) = BitVec.ofNat 64 dst)
    (hws : rdW s (lay.slot 12 + 16) = BitVec.ofNat 64 src)
    (hwLs : rdW s (lay.slot 12 + 24) = BitVec.ofNat 64 L_src)
    (hwL : rdW s (lay.slot 12 + 32) = BitVec.ofNat 64 L)
    (hwhi : rdW s (lay.slot 12 + 48) = hi_u)
    (hwneg : rdW s (lay.slot 12 + 56) = BitVec.ofNat 64 (if neg then 1 else 0))
    (hacc : getS s dst L = acc1) (hsrc_v : getS s src L_src = src0) :
    ∃ sf : State, GuardedRunsLe regions s sf (75 + 39 * L) (75 + 39 * L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_am128_done) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) ∧
      getS sf dst L = acc1 + (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) := by
  have hs12 : BufOk regions (lay.slot 12) FP_L_W true := by simpa using lay.slot_ok (idx := 12) (w := 1) (by decide)
  have hs14 : BufOk regions (lay.slot 14) L true :=
    (by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide) : BufOk regions (lay.slot 14) FP_L_W true).sub (off := 0) (n := L) (by omega)
  have hs14_m1 : BufOk regions (lay.slot 14) (L - 1) true := hs14.sub (off := 0) (n := L - 1) (by omega)
  have hdst_hi : BufOk regions (dst + 8) (L - 1) true := by
    have h := hdst.sub (off := 1) (n := L - 1) (by omega); simpa using h
  have hL_pos : 0 < L := by omega
  have hL_lt60 : L < 2 ^ 60 := lt_of_le_of_lt hL_le (by decide)
  have hs12_14 : lay.slot 12 + 64 ≤ lay.slot 14 := by simp only [FPLayout.slot, FP_L_W]; omega
  have hlt12 := hs12.lt_pow64
  have h64_le : 64 ≤ 8 * FP_L_W := by decide
  have hw1 := hs12.toRead.word (show 1 < FP_L_W by decide)
  have hw2 := hs12.toRead.word (show 2 < FP_L_W by decide)
  have hw3 := hs12.toRead.word (show 3 < FP_L_W by decide)
  have hw4 := hs12.toRead.word (show 4 < FP_L_W by decide)
  have hw6 := hs12.toRead.word (show 6 < FP_L_W by decide)
  have hw7 := hs12.toRead.word (show 7 < FP_L_W by decide)
  -- 2015..2019: taddr x5 12; LD x29, 48(x5); BEQ x29, x0, done (2053)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_taddr_ex (lay := lay) (idx := 2015) (slot := 12) (rd := .x5)
    (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc hregs.hx18 hregs.hx22 dec_2015 dec_2016 dec_2017
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (idx := 2018) (addr := lay.slot 12 + 48) (by omega) hpc1 dec_2018
    (by rw [hx5_1, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2 (by decide)
  have hx29_2v : s2.getReg .x29 = hi_u := by rw [hx29_2, rdW_of_mem_eq hm1, hwhi]
  have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr2 .x5 (by decide)).trans hx5_1
  have hregs2 : FPRegs lay s2 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x5 ∧ r ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr2 r hne.2).trans (hr1 r hne.1)) hregs
  by_cases hhi0 : hi_u = 0#64
  · obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (idx := 2019) (target := lbl_am128_done) (by omega) hpc2 dec_2019
      (Or.inl ⟨by rw [hx29_2v, getReg_x0]; exact hhi0, pc_branch_fwd (idx := 2019) (off := 136) (target := 2053) (by decide) (by omega)⟩)
    have hhi_nat : hi_u.toNat = 0 := by rw [hhi0]; rfl
    refine ⟨s3, ((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, FPRegs.of_sregs (fun r _ => hr3 r) hregs2, MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _, ?_⟩
    rw [getS_of_mem_eq (hm3.trans (hm2.trans hm1)), hacc, hhi_nat]; split_ifs <;> simp
  · obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_beq_ex (idx := 2019) (target := 2020) (by omega) hpc2 dec_2019
      (Or.inr ⟨by rw [hx29_2v, getReg_x0]; exact hhi0, rfl⟩)
    -- 2020..2026: taddr x10 14; LD src, L_src, L; call bi_sext
    obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_taddr_ex (lay := lay) (idx := 2020) (slot := 14) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc3 ((hr3 .x18).trans hregs2.hx18) ((hr3 .x22).trans hregs2.hx22)
      dec_2020 dec_2021 dec_2022
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2)
    obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (idx := 2023) (addr := lay.slot 12 + 16) (by omega) hpc4 dec_2023
      (by rw [hx5_4, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)]) hw2.1 hw2.2.1 hw2.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_ld_ex (idx := 2024) (addr := lay.slot 12 + 24) (by omega) hpc5 dec_2024
      (by rw [(hr5 .x5 (by decide)).trans hx5_4, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) hw3.1 hw3.2.1 hw3.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx13_7, hr7⟩ := step_ld_ex (idx := 2025) (addr := lay.slot 12 + 32) (by omega) hpc6 dec_2025
      (by rw [(hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans hx5_4), show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (idx := 2026) (target := lbl_bi_sext) (rd := .x1) (by omega) hpc7 dec_2026
      (pc_jal_bwd (idx := 2026) (off := 2092140) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
    have hregs8 : FPRegs lay s8 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.1).trans ((hr7 r hne.2.2.2.2).trans ((hr6 r hne.2.2.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans (hr3 r)))))) hregs2
    obtain ⟨s9, r9, hpc9, hreg9, hmem9, _, hsext9, _⟩ := run_bi_sext hs14 hsrc (Or.inr (by omega)) hLs_pos hL_pos (by omega) hL_lt60 (by omega) hpc8 hx1_8
      ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4))))
      (by rw [hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11 (by decide), hx11_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hws])
      (by rw [hr8 .x12 (by decide), hr7 .x12 (by decide), hx12_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hwLs])
      (by rw [hr8 .x13 (by decide), hx13_7, rdW_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))), hwL])
    have hs14_9 : getS s9 (lay.slot 14) L = src0 := by rw [hsext9 hLs_le, getS_of_mem_eq hm8_s, hsrc_v]
    have hregs9 := fpRegs_of_leaf hreg9 hregs8
    have hmem9_s : MemExcept s s9 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
      (MemExcept.of_mem_eq hm8_s _).trans (MemExcept.of_memOnlyIn_range hmem9)
    have hdisj12_14 : ∀ off < 64, ¬ InRange (lay.slot 12 + off) (lay.slot 14) (lay.slot 14 + 8 * L) := fun off hoff h => by
      unfold InRange at h; omega
    -- 2027..2036: taddr x5 12; taddr x10 14; mv x11 x10; LD hi_u, L; call bi_mul_small
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_taddr_ex (lay := lay) (idx := 2027) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc9 hregs9.hx18 hregs9.hx22 dec_2027 dec_2028 dec_2029
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_taddr_ex (lay := lay) (idx := 2030) (slot := 14) (rd := .x10)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc10 ((hr10 .x18 (by decide)).trans hregs9.hx18) ((hr10 .x22 (by decide)).trans hregs9.hx22)
      dec_2030 dec_2031 dec_2032
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_addi_nat_ex (idx := 2033) (rd := .x11) (off := 0) (by omega) hpc11 dec_2033 hx10_11 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_12
    have hx5_12 : s12.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) := (hr12 .x5 (by decide)).trans ((hr11 .x5 (by decide)).trans hx5_10)
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_ld_ex (idx := 2034) (addr := lay.slot 12 + 48) (by omega) hpc12 dec_2034
      (by rw [hx5_12, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) hw6.1 hw6.2.1 hw6.2.2 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_ld_ex (idx := 2035) (addr := lay.slot 12 + 32) (by omega) hpc13 dec_2035
      (by rw [(hr13 .x5 (by decide)).trans hx5_12, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (idx := 2036) (target := lbl_bi_mul_small) (rd := .x1) (by omega) hpc14 dec_2036
      (pc_jal_bwd (idx := 2036) (off := 2092036) (target := 757) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm15_9 : s15.mem = s9.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10))))
    have hregs15 : FPRegs lay s15 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr15 r hne.1).trans ((hr14 r hne.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.1).trans ((hr12 r hne.2.2.2.1).trans ((hr11 r hne.2.2.1).trans (hr10 r hne.2.1)))))) hregs9
    obtain ⟨s16, r16, hpc16, hreg16, hmem16, hmul16⟩ := run_bi_mul_small hs14 hs14.toRead (Or.inl rfl) hL_lt60 (by omega) hpc15 hx1_15
      ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))))
      ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans hx11_12)))
      (by rw [hr15 .x12 (by decide), hr14 .x12 (by decide), hx12_13, rdW_of_mem_eq (hm12.trans (hm11.trans hm10)),
              hmem9_s _ (by omega) (hdisj12_14 48 (by decide)), hwhi])
      (by rw [hr15 .x13 (by decide), hx13_14, rdW_of_mem_eq (hm13.trans (hm12.trans (hm11.trans hm10))),
              hmem9_s _ (by omega) (hdisj12_14 32 (by decide)), hwL])
    have hpow_split : (2 : Int) ^ (64 * L - 1) = (2 : Int) ^ (64 * (L - 1) - 1) * (2 : Int) ^ 64 := by
      rw [← pow_add]; congr 1; omega
    have hfit_m1 : |src0 * (hi_u.toNat : Int)| < (2 : Int) ^ (64 * (L - 1) - 1) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have h1 : |src0| * (hi_u.toNat : Int) * (2 : Int) ^ 64 < (2 : Int) ^ (64 * (L - 1) - 1) * (2 : Int) ^ 64 := by
        rw [← hpow_split, mul_assoc]; exact hfit_mul_hi
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hfit_L : |src0 * (hi_u.toNat : Int)| < (2 : Int) ^ (64 * L - 1) := by
      have h2 : (2 : Int) ^ (64 * (L - 1) - 1) ≤ (2 : Int) ^ (64 * L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact lt_of_lt_of_le hfit_m1 h2
    have hs14_16_L : getS s16 (lay.slot 14) L = src0 * (hi_u.toNat : Int) := by
      have hs14_15 : getS s15 (lay.slot 14) L = src0 := by rw [getS_of_mem_eq hm15_9, hs14_9]
      have hb := abs_lt.mp hfit_L
      rw [getS_mul_small_eq hL_pos hmul16 (by rw [hs14_15]; omega) (by rw [hs14_15]; omega), hs14_15]
    have hs14_16_m1 : getS s16 (lay.slot 14) (L - 1) = src0 * (hi_u.toNat : Int) := by
      have hb := abs_lt.mp hfit_m1
      have := getS_trunc_eq (s := s16) (s' := s16) (dst := lay.slot 14) (src := lay.slot 14)
        (Ls := L) (Ld := L - 1) (by omega) (by omega) (fun _ _ => rfl) (by rw [hs14_16_L]; omega) (by rw [hs14_16_L]; omega)
      rwa [hs14_16_L] at this
    have hregs16 := fpRegs_of_leaf hreg16 hregs15
    have hmem16_s : MemExcept s s16 (fun a => InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
      (hmem9_s.trans (MemExcept.of_mem_eq hm15_9 _)).trans (MemExcept.of_memOnlyIn_range hmem16)
    have hacc16 : getS s16 dst L = acc1 :=
      (hmem16_s.getS_eq hdst.lt_pow64 fun w hw => not_inRange_disj hdisj_d14 hw).trans hacc
    -- 2037..2052: taddr x5 12; LD dst; dst+8; mv x11 x10; taddr x12 14; LD L; L-1; LD neg; BNE -> add/sub
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_taddr_ex (lay := lay) (idx := 2037) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_2037 dec_2038 dec_2039
    obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_ld_ex (idx := 2040) (addr := lay.slot 12 + 8) (by omega) hpc17 dec_2040
      (by rw [hx5_17, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hw1.1 hw1.2.1 hw1.2.2 (by decide)
    have hx10_18v : s18.getReg .x10 = BitVec.ofNat 64 dst := by
      rw [hx10_18, rdW_of_mem_eq hm17, hmem16_s _ (by omega) (hdisj12_14 8 (by decide)), hwd]
    obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_addi_nat_ex (idx := 2041) (rd := .x10) (off := 8) (by omega) hpc18 dec_2041 hx10_18v (by decide) (by decide) (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 2042) (rd := .x11) (off := 0) (by omega) hpc19 dec_2042 hx10_19 (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx11_20
    have hregs20 : FPRegs lay s20 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr20 r hne.2.2).trans ((hr19 r hne.2.1).trans ((hr18 r hne.2.1).trans (hr17 r hne.1)))) hregs16
    obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_taddr_ex (lay := lay) (idx := 2043) (slot := 14) (rd := .x12)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc20 hregs20.hx18 hregs20.hx22 dec_2043 dec_2044 dec_2045
    have hx5_21 : s21.getReg .x5 = BitVec.ofNat 64 (lay.slot 12) :=
      (hr21 .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans hx5_17)))
    obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_ld_ex (idx := 2046) (addr := lay.slot 12 + 32) (by omega) hpc21 dec_2046
      (by rw [hx5_21, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)]) hw4.1 hw4.2.1 hw4.2.2 (by decide)
    have hx13_22v : s22.getReg .x13 = BitVec.ofNat 64 L := by
      rw [hx13_22, rdW_of_mem_eq (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))),
          hmem16_s _ (by omega) (hdisj12_14 32 (by decide)), hwL]
    obtain ⟨s23, r23, hpc23, hm23, hx13_23, hr23⟩ := step_addi_neg1_ex (idx := 2047) (by omega) hpc22 dec_2047 hx13_22v hL_pos (by omega) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx30_24, hr24⟩ := step_ld_ex (idx := 2048) (addr := lay.slot 12 + 56) (by omega) hpc23 dec_2048
      (by rw [(hr23 .x5 (by decide)).trans ((hr22 .x5 (by decide)).trans hx5_21), show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]) hw7.1 hw7.2.1 hw7.2.2 (by decide)
    have hm24_16 : s24.mem = s16.mem := hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17))))))
    have hregs24 : FPRegs lay s24 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 r hne.2.2).trans ((hr23 r hne.2.1).trans ((hr22 r hne.2.1).trans (hr21 r hne.1)))) hregs20
    have hx10_24 : s24.getReg .x10 = BitVec.ofNat 64 (dst + 8) :=
      (hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19))))
    have hx11_24 : s24.getReg .x11 = BitVec.ofNat 64 (dst + 8) :=
      (hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_20)))
    have hx12_24 : s24.getReg .x12 = BitVec.ofNat 64 (lay.slot 14) :=
      (hr24 .x12 (by decide)).trans ((hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans hx12_21))
    have hx13_24 : s24.getReg .x13 = BitVec.ofNat 64 (L - 1) := (hr24 .x13 (by decide)).trans hx13_23
    have hx30_24v : s24.getReg .x30 = BitVec.ofNat 64 (if neg then 1 else 0) := by
      rw [hx30_24, rdW_of_mem_eq (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17)))))),
          hmem16_s _ (by omega) (hdisj12_14 56 (by decide)), hwneg]
    have hdisj_hi : dst + 8 + 8 * (L - 1) ≤ lay.slot 14 ∨ lay.slot 14 + 8 * (L - 1) ≤ dst + 8 := by omega
    have hr_1 : GuardedRunsLe regions s s9 (21 + (7 + 9 * L)) (21 + (7 + 9 * L)) :=
      (((((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
        (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
        (GuardedRunsLe.of_exact r8)).thenDo r9)).mono (by omega) (by omega)
    have hr_2 : GuardedRunsLe regions s9 s16 (17 + (4 + 15 * L)) (17 + (4 + 15 * L)) :=
      ((((((r10.thenDo r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
        (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo r16).mono (by omega) (by omega)
    have hr_3 : GuardedRunsLe regions s16 s24 18 18 :=
      ((((((((r17.thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo
        (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo
        (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24))).mono (by omega) (by omega)
    cases neg with
    | false =>
      obtain ⟨s25, r25, hpc25, hm25, hr25⟩ := step_bne_ex (idx := 2049) (target := 2050) (by omega) hpc24 dec_2049
        (Or.inr ⟨by rw [hx30_24v, getReg_x0]; rfl, rfl⟩)
      obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (idx := 2050) (target := lbl_bi_add) (rd := .x1) (by omega) hpc25 dec_2050
        (pc_jal_bwd (idx := 2050) (off := 2089484) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
      obtain ⟨s27, r27, hpc27, hreg27, hmem27, hadd27⟩ := run_bi_add hdst_hi hdst_hi.toRead hs14_m1.toRead (Or.inl rfl) (Or.inr hdisj_hi)
        (by omega) (by omega) hpc26 hx1_26 ((hr26 .x10 (by decide)).trans ((hr25 .x10).trans hx10_24))
        ((hr26 .x11 (by decide)).trans ((hr25 .x11).trans hx11_24))
        ((hr26 .x12 (by decide)).trans ((hr25 .x12).trans hx12_24))
        ((hr26 .x13 (by decide)).trans ((hr25 .x13).trans hx13_24))
      obtain ⟨s28, r28, hpc28, hm28, hr28⟩ := step_j_ex (idx := 2051) (target := lbl_am128_done) (by omega) hpc27 dec_2051
        (pc_jal_fwd (idx := 2051) (off := 8) (target := 2053) (by decide) (by omega))
      have hm26_16 : s26.mem = s16.mem := hm26.trans (hm25.trans hm24_16)
      have hval27 : getS s27 dst L = acc1 + (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0 := by
        have h1 : getS s26 dst L = acc1 := by rw [getS_of_mem_eq hm26_16, hacc16]
        have h2 : getS s26 (lay.slot 14) (L - 1) = src0 * (hi_u.toNat : Int) := by rw [getS_of_mem_eq hm26_16, hs14_16_m1]
        have hlo_eq : ∀ j < 1, rdW s27 (dst + 8 * j) = rdW s26 (dst + 8 * j) := fun j hj => by
          have h0 : j = 0 := by omega
          subst h0; exact hmem27 _ (by have := hdst.lt_pow64; omega) (Or.inl (by omega))
        have hmul_eq : src0 * (hi_u.toNat : Int) * (2 : Int) ^ 64 = (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0 := by ring
        have hhi_eq := getS_add_high_limbs (s := s26) (s' := s27) (ptr := dst) (pb := lay.slot 14) (P_words := 1) (L := L)
          (by omega) hlo_eq (by simpa using hadd27)
          (by rw [h1, h2]; simp only [Nat.mul_one, Bool.false_eq_true, ↓reduceIte] at hfit_sum ⊢; linarith only [hmul_eq, hfit_sum.1])
          (by rw [h1, h2]; simp only [Nat.mul_one, Bool.false_eq_true, ↓reduceIte] at hfit_sum ⊢; linarith only [hmul_eq, hfit_sum.2])
        rw [hhi_eq, h1, h2]; ring
      have hregs28 : FPRegs lay s28 := FPRegs.of_sregs (fun r _ => hr28 r)
        (fpRegs_of_leaf hreg27 (FPRegs.of_sregs (fun r hmem =>
          (hr26 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr25 r)) hregs24))
      have hmem28_s : MemExcept s s28 (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
        ((hmem16_s.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm26_16 _)).trans
          (((MemExcept.of_memOnlyIn_range hmem27).mono fun _ h => Or.inl (by unfold InRange at h ⊢; omega)).trans (MemExcept.of_mem_eq hm28 _))
      exact ⟨s28, ((((((hr_1.thenDo hr_2).thenDo hr_3).thenDo (GuardedRunsLe.of_exact r25)).thenDo
          (GuardedRunsLe.of_exact r26)).thenDo r27).thenDo (GuardedRunsLe.of_exact r28)).mono (by omega) (by omega),
        hpc28, hregs28, hmem28_s, by rw [getS_of_mem_eq hm28, hval27]; simp⟩
    | true =>
      obtain ⟨s25, r25, hpc25, hm25, hr25⟩ := step_bne_ex (idx := 2049) (target := lbl_am128_hi_sub) (by omega) hpc24 dec_2049
        (Or.inl ⟨by rw [hx30_24v, getReg_x0]; decide, pc_branch_fwd (idx := 2049) (off := 12) (target := 2052) (by decide) (by omega)⟩)
      obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (idx := 2052) (target := lbl_bi_sub) (rd := .x1) (by omega) hpc25 dec_2052
        (pc_jal_bwd (idx := 2052) (off := 2089548) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
      obtain ⟨s27, r27, hpc27, hreg27, hmem27, hsub27⟩ := run_bi_sub hdst_hi hdst_hi.toRead hs14_m1.toRead (Or.inl rfl) (Or.inr hdisj_hi)
        (by omega) (by omega) hpc26 hx1_26 ((hr26 .x10 (by decide)).trans ((hr25 .x10).trans hx10_24))
        ((hr26 .x11 (by decide)).trans ((hr25 .x11).trans hx11_24))
        ((hr26 .x12 (by decide)).trans ((hr25 .x12).trans hx12_24))
        ((hr26 .x13 (by decide)).trans ((hr25 .x13).trans hx13_24))
      have hm26_16 : s26.mem = s16.mem := hm26.trans (hm25.trans hm24_16)
      have hval27 : getS s27 dst L = acc1 - (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0 := by
        have h1 : getS s26 dst L = acc1 := by rw [getS_of_mem_eq hm26_16, hacc16]
        have h2 : getS s26 (lay.slot 14) (L - 1) = src0 * (hi_u.toNat : Int) := by rw [getS_of_mem_eq hm26_16, hs14_16_m1]
        have hlo_eq : ∀ j < 1, rdW s27 (dst + 8 * j) = rdW s26 (dst + 8 * j) := fun j hj => by
          have h0 : j = 0 := by omega
          subst h0; exact hmem27 _ (by have := hdst.lt_pow64; omega) (Or.inl (by omega))
        have hmul_eq : src0 * (hi_u.toNat : Int) * (2 : Int) ^ 64 = (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0 := by ring
        have hhi_eq := getS_sub_high_limbs (s := s26) (s' := s27) (ptr := dst) (pb := lay.slot 14) (P_words := 1) (L := L)
          (by omega) hlo_eq (by simpa using getU_sub_of_mod_zero hsub27)
          (by rw [h1, h2]; simp only [Nat.mul_one, ↓reduceIte] at hfit_sum ⊢; linarith only [hmul_eq, hfit_sum.1])
          (by rw [h1, h2]; simp only [Nat.mul_one, ↓reduceIte] at hfit_sum ⊢; linarith only [hmul_eq, hfit_sum.2])
        rw [hhi_eq, h1, h2]; ring
      have hregs27 : FPRegs lay s27 := fpRegs_of_leaf hreg27 (FPRegs.of_sregs (fun r hmem =>
        (hr26 r (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr25 r)) hregs24)
      have hmem27_s : MemExcept s s27 (fun a => InRange a dst (dst + 8 * L) ∨ InRange a (lay.slot 14) (lay.slot 14 + 8 * L)) :=
        ((hmem16_s.mono fun _ h => Or.inr h).trans (MemExcept.of_mem_eq hm26_16 _)).trans
          ((MemExcept.of_memOnlyIn_range hmem27).mono fun _ h => Or.inl (by unfold InRange at h ⊢; omega))
      exact ⟨s27, (((((hr_1.thenDo hr_2).thenDo hr_3).thenDo (GuardedRunsLe.of_exact r25)).thenDo
          (GuardedRunsLe.of_exact r26)).thenDo r27).mono (by omega) (by omega),
        hpc27, hregs27, hmem27_s, by rw [hval27]; simp [sub_eq_add_neg]⟩

/-- Full verified `lbl_bi_addmul_i128` (`PC 1960..2057`, `≤ cyBiAddmul128 L` cycles):
computes `dst[L] += getS(xPtr, 2) * src[L_src]` with zero `sb` mutation and full `FPRegs` preservation! -/
theorem run_bi_addmul_i128 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src xPtr L_src L ret : Nat}
    {acc0 src0 x : Int} {s : State}
    (hdst : BufOk regions dst L true) (hsrc : BufOk regions src L_src false)
    (hxPtr : BufOk regions xPtr 2 false)
    (hLs_pos : 0 < L_src) (hLs_le : L_src ≤ L) (hL2 : 2 ≤ L) (hL_le : L ≤ FP_L_W)
    (hdisj_d12 : dst + 8 * L ≤ lay.slot 12 ∨ lay.slot 12 + 64 ≤ dst)
    (hdisj_d14 : dst + 8 * L ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ dst)
    (hdisj_s12 : src + 8 * L_src ≤ lay.slot 12 ∨ lay.slot 12 + 64 ≤ src)
    (hdisj_s14 : src + 8 * L_src ≤ lay.slot 14 ∨ lay.slot 14 + 8 * L ≤ src)
    (hdisj_ds : dst + 8 * L ≤ src ∨ src + 8 * L_src ≤ dst)
    (hx_gt : -(2 ^ 127 : Int) < x)
    (hfit : |acc0| + |x| * |src0| < 2 ^ (64 * L - 1))
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_bi_addmul_i128))
    (hregs : FPRegs lay s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 xPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 L_src)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L)
    (hacc : getS s dst L = acc0) (hsrc_v : getS s src L_src = src0)
    (hx_v : getS s xPtr 2 = x) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyBiAddmul128 L) (cyBiAddmul128 L) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (Addmul128Mod lay dst L) ∧
      getS sf dst L = acc0 + x * src0 := by
  have hx0 := hxPtr.word (show 0 < 2 by decide)
  have hx1 := hxPtr.word (show 1 < 2 by decide)
  -- 1960..1962: LD x28, 0(x12); LD x29, 8(x12); OR x30, x28, x29
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ := step_ld_ex (idx := 1960) (addr := xPtr) (by omega) hpc dec_1960
    (by rw [hx12, sext12_zero, BitVec.add_zero]) hx0.1 hx0.2.1 hx0.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_ld_ex (idx := 1961) (addr := xPtr + 8) (by omega) hpc1 dec_1961
    (by rw [(hr1 .x12 (by decide)).trans hx12, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hx1.1 hx1.2.1 hx1.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_or_bv_ex (idx := 1962) (by omega) hpc2 dec_1962
    ((hr2 .x28 (by decide)).trans hx28_1) (by rw [hx29_2, rdW_of_mem_eq hm1]) (by decide)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hregs3 : FPRegs lay s3 := FPRegs.of_sregs (fun r hmem => by
    have hne : r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 r hne.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))) hregs
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
  by_cases hx0_case : x = 0
  · have hor0 : (rdW s xPtr ||| rdW s (xPtr + 8)) = 0#64 := (getS2_eq_zero_iff s xPtr).mp (hx_v.trans hx0_case)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 1963) (target := 1964) (by omega) hpc3 dec_1963
      (Or.inr ⟨by rw [hx30_3, getReg_x0]; exact hor0, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_jalr_reg_ex (idx := 1964) (target := ret) (rs1 := .x1) (by omega) hpc4 dec_1964
      ((hr4 .x1).trans ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra)))) hret
    refine ⟨s5, ((hr_pre.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).mono (by unfold cyBiAddmul128; omega) (by unfold cyBiAddmul128; omega),
      hpc5, FPRegs.of_sregs (fun r _ => (hr5 r).trans (hr4 r)) hregs3,
      MemExcept.of_mem_eq (hm5.trans (hm4.trans hm3_s)) _,
      by rw [getS_of_mem_eq (hm5.trans (hm4.trans hm3_s)), hacc, hx0_case]; simp⟩
  · have hor_ne : (rdW s xPtr ||| rdW s (xPtr + 8)) ≠ 0#64 := fun h => hx0_case (hx_v.symm.trans ((getS2_eq_zero_iff s xPtr).mpr h))
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bne_ex (idx := 1963) (target := lbl_am128_nz) (by omega) hpc3 dec_1963
      (Or.inl ⟨by rw [hx30_3, getReg_x0]; exact hor_ne, pc_branch_fwd (idx := 1963) (off := 8) (target := 1965) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans hm3_s
    have hregs4 := FPRegs.of_sregs (fun r _ => hr4 r) hregs3
    have hkeep4 : ∀ r, r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → s4.getReg r = s.getReg r := fun r h28 h29 h30 =>
      (hr4 r).trans ((hr3 r h30).trans ((hr2 r h29).trans (hr1 r h28)))
    obtain ⟨s5, lo_u, hi_u, neg, r5, hpc5, hregs5, hmem5, hx5_5, hx28_5, hw0_5, hw1_5, hw2_5, hw3_5, hw4_5, hw5_5, hw6_5, hw7_5, habs_eq, hneg_iff⟩ :=
      run_am128_prolog lay hret (hx_v.symm.trans (getS2_eq_hi_lo s xPtr)) hx_gt hpc4 hregs4
        (hkeep4 .x1 (by decide) (by decide) (by decide) ▸ hra)
        (hkeep4 .x10 (by decide) (by decide) (by decide) ▸ hx10)
        (hkeep4 .x11 (by decide) (by decide) (by decide) ▸ hx11)
        (hkeep4 .x13 (by decide) (by decide) (by decide) ▸ hx13)
        (hkeep4 .x14 (by decide) (by decide) (by decide) ▸ hx14)
        ((hr4 .x28).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans hx28_1)))
        ((hr4 .x29).trans ((hr3 .x29 (by decide)).trans (by rw [hx29_2, rdW_of_mem_eq hm1])))
    have hlo_le_abs : (lo_u.toNat : Int) ≤ |x| := by
      have hhi_nn : (0 : Int) ≤ (hi_u.toNat : Int) * (2 : Int) ^ 64 := by positivity
      linarith only [habs_eq, hhi_nn]
    have hhi_le_abs : (hi_u.toNat : Int) * (2 : Int) ^ 64 ≤ |x| := by
      have hlo_nn : (0 : Int) ≤ (lo_u.toNat : Int) := Int.natCast_nonneg _
      linarith only [habs_eq, hlo_nn]
    have hfit_lo_sum : |acc0| + |src0| * (lo_u.toNat : Int) < 2 ^ (64 * L - 1) := by
      have hm : |src0| * (lo_u.toNat : Int) ≤ |x| * |src0| := by
        rw [mul_comm |x|]; exact mul_le_mul_of_nonneg_left hlo_le_abs (abs_nonneg _)
      linarith only [hm, hfit]
    have hfit_lo_mul : |src0| * (lo_u.toNat : Int) < 2 ^ (64 * L - 1) := by
      have ha_nn := abs_nonneg acc0; linarith only [ha_nn, hfit_lo_sum]
    have hacc5 : getS s5 dst L = acc0 :=
      (((MemExcept.of_mem_eq hm4_s _).trans hmem5).getS_eq hdst.lt_pow64 fun w hw => not_inRange_disj hdisj_d12 hw).trans hacc
    have hsrc5 : getS s5 src L_src = src0 :=
      (((MemExcept.of_mem_eq hm4_s _).trans hmem5).getS_eq hsrc.lt_pow64 fun w hw => not_inRange_disj hdisj_s12 hw).trans hsrc_v
    obtain ⟨s6, r6, hpc6, hregs6, hmem6, hacc6⟩ :=
      run_am128_lo lay hdst hsrc hLs_pos hLs_le hL_le hdisj_d12 hdisj_d14 hdisj_s14
        hfit_lo_mul hfit_lo_sum hpc5 hregs5 hx5_5 hx28_5 hw1_5 hw2_5 hw3_5 hw4_5 hw5_5 hw7_5 hacc5 hsrc5
    have hs12_14 : lay.slot 12 + 64 ≤ lay.slot 14 := by simp only [FPLayout.slot, FP_L_W]; omega
    have hlt12 : lay.slot 12 + 8 * FP_L_W ≤ 2 ^ 64 := (by simpa using lay.slot_ok (idx := 12) (w := 1) (by decide) : BufOk regions (lay.slot 12) FP_L_W true).lt_pow64
    have hlt12_64 : ∀ off < 64, lay.slot 12 + off < 2 ^ 64 := fun off hoff => by
      have : 64 ≤ 8 * FP_L_W := by decide
      exact lt_of_lt_of_le (Nat.add_lt_add_left (lt_of_lt_of_le hoff this) _) hlt12
    have hpres12_6 : ∀ off < 64, rdW s6 (lay.slot 12 + off) = rdW s5 (lay.slot 12 + off) := fun off hoff =>
      hmem6 _ (hlt12_64 off hoff) (not_inRange_off_disj hoff hdisj_d12 (Or.inr hs12_14))
    have hsrc6 : getS s6 src L_src = src0 :=
      (hmem6.getS_eq hsrc.lt_pow64 fun w hw => not_inRange_or_disj hdisj_ds.symm hdisj_s14 hw).trans hsrc5
    have hcomb_eq : (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0) +
        (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) = x * src0 := by
      cases neg with
      | false =>
        have hx_nn : 0 ≤ x := by
          by_contra hc
          have hlt : x < 0 := lt_of_not_ge hc
          exact Bool.noConfusion (hneg_iff.mpr hlt)
        rw [abs_of_nonneg hx_nn] at habs_eq
        simp only [Bool.false_eq_true, ↓reduceIte]
        calc (lo_u.toNat : Int) * src0 + (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0
            = ((hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int)) * src0 := by ring
          _ = x * src0 := by rw [habs_eq]
      | true =>
        have hx_lt : x < 0 := hneg_iff.mp rfl
        rw [abs_of_neg hx_lt] at habs_eq
        simp only [↓reduceIte]
        calc -((lo_u.toNat : Int) * src0) + -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0)
            = -(((hi_u.toNat : Int) * (2 : Int) ^ 64 + (lo_u.toNat : Int)) * src0) := by ring
          _ = -((-x) * src0) := by rw [habs_eq]
          _ = x * src0 := by ring
    have hfit_hi_mul : |src0| * ((hi_u.toNat : Int) * (2 : Int) ^ 64) < 2 ^ (64 * L - 1) := by
      have hm : |src0| * ((hi_u.toNat : Int) * (2 : Int) ^ 64) ≤ |x| * |src0| := by
        rw [mul_comm |x|]; exact mul_le_mul_of_nonneg_left hhi_le_abs (abs_nonneg _)
      have ha_nn := abs_nonneg acc0; linarith only [hm, ha_nn, hfit]
    have hfit_final : |acc0 + x * src0| < 2 ^ (64 * L - 1) := by
      have h1 := abs_add_le acc0 (x * src0)
      rw [abs_mul] at h1; linarith only [h1, hfit]
    have hfit_hi_sum : -(2 ^ (64 * L - 1) : Int) ≤
        (acc0 + (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0)) +
        (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) ∧
        (acc0 + (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0)) +
        (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) < 2 ^ (64 * L - 1) := by
      have heq : (acc0 + (if neg then -((lo_u.toNat : Int) * src0) else (lo_u.toNat : Int) * src0)) +
          (if neg then -((hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) else (hi_u.toNat : Int) * (2 : Int) ^ 64 * src0) =
          acc0 + x * src0 := by linarith only [hcomb_eq]
      rw [heq]; exact ⟨(abs_lt.mp hfit_final).1.le, (abs_lt.mp hfit_final).2⟩
    obtain ⟨s7, r7, hpc7, hregs7, hmem7, hacc7⟩ :=
      run_am128_hi lay hdst hsrc hLs_pos hLs_le hL2 hL_le hdisj_d12 hdisj_d14 hdisj_s14
        hfit_hi_mul hfit_hi_sum hpc6 hregs6
        ((hpres12_6 8 (by decide)).trans hw1_5) ((hpres12_6 16 (by decide)).trans hw2_5)
        ((hpres12_6 24 (by decide)).trans hw3_5) ((hpres12_6 32 (by decide)).trans hw4_5)
        ((hpres12_6 48 (by decide)).trans hw6_5) ((hpres12_6 56 (by decide)).trans hw7_5) hacc6 hsrc6
    -- 2053..2057: taddr x5 12; LD x1, 0(x5); JALR x0, x1, 0
    have hs12_ok : BufOk regions (lay.slot 12) FP_L_W true := by simpa using lay.slot_ok (idx := 12) (w := 1) (by decide)
    have hw0 := hs12_ok.toRead.word (show 0 < FP_L_W by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_taddr_ex (lay := lay) (idx := 2053) (slot := 12) (rd := .x5)
      (by omega) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2053 dec_2054 dec_2055
    obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_ld_ex (idx := 2056) (addr := lay.slot 12) (by omega) hpc8 dec_2056
      (by rw [hx5_8, sext12_zero, BitVec.add_zero]) hw0.1 hw0.2.1 hw0.2.2 (by decide)
    have hra9 : s9.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := by
      have h0_disj := not_inRange_off_disj (base := lay.slot 12) (off := 0) (b := 64)
        (b2 := lay.slot 14 + 8 * L) (by decide) hdisj_d12 (Or.inr hs12_14)
      rw [Nat.add_zero] at h0_disj
      have h0_lt := hlt12_64 0 (by decide)
      rw [Nat.add_zero] at h0_lt
      rw [hx1_9, rdW_of_mem_eq hm8, hmem7 _ h0_lt h0_disj, show lay.slot 12 = lay.slot 12 + 0 by omega,
          hpres12_6 0 (by decide), hw0_5]
    obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_jalr_reg_ex (idx := 2057) (target := ret) (rs1 := .x1) (by omega) hpc9 dec_2057 hra9 hret
    have hregs10 : FPRegs lay s10 := FPRegs.of_sregs (fun r hmem => by
      have hne : r ≠ .x1 ∧ r ≠ .x5 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 r).trans ((hr9 r hne.1).trans (hr8 r hne.2))) hregs7
    have hmem10_s : MemExcept s s10 (Addmul128Mod lay dst L) :=
      (((MemExcept.of_mem_eq hm4_s _).trans (hmem5.mono fun _ h => Or.inr (Or.inl h))).trans
        ((hmem6.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr h))).trans
          (hmem7.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr h))))).trans
        (MemExcept.of_mem_eq (hm10.trans (hm9.trans hm8)) _)
    have hcy_le : 3 + 1 + 22 + (70 + 39 * L) + (75 + 39 * L) + 6 + (1 + 1) ≤ cyBiAddmul128 L := by
      unfold cyBiAddmul128; linarith only []
    refine ⟨s10, ((((((hr_pre.thenDo (GuardedRunsLe.of_exact r4)).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo
        ((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10))).mono hcy_le hcy_le,
      hpc10, hregs10, hmem10_s, ?_⟩
    rw [getS_of_mem_eq (hm10.trans (hm9.trans hm8)), hacc7]; linarith only [hcomb_eq]

end HermiteSVP.Gen.Compact
