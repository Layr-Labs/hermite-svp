import Submission.Compressor.Dual.ModeBWtuCore
import Submission.Compressor.Dual.Lift

/-!
# Mode B On-the-Fly Size-Reduced `W * T_hat = U` Master Proofs (`Compressor.Dual.ModeBWtu`)

Composes the 278-instruction relocatable RV64IM kernel `dualWtuSolveCode` from `ModeBWtuCore`:
- `dualWtu_dot_step` (`43..65 -> 43`): `acc += W[i, l] * T[l, j]` via `biMulSCode` + `biAddCode`.
- `dualWtu_roundU` (`66..83 -> 84`): `s_fp = roundShiftWords acc w_inv`, `u_ij = roundShiftWords s_fp w_inv`,
  and lossless 1-cycle `SH` store into compact `int16_t` `U[colUpperIdx i j]`.
- `dualWtu_subT` (`84..102 -> 37`): `T[i, j] = (u_ij << 64*w_inv) - s_fp` via `biZeroCode` + `SD` + `biSubCode`.
- `dualWtuSolve_spec`: exact bit-level RV64IM agreement with `wtuTRef` and `readUnitUpperH16Mat` = `wtuURef`,
  explicit `GuardedRunsLe` cycle bound `wtuTotalCyc c`, `IsCalleeSaved`, and `MemExcept s0 sf (m.ModRange c)`.
- `dualWtuSolve_matrix_spec`: direct end-to-end bridge to `Compressor.Dual.modeB_single_exp_convolution_bound`
  and `Compressor.Dual.modeB_exact_backward_perturbation`!
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Matrix

-- =====================================================================
-- Section 1: Cycle Bounds & Small Memory/Arithmetic Helpers
-- =====================================================================

def wtuDotCyc (c : WtuCfg) : Nat :=
  60 + 72 * c.L_inv + c.L_inv * (13 + 21 * c.L_inv)

def wtuRoundUCyc (c : WtuCfg) : Nat :=
  52 + 10 * c.L_inv

def wtuSubTCyc (c : WtuCfg) : Nat :=
  29 + 21 * c.L_inv

def wtuRowCyc (c : WtuCfg) : Nat :=
  91 + 43 * c.L_inv + c.k * wtuDotCyc c

def wtuColCyc (c : WtuCfg) : Nat :=
  22 + 6 * c.L_inv + c.k * wtuRowCyc c

def wtuTotalCyc (c : WtuCfg) : Nat :=
  39 + c.k * wtuColCyc c

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem alignToDword_ofNat' {a : Nat} (_ha : a < 2 ^ 64) :
    alignToDword (BitVec.ofNat 64 a) = BitVec.ofNat 64 ((a / 8) * 8) := by
  unfold alignToDword
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h3 : i < 3
  · have ht7 : Nat.testBit 7 i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [ht7, Bool.not_true, Bool.and_false, Nat.testBit_eq_decide_div_mod_eq]
    have hmul : ((a / 8) * 8) / 2 ^ i % 2 = 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact (decide_eq_false (by omega)).symm
  · have ht7 : Nat.testBit 7 i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 8 ≤ 2 ^ i := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt (by omega)]; decide
    rw [ht7, Bool.not_false, Bool.and_true,
        Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 8 * 2 ^ (i - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
    have hd1 : a / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by rw [hpow, Nat.div_div_eq_div_mul]
    have hd2 : ((a / 8) * 8) / 2 ^ i = (a / 8) / 2 ^ (i - 3) := by
      rw [hpow, Nat.mul_comm (a / 8) 8, Nat.mul_div_mul_left _ _ (by decide : 0 < 8)]
    rw [hd1, hd2]

/-- If `MemExcept s s' P` never touches `U_ptr`'s 8-byte dword array, every halfword `rdH` in `U_ptr` is preserved. -/
private theorem rdH_eq_of_memExcept_U {regions : MemoryRegions} {image : Image}
    {c : WtuCfg} {m : WtuMem} {s s' : State} {P : Nat → Prop}
    (hU : HalfBufOk regions image m.U_ptr (colUpperCount c.k) true)
    (hm : MemExcept s s' P)
    (hdisj : ∀ dw, dw < halfWordsFor (colUpperCount c.k) → ¬P (m.U_ptr + 8 * dw))
    {idx : Nat} (hidx : idx < colUpperCount c.k) :
    rdH s' (m.U_ptr + 2 * idx) = rdH s (m.U_ptr + 2 * idx) := by
  have hlt64 := hU.lt_pow64
  have hdw_align : ((m.U_ptr + 2 * idx) / 8) * 8 = m.U_ptr + 8 * (idx / 4) := by have := hU.1; omega
  have hdw_lt : idx / 4 < halfWordsFor (colUpperCount c.k) := by unfold halfWordsFor; omega
  have ha64 : m.U_ptr + 2 * idx < 2 ^ 64 := by unfold halfWordsFor at hlt64; omega
  have hdw_eq : rdW s' (((m.U_ptr + 2 * idx) / 8) * 8) = rdW s (((m.U_ptr + 2 * idx) / 8) * 8) := by
    rw [hdw_align]; exact hm.rdW_eq (by omega) (hdisj (idx / 4) hdw_lt)
  unfold rdH MachineState.getHalfword
  rw [alignToDword_ofNat' ha64]
  exact congrArg (fun w => extractHalfword w (byteOffset (BitVec.ofNat 64 (m.U_ptr + 2 * idx)) / 2)) hdw_eq

/-- Exact signed value of a `(w + 1)`-limb buffer whose lower `w` limbs are `0` and top limb is `u`. -/
private theorem getS_top_word_only {s : State} {ptr w : Nat} {u : BitVec 64}
    (hlo : ∀ j, j < w → rdW s (ptr + 8 * j) = 0#64)
    (htop : rdW s (ptr + 8 * w) = u) :
    getS s ptr (w + 1) = u.toInt * (2 ^ (64 * w) : Int) := by
  have hgu_lo : getU s ptr w = 0 := by
    unfold getU; refine Finset.sum_eq_zero fun j hj => ?_
    rw [hlo j (Finset.mem_range.mp hj), show (0#64).toNat = 0 from rfl, Nat.zero_mul]
  have hgu : getU s ptr (w + 1) = u.toNat * 2 ^ (64 * w) := by
    rw [getU_succ, hgu_lo, htop, Nat.zero_add]
  unfold getS; rw [hgu, bv64_toInt_eq]
  have hpow1 : 2 ^ (64 * (w + 1) - 1) = 2 ^ 63 * 2 ^ (64 * w) := by
    rw [show 64 * (w + 1) - 1 = 63 + 64 * w by omega, Nat.pow_add]
  have hpow2 : 2 ^ (64 * (w + 1)) = 2 ^ 64 * 2 ^ (64 * w) := by
    rw [show 64 * (w + 1) = 64 + 64 * w by omega, Nat.pow_add]
  have hpos : 0 < 2 ^ (64 * w) := by positivity
  by_cases h : u.toNat < 2 ^ 63
  · have hlt : u.toNat * 2 ^ (64 * w) < 2 ^ (64 * (w + 1) - 1) := by
      rw [hpow1]; exact Nat.mul_lt_mul_of_pos_right h hpos
    simp only [h, hlt, ↓reduceIte]; push_cast; rfl
  · have hge : ¬(u.toNat * 2 ^ (64 * w) < 2 ^ (64 * (w + 1) - 1)) := by
      rw [hpow1]; intro hlt; exact h (Nat.lt_of_mul_lt_mul_right hlt)
    simp only [h, hge, ↓reduceIte]; rw [hpow2]; push_cast; ring

-- =====================================================================
-- Section 2: Inner Dot Step (`43..65 -> 43`), `roundU` (`66..83`), `subT` (`84..102`)
-- =====================================================================

private theorem dualWtu_dot_mul {regions : MemoryRegions} {image : Image}
    {base i j l : Nat} {c : WtuCfg} {m : WtuMem} {s0 st : State}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st)
    (_hi : i < j) (hl2 : l ≤ j) (hj : j < c.k) (hpc : st.pc = pcAt (base + 43))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 j) (hx25 : st.getReg .x25 = BitVec.ofNat 64 i)
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 l)
    (hT_l : getS st (m.tEntry c l j) c.L_inv = wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j) :
    ∃ m1 : State,
      GuardedRunsLe regions image st m1 (44 + 42 * c.L_inv + c.L_inv * (13 + 19 * c.L_inv))
        (48 + 42 * c.L_inv + c.L_inv * (13 + 21 * c.L_inv)) ∧
      m1.pc = pcAt (base + 59) ∧ (∀ r, IsCalleeSaved r → r ≠ .x1 → m1.getReg r = st.getReg r) ∧
      m1.getReg .x10 = BitVec.ofNat 64 (m.prodPtr c) ∧
      MemOnlyIn st m1 (m.prodPtr c) (m.prodPtr c + 16 * c.L_inv) ∧
      getS m1 (m.prodPtr c) (2 * c.L_inv) =
        getS s0 (m.wEntry c i l) c.L_inv * wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j := by
  have hk_b := ctx.hc.hk_bound; have hw_b := ctx.hc.hw_bound; have hLpos := ctx.hc.L_inv_pos
  have hkkL := ctx.hc.kkL_lt; have hbase := ctx.hbase; have hblen := dualWtuSolveCode_length
  have hL_lt : c.L_inv < 2 ^ 20 := by unfold WtuCfg.L_inv; omega
  have hsl := ctx.sl_dot
  have hpc0 : st.pc = pcAt (base + 43 + 0) := hpc
  have hge_jl : (st.getReg .x26).toNat ≤ (st.getReg .x24).toNat := by
    rw [hx26, hx24, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hl2
  obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hge_jl
  obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx5_3, hr3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx10_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx5_5, hr5⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx5_6, hr6⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx5_7, hr7⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 (by decide)
  obtain ⟨t8, rt8, hp8, hm8, hx5_8, hr8⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 (by decide)
  obtain ⟨t9, rt9, hp9, hm9, hx11_9, hr9⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, rt10, hp10, hm10, hx6_10, hr10⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hp9) hp9 (by decide)
  obtain ⟨t11, rt11, hp11, hm11, hx6_11, hr11⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hm12, hx6_12, hr12⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hp11) hp11 (by decide)
  obtain ⟨t13, rt13, hp13, hm13, hx6_13, hr13⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hp12) hp12 (by decide)
  obtain ⟨t14, rt14, hp14, hm14, hx12_14, hr14⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hp13) hp13 (by decide)
  obtain ⟨t15, rt15, hp15, hm15, hx13_15, hr15⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hp14) hp14 (by decide)
  obtain ⟨t16, rt16, hp16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hp15) hp15 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_t16 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t16.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr16 r h1).trans ((hr15 r hne.2.2.2.2.2).trans ((hr14 r hne.2.2.2.2.1).trans ((hr13 r hne.2.1).trans
      ((hr12 r hne.2.1).trans ((hr11 r hne.2.1).trans ((hr10 r hne.2.1).trans ((hr9 r hne.2.2.2.1).trans
        ((hr8 r hne.1).trans ((hr7 r hne.1).trans ((hr6 r hne.1).trans ((hr5 r hne.1).trans
          ((hr4 r hne.2.2.1).trans ((hr3 r hne.1).trans ((hr2 r hne.1).trans (hr1 r)))))))))))))))
  have hm16_st : t16.mem = st.mem :=
    hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans
      (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))
  have hikl_lt : (i * c.k + l) * c.L_inv < 2 ^ 50 := by
    have h1 := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_inv (show i * c.k + l ≤ c.k * c.k by omega); omega
  have hlkj_lt : (l * c.k + j) * c.L_inv < 2 ^ 50 := by
    have h1 := Nat.mul_le_mul_right c.k (show l + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_inv (show l * c.k + j ≤ c.k * c.k by omega); omega
  have hx10_16 : t16.getReg .x10 = BitVec.ofNat 64 (m.prodPtr c) := by
    rw [hr16 .x10 (by decide), hr15 .x10 (by decide), hr14 .x10 (by decide), hr13 .x10 (by decide),
        hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide),
        hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide),
        hx10_4, hr3 .x27 (by decide), hr2 .x27 (by decide), hr1 .x27, inv.hs11,
        hx5_3, hx5_2, hr1 .x22, inv.hs6, slli1_eq_mul2 (by omega), slli3_eq_mul8 (by omega), bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold WtuMem.prodPtr WtuMem.accPtr WtuCfg.offProd; omega)
  have hx11_16 : t16.getReg .x11 = BitVec.ofNat 64 (m.wEntry c i l) := by
    rw [hr16 .x11 (by decide), hr15 .x11 (by decide), hr14 .x11 (by decide), hr13 .x11 (by decide),
        hr12 .x11 (by decide), hr11 .x11 (by decide), hr10 .x11 (by decide), hx11_9,
        hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide),
        hr4 .x9 (by decide), hr3 .x9 (by decide), hr2 .x9 (by decide), hr1 .x9, inv.hs1,
        hx5_8, hx5_7, hx5_6, hx5_5, hr4 .x25 (by decide), hr3 .x25 (by decide), hr2 .x25 (by decide), hr1 .x25, hx25,
        hr4 .x20 (by decide), hr3 .x20 (by decide), hr2 .x20 (by decide), hr1 .x20, inv.hs4,
        hr5 .x26 (by decide), hr4 .x26 (by decide), hr3 .x26 (by decide), hr2 .x26 (by decide), hr1 .x26, hx26,
        hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22 (by decide), hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22, inv.hs6,
        ← BitVec.ofNat_mul, bv64_add, ← BitVec.ofNat_mul, slli3_eq_mul8 (by omega), bv64_add]; rfl
  have hx12_16 : t16.getReg .x12 = BitVec.ofNat 64 (m.tEntry c l j) := by
    rw [hr16 .x12 (by decide), hr15 .x12 (by decide), hx12_14,
        hr13 .x18 (by decide), hr12 .x18 (by decide), hr11 .x18 (by decide), hr10 .x18 (by decide),
        hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide),
        hr5 .x18 (by decide), hr4 .x18 (by decide), hr3 .x18 (by decide), hr2 .x18 (by decide), hr1 .x18, inv.hs2,
        hx6_13, hx6_12, hx6_11, hx6_10,
        hr9 .x26 (by decide), hr8 .x26 (by decide), hr7 .x26 (by decide), hr6 .x26 (by decide),
        hr5 .x26 (by decide), hr4 .x26 (by decide), hr3 .x26 (by decide), hr2 .x26 (by decide), hr1 .x26, hx26,
        hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide),
        hr5 .x20 (by decide), hr4 .x20 (by decide), hr3 .x20 (by decide), hr2 .x20 (by decide), hr1 .x20, inv.hs4,
        hr10 .x24 (by decide), hr9 .x24 (by decide), hr8 .x24 (by decide), hr7 .x24 (by decide),
        hr6 .x24 (by decide), hr5 .x24 (by decide), hr4 .x24 (by decide), hr3 .x24 (by decide), hr2 .x24 (by decide), hr1 .x24, hx24,
        hr11 .x22 (by decide), hr10 .x22 (by decide), hr9 .x22 (by decide), hr8 .x22 (by decide),
        hr7 .x22 (by decide), hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22 (by decide),
        hr3 .x22 (by decide), hr2 .x22 (by decide), hr1 .x22, inv.hs6,
        ← BitVec.ofNat_mul, bv64_add, ← BitVec.ofNat_mul, slli3_eq_mul8 (by omega), bv64_add]; rfl
  have hx13_16 : t16.getReg .x13 = BitVec.ofNat 64 c.L_inv :=
    (hr16 .x13 (by decide)).trans (hx13_15.trans ((hr14 .x22 (by decide)).trans ((hr13 .x22 (by decide)).trans
      ((hr12 .x22 (by decide)).trans ((hr11 .x22 (by decide)).trans ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans
        ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans
          ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22).trans inv.hs6)))))))))))))))
  have hdisj_pW : m.prodPtr c + 16 * c.L_inv ≤ m.wEntry c i l ∨ m.wEntry c i l + 8 * c.L_inv ≤ m.prodPtr c := by
    have h1 := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_inv (show i * c.k + l + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2
    have := ctx.hm.hW_S; unfold DisjointBuf WtuMem.prodPtr WtuMem.wEntry WtuCfg.offProd WtuCfg.scratchWords at *; rcases this with h | h <;> [right; left] <;> omega
  have hdisj_pT : m.prodPtr c + 16 * c.L_inv ≤ m.tEntry c l j ∨ m.tEntry c l j + 8 * c.L_inv ≤ m.prodPtr c := by
    have h1 := Nat.mul_le_mul_right c.k (show l + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_inv (show l * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2
    have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.prodPtr WtuMem.tEntry WtuCfg.offProd WtuCfg.scratchWords at *; rcases this with h | h <;> [right; left] <;> omega
  obtain ⟨m1, rm1, hpm1, hreg_m1, hmem_m1, hprod_m1⟩ :=
    biMulS_spec (ret := base + 59) ctx.sl_mulS ctx.hm.prod_buf
      (ctx.hm.wEntry_buf (show i < c.k by omega) (show l < c.k by omega)) (ctx.hm.tEntry_buf (show l < c.k by omega) hj).toRead
      hdisj_pW hdisj_pT hLpos (by omega) (by omega) hp16
      (by rw [hx1_16, show base + 43 + 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 59 by omega])
      hx10_16 hx11_16 hx12_16 hx13_16
  have r1_16 := (((((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15).thenDo rt16)
  refine ⟨m1, ((GuardedRunsLe.of_exact r1_16).thenDo rm1).mono (by omega) (by omega), hpm1,
    fun r hr h1 => (hreg_m1 r (Or.inl hr)).trans (hcs_t16 r hr h1),
    (hreg_m1 .x10 (by decide)).trans hx10_16, (MemOnlyIn.of_mem_eq hm16_st _ _).trans hmem_m1, ?_⟩
  rw [hprod_m1]
  have hW1 : getS t16 (m.wEntry c i l) c.L_inv = getS s0 (m.wEntry c i l) c.L_inv := by
    have hu : getU t16 (m.wEntry c i l) c.L_inv = getU st (m.wEntry c i l) c.L_inv := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm16_st]
    exact (by unfold getS; rw [hu] : getS t16 _ _ = getS st _ _).trans (inv.w_getS ctx (by omega) (by omega))
  have hT1 : getS t16 (m.tEntry c l j) c.L_inv = wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j := by
    have hu : getU t16 (m.tEntry c l j) c.L_inv = getU st (m.tEntry c l j) c.L_inv := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm16_st]
    exact (by unfold getS; rw [hu] : getS t16 _ _ = getS st _ _).trans hT_l
  rw [hW1, hT1]

private theorem dualWtu_dot_step {regions : MemoryRegions} {image : Image}
    {base i j l : Nat} {c : WtuCfg} {m : WtuMem} {s0 st : State}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st)
    (_hi : i < j) (hl1 : i + 1 ≤ l) (hl2 : l ≤ j) (hj : j < c.k)
    (hpc : st.pc = pcAt (base + 43))
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (colUpperCount j))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 j)
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 i)
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 l)
    (hT_l : getS st (m.tEntry c l j) c.L_inv = wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j)
    (hacc : ((getU st m.accPtr (2 * c.L_inv) : Nat) : Int) % (2 ^ (64 * (2 * c.L_inv)) : Int) =
      (∑ t ∈ Finset.Ico (i + 1) l,
        getS s0 (m.wEntry c i t) c.L_inv *
        wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) t j) % (2 ^ (64 * (2 * c.L_inv)) : Int)) :
    let ModDot : Nat → Prop := fun a => InRange a m.accPtr (m.accPtr + 32 * c.L_inv)
    ∃ st' : State,
      GuardedRunsLe regions image st st' (wtuDotCyc c) (wtuDotCyc c) ∧
      st'.pc = pcAt (base + 43) ∧ WtuInv c m s0 st' ∧
      st'.getReg .x23 = BitVec.ofNat 64 (colUpperCount j) ∧
      st'.getReg .x24 = BitVec.ofNat 64 j ∧ st'.getReg .x25 = BitVec.ofNat 64 i ∧
      st'.getReg .x26 = BitVec.ofNat 64 (l + 1) ∧ MemExcept st st' ModDot ∧
      ((getU st' m.accPtr (2 * c.L_inv) : Nat) : Int) % (2 ^ (64 * (2 * c.L_inv)) : Int) =
        (∑ t ∈ Finset.Ico (i + 1) (l + 1),
          getS s0 (m.wEntry c i t) c.L_inv *
          wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) t j) % (2 ^ (64 * (2 * c.L_inv)) : Int) := by
  dsimp only
  have hw_b := ctx.hc.hw_bound; have hbase := ctx.hbase; have hblen := dualWtuSolveCode_length
  have hL_lt : c.L_inv < 2 ^ 20 := by unfold WtuCfg.L_inv; omega
  have hsl := ctx.sl_dot
  obtain ⟨m1, rm1, hpm1, hcs_m1, hx10_m1, hmem_m1, hprod_eq⟩ :=
    dualWtu_dot_mul ctx inv _hi hl2 hj hpc hx24 hx25 hx26 hT_l
  have hpm1' : m1.pc = pcAt (base + 43 + 16) := by rw [hpm1]
  obtain ⟨a1, ra1, hpa1, hma1, hx12_a1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpm1') hpm1' (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx10_a2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx11_a3, hra3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hpa2) hpa2 (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx13_a4, hra4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 19) (by decide) hpa3) hpa3 (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx1_a5, hra5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 20) (by decide) hpa4) hpa4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_a5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → a5.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hra5 r h1).trans ((hra4 r hne.2.2.2).trans ((hra3 r hne.2.1).trans ((hra2 r hne.1).trans ((hra1 r hne.2.2.1).trans (hcs_m1 r hr h1)))))
  have hma5_m1 : a5.mem = m1.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  have hx10_a5 : a5.getReg .x10 = BitVec.ofNat 64 m.accPtr :=
    (hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans (hx10_a2.trans ((hra1 .x27 (by decide)).trans ((hcs_m1 .x27 (by decide) (by decide)).trans inv.hs11)))))
  have hx11_a5 : a5.getReg .x11 = BitVec.ofNat 64 m.accPtr :=
    (hra5 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans (hx11_a3.trans ((hra2 .x27 (by decide)).trans ((hra1 .x27 (by decide)).trans ((hcs_m1 .x27 (by decide) (by decide)).trans inv.hs11)))))
  have hx12_a5 : a5.getReg .x12 = BitVec.ofNat 64 (m.prodPtr c) :=
    (hra5 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans ((hra3 .x12 (by decide)).trans ((hra2 .x12 (by decide)).trans (hx12_a1.trans hx10_m1))))
  have hx13_a5 : a5.getReg .x13 = BitVec.ofNat 64 (2 * c.L_inv) := by
    rw [hra5 .x13 (by decide), hx13_a4, hra3 .x22 (by decide), hra2 .x22 (by decide), hra1 .x22 (by decide),
        hcs_m1 .x22 (by decide) (by decide), inv.hs6, slli1_eq_mul2 (by omega)]
  have hdisj_ap : m.accPtr = m.prodPtr c ∨ m.accPtr + 8 * (2 * c.L_inv) ≤ m.prodPtr c ∨ m.prodPtr c + 8 * (2 * c.L_inv) ≤ m.accPtr := by
    right; left; unfold WtuMem.accPtr WtuMem.prodPtr WtuCfg.offProd; omega
  obtain ⟨a6, ra6, hpa6, hcs_a6, hmem_a6, _, hadd_a6⟩ :=
    biAdd_spec (ret := base + 64) ctx.sl_add ctx.hm.acc_buf ctx.hm.acc_buf.toRead ctx.hm.prod_buf.toRead
      (Or.inl rfl) hdisj_ap (by omega) (by omega) hpa5
      (by rw [hx1_a5, show base + 43 + 16 + 1 + 1 + 1 + 1 + 1 = base + 64 by omega]) hx10_a5 hx11_a5 hx12_a5 hx13_a5
  have hpa6' : a6.pc = pcAt (base + 43 + 21) := by rw [hpa6]
  obtain ⟨e1, re1, hpe1, hme1, hx26_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 21) (by decide) hpa6') hpa6' (by decide)
      ((hcs_a6 .x26 (by decide)).trans ((hcs_a5 .x26 (by decide) (by decide)).trans hx26)) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hre2⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 22) (by decide) hpe1) hpe1 (pcAt_jl base (by omega) (by decide) (by decide))
  let ModDot : Nat → Prop := fun a => InRange a m.accPtr (m.accPtr + 32 * c.L_inv)
  have hmem_all : MemExcept st e2 ModDot :=
    (((MemExcept.of_memOnlyIn hmem_m1 fun a h1 h2 => by dsimp only [ModDot]; unfold WtuMem.prodPtr WtuMem.accPtr WtuCfg.offProd at *; exact ⟨by omega, by omega⟩).trans
      (MemExcept.of_mem_eq hma5_m1 ModDot)).trans (MemExcept.of_memOnlyIn hmem_a6 fun a h1 h2 => ⟨h1, by omega⟩)).trans (MemExcept.of_mem_eq (hme2.trans hme1) ModDot)
  have hcs_e2 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x26 → e2.getReg r = st.getReg r := fun r hr h1 h26 =>
    (hre2 r).trans ((hre1 r h26).trans ((hcs_a6 r hr).trans (hcs_a5 r hr h1)))
  have hinv' : WtuInv c m s0 e2 :=
    inv.preserve_except ctx.hm.hscr.lt_pow64 hmem_all
      (fun a ⟨h1, h2⟩ => Or.inr (Or.inr ⟨by unfold WtuMem.accPtr at h1; omega, by unfold WtuMem.accPtr WtuCfg.scratchWords at *; omega⟩))
      (fun k hk ⟨h1, _⟩ => by unfold WtuMem.accPtr at h1; omega)
      (fun r hr => hcs_e2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have ra1_5 := ((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5)
  have hrun := ((rm1.thenDo (GuardedRunsLe.of_exact ra1_5)).thenDo ra6).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  have hmul_le : c.L_inv * (13 + 19 * c.L_inv) ≤ c.L_inv * (13 + 21 * c.L_inv) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨e2, hrun.mono (by unfold wtuDotCyc; omega) (by unfold wtuDotCyc; omega),
    hpe2, hinv', (hcs_e2 .x23 (by decide) (by decide) (by decide)).trans hx23,
    (hcs_e2 .x24 (by decide) (by decide) (by decide)).trans hx24,
    (hcs_e2 .x25 (by decide) (by decide) (by decide)).trans hx25, (hre2 .x26).trans hx26_e1, hmem_all, ?_⟩
  have hacc_a5 : getU a5 m.accPtr (2 * c.L_inv) = getU st m.accPtr (2 * c.L_inv) :=
    (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma5_m1]).trans
      (hmem_m1.getU_eq (by have := ctx.hm.acc_buf.lt_pow64; omega) (by left; unfold WtuMem.accPtr WtuMem.prodPtr WtuCfg.offProd; omega))
  have hprod_a5 : getU a5 (m.prodPtr c) (2 * c.L_inv) = getU m1 (m.prodPtr c) (2 * c.L_inv) :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hma5_m1]
  have hacc_e2 : getU e2 m.accPtr (2 * c.L_inv) = getU a6 m.accPtr (2 * c.L_inv) :=
    getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]
  rw [hacc_e2, Finset.sum_Ico_succ_top hl1]; rw [hacc_a5, hprod_a5] at hadd_a6
  have haddZ : ((getU a6 m.accPtr (2 * c.L_inv) : Nat) : Int) + ((a6.getReg .x10).toNat : Int) * (2 ^ (64 * (2 * c.L_inv)) : Int) =
      ((getU st m.accPtr (2 * c.L_inv) : Nat) : Int) + ((getU m1 (m.prodPtr c) (2 * c.L_inv) : Nat) : Int) := by exact_mod_cast hadd_a6
  have hmod1 : ((getU a6 m.accPtr (2 * c.L_inv) : Nat) : Int) % (2 ^ (64 * (2 * c.L_inv)) : Int) =
      (((getU st m.accPtr (2 * c.L_inv) : Nat) : Int) + ((getU m1 (m.prodPtr c) (2 * c.L_inv) : Nat) : Int)) % (2 ^ (64 * (2 * c.L_inv)) : Int) := by
    have h1 : ((getU a6 m.accPtr (2 * c.L_inv) : Nat) : Int) = ((getU st m.accPtr (2 * c.L_inv) : Nat) : Int) +
        ((getU m1 (m.prodPtr c) (2 * c.L_inv) : Nat) : Int) + (-((a6.getReg .x10).toNat : Int)) * (2 ^ (64 * (2 * c.L_inv)) : Int) := by linarith
    rw [h1, Int.add_mul_emod_self_right]
  rw [hmod1, Int.add_emod, hacc, ← getS_modEq_getU m1 (m.prodPtr c) (2 * c.L_inv), hprod_eq, Int.emod_emod, ← Int.add_emod]

private theorem dualWtu_roundU_rsh {regions : MemoryRegions} {image : Image}
    {base i j : Nat} {c : WtuCfg} {m : WtuMem} {s0 st : State}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st)
    (hi : i < j) (hj : j < c.k)
    (hW_bnd : ∀ r col, r < col → col < c.k →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ getS s0 (m.wEntry c r col) c.L_inv ∧
      getS s0 (m.wEntry c r col) c.L_inv ≤ (2 ^ (64 * c.w_inv - 1) : Int))
    (hpc : st.pc = pcAt (base + 66))
    (hacc : getS st m.accPtr (2 * c.L_inv) =
      ∑ l ∈ Finset.Icc (i + 1) j, getS s0 (m.wEntry c i l) c.L_inv * wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j) :
    let acc := ∑ l ∈ Finset.Icc (i + 1) j, getS s0 (m.wEntry c i l) c.L_inv * wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j
    let s_fp := roundShiftWords acc c.w_inv
    let u_ij := roundShiftWords s_fp c.w_inv
    ∃ r2 : State, GuardedRunsLe regions image st r2 (47 + 10 * c.L_inv) (47 + 10 * c.L_inv) ∧
      r2.pc = pcAt (base + 79) ∧ (∀ r, IsCalleeSaved r → r ≠ .x1 → r2.getReg r = st.getReg r) ∧
      r2.getReg .x10 = BitVec.ofNat 64 m.u1Ptr ∧ r2.getReg .x11 = BitVec.ofNat 64 (m.sFpPtr c) ∧
      MemExcept st r2 (fun a => InRange a (m.sFpPtr c) (m.sFpPtr c + 8 * c.L_inv) ∨ InRange a m.u1Ptr (m.u1Ptr + 8)) ∧
      getS r2 (m.sFpPtr c) c.L_inv = s_fp ∧ (rdW r2 m.u1Ptr).toInt = u_ij := by
  dsimp only
  set W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
  set acc := ∑ l ∈ Finset.Icc (i + 1) j, W_fn i l * wtuTRef c.w_inv W_fn l j
  set s_fp := roundShiftWords acc c.w_inv
  set u_ij := roundShiftWords s_fp c.w_inv
  have hk_b := ctx.hc.hk_bound; have hw_p := ctx.hc.hw_pos; have hw_b := ctx.hc.hw_bound
  have hLpos := ctx.hc.L_inv_pos; have hbase := ctx.hbase; have hblen := dualWtuSolveCode_length
  have hL_lt : c.L_inv < 2 ^ 20 := by unfold WtuCfg.L_inv; omega
  have ⟨_, _, hs_lo, hs_hi, hu_lo, hu_hi, _⟩ := wtuRef_bounds hw_p hk_b W_fn hW_bnd hi hj
  have hsl := ctx.sl_roundU
  have hpc0 : st.pc = pcAt (base + 66 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx5_3, hr3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx10_4, hr4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
  obtain ⟨t5, rt5, hp5, hm5, hx11_5, hr5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, rt6, hp6, hm6, hx12_6, hr6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, rt7, hp7, hm7, hx13_7, hr7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 (by decide)
  obtain ⟨t8, rt8, hp8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_t8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t8.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr8 r h1).trans ((hr7 r hne.2.2.2.2).trans ((hr6 r hne.2.2.2.1).trans ((hr5 r hne.2.2.1).trans
      ((hr4 r hne.2.1).trans ((hr3 r hne.1).trans ((hr2 r hne.1).trans (hr1 r hne.1)))))))
  have hm8_st : t8.mem = st.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hx10_t8 : t8.getReg .x10 = BitVec.ofNat 64 (m.sFpPtr c) := by
    rw [hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide),
        hx10_4, hr3 .x27 (by decide), hr2 .x27 (by decide), hr1 .x27 (by decide), inv.hs11,
        hx5_3, hx5_2, hx5_1, inv.hs6, slli1_eq_mul2 (by omega), slli1_eq_mul2 (by omega), slli3_eq_mul8 (by omega), bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold WtuMem.sFpPtr WtuMem.accPtr WtuCfg.offSFp; omega)
  have hx11_t8 : t8.getReg .x11 = BitVec.ofNat 64 m.accPtr :=
    (hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans (hx11_5.trans
      ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans inv.hs11)))))))
  have hx12_t8 : t8.getReg .x12 = BitVec.ofNat 64 c.w_inv :=
    (hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans (hx12_6.trans ((hr5 .x21 (by decide)).trans
      ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans inv.hs5)))))))
  have hx13_t8 : t8.getReg .x13 = BitVec.ofNat 64 c.L_inv :=
    (hr8 .x13 (by decide)).trans (hx13_7.trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans
      ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans inv.hs6)))))))
  have hacc_t8 : getS t8 m.accPtr (2 * c.L_inv) = acc := by
    have hu : getU t8 m.accPtr (2 * c.L_inv) = getU st m.accPtr (2 * c.L_inv) := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm8_st]
    exact (by unfold getS; rw [hu] : getS t8 _ _ = getS st _ _).trans hacc
  obtain ⟨r1, rr1, hpr1, hnt_r1, hmem_r1, hs_r1⟩ :=
    biRoundShiftWords_spec (ret := base + 74) (L_in := 2 * c.L_inv) ctx.sl_rsh ctx.hm.sFp_buf ctx.hm.acc_buf.toRead
      (Or.inr (by unfold WtuMem.accPtr WtuMem.sFpPtr WtuCfg.offSFp; omega)) hLpos
      (by unfold WtuCfg.L_inv; omega) (by omega) (by rw [hacc_t8]; exact hs_lo) (by rw [hacc_t8]; exact hs_hi)
      (by omega) hp8 (by rw [hx1_8, show base + 66 + 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 74 by omega])
      hx10_t8 hx11_t8 hx12_t8 hx13_t8
  rw [hacc_t8] at hs_r1
  have hpr1' : r1.pc = pcAt (base + 66 + 8) := by rw [hpr1]
  obtain ⟨u1, ru1, hpu1, hmu1, hx11_u1, hru1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpr1') hpr1' (by decide)
  obtain ⟨u2, ru2, hpu2, hmu2, hx10_u2, hru2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hpu1) hpu1 (by decide)
    ((hru1 .x8 (by decide)).trans ((hnt_r1 .x8 (by decide)).trans ((hcs_t8 .x8 (by decide) (by decide)).trans inv.hs0))) (by decide)
  obtain ⟨u3, ru3, hpu3, hmu3, hx12_u3, hru3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hpu2) hpu2 (by decide)
  obtain ⟨u4, ru4, hpu4, hmu4, hx13_u4, hru4⟩ := step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hpu3) hpu3 (by decide)
  rw [sext12_one] at hx13_u4
  obtain ⟨u5, ru5, hpu5, hmu5, hx1_u5, hru5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpu4) hpu4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_u5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → u5.getReg r = st.getReg r := fun r hr h1 => by
    have hne : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hru5 r h1).trans ((hru4 r hne.2.2.2.2).trans ((hru3 r hne.2.2.2.1).trans ((hru2 r hne.2.1).trans
      ((hru1 r hne.2.2.1).trans ((hnt_r1 r hne.1).trans (hcs_t8 r hr h1))))))
  have hmu5_r1 : u5.mem = r1.mem := hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))
  have hx10_u5 : u5.getReg .x10 = BitVec.ofNat 64 m.u1Ptr := (hru5 .x10 (by decide)).trans ((hru4 .x10 (by decide)).trans ((hru3 .x10 (by decide)).trans hx10_u2))
  have hx11_u5 : u5.getReg .x11 = BitVec.ofNat 64 (m.sFpPtr c) :=
    (hru5 .x11 (by decide)).trans ((hru4 .x11 (by decide)).trans ((hru3 .x11 (by decide)).trans ((hru2 .x11 (by decide)).trans (hx11_u1.trans ((hnt_r1 .x10 (by decide)).trans hx10_t8)))))
  have hx12_u5 : u5.getReg .x12 = BitVec.ofNat 64 c.w_inv :=
    (hru5 .x12 (by decide)).trans ((hru4 .x12 (by decide)).trans (hx12_u3.trans ((hru2 .x21 (by decide)).trans ((hru1 .x21 (by decide)).trans ((hnt_r1 .x21 (by decide)).trans ((hcs_t8 .x21 (by decide) (by decide)).trans inv.hs5))))))
  have hs_u5 : getS u5 (m.sFpPtr c) c.L_inv = s_fp := by
    have hu : getU u5 (m.sFpPtr c) c.L_inv = getU r1 (m.sFpPtr c) c.L_inv := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmu5_r1]
    exact (by unfold getS; rw [hu] : getS u5 _ _ = getS r1 _ _).trans hs_r1
  obtain ⟨r2, rr2, hpr2, hnt_r2, hmem_r2, hu_r2⟩ :=
    biRoundShiftWords_spec (ret := base + 79) (L_in := c.L_inv) ctx.sl_rsh ctx.hm.u1_buf ctx.hm.sFp_buf.toRead
      (Or.inl (by unfold WtuMem.u1Ptr WtuMem.sFpPtr WtuCfg.offSFp; omega)) (by decide)
      (by unfold WtuCfg.L_inv; omega) (by omega)
      (by rw [hs_u5]; dsimp only [s_fp, acc]; have : -(2 ^ (64 * 1 - 1) : Int) ≤ -(2 ^ 15 : Int) := (by decide); omega)
      (by rw [hs_u5]; dsimp only [s_fp, acc]; have : (2 ^ 15 : Int) ≤ (2 ^ (64 * 1 - 1) : Int) := (by decide); omega)
      (by omega) hpu5 (by rw [hx1_u5, show base + 66 + 8 + 1 + 1 + 1 + 1 + 1 = base + 79 by omega])
      hx10_u5 hx11_u5 hx12_u5 ((hru5 .x13 (by decide)).trans hx13_u4)
  rw [hs_u5] at hu_r2
  have rt1_8 := (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8)
  have ru1_5 := ((((ru1.thenDo ru2).thenDo ru3).thenDo ru4).thenDo ru5)
  refine ⟨r2, ((((GuardedRunsLe.of_exact rt1_8).thenDo rr1).thenDo (GuardedRunsLe.of_exact ru1_5)).thenDo rr2).mono (by omega) (by omega),
    hpr2, fun r hr h1 => (hnt_r2 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hcs_u5 r hr h1),
    (hnt_r2 .x10 (by decide)).trans hx10_u5, (hnt_r2 .x11 (by decide)).trans hx11_u5,
    (((MemExcept.of_mem_eq hm8_st _).trans (MemExcept.of_memOnlyIn hmem_r1 fun _ h1 h2 => Or.inl ⟨h1, h2⟩)).trans
      (MemExcept.of_mem_eq hmu5_r1 _)).trans (MemExcept.of_memOnlyIn hmem_r2 fun _ h1 h2 => Or.inr ⟨h1, by omega⟩),
    (hmem_r2.getS_eq (by have := ctx.hm.sFp_buf.lt_pow64; omega) (Or.inr (by unfold WtuMem.u1Ptr WtuMem.sFpPtr WtuCfg.offSFp; omega))).trans hs_u5, ?_⟩
  have h1 : getS r2 m.u1Ptr 1 = (rdW r2 m.u1Ptr).toInt := by
    unfold getS getU; simp only [Finset.range_one, Finset.sum_singleton, Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one]; rw [bv64_toInt_eq]
  rw [← h1, hu_r2]

private theorem dualWtu_roundU {regions : MemoryRegions} {image : Image}
    {base i j : Nat} {c : WtuCfg} {m : WtuMem} {s0 st : State}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st)
    (hi : i < j) (hj : j < c.k)
    (hW_bnd : ∀ r col, r < col → col < c.k →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ getS s0 (m.wEntry c r col) c.L_inv ∧
      getS s0 (m.wEntry c r col) c.L_inv ≤ (2 ^ (64 * c.w_inv - 1) : Int))
    (hpc : st.pc = pcAt (base + 66))
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (colUpperCount j))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 j) (hx25 : st.getReg .x25 = BitVec.ofNat 64 i)
    (hacc : getS st m.accPtr (2 * c.L_inv) =
      ∑ l ∈ Finset.Icc (i + 1) j, getS s0 (m.wEntry c i l) c.L_inv * wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j) :
    let W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
    let acc := ∑ l ∈ Finset.Icc (i + 1) j, W_fn i l * wtuTRef c.w_inv W_fn l j
    let s_fp := roundShiftWords acc c.w_inv
    let u_ij := roundShiftWords s_fp c.w_inv
    let ModRU : Nat → Prop := fun a =>
      InRange a (m.sFpPtr c) (m.sFpPtr c + 8 * c.L_inv) ∨ InRange a m.u1Ptr (m.u1Ptr + 8) ∨
      InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k))
    ∃ st' : State, GuardedRunsLe regions image st st' (wtuRoundUCyc c) (wtuRoundUCyc c) ∧
      st'.pc = pcAt (base + 84) ∧ WtuInv c m s0 st' ∧
      st'.getReg .x23 = BitVec.ofNat 64 (colUpperCount j) ∧ st'.getReg .x24 = BitVec.ofNat 64 j ∧
      st'.getReg .x25 = BitVec.ofNat 64 i ∧ st'.getReg .x11 = BitVec.ofNat 64 (m.sFpPtr c) ∧
      MemExcept st st' ModRU ∧ getS st' (m.sFpPtr c) c.L_inv = s_fp ∧ (rdW st' m.u1Ptr).toInt = u_ij ∧
      getH16 st' (m.uEntry i j) = u_ij ∧
      (∀ idx, idx < colUpperCount c.k → idx ≠ colUpperIdx i j → rdH st' (m.U_ptr + 2 * idx) = rdH st (m.U_ptr + 2 * idx)) := by
  dsimp only
  set W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
  set acc := ∑ l ∈ Finset.Icc (i + 1) j, W_fn i l * wtuTRef c.w_inv W_fn l j
  set s_fp := roundShiftWords acc c.w_inv
  set u_ij := roundShiftWords s_fp c.w_inv
  have hk_b := ctx.hc.hk_bound; have hw_p := ctx.hc.hw_pos
  have ⟨_, _, _, _, hu_lo, hu_hi, _⟩ := wtuRef_bounds hw_p hk_b W_fn hW_bnd hi hj
  have hsl := ctx.sl_roundU
  obtain ⟨r2, rr2, hpr2, hcs_r2, hx10_r2, hx11_r2, hmem_r2, hs_r2, hu_word_r2⟩ :=
    dualWtu_roundU_rsh ctx inv hi hj hW_bnd hpc hacc
  have hpr2' : r2.pc = pcAt (base + 66 + 13) := by rw [hpr2]
  have haddr_u1 : r2.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (m.u1Ptr + 8 * 0) := by
    rw [hx10_r2, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]
  obtain ⟨v1, rv1, hpv1, hmv1, hx6_v1, hrv1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpr2') hpr2' ctx.hm.u1_buf.toRead (by decide) haddr_u1 (by decide)
  obtain ⟨v2, rv2, hpv2, hmv2, hx5_v2, hrv2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hpv1) hpv1 (by decide)
  obtain ⟨v3, rv3, hpv3, hmv3, hx5_v3, hrv3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpv2) hpv2 (by decide)
  obtain ⟨v4, rv4, hpv4, hmv4, hx5_v4, hrv4⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpv3) hpv3 (by decide)
  have hidx_lt := colUpperIdx_lt hi hj
  have hidx_small : colUpperIdx i j < 2 ^ 31 := by
    have : colUpperCount c.k ≤ c.k * c.k := (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left c.k (Nat.sub_le c.k 1))
    have hkk : c.k * c.k ≤ 2 ^ 15 * 2 ^ 15 := Nat.mul_le_mul hk_b hk_b; omega
  have hcol_add_lt : colUpperCount j + i < 2 ^ 63 := by have := hidx_small; unfold colUpperIdx at this; unfold colUpperCount; omega
  have hx5_uaddr : v4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (m.uEntry i j) := by
    rw [sext12_zero, BitVec.add_zero, hx5_v4, hrv3 .x19 (by decide), hrv2 .x19 (by decide), hrv1 .x19 (by decide),
        hcs_r2 .x19 (by decide) (by decide), inv.hs3, hx5_v3, hx5_v2, hrv1 .x23 (by decide),
        hcs_r2 .x23 (by decide) (by decide), hx23, hrv1 .x25 (by decide), hcs_r2 .x25 (by decide) (by decide), hx25,
        bv64_add, slli1_eq_mul2 hcol_add_lt, bv64_add]; rfl
  obtain ⟨hmem_u, halign_u, hperm_u⟩ := ctx.hm.hU.half hidx_lt
  obtain ⟨v5, rv5, hpv5, hwr_h, hoth_h, hoth_w, hrv5⟩ := step_sh_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hpv4) hpv4 hx5_uaddr hmem_u halign_u hperm_u
  have hmv4_r2 : v4.mem = r2.mem := hmv4.trans (hmv3.trans (hmv2.trans hmv1))
  let ModRU : Nat → Prop := fun a =>
    InRange a (m.sFpPtr c) (m.sFpPtr c + 8 * c.L_inv) ∨ InRange a m.u1Ptr (m.u1Ptr + 8) ∨
    InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k))
  have hmem_v5 : MemExcept v4 v5 ModRU := fun a ha hnot => by
    apply hoth_w a ha; intro heq; apply hnot; right; right
    have hdw_align : ((m.uEntry i j) / 8) * 8 = m.U_ptr + 8 * (colUpperIdx i j / 4) := by unfold WtuMem.uEntry; have := ctx.hm.hU.1; omega
    have hdw_lt : colUpperIdx i j / 4 < halfWordsFor (colUpperCount c.k) := by unfold halfWordsFor; omega
    rw [heq, hdw_align]; exact ⟨by omega, by omega⟩
  have hmem_st_v4 : MemExcept st v4 (fun a => InRange a (m.sFpPtr c) (m.sFpPtr c + 8 * c.L_inv) ∨ InRange a m.u1Ptr (m.u1Ptr + 8)) :=
    hmem_r2.trans (MemExcept.of_mem_eq hmv4_r2 _)
  have hmem_all : MemExcept st v5 ModRU := (hmem_st_v4.mono fun _ ha => by rcases ha with h | h; exact Or.inl h; exact Or.inr (Or.inl h)).trans hmem_v5
  have hcs_v5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → v5.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrv5 r).trans ((hrv4 r hne.1).trans ((hrv3 r hne.1).trans ((hrv2 r hne.1).trans ((hrv1 r hne.2).trans (hcs_r2 r hr h1)))))
  have hinv' : WtuInv c m s0 v5 :=
    inv.preserve_except ctx.hm.hscr.lt_pow64 hmem_all
      (fun a ha => by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨by unfold WtuMem.sFpPtr WtuCfg.offSFp at h1; omega, by unfold WtuMem.sFpPtr WtuCfg.offSFp WtuCfg.scratchWords at *; omega⟩)
        · exact Or.inr (Or.inr ⟨by unfold WtuMem.u1Ptr at h1; omega, by unfold WtuMem.u1Ptr WtuCfg.scratchWords at *; omega⟩)
        · exact Or.inr (Or.inl ⟨h1, h2⟩))
      (fun k hk ha => by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · unfold WtuMem.sFpPtr WtuCfg.offSFp at h1; omega
        · unfold WtuMem.u1Ptr at h1; omega
        · have := ctx.hm.hU_S; unfold DisjointBuf WtuCfg.scratchWords at this; rcases this with hd | hd <;> omega)
      (fun r hr => hcs_v5 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have rv1_5 := ((((rv1.thenDo rv2).thenDo rv3).thenDo rv4).thenDo rv5)
  have hdisj_U_s : ∀ a, InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k)) →
      ¬InRange a (m.sFpPtr c) (m.sFpPtr c + 8 * c.L_inv) ∧ ¬InRange a m.u1Ptr (m.u1Ptr + 8) := fun a ⟨h1, h2⟩ => by
    have := ctx.hm.hU_S; unfold DisjointBuf WtuMem.sFpPtr WtuMem.u1Ptr WtuCfg.offSFp WtuCfg.scratchWords at *
    constructor <;> (intro ⟨h3, h4⟩; rcases this with hd | hd <;> omega)
  refine ⟨v5, (rr2.thenDo (GuardedRunsLe.of_exact rv1_5)).mono (by unfold wtuRoundUCyc; omega) (by unfold wtuRoundUCyc; omega),
    by rw [hpv5], hinv', (hcs_v5 .x23 (by decide) (by decide)).trans hx23, (hcs_v5 .x24 (by decide) (by decide)).trans hx24,
    (hcs_v5 .x25 (by decide) (by decide)).trans hx25,
    (hrv5 .x11).trans ((hrv4 .x11 (by decide)).trans ((hrv3 .x11 (by decide)).trans ((hrv2 .x11 (by decide)).trans ((hrv1 .x11 (by decide)).trans hx11_r2)))),
    hmem_all, ?_, ?_, ?_, ?_⟩
  · have hu : getU v5 (m.sFpPtr c) c.L_inv = getU r2 (m.sFpPtr c) c.L_inv := getU_congr fun w hw => by
      have ha64 : m.sFpPtr c + 8 * w < 2 ^ 64 := by have := ctx.hm.sFp_buf.lt_pow64; omega
      rw [hoth_w _ ha64 (by
        intro heq; have hdw : ((m.uEntry i j) / 8) * 8 = m.U_ptr + 8 * (colUpperIdx i j / 4) := by unfold WtuMem.uEntry; have := ctx.hm.hU.1; omega
        have hdw_lt : colUpperIdx i j / 4 < halfWordsFor (colUpperCount c.k) := by unfold halfWordsFor; omega
        have := ctx.hm.hU_S; unfold DisjointBuf WtuMem.sFpPtr WtuCfg.offSFp WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega)]
      unfold rdW MachineState.getMem; rw [hmv4_r2]
    exact (by unfold getS; rw [hu] : getS v5 _ _ = getS r2 _ _).trans hs_r2
  · have hu1_eq : rdW v5 m.u1Ptr = rdW r2 m.u1Ptr := by
      have ha64 : m.u1Ptr < 2 ^ 64 := by have := ctx.hm.u1_buf.lt_pow64; omega
      rw [hoth_w _ ha64 (by
        intro heq; have hdw : ((m.uEntry i j) / 8) * 8 = m.U_ptr + 8 * (colUpperIdx i j / 4) := by unfold WtuMem.uEntry; have := ctx.hm.hU.1; omega
        have hdw_lt : colUpperIdx i j / 4 < halfWordsFor (colUpperCount c.k) := by unfold halfWordsFor; omega
        have := ctx.hm.hU_S; unfold DisjointBuf WtuMem.u1Ptr WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega)]
      unfold rdW MachineState.getMem; rw [hmv4_r2]
    rw [hu1_eq]; exact hu_word_r2
  · unfold getH16; rw [hwr_h, hrv4 .x6 (by decide), hrv3 .x6 (by decide), hrv2 .x6 (by decide), hx6_v1, Nat.mul_zero, Nat.add_zero]
    exact (truncate16_toInt_eq (by rw [hu_word_r2]; exact hu_lo) (by rw [hu_word_r2]; exact hu_hi)).trans hu_word_r2
  · intro idx hidx hne
    have ha64 : m.U_ptr + 2 * idx < 2 ^ 64 := by have := ctx.hm.hU.lt_pow64; unfold halfWordsFor at this; omega
    have ha2 : (m.U_ptr + 2 * idx) % 2 = 0 := by have := ctx.hm.hU.1; omega
    rw [hoth_h _ ha64 ha2 (by unfold WtuMem.uEntry; omega)]
    exact rdH_eq_of_memExcept_U ctx.hm.hU hmem_st_v4 (fun dw hdw h => by
      rcases h with h1 | h1; exact (hdisj_U_s _ ⟨by omega, by omega⟩).1 h1; exact (hdisj_U_s _ ⟨by omega, by omega⟩).2 h1) hidx

private theorem dualWtu_subT_shift {regions : MemoryRegions} {image : Image}
    {base : Nat} {u_ij : Int} {c : WtuCfg} {m : WtuMem} {s0 st : State}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st)
    (hpc : st.pc = pcAt (base + 84)) (hx11 : st.getReg .x11 = BitVec.ofNat 64 (m.sFpPtr c))
    (hu1 : (rdW st m.u1Ptr).toInt = u_ij) :
    ∃ p4 : State, GuardedRunsLe regions image st p4 (11 + 6 * c.L_inv) (11 + 6 * c.L_inv) ∧
      p4.pc = pcAt (base + 92) ∧ (∀ r, IsCalleeSaved r → r ≠ .x1 → p4.getReg r = st.getReg r) ∧
      p4.getReg .x10 = BitVec.ofNat 64 (m.uShiftPtr c) ∧
      MemExcept st p4 (fun a => InRange a (m.uShiftPtr c) (m.uShiftPtr c + 8 * c.L_inv)) ∧
      getS p4 (m.uShiftPtr c) c.L_inv = u_ij * (2 ^ (64 * c.w_inv) : Int) := by
  have hw_b := ctx.hc.hw_bound; have hbase := ctx.hbase; have hblen := dualWtuSolveCode_length
  have hL_lt : c.L_inv < 2 ^ 20 := by unfold WtuCfg.L_inv; omega
  have hsl := ctx.sl_subT
  have hpc0 : st.pc = pcAt (base + 84 + 0) := hpc
  obtain ⟨t1, rt1, hp1, hm1, hx5_1, hr1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨t2, rt2, hp2, hm2, hx10_2, hr2⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, rt3, hp3, hm3, hx11_3, hr3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨t4, rt4, hp4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_t4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr4 r h1).trans ((hr3 r hne.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))
  have hm4_st : t4.mem = st.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx10_t4 : t4.getReg .x10 = BitVec.ofNat 64 (m.uShiftPtr c) := by
    rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hx10_2, hr1 .x11 (by decide), hx11, hx5_1, inv.hs6, slli3_eq_mul8 (by omega), bv64_add]
    exact congrArg (BitVec.ofNat 64) (by unfold WtuMem.uShiftPtr WtuMem.sFpPtr WtuCfg.offUShift WtuCfg.offSFp; omega)
  obtain ⟨z1, rz1, hpz1, hnt_z1, hmem_z1, hzero_z1⟩ :=
    biZero_spec (ret := base + 88) ctx.sl_zero ctx.hm.uShift_buf (by omega) (by omega) hp4
      (by rw [hx1_4, show base + 84 + 0 + 1 + 1 + 1 + 1 = base + 88 by omega]) hx10_t4
      ((hr4 .x11 (by decide)).trans (hx11_3.trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans inv.hs6))))
  have hpz1' : z1.pc = pcAt (base + 84 + 4) := by rw [hpz1]
  have haddr_u1 : z1.getReg .x8 + signExtend12 (104 : BitVec 12) = BitVec.ofNat 64 (m.u1Ptr + 8 * 0) := by
    rw [hnt_z1 .x8 (by decide), hcs_t4 .x8 (by decide) (by decide), inv.hs0,
        show signExtend12 (104 : BitVec 12) = BitVec.ofNat 64 104 from rfl, bv64_add]; rfl
  obtain ⟨p1, rp1, hpp1, hmp1, hx6_p1, hrp1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hpz1') hpz1' ctx.hm.u1_buf.toRead (by decide) haddr_u1 (by decide)
  obtain ⟨p2, rp2, hpp2, hmp2, hx5_p2, hrp2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hpp1) hpp1 (by decide)
  obtain ⟨p3, rp3, hpp3, hmp3, hx5_p3, hrp3⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hpp2) hpp2 (by decide)
  have hx10_p3 : p3.getReg .x10 = BitVec.ofNat 64 (m.uShiftPtr c) :=
    (hrp3 .x10 (by decide)).trans ((hrp2 .x10 (by decide)).trans ((hrp1 .x10 (by decide)).trans ((hnt_z1 .x10 (by decide)).trans hx10_t4)))
  have haddr_top : p3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (m.uShiftPtr c + 8 * c.w_inv) := by
    rw [sext12_zero, BitVec.add_zero, hx5_p3, hrp2 .x10 (by decide), hrp1 .x10 (by decide), hnt_z1 .x10 (by decide), hx10_t4,
        hx5_p2, hrp1 .x21 (by decide), hnt_z1 .x21 (by decide), hcs_t4 .x21 (by decide) (by decide), inv.hs5, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨p4, rp4, hpp4, hwr_top, hfr_top, hrp4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hpp3) hpp3 ctx.hm.uShift_buf (by unfold WtuCfg.L_inv; omega) haddr_top
  have hmp3_z1 : p3.mem = z1.mem := hmp3.trans (hmp2.trans hmp1)
  have hzero_rd : ∀ k, k < c.w_inv → rdW p4 (m.uShiftPtr c + 8 * k) = 0#64 := fun k hk => by
    have ha64 : m.uShiftPtr c + 8 * k < 2 ^ 64 := by have := ctx.hm.uShift_buf.lt_pow64; unfold WtuCfg.L_inv at this; omega
    rw [hfr_top _ ha64 (by omega), show rdW p3 _ = rdW z1 _ by unfold rdW MachineState.getMem; rw [hmp3_z1]]
    have hterm_le : (rdW z1 (m.uShiftPtr c + 8 * k)).toNat * 2 ^ (64 * k) ≤ getU z1 (m.uShiftPtr c) c.L_inv :=
      Finset.single_le_sum (f := fun idx => (rdW z1 (m.uShiftPtr c + 8 * idx)).toNat * 2 ^ (64 * idx)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by unfold WtuCfg.L_inv; omega))
    rw [hzero_z1] at hterm_le; have hpos : 0 < 2 ^ (64 * k) := by positivity
    exact BitVec.eq_of_toNat_eq (by rw [show (rdW z1 (m.uShiftPtr c + 8 * k)).toNat = 0 by nlinarith]; rfl)
  have hu1_z1 : rdW z1 m.u1Ptr = rdW st m.u1Ptr := by
    rw [hmem_z1 _ (by have := ctx.hm.u1_buf.lt_pow64; omega) (Or.inl (by unfold WtuMem.u1Ptr WtuMem.uShiftPtr WtuCfg.offUShift; omega))]
    unfold rdW MachineState.getMem; rw [hm4_st]
  have rt1_4 := (((rt1.thenDo rt2).thenDo rt3).thenDo rt4); have rp1_4 := (((rp1.thenDo rp2).thenDo rp3).thenDo rp4)
  refine ⟨p4, (((GuardedRunsLe.of_exact rt1_4).thenDo rz1).thenDo (GuardedRunsLe.of_exact rp1_4)).mono (by omega) (by omega),
    hpp4, fun r hr h1 => by
      have hne : IsNotTemp r ∧ r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrp4 r).trans ((hrp3 r hne.2.1).trans ((hrp2 r hne.2.1).trans ((hrp1 r hne.2.2).trans ((hnt_z1 r hne.1).trans (hcs_t4 r hr h1))))),
    (hrp4 .x10).trans hx10_p3,
    (((MemExcept.of_mem_eq hm4_st _).trans (MemExcept.of_memOnlyIn hmem_z1 fun _ h1 h2 => ⟨h1, h2⟩)).trans
      (MemExcept.of_mem_eq hmp3_z1 _)).trans (fun a ha hnot => hfr_top a ha fun heq => hnot ⟨by rw [heq]; omega, by rw [heq]; unfold WtuCfg.L_inv; omega⟩), ?_⟩
  change getS p4 (m.uShiftPtr c) (c.w_inv + 1) = _
  rw [getS_top_word_only hzero_rd hwr_top, hrp3 .x6 (by decide), hrp2 .x6 (by decide), hx6_p1, Nat.mul_zero, Nat.add_zero, hu1_z1, hu1]

private theorem dualWtu_subT {regions : MemoryRegions} {image : Image}
    {base i j : Nat} {c : WtuCfg} {m : WtuMem} {s0 st : State}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st)
    (hi : i < j) (hj : j < c.k)
    (_hW_bnd : ∀ r col, r < col → col < c.k →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ getS s0 (m.wEntry c r col) c.L_inv ∧
      getS s0 (m.wEntry c r col) c.L_inv ≤ (2 ^ (64 * c.w_inv - 1) : Int))
    (hpc : st.pc = pcAt (base + 84)) (hx11 : st.getReg .x11 = BitVec.ofNat 64 (m.sFpPtr c))
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (colUpperCount j))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 j) (hx25 : st.getReg .x25 = BitVec.ofNat 64 i)
    (hs_fp : getS st (m.sFpPtr c) c.L_inv =
      roundShiftWords (∑ l ∈ Finset.Icc (i + 1) j, getS s0 (m.wEntry c i l) c.L_inv * wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j) c.w_inv)
    (hu1 : (rdW st m.u1Ptr).toInt =
      roundShiftWords (roundShiftWords (∑ l ∈ Finset.Icc (i + 1) j, getS s0 (m.wEntry c i l) c.L_inv * wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) l j) c.w_inv) c.w_inv) :
    let ModST : Nat → Prop := fun a =>
      InRange a (m.uShiftPtr c) (m.uShiftPtr c + 8 * c.L_inv) ∨ InRange a (m.tEntry c i j) (m.tEntry c i j + 8 * c.L_inv)
    ∃ st' : State, GuardedRunsLe regions image st st' (wtuSubTCyc c) (wtuSubTCyc c) ∧
      st'.pc = pcAt (base + 37) ∧ WtuInv c m s0 st' ∧
      st'.getReg .x23 = BitVec.ofNat 64 (colUpperCount j) ∧ st'.getReg .x24 = BitVec.ofNat 64 j ∧
      st'.getReg .x25 = BitVec.ofNat 64 i ∧ MemExcept st st' ModST ∧
      getS st' (m.tEntry c i j) c.L_inv = wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) i j := by
  dsimp only
  set W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
  set acc := ∑ l ∈ Finset.Icc (i + 1) j, W_fn i l * wtuTRef c.w_inv W_fn l j
  set s_fp := roundShiftWords acc c.w_inv
  set u_ij := roundShiftWords s_fp c.w_inv
  have hk_b := ctx.hc.hk_bound; have hw_p := ctx.hc.hw_pos; have hw_b := ctx.hc.hw_bound
  have hLpos := ctx.hc.L_inv_pos; have hkkL := ctx.hc.kkL_lt; have hbase := ctx.hbase; have hblen := dualWtuSolveCode_length
  have hL_lt : c.L_inv < 2 ^ 20 := by unfold WtuCfg.L_inv; omega
  have hsl := ctx.sl_subT
  obtain ⟨p4, rp4, hpp4, hcs_p4, hx10_p4, hmem_p4, huShift_val⟩ := dualWtu_subT_shift ctx inv hpc hx11 hu1
  have hpp4' : p4.pc = pcAt (base + 84 + 8) := by rw [hpp4]
  obtain ⟨q1, rq1, hpq1, hmq1, hx11_q1, hrq1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpp4') hpp4' (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx5_q2, hrq2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 9) (by decide) hpq1) hpq1 (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx12_q3, hrq3⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 10) (by decide) hpq2) hpq2 (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx5_q4, hrq4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 11) (by decide) hpq3) hpq3 (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx5_q5, hrq5⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 12) (by decide) hpq4) hpq4 (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx5_q6, hrq6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 13) (by decide) hpq5) hpq5 (by decide)
  obtain ⟨q7, rq7, hpq7, hmq7, hx5_q7, hrq7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 14) (by decide) hpq6) hpq6 (by decide)
  obtain ⟨q8, rq8, hpq8, hmq8, hx10_q8, hrq8⟩ := step_add_ex (regions := regions) (fetch_of_slice hsl (k := 15) (by decide) hpq7) hpq7 (by decide)
  obtain ⟨q9, rq9, hpq9, hmq9, hx13_q9, hrq9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 16) (by decide) hpq8) hpq8 (by decide)
  obtain ⟨q10, rq10, hpq10, hmq10, hx1_q10, hrq10⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 17) (by decide) hpq9) hpq9 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_q10 : ∀ r, IsCalleeSaved r → r ≠ .x1 → q10.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrq10 r h1).trans ((hrq9 r hne.2.2.2.2).trans ((hrq8 r hne.2.1).trans ((hrq7 r hne.1).trans ((hrq6 r hne.1).trans
      ((hrq5 r hne.1).trans ((hrq4 r hne.1).trans ((hrq3 r hne.2.2.2.1).trans ((hrq2 r hne.1).trans ((hrq1 r hne.2.2.1).trans (hcs_p4 r hr h1))))))))))
  have hmq10_p4 : q10.mem = p4.mem := hmq10.trans (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))))
  have hikj_lt : (i * c.k + j) * c.L_inv < 2 ^ 50 := by
    have h1 := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_inv (show i * c.k + j ≤ c.k * c.k by omega); omega
  have hx10_q10 : q10.getReg .x10 = BitVec.ofNat 64 (m.tEntry c i j) := by
    rw [hrq10 .x10 (by decide), hrq9 .x10 (by decide), hx10_q8,
        hrq7 .x18 (by decide), hrq6 .x18 (by decide), hrq5 .x18 (by decide), hrq4 .x18 (by decide),
        hrq3 .x18 (by decide), hrq2 .x18 (by decide), hrq1 .x18 (by decide), hcs_p4 .x18 (by decide) (by decide), inv.hs2,
        hx5_q7, hx5_q6, hx5_q5, hx5_q4,
        hrq3 .x25 (by decide), hrq2 .x25 (by decide), hrq1 .x25 (by decide), hcs_p4 .x25 (by decide) (by decide), hx25,
        hrq3 .x20 (by decide), hrq2 .x20 (by decide), hrq1 .x20 (by decide), hcs_p4 .x20 (by decide) (by decide), inv.hs4,
        hrq4 .x24 (by decide), hrq3 .x24 (by decide), hrq2 .x24 (by decide), hrq1 .x24 (by decide), hcs_p4 .x24 (by decide) (by decide), hx24,
        hrq5 .x22 (by decide), hrq4 .x22 (by decide), hrq3 .x22 (by decide), hrq2 .x22 (by decide), hrq1 .x22 (by decide),
        hcs_p4 .x22 (by decide) (by decide), inv.hs6, ← BitVec.ofNat_mul, bv64_add, ← BitVec.ofNat_mul, slli3_eq_mul8 (by omega), bv64_add]; rfl
  have hx11_q10 : q10.getReg .x11 = BitVec.ofNat 64 (m.uShiftPtr c) :=
    (hrq10 .x11 (by decide)).trans ((hrq9 .x11 (by decide)).trans ((hrq8 .x11 (by decide)).trans ((hrq7 .x11 (by decide)).trans
      ((hrq6 .x11 (by decide)).trans ((hrq5 .x11 (by decide)).trans ((hrq4 .x11 (by decide)).trans ((hrq3 .x11 (by decide)).trans ((hrq2 .x11 (by decide)).trans (hx11_q1.trans hx10_p4)))))))))
  have hx12_q10 : q10.getReg .x12 = BitVec.ofNat 64 (m.sFpPtr c) := by
    rw [hrq10 .x12 (by decide), hrq9 .x12 (by decide), hrq8 .x12 (by decide), hrq7 .x12 (by decide),
        hrq6 .x12 (by decide), hrq5 .x12 (by decide), hrq4 .x12 (by decide), hx12_q3, hrq2 .x11 (by decide), hx11_q1, hx10_p4,
        hx5_q2, hrq1 .x22 (by decide), hcs_p4 .x22 (by decide) (by decide), inv.hs6, slli3_eq_mul8 (by omega)]
    have hlt64 := ctx.hm.uShift_buf.lt_pow64; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by unfold WtuMem.uShiftPtr WtuMem.sFpPtr WtuCfg.offUShift WtuCfg.offSFp at *; omega)]
    unfold WtuMem.uShiftPtr WtuMem.sFpPtr WtuCfg.offUShift WtuCfg.offSFp at *; omega
  have hx13_q10 : q10.getReg .x13 = BitVec.ofNat 64 c.L_inv :=
    (hrq10 .x13 (by decide)).trans (hx13_q9.trans ((hrq8 .x22 (by decide)).trans ((hrq7 .x22 (by decide)).trans
      ((hrq6 .x22 (by decide)).trans ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans
        ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans ((hcs_p4 .x22 (by decide) (by decide)).trans inv.hs6))))))))))
  have hdisj_TuS : m.tEntry c i j = m.uShiftPtr c ∨ m.tEntry c i j + 8 * c.L_inv ≤ m.uShiftPtr c ∨ m.uShiftPtr c + 8 * c.L_inv ≤ m.tEntry c i j := by
    right; have h1 := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_inv (show i * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2
    have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuMem.uShiftPtr WtuCfg.offUShift WtuCfg.scratchWords at *; rcases this with h | h <;> [left; right] <;> omega
  have hdisj_TsF : m.tEntry c i j = m.sFpPtr c ∨ m.tEntry c i j + 8 * c.L_inv ≤ m.sFpPtr c ∨ m.sFpPtr c + 8 * c.L_inv ≤ m.tEntry c i j := by
    right; have h1 := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_inv (show i * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2
    have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuMem.sFpPtr WtuCfg.offSFp WtuCfg.scratchWords at *; rcases this with h | h <;> [left; right] <;> omega
  obtain ⟨sb, rsb, hpsb, hcs_sb, hmem_sb, _, hsub_sb⟩ :=
    biSub_spec (ret := base + 102) ctx.sl_sub (ctx.hm.tEntry_buf (show i < c.k by omega) hj) ctx.hm.uShift_buf.toRead ctx.hm.sFp_buf.toRead
      hdisj_TuS hdisj_TsF (by omega) (by omega) hpq10
      (by rw [hx1_q10, show base + 84 + 8 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 102 by omega]) hx10_q10 hx11_q10 hx12_q10 hx13_q10
  have hpsb' : sb.pc = pcAt (base + 84 + 18) := by rw [hpsb]
  obtain ⟨ef, ref, hpef, hmef, href⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl (k := 18) (by decide) hpsb') hpsb' (pcAt_jl base (by omega) (by decide) (by decide))
  let ModST : Nat → Prop := fun a => InRange a (m.uShiftPtr c) (m.uShiftPtr c + 8 * c.L_inv) ∨ InRange a (m.tEntry c i j) (m.tEntry c i j + 8 * c.L_inv)
  have hmem_all : MemExcept st ef ModST :=
    (((hmem_p4.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq hmq10_p4 ModST)).trans (MemExcept.of_memOnlyIn hmem_sb fun _ h1 h2 => Or.inr ⟨h1, h2⟩)).trans (MemExcept.of_mem_eq hmef ModST)
  have hcs_ef : ∀ r, IsCalleeSaved r → r ≠ .x1 → ef.getReg r = st.getReg r := fun r hr h1 => (href r).trans ((hcs_sb r hr).trans (hcs_q10 r hr h1))
  have hinv' : WtuInv c m s0 ef :=
    inv.preserve_except ctx.hm.hscr.lt_pow64 hmem_all
      (fun a ha => by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨by unfold WtuMem.uShiftPtr WtuCfg.offUShift at h1; omega, by unfold WtuMem.uShiftPtr WtuCfg.offUShift WtuCfg.scratchWords at *; omega⟩)
        · have h1' := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
          have h2' := Nat.mul_le_mul_right c.L_inv (show i * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
          exact Or.inl ⟨by unfold WtuMem.tEntry at h1; omega, by unfold WtuMem.tEntry at h2; omega⟩)
      (fun k hk ha => by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · unfold WtuMem.uShiftPtr WtuCfg.offUShift at h1; omega
        · have h1' := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
          have h2' := Nat.mul_le_mul_right c.L_inv (show i * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
          have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega)
      (fun r hr => hcs_ef r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have rq1_10 := (((((((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6).thenDo rq7).thenDo rq8).thenDo rq9).thenDo rq10)
  have hrun := ((rp4.thenDo (GuardedRunsLe.of_exact rq1_10)).thenDo rsb).thenDo (GuardedRunsLe.of_exact ref)
  refine ⟨ef, hrun.mono (by unfold wtuSubTCyc; omega) (by unfold wtuSubTCyc; omega),
    hpef, hinv', (hcs_ef .x23 (by decide) (by decide)).trans hx23, (hcs_ef .x24 (by decide) (by decide)).trans hx24,
    (hcs_ef .x25 (by decide) (by decide)).trans hx25, hmem_all, ?_⟩
  have hT_ef : getS ef (m.tEntry c i j) c.L_inv = getS sb (m.tEntry c i j) c.L_inv := by
    have hu : getU ef (m.tEntry c i j) c.L_inv = getU sb (m.tEntry c i j) c.L_inv := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmef]
    unfold getS; rw [hu]
  have huS_q10 : getS q10 (m.uShiftPtr c) c.L_inv = u_ij * (2 ^ (64 * c.w_inv) : Int) := by
    have hu : getU q10 (m.uShiftPtr c) c.L_inv = getU p4 (m.uShiftPtr c) c.L_inv := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmq10_p4]
    exact (by unfold getS; rw [hu] : getS q10 _ _ = getS p4 _ _).trans huShift_val
  have hsF_q10 : getS q10 (m.sFpPtr c) c.L_inv = s_fp :=
    ((hmem_p4.trans (MemExcept.of_mem_eq hmq10_p4 _)).getS_eq (by have := ctx.hm.sFp_buf.lt_pow64; omega) fun _ _ ⟨h1, _⟩ => by
      unfold WtuMem.sFpPtr WtuMem.uShiftPtr WtuCfg.offSFp WtuCfg.offUShift at h1; omega).trans hs_fp
  have ⟨ht_lo, ht_hi⟩ := wtuTRef_size_reduced hw_p W_fn hi
  have hwtu_eq : wtuTRef c.w_inv W_fn i j = u_ij * (2 ^ (64 * c.w_inv) : Int) - s_fp := by
    unfold wtuTRef; rw [wtuPairRef_of_lt c.w_inv W_fn hi]; push_cast; rfl
  have hpow_le : (2 ^ (64 * c.w_inv - 1) : Int) < (2 ^ (64 * c.L_inv - 1) : Int) := by
    have : 2 ^ (64 * c.w_inv - 1) < 2 ^ (64 * c.L_inv - 1) := Nat.pow_lt_pow_right (by decide) (by unfold WtuCfg.L_inv; omega)
    exact_mod_cast this
  rw [hT_ef, biSub_signed_of_unsigned hLpos hsub_sb (by rw [huS_q10, hsF_q10, ← hwtu_eq]; omega)
        (by rw [huS_q10, hsF_q10, ← hwtu_eq]; omega), huS_q10, hsF_q10, ← hwtu_eq]

-- =====================================================================
-- Section 3: Column Step, Master `dualWtuSolve_spec` & Matrix Bridge
-- =====================================================================

private theorem dualWtu_col_diag {regions : MemoryRegions} {image : Image}
    {base j : Nat} {c : WtuCfg} {m : WtuMem} {s0 st : State}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st) (hj : j < c.k)
    (hpc : st.pc = pcAt (base + 24))
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (colUpperCount j))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 j) :
    let W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
    ∃ d5 : State, GuardedRunsLe regions image st d5 (18 + 6 * c.L_inv) (18 + 6 * c.L_inv) ∧
      d5.pc = pcAt (base + 37) ∧ WtuInv c m s0 d5 ∧
      d5.getReg .x23 = BitVec.ofNat 64 (colUpperCount j) ∧
      d5.getReg .x24 = BitVec.ofNat 64 j ∧ d5.getReg .x25 = BitVec.ofNat 64 j ∧
      MemExcept st d5 (fun a => InRange a (m.tEntry c j j) (m.tEntry c j j + 8 * c.L_inv)) ∧
      getS d5 (m.tEntry c j j) c.L_inv = wtuTRef c.w_inv W_fn j j := by
  dsimp only
  set W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
  have hk_b := ctx.hc.hk_bound; have hw_p := ctx.hc.hw_pos; have hw_b := ctx.hc.hw_bound
  have hLpos := ctx.hc.L_inv_pos; have hkkL := ctx.hc.kkL_lt; have hbase := ctx.hbase; have hblen := dualWtuSolveCode_length
  have hL_lt : c.L_inv < 2 ^ 20 := by unfold WtuCfg.L_inv; omega
  have hslCI := ctx.sl_colInit
  have hpc0 : st.pc = pcAt (base + 24 + 0) := hpc
  have hlt_jk : (st.getReg .x24).toNat < (st.getReg .x20).toNat := by
    rw [hx24, inv.hs4, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨c1, rc1, hpc1, hmc1, hrc1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslCI (k := 0) (by decide) hpc0) hpc0 hlt_jk
  obtain ⟨c2, rc2, hpc2, hmc2, hx5_c2, hrc2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslCI (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx5_c3, hrc3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslCI (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx5_c4, hrc4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslCI (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨c5, rc5, hpc5, hmc5, hx5_c5, hrc5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslCI (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨c6, rc6, hpc6, hmc6, hx10_c6, hrc6⟩ := step_add_ex (regions := regions) (fetch_of_slice hslCI (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨c7, rc7, hpc7, hmc7, hx11_c7, hrc7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslCI (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨c8, rc8, hpc8, hmc8, hx1_c8, hrc8⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslCI (k := 7) (by decide) hpc7) hpc7 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_c8 : ∀ r, IsCalleeSaved r → r ≠ .x1 → c8.getReg r = st.getReg r := fun r hr h1 => by
    have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrc8 r h1).trans ((hrc7 r hne.2.2).trans ((hrc6 r hne.2.1).trans ((hrc5 r hne.1).trans ((hrc4 r hne.1).trans ((hrc3 r hne.1).trans ((hrc2 r hne.1).trans (hrc1 r)))))))
  have hmc8_st : c8.mem = st.mem := hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))
  have hjkj_lt : (j * c.k + j) * c.L_inv < 2 ^ 50 := by
    have h1 := Nat.mul_le_mul_right c.k (show j + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1
    have h2 := Nat.mul_le_mul_right c.L_inv (show j * c.k + j ≤ c.k * c.k by omega); omega
  have hx10_c8 : c8.getReg .x10 = BitVec.ofNat 64 (m.tEntry c j j) := by
    rw [hrc8 .x10 (by decide), hrc7 .x10 (by decide), hx10_c6, hrc5 .x18 (by decide), hrc4 .x18 (by decide), hrc3 .x18 (by decide), hrc2 .x18 (by decide), hrc1 .x18, inv.hs2,
        hx5_c5, hx5_c4, hx5_c3, hx5_c2, hrc1 .x24, hx24, hrc1 .x20, inv.hs4, hrc2 .x24 (by decide), hrc1 .x24, hx24, hrc3 .x22 (by decide), hrc2 .x22 (by decide), hrc1 .x22, inv.hs6,
        ← BitVec.ofNat_mul, bv64_add, ← BitVec.ofNat_mul, slli3_eq_mul8 (by omega), bv64_add]; rfl
  have hx11_c8 : c8.getReg .x11 = BitVec.ofNat 64 c.L_inv :=
    (hrc8 .x11 (by decide)).trans (hx11_c7.trans ((hrc6 .x22 (by decide)).trans ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22).trans inv.hs6)))))))
  obtain ⟨z0, rz0, hpz0, hnt_z0, hmem_z0, hzero_z0⟩ :=
    biZero_spec (ret := base + 32) ctx.sl_zero (ctx.hm.tEntry_buf hj hj) (by omega) (by omega) hpc8 (by rw [hx1_c8, show base + 24 + 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = base + 32 by omega]) hx10_c8 hx11_c8
  have hpz0' : z0.pc = pcAt (base + 24 + 8) := by rw [hpz0]
  obtain ⟨d1, rd1, hpd1, hmd1, hx5_d1, hrd1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslCI (k := 8) (by decide) hpz0') hpz0' (by decide)
  obtain ⟨d2, rd2, hpd2, hmd2, hx5_d2, hrd2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslCI (k := 9) (by decide) hpd1) hpd1 (by decide)
  obtain ⟨d3, rd3, hpd3, hmd3, hx6_d3, hrd3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslCI (k := 10) (by decide) hpd2) hpd2 (by decide)
  rw [sext12_one] at hx6_d3
  have haddr_diag : d3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (m.tEntry c j j + 8 * c.w_inv) := by
    rw [sext12_zero, BitVec.add_zero, hrd3 .x5 (by decide), hx5_d2, hrd1 .x10 (by decide), hnt_z0 .x10 (by decide), hx10_c8,
        hx5_d1, hnt_z0 .x21 (by decide), hcs_c8 .x21 (by decide) (by decide), inv.hs5, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨d4, rd4, hpd4, hwr_d, hfr_d, hrd4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslCI (k := 11) (by decide) hpd3) hpd3 (ctx.hm.tEntry_buf hj hj) (by unfold WtuCfg.L_inv; omega) haddr_diag
  obtain ⟨d5, rd5, hpd5, hmd5, hx25_d5, hrd5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslCI (k := 12) (by decide) hpd4) hpd4 (by decide)
  have hcs_d5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → d5.getReg r = st.getReg r := fun r hr h1 h25 => by
    have hne : IsNotTemp r ∧ r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrd5 r h25).trans ((hrd4 r).trans ((hrd3 r hne.2.2).trans ((hrd2 r hne.2.1).trans ((hrd1 r hne.2.1).trans ((hnt_z0 r hne.1).trans (hcs_c8 r hr h1))))))
  have hdiag_val : getS d5 (m.tEntry c j j) c.L_inv = wtuTRef c.w_inv W_fn j j := by
    have hmd3_z0 : d3.mem = z0.mem := hmd3.trans (hmd2.trans hmd1)
    have hlo : ∀ w, w < c.w_inv → rdW d5 (m.tEntry c j j + 8 * w) = 0#64 := fun w hw => by
      have ha64 : m.tEntry c j j + 8 * w < 2 ^ 64 := by have := (ctx.hm.tEntry_buf hj hj).lt_pow64; unfold WtuCfg.L_inv at this; omega
      rw [show rdW d5 _ = rdW d4 _ by unfold rdW MachineState.getMem; rw [hmd5], hfr_d _ ha64 (by omega), show rdW d3 _ = rdW z0 _ by unfold rdW MachineState.getMem; rw [hmd3_z0]]
      have hterm_le : (rdW z0 (m.tEntry c j j + 8 * w)).toNat * 2 ^ (64 * w) ≤ getU z0 (m.tEntry c j j) c.L_inv :=
        Finset.single_le_sum (f := fun idx => (rdW z0 (m.tEntry c j j + 8 * idx)).toNat * 2 ^ (64 * idx)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by unfold WtuCfg.L_inv; omega))
      rw [hzero_z0] at hterm_le; have hpos : 0 < 2 ^ (64 * w) := by positivity
      exact BitVec.eq_of_toNat_eq (by rw [show (rdW z0 (m.tEntry c j j + 8 * w)).toNat = 0 by nlinarith]; rfl)
    have htop : rdW d5 (m.tEntry c j j + 8 * c.w_inv) = 1#64 := by rw [show rdW d5 _ = rdW d4 _ by unfold rdW MachineState.getMem; rw [hmd5], hwr_d, hx6_d3]
    change getS d5 (m.tEntry c j j) (c.w_inv + 1) = _; rw [getS_top_word_only hlo htop, show (1#64).toInt = 1 from rfl, one_mul]; unfold wtuTRef; rw [wtuPairRef_diag]; push_cast; rfl
  have hmem_st_d5 : MemExcept st d5 (fun a => InRange a (m.tEntry c j j) (m.tEntry c j j + 8 * c.L_inv)) :=
    ((((MemExcept.of_mem_eq hmc8_st _).trans (MemExcept.of_memOnlyIn hmem_z0 fun _ h1 h2 => ⟨h1, h2⟩)).trans
      (MemExcept.of_mem_eq (hmd3.trans (hmd2.trans hmd1)) _)).trans
      (fun a ha hnot => hfr_d a ha fun heq => hnot ⟨by rw [heq]; omega, by rw [heq]; unfold WtuCfg.L_inv; omega⟩)).trans (MemExcept.of_mem_eq hmd5 _)
  have hinv_d5 : WtuInv c m s0 d5 :=
    inv.preserve_except ctx.hm.hscr.lt_pow64 hmem_st_d5
      (fun a ⟨h1, h2⟩ => by
        have h1' := Nat.mul_le_mul_right c.k (show j + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
        have h2' := Nat.mul_le_mul_right c.L_inv (show j * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
        exact Or.inl ⟨by unfold WtuMem.tEntry at h1; omega, by unfold WtuMem.tEntry at h2; omega⟩)
      (fun k hk ⟨h1, h2⟩ => by
        have h1' := Nat.mul_le_mul_right c.k (show j + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
        have h2' := Nat.mul_le_mul_right c.L_inv (show j * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
        have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega)
      (fun r hr => hcs_d5 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have rc1_8 := (((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rc6).thenDo rc7).thenDo rc8)
  have rd1_5 := ((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5)
  exact ⟨d5, (((GuardedRunsLe.of_exact rc1_8).thenDo rz0).thenDo (GuardedRunsLe.of_exact rd1_5)).mono (by omega) (by omega),
    by rw [hpd5], hinv_d5, (hcs_d5 .x23 (by decide) (by decide) (by decide)).trans hx23,
    (hcs_d5 .x24 (by decide) (by decide) (by decide)).trans hx24,
    hx25_d5.trans ((hrd4 .x24).trans ((hrd3 .x24 (by decide)).trans ((hrd2 .x24 (by decide)).trans ((hrd1 .x24 (by decide)).trans ((hnt_z0 .x24 (by decide)).trans ((hcs_c8 .x24 (by decide) (by decide)).trans hx24)))))),
    hmem_st_d5, hdiag_val⟩

private theorem dualWtu_col_row_step {regions : MemoryRegions} {image : Image}
    {base j i : Nat} {c : WtuCfg} {m : WtuMem} {s0 st rst : State}
    (ctx : WtuCtx regions image base c m s0) (inv_r : WtuInv c m s0 rst)
    (hj : j < c.k) (hi1 : i + 1 ≤ j)
    (hW_bnd : ∀ r col, r < col → col < c.k →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ getS s0 (m.wEntry c r col) c.L_inv ∧
      getS s0 (m.wEntry c r col) c.L_inv ≤ (2 ^ (64 * c.w_inv - 1) : Int))
    (hpc_r : rst.pc = pcAt (base + 37))
    (hx23_r : rst.getReg .x23 = BitVec.ofNat 64 (colUpperCount j))
    (hx24_r : rst.getReg .x24 = BitVec.ofNat 64 j)
    (hx25_r : rst.getReg .x25 = BitVec.ofNat 64 (i + 1))
    (hT_r : ∀ r, i + 1 ≤ r → r ≤ j → getS rst (m.tEntry c r j) c.L_inv = wtuTRef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) r j)
    (hU_r : ∀ r, i + 1 ≤ r → r < j → getH16 rst (m.uEntry r j) = wtuURef c.w_inv (fun r col => getS s0 (m.wEntry c r col) c.L_inv) r j)
    (hUprev_r : ∀ idx, idx < colUpperCount j → rdH rst (m.U_ptr + 2 * idx) = rdH st (m.U_ptr + 2 * idx)) :
    let W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
    let ModCol : Nat → Prop := fun a =>
      (∃ r, r ≤ j ∧ InRange a (m.tEntry c r j) (m.tEntry c r j + 8 * c.L_inv)) ∨
      InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k)) ∨
      InRange a m.u1Ptr (m.scratch_ptr + 8 * c.scratchWords)
    ∃ sf : State, GuardedRunsLe regions image rst sf (wtuRowCyc c) (wtuRowCyc c) ∧
      MemExcept rst sf ModCol ∧ sf.pc = pcAt (base + 37) ∧ WtuInv c m s0 sf ∧
      sf.getReg .x23 = BitVec.ofNat 64 (colUpperCount j) ∧ sf.getReg .x24 = BitVec.ofNat 64 j ∧ sf.getReg .x25 = BitVec.ofNat 64 i ∧
      (∀ r, i ≤ r → r ≤ j → getS sf (m.tEntry c r j) c.L_inv = wtuTRef c.w_inv W_fn r j) ∧
      (∀ r, i ≤ r → r < j → getH16 sf (m.uEntry r j) = wtuURef c.w_inv W_fn r j) ∧
      (∀ idx, idx < colUpperCount j → rdH sf (m.U_ptr + 2 * idx) = rdH st (m.U_ptr + 2 * idx)) := by
  dsimp only
  set W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
  let ModCol : Nat → Prop := fun a =>
    (∃ r, r ≤ j ∧ InRange a (m.tEntry c r j) (m.tEntry c r j + 8 * c.L_inv)) ∨
    InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k)) ∨
    InRange a m.u1Ptr (m.scratch_ptr + 8 * c.scratchWords)
  have hk_b := ctx.hc.hk_bound; have hw_p := ctx.hc.hw_pos; have hw_b := ctx.hc.hw_bound
  have hLpos := ctx.hc.L_inv_pos; have hkkL := ctx.hc.kkL_lt; have hbase := ctx.hbase; have hblen := dualWtuSolveCode_length
  have hL_lt : c.L_inv < 2 ^ 20 := by unfold WtuCfg.L_inv; omega
  have hslRI := ctx.sl_rowInit; have hij : i < j := by omega
  have hpc_r0 : rst.pc = pcAt (base + 37 + 0) := hpc_r
  have hne0 : rst.getReg .x25 ≠ rst.getReg .x0 := by
    rw [hx25_r, getReg_x0]; intro h; have := congrArg BitVec.toNat h; rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨w1, rw1, hpw1, hmw1, hrw1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hslRI (k := 0) (by decide) hpc_r0) hpc_r0 hne0
  obtain ⟨w2, rw2, hpw2, hmw2, hx25_w2, hrw2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslRI (k := 1) (by decide) hpw1) hpw1 (by decide)
  have hx25_i : w2.getReg .x25 = BitVec.ofNat 64 i := by rw [hx25_w2, hrw1 .x25, hx25_r, bv64_sub_one (by omega) (by omega), show i + 1 - 1 = i by omega]
  obtain ⟨w3, rw3, hpw3, hmw3, hx10_w3, hrw3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRI (k := 2) (by decide) hpw2) hpw2 (by decide)
  obtain ⟨w4, rw4, hpw4, hmw4, hx11_w4, hrw4⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslRI (k := 3) (by decide) hpw3) hpw3 (by decide)
  obtain ⟨w5, rw5, hpw5, hmw5, hx1_w5, hrw5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hslRI (k := 4) (by decide) hpw4) hpw4 (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hcs_w5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → w5.getReg r = rst.getReg r := fun r hr h1 h25 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrw5 r h1).trans ((hrw4 r hne.2).trans ((hrw3 r hne.1).trans ((hrw2 r h25).trans (hrw1 r))))
  have hmw5_r : w5.mem = rst.mem := hmw5.trans (hmw4.trans (hmw3.trans (hmw2.trans hmw1)))
  have hx10_w5 : w5.getReg .x10 = BitVec.ofNat 64 m.accPtr := (hrw5 .x10 (by decide)).trans ((hrw4 .x10 (by decide)).trans (hx10_w3.trans ((hrw2 .x27 (by decide)).trans ((hrw1 .x27).trans inv_r.hs11))))
  have hx11_w5 : w5.getReg .x11 = BitVec.ofNat 64 (2 * c.L_inv) := by rw [hrw5 .x11 (by decide), hx11_w4, hrw3 .x22 (by decide), hrw2 .x22 (by decide), hrw1 .x22, inv_r.hs6, slli1_eq_mul2 (by omega)]
  obtain ⟨w6, rw6, hpw6, hnt_w6, hmem_w6, hzero_w6⟩ := biZero_spec (ret := base + 42) ctx.sl_zero ctx.hm.acc_buf (by omega) (by omega) hpw5 (by rw [hx1_w5, show base + 37 + 0 + 1 + 1 + 1 + 1 + 1 = base + 42 by omega]) hx10_w5 hx11_w5
  have hpw6' : w6.pc = pcAt (base + 37 + 5) := by rw [hpw6]
  obtain ⟨w7, rw7, hpw7, hmw7, hx26_w7, hrw7⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslRI (k := 5) (by decide) hpw6') hpw6' (by decide) ((hnt_w6 .x25 (by decide)).trans ((hrw5 .x25 (by decide)).trans ((hrw4 .x25 (by decide)).trans ((hrw3 .x25 (by decide)).trans hx25_i)))) (by decide)
  have hmem_r_w7 : MemExcept rst w7 (fun a => InRange a m.accPtr (m.accPtr + 32 * c.L_inv)) :=
    ((MemExcept.of_mem_eq hmw5_r _).trans (MemExcept.of_memOnlyIn hmem_w6 fun a h1 h2 => ⟨h1, by omega⟩)).trans (MemExcept.of_mem_eq hmw7 _)
  have hcs_w7 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x25 → r ≠ .x26 → w7.getReg r = rst.getReg r := fun r hr h1 h25 h26 => by
    have hnt : IsNotTemp r := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hrw7 r h26).trans ((hnt_w6 r hnt).trans (hcs_w5 r hr h1 h25))
  have hinv_w7 : WtuInv c m s0 w7 :=
    inv_r.preserve_except ctx.hm.hscr.lt_pow64 hmem_r_w7
      (fun a ⟨h1, h2⟩ => Or.inr (Or.inr ⟨by unfold WtuMem.accPtr at h1; omega, by unfold WtuMem.accPtr WtuCfg.scratchWords at *; omega⟩))
      (fun k hk ⟨h1, _⟩ => by unfold WtuMem.accPtr at h1; omega)
      (fun r hr => hcs_w7 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  let DotInv : Nat → State → Prop := fun d dst =>
    dst.pc = pcAt (base + 43) ∧ WtuInv c m s0 dst ∧ dst.getReg .x23 = BitVec.ofNat 64 (colUpperCount j) ∧
    dst.getReg .x24 = BitVec.ofNat 64 j ∧ dst.getReg .x25 = BitVec.ofNat 64 i ∧ dst.getReg .x26 = BitVec.ofNat 64 (i + 1 + d) ∧
    MemExcept rst dst (fun a => InRange a m.accPtr (m.accPtr + 32 * c.L_inv)) ∧
    ((getU dst m.accPtr (2 * c.L_inv) : Nat) : Int) % (2 ^ (64 * (2 * c.L_inv)) : Int) =
      (∑ t ∈ Finset.Ico (i + 1) (i + 1 + d), W_fn i t * wtuTRef c.w_inv W_fn t j) % (2 ^ (64 * (2 * c.L_inv)) : Int)
  have hDot0 : DotInv 0 w7 := ⟨by rw [hpw7], hinv_w7,
    (hcs_w7 .x23 (by decide) (by decide) (by decide) (by decide)).trans hx23_r,
    (hcs_w7 .x24 (by decide) (by decide) (by decide) (by decide)).trans hx24_r,
    (hrw7 .x25 (by decide)).trans ((hnt_w6 .x25 (by decide)).trans ((hrw5 .x25 (by decide)).trans ((hrw4 .x25 (by decide)).trans ((hrw3 .x25 (by decide)).trans hx25_i)))),
    hx26_w7, hmem_r_w7,
    by rw [show getU w7 m.accPtr (2 * c.L_inv) = getU w6 m.accPtr (2 * c.L_inv) from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmw7], hzero_w6, Nat.add_zero, Finset.Ico_self, Finset.sum_empty]; rfl⟩
  have hDotStep : ∀ d dst, d < j - i → DotInv d dst →
      ∃ dst', GuardedRunsLe regions image dst dst' (wtuDotCyc c) (wtuDotCyc c) ∧ True ∧ DotInv (d + 1) dst' := by
    intro d dst hd ⟨hpc_d, inv_d, hx23_d, hx24_d, hx25_d, hx26_d, hmem_d, hacc_d⟩
    have hT_l : getS dst (m.tEntry c (i + 1 + d) j) c.L_inv = wtuTRef c.w_inv W_fn (i + 1 + d) j := by
      have h1' := Nat.mul_le_mul_right c.k (show (i + 1 + d) + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
      have h2' := Nat.mul_le_mul_right c.L_inv (show (i + 1 + d) * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
      exact (hmem_d.getS_eq (by have := (ctx.hm.tEntry_buf (show i + 1 + d < c.k by omega) hj).lt_pow64; omega)
        fun w hw ⟨h1, h2⟩ => by have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuMem.accPtr WtuCfg.scratchWords at *; rcases this with hd' | hd' <;> omega).trans (hT_r (i + 1 + d) (by omega) (by omega))
    obtain ⟨dst', rdst, hpc', inv', hx23', hx24', hx25', hx26', hmem', hacc'⟩ :=
      dualWtu_dot_step ctx inv_d hij (by omega) (by omega) hj hpc_d hx23_d hx24_d hx25_d hx26_d hT_l hacc_d
    exact ⟨dst', rdst, trivial, hpc', inv', hx23', hx24', hx25', by rw [hx26', show i + 1 + d + 1 = i + 1 + (d + 1) by omega],
      hmem_d.trans hmem', by rw [show i + 1 + (d + 1) = i + 1 + d + 1 by omega]; exact hacc'⟩
  obtain ⟨df, rdf, _, hpc_df, inv_df, hx23_df, hx24_df, hx25_df, hx26_df, hmem_df, hacc_df⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) (j - i) hDotStep hDot0
  have hlt_jl : (df.getReg .x24).toNat < (df.getReg .x26).toNat := by rw [hx24_df, hx26_df, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega
  have hpc_df0 : df.pc = pcAt (base + 43 + 0) := hpc_df
  obtain ⟨de, rde, hp_de, hm_de, hr_de⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice ctx.sl_dot (k := 0) (by decide) hpc_df0) hpc_df0 hlt_jl (pcAt_br base (by omega) (by decide) (by decide))
  have inv_de := inv_df.preserve_mem_eq hm_de (fun r _ => hr_de r)
  have ⟨hacc_lo, hacc_hi, _, _, _, _, _⟩ := wtuRef_bounds hw_p hk_b W_fn hW_bnd hij hj
  have hacc_de : getS de m.accPtr (2 * c.L_inv) = ∑ l ∈ Finset.Icc (i + 1) j, W_fn i l * wtuTRef c.w_inv W_fn l j := by
    have hico_eq : Finset.Ico (i + 1) (i + 1 + (j - i)) = Finset.Icc (i + 1) j := by ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hico_eq] at hacc_df
    exact getS_eq_of_modEq (by omega) (by rw [show getU de m.accPtr (2 * c.L_inv) = getU df m.accPtr (2 * c.L_inv) from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm_de]]; exact hacc_df) hacc_lo hacc_hi
  obtain ⟨ru, rru, hp_ru, inv_ru, hx23_ru, hx24_ru, hx25_ru, hx11_ru, hmem_ru, hs_ru, hu1_ru, hU_ru, hUoth_ru⟩ :=
    dualWtu_roundU ctx inv_de hij hj hW_bnd hp_de ((hr_de .x23).trans hx23_df) ((hr_de .x24).trans hx24_df) ((hr_de .x25).trans hx25_df) hacc_de
  obtain ⟨sf, rsf, hp_sf, inv_sf, hx23_sf, hx24_sf, hx25_sf, hmem_sf, hT_sf⟩ :=
    dualWtu_subT ctx inv_ru hij hj hW_bnd hp_ru hx11_ru hx23_ru hx24_ru hx25_ru hs_ru hu1_ru
  have hmem_r_de : MemExcept rst de (fun a => InRange a m.accPtr (m.accPtr + 32 * c.L_inv)) := hmem_df.trans (MemExcept.of_mem_eq hm_de _)
  have hmem_row : MemExcept rst sf ModCol :=
    ((hmem_r_de.mono fun a ⟨h1, h2⟩ => Or.inr (Or.inr ⟨by unfold WtuMem.accPtr WtuMem.u1Ptr at *; omega, by unfold WtuMem.accPtr WtuCfg.scratchWords at *; omega⟩)).trans
    (hmem_ru.mono fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨by unfold WtuMem.sFpPtr WtuMem.u1Ptr WtuCfg.offSFp at *; omega, by unfold WtuMem.sFpPtr WtuCfg.offSFp WtuCfg.scratchWords at *; omega⟩)
      · exact Or.inr (Or.inr ⟨h1, by unfold WtuMem.u1Ptr WtuCfg.scratchWords at *; omega⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩))).trans
    (hmem_sf.mono fun a ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨by unfold WtuMem.uShiftPtr WtuMem.u1Ptr WtuCfg.offUShift at *; omega, by unfold WtuMem.uShiftPtr WtuCfg.offUShift WtuCfg.scratchWords at *; omega⟩)
      · exact Or.inl ⟨i, hij.le, ⟨h1, h2⟩⟩)
  have rw1_5 := ((((rw1.thenDo rw2).thenDo rw3).thenDo rw4).thenDo rw5)
  have hrun := ((((((GuardedRunsLe.of_exact rw1_5).thenDo rw6).thenDo (GuardedRunsLe.of_exact rw7)).thenDo rdf).thenDo (GuardedRunsLe.of_exact rde)).thenDo rru).thenDo rsf
  have hcyc_le : (j - i) * wtuDotCyc c ≤ c.k * wtuDotCyc c := Nat.mul_le_mul_right _ (by omega)
  have hU_sf_eq : ∀ idx, idx < colUpperCount c.k → rdH sf (m.U_ptr + 2 * idx) = rdH ru (m.U_ptr + 2 * idx) :=
    fun idx hidx => rdH_eq_of_memExcept_U ctx.hm.hU hmem_sf (fun dw hdw ha => by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := ctx.hm.hU_S; unfold DisjointBuf WtuMem.uShiftPtr WtuCfg.offUShift WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega
      · have h1' := Nat.mul_le_mul_right c.k (show i + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
        have h2' := Nat.mul_le_mul_right c.L_inv (show i * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
        have := ctx.hm.hT_U; unfold DisjointBuf WtuMem.tEntry at *; rcases this with hd | hd <;> omega) hidx
  have hU_de_eq : ∀ idx, idx < colUpperCount c.k → rdH de (m.U_ptr + 2 * idx) = rdH rst (m.U_ptr + 2 * idx) :=
    fun idx hidx => rdH_eq_of_memExcept_U ctx.hm.hU hmem_r_de (fun dw hdw ⟨h1, h2⟩ => by
      have := ctx.hm.hU_S; unfold DisjointBuf WtuMem.accPtr WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega) hidx
  refine ⟨sf, hrun.mono (by unfold wtuRowCyc wtuRoundUCyc wtuSubTCyc; omega) (by unfold wtuRowCyc wtuRoundUCyc wtuSubTCyc; omega),
    hmem_row, hp_sf, inv_sf, hx23_sf, hx24_sf, hx25_sf, ?_, ?_, ?_⟩
  · intro r hr1 hr2
    by_cases hri : r = i
    · subst hri; exact hT_sf
    · have h1' := Nat.mul_le_mul_right c.k (show r + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
      have h2' := Nat.mul_le_mul_right c.L_inv (show r * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
      have hT_ne : m.tEntry c r j + 8 * c.L_inv ≤ m.tEntry c i j ∨ m.tEntry c i j + 8 * c.L_inv ≤ m.tEntry c r j := by
        right; have hstep : (i * c.k + j) + 1 ≤ r * c.k + j := by have : (i + 1) * c.k ≤ r * c.k := Nat.mul_le_mul_right c.k (by omega); rw [Nat.succ_mul] at this; omega
        have hmul := Nat.mul_le_mul_right c.L_inv hstep; rw [Nat.succ_mul] at hmul; unfold WtuMem.tEntry; omega
      have h3 : getS sf (m.tEntry c r j) c.L_inv = getS ru (m.tEntry c r j) c.L_inv :=
        hmem_sf.getS_eq (by have := (ctx.hm.tEntry_buf (show r < c.k by omega) hj).lt_pow64; omega) fun w hw ha => by
          rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuMem.uShiftPtr WtuCfg.offUShift WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega
          · rcases hT_ne with hd | hd <;> omega
      have h2 : getS ru (m.tEntry c r j) c.L_inv = getS de (m.tEntry c r j) c.L_inv :=
        hmem_ru.getS_eq (by have := (ctx.hm.tEntry_buf (show r < c.k by omega) hj).lt_pow64; omega) fun w hw ha => by
          rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuMem.sFpPtr WtuCfg.offSFp WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega
          · have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuMem.u1Ptr WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega
          · have := ctx.hm.hT_U; unfold DisjointBuf WtuMem.tEntry at *; rcases this with hd | hd <;> omega
      have h1 : getS de (m.tEntry c r j) c.L_inv = getS rst (m.tEntry c r j) c.L_inv :=
        hmem_r_de.getS_eq (by have := (ctx.hm.tEntry_buf (show r < c.k by omega) hj).lt_pow64; omega) fun w hw ⟨h1, h2⟩ => by
          have := ctx.hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuMem.accPtr WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega
      exact (h3.trans (h2.trans h1)).trans (hT_r r (by omega) hr2)
  · intro r hr1 hr2
    by_cases hri : r = i
    · subst hri; unfold getH16 WtuMem.uEntry; rw [hU_sf_eq (colUpperIdx r j) (colUpperIdx_lt hr2 hj)]; exact hU_ru.trans (by unfold wtuURef; rw [wtuPairRef_of_lt c.w_inv W_fn hr2])
    · unfold getH16 WtuMem.uEntry; rw [hU_sf_eq (colUpperIdx r j) (colUpperIdx_lt hr2 hj), hUoth_ru (colUpperIdx r j) (colUpperIdx_lt hr2 hj) (by unfold colUpperIdx; omega), hU_de_eq (colUpperIdx r j) (colUpperIdx_lt hr2 hj)]; exact hU_r r (by omega) hr2
  · intro idx hidx
    rw [hU_sf_eq idx (lt_of_lt_of_le hidx (colUpperCount_mono hj.le)), hUoth_ru idx (lt_of_lt_of_le hidx (colUpperCount_mono hj.le)) (by unfold colUpperIdx; unfold colUpperCount at hidx; omega), hU_de_eq idx (lt_of_lt_of_le hidx (colUpperCount_mono hj.le))]; exact hUprev_r idx hidx

private theorem dualWtu_col_step {regions : MemoryRegions} {image : Image}
    {base j : Nat} {c : WtuCfg} {m : WtuMem} {s0 st : State}
    (ctx : WtuCtx regions image base c m s0) (inv : WtuInv c m s0 st)
    (hj : j < c.k)
    (hW_bnd : ∀ r col, r < col → col < c.k →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ getS s0 (m.wEntry c r col) c.L_inv ∧
      getS s0 (m.wEntry c r col) c.L_inv ≤ (2 ^ (64 * c.w_inv - 1) : Int))
    (hpc : st.pc = pcAt (base + 24))
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (colUpperCount j))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 j) :
    let W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
    let ModCol : Nat → Prop := fun a =>
      (∃ r, r ≤ j ∧ InRange a (m.tEntry c r j) (m.tEntry c r j + 8 * c.L_inv)) ∨
      InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k)) ∨
      InRange a m.u1Ptr (m.scratch_ptr + 8 * c.scratchWords)
    ∃ st' : State,
      GuardedRunsLe regions image st st' (wtuColCyc c) (wtuColCyc c) ∧
      st'.pc = pcAt (base + 24) ∧ WtuInv c m s0 st' ∧
      st'.getReg .x23 = BitVec.ofNat 64 (colUpperCount (j + 1)) ∧
      st'.getReg .x24 = BitVec.ofNat 64 (j + 1) ∧
      MemExcept st st' ModCol ∧
      (∀ r, r ≤ j → getS st' (m.tEntry c r j) c.L_inv = wtuTRef c.w_inv W_fn r j) ∧
      (∀ r, r < j → getH16 st' (m.uEntry r j) = wtuURef c.w_inv W_fn r j) ∧
      (∀ idx, idx < colUpperCount j → rdH st' (m.U_ptr + 2 * idx) = rdH st (m.U_ptr + 2 * idx)) := by
  dsimp only
  set W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
  have hk_b := ctx.hc.hk_bound; have hLpos := ctx.hc.L_inv_pos; have hkkL := ctx.hc.kkL_lt
  have hbase := ctx.hbase; have hblen := dualWtuSolveCode_length
  have hslRI := ctx.sl_rowInit; have hslCE := ctx.sl_colEnd
  let ModCol : Nat → Prop := fun a =>
    (∃ r, r ≤ j ∧ InRange a (m.tEntry c r j) (m.tEntry c r j + 8 * c.L_inv)) ∨
    InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k)) ∨
    InRange a m.u1Ptr (m.scratch_ptr + 8 * c.scratchWords)
  obtain ⟨d5, rd5_all, hpd5, hinv_d5, hx23_d5, hx24_d5, hx25_d5, hmem_st_d5, hdiag_val⟩ :=
    dualWtu_col_diag ctx inv hj hpc hx23 hx24
  have hU_d5 : ∀ idx, idx < colUpperCount c.k → rdH d5 (m.U_ptr + 2 * idx) = rdH st (m.U_ptr + 2 * idx) :=
    fun idx hidx => rdH_eq_of_memExcept_U ctx.hm.hU hmem_st_d5 (fun dw hdw ⟨h1, h2⟩ => by
      have h1' := Nat.mul_le_mul_right c.k (show j + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
      have h2' := Nat.mul_le_mul_right c.L_inv (show j * c.k + j + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
      have := ctx.hm.hT_U; unfold DisjointBuf WtuMem.tEntry at *; rcases this with hd | hd <;> omega) hidx
  let RowInv : Nat → State → Prop := fun irem rst =>
    irem ≤ j ∧ rst.pc = pcAt (base + 37) ∧ WtuInv c m s0 rst ∧
    rst.getReg .x23 = BitVec.ofNat 64 (colUpperCount j) ∧ rst.getReg .x24 = BitVec.ofNat 64 j ∧ rst.getReg .x25 = BitVec.ofNat 64 irem ∧
    (∀ r, irem ≤ r → r ≤ j → getS rst (m.tEntry c r j) c.L_inv = wtuTRef c.w_inv W_fn r j) ∧
    (∀ r, irem ≤ r → r < j → getH16 rst (m.uEntry r j) = wtuURef c.w_inv W_fn r j) ∧
    (∀ idx, idx < colUpperCount j → rdH rst (m.U_ptr + 2 * idx) = rdH st (m.U_ptr + 2 * idx))
  have hRow0 : RowInv j d5 := ⟨le_rfl, hpd5, hinv_d5, hx23_d5, hx24_d5, hx25_d5,
    fun r hr1 hr2 => by have heq : r = j := (by omega); rw [heq]; exact hdiag_val,
    fun _ hr1 hr2 => by omega, fun idx hidx => hU_d5 idx (lt_of_lt_of_le hidx (colUpperCount_mono hj.le))⟩
  have hRowStep : ∀ i rst, RowInv (i + 1) rst →
      ∃ rst', GuardedRunsLe regions image rst rst' (wtuRowCyc c) (wtuRowCyc c) ∧ MemExcept rst rst' ModCol ∧ RowInv i rst' :=
    fun i rst ⟨hi1, hpc_r, inv_r, hx23_r, hx24_r, hx25_r, hT_r, hU_r, hUprev_r⟩ => by
      obtain ⟨sf, rsf, hmr, hps, invs, h23, h24, h25, hT, hU, hUp⟩ :=
        dualWtu_col_row_step ctx inv_r hj hi1 hW_bnd hpc_r hx23_r hx24_r hx25_r hT_r hU_r hUprev_r
      exact ⟨sf, rsf, hmr, by omega, hps, invs, h23, h24, h25, hT, hU, hUp⟩
  obtain ⟨rf, rloop, hmem_loop, _, hpc_rf, inv_rf, hx23_rf, hx24_rf, hx25_rf, hT_rf, hU_rf, hUprev_rf⟩ :=
    GuardedRunsLe.loop_down (R := fun a b => MemExcept a b ModCol) (fun u => MemExcept.refl u ModCol) (fun _ _ _ => MemExcept.trans) hRowStep j d5 hRow0
  have hpc_rf0 : rf.pc = pcAt (base + 37 + 0) := hpc_rf
  have h0_25 : rf.getReg .x25 = rf.getReg .x0 := by rw [hx25_rf, getReg_x0]
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hslRI (k := 0) (by decide) hpc_rf0) hpc_rf0 h0_25 (pcAt_br base (by omega) (by decide) (by decide))
  have hpe0' : e0.pc = pcAt (base + 103 + 0) := hpe0
  obtain ⟨e1, re1, hpe1, hme1, hx23_e1, hre1⟩ := step_add_ex (regions := regions) (fetch_of_slice hslCE (k := 0) (by decide) hpe0') hpe0' (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx24_e2, hre2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslCE (k := 1) (by decide) hpe1) hpe1 (by decide) ((hre1 .x24 (by decide)).trans ((hre0 .x24).trans hx24_rf)) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hre3⟩ := step_j_ex (regions := regions) (fetch_of_slice hslCE (k := 2) (by decide) hpe2) hpe2 (pcAt_jl base (by omega) (by decide) (by decide))
  have hme3_rf : e3.mem = rf.mem := hme3.trans (hme2.trans (hme1.trans hme0))
  have inv_e3 := inv_rf.preserve_mem_eq hme3_rf fun r hr => by
    have hne : r ≠ .x23 ∧ r ≠ .x24 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hre3 r).trans ((hre2 r hne.2).trans ((hre1 r hne.1).trans (hre0 r)))
  have hrun := (rd5_all.thenDo rloop).thenDo (GuardedRunsLe.of_exact (((re0.thenDo re1).thenDo re2).thenDo re3))
  have hj_le_k : j * wtuRowCyc c ≤ c.k * wtuRowCyc c := Nat.mul_le_mul_right _ hj.le
  refine ⟨e3, hrun.mono (by unfold wtuColCyc; omega) (by unfold wtuColCyc; omega),
    hpe3, inv_e3,
    by rw [hre3 .x23, hre2 .x23 (by decide), hx23_e1, hre0 .x23, hx23_rf, hre0 .x24, hx24_rf, bv64_add, ← colUpperCount_succ],
    (hre3 .x24).trans hx24_e2,
    ((hmem_st_d5.mono fun a ha => Or.inl ⟨j, le_rfl, ha⟩).trans hmem_loop).trans (MemExcept.of_mem_eq hme3_rf ModCol),
    fun r hr => (show getS e3 (m.tEntry c r j) c.L_inv = getS rf (m.tEntry c r j) c.L_inv from by
      have hu : getU e3 (m.tEntry c r j) c.L_inv = getU rf (m.tEntry c r j) c.L_inv := getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme3_rf]
      unfold getS; rw [hu]).trans (hT_rf r (Nat.zero_le r) hr),
    fun r hr => (show getH16 e3 (m.uEntry r j) = getH16 rf (m.uEntry r j) from by unfold getH16 rdH MachineState.getHalfword MachineState.getMem; rw [hme3_rf]).trans (hU_rf r (Nat.zero_le r) hr),
    fun idx hidx => (show rdH e3 (m.U_ptr + 2 * idx) = rdH rf (m.U_ptr + 2 * idx) from by unfold rdH MachineState.getHalfword MachineState.getMem; rw [hme3_rf]).trans (hUprev_rf idx hidx)⟩

/-- **Master Relocatable Bit-Level Spec for `dualWtuSolveCode` (278 instructions):**
Computes the exact on-the-fly size-reduced reversed dual factor `T_fp` (dense row-major `k × k`,
`L_inv = w_inv + 1` signed limbs/entry, directly readable by `compRoundTriCode`) and compact
unimodular `U ∈ SL_k(ℤ)` (packed column-major `int16_t`, directly readable by `dualLiftModeBCode`)
with ZERO `(3/2)^k` blowup, touching ONLY `m.ModRange c` (`T_ptr`, `U_ptr`, `scratch_ptr`)
and preserving ALL `IsCalleeSaved` registers (`ra, s0..s11`)! -/
theorem dualWtuSolve_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : WtuCfg} {m : WtuMem} {s0 : State}
    (hslice : SliceAt image base dualWtuSolveCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualWtuSolveCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hW_bnd : ∀ r col, r < col → col < c.k →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ getS s0 (m.wEntry c r col) c.L_inv ∧
      getS s0 (m.wEntry c r col) c.L_inv ≤ (2 ^ (64 * c.w_inv - 1) : Int)) :
    let W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (wtuTotalCyc c) (wtuTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      (∀ i j, i ≤ j → j < c.k → getS sf (m.tEntry c i j) c.L_inv = wtuTRef c.w_inv W_fn i j) ∧
      readUnitUpperH16Mat sf m.U_ptr c.k = Matrix.of fun i j => wtuURef c.w_inv W_fn i.val j.val := by
  dsimp only
  set W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
  have ctx : WtuCtx regions image base c m s0 := ⟨hslice, hc, hm, hdesc, hbase⟩
  obtain ⟨p1, rp1, hpp1, inv1, hx23_1, hx24_1⟩ := dualWtu_prologue ctx hpc hx10
  let ColInv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (base + 24) ∧ WtuInv c m s0 st ∧
    st.getReg .x23 = BitVec.ofNat 64 (colUpperCount j) ∧
    st.getReg .x24 = BitVec.ofNat 64 j ∧
    (∀ r col, r ≤ col → col < j → getS st (m.tEntry c r col) c.L_inv = wtuTRef c.w_inv W_fn r col) ∧
    (∀ r col, r < col → col < j → getH16 st (m.uEntry r col) = wtuURef c.w_inv W_fn r col)
  have hCol0 : ColInv 0 p1 := ⟨hpp1, inv1, hx23_1, hx24_1,
    fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have hColStep : ∀ j st, j < c.k → ColInv j st →
      ∃ st', GuardedRunsLe regions image st st' (wtuColCyc c) (wtuColCyc c) ∧ True ∧ ColInv (j + 1) st' := by
    intro j st hj ⟨hpc_j, inv_j, hx23_j, hx24_j, hT_j, hU_j⟩
    obtain ⟨st', rcol, hpc', inv', hx23', hx24', hmem', hT_cur, hU_cur, hU_prev⟩ :=
      dualWtu_col_step ctx inv_j hj hW_bnd hpc_j hx23_j hx24_j
    refine ⟨st', rcol, trivial, hpc', inv', hx23', hx24', ?_, ?_⟩
    · intro r col hrc hcol
      by_cases hcj : col = j
      · subst hcj; exact hT_cur r hrc
      · have h1' := Nat.mul_le_mul_right c.k (show r + 1 ≤ c.k by omega); rw [Nat.succ_mul] at h1'
        have h2' := Nat.mul_le_mul_right c.L_inv (show r * c.k + col + 1 ≤ c.k * c.k by omega); rw [Nat.succ_mul] at h2'
        have hT_eq : getS st' (m.tEntry c r col) c.L_inv = getS st (m.tEntry c r col) c.L_inv :=
          hmem'.getS_eq (by have := (hm.tEntry_buf (show r < c.k by omega) (show col < c.k by omega)).lt_pow64; omega) fun w hw ha => by
            rcases ha with ⟨r', hr', h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hne : r * c.k + col ≠ r' * c.k + j := by
                intro heq
                have hmod := congrArg (· % c.k) heq
                rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
                    Nat.mod_eq_of_lt (show col < c.k by omega), Nat.mod_eq_of_lt hj] at hmod
                exact hcj hmod
              have hdisj_e : m.tEntry c r col + 8 * c.L_inv ≤ m.tEntry c r' j ∨ m.tEntry c r' j + 8 * c.L_inv ≤ m.tEntry c r col := by
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · left; have := Nat.mul_le_mul_right c.L_inv (show r * c.k + col + 1 ≤ r' * c.k + j by omega)
                  rw [Nat.succ_mul] at this; unfold WtuMem.tEntry; omega
                · right; have := Nat.mul_le_mul_right c.L_inv (show r' * c.k + j + 1 ≤ r * c.k + col by omega)
                  rw [Nat.succ_mul] at this; unfold WtuMem.tEntry; omega
              rcases hdisj_e with hd | hd <;> omega
            · have := hm.hT_U; unfold DisjointBuf WtuMem.tEntry at *; rcases this with hd | hd <;> omega
            · have := hm.hT_S; unfold DisjointBuf WtuMem.tEntry WtuMem.u1Ptr WtuCfg.scratchWords at *; rcases this with hd | hd <;> omega
        exact hT_eq.trans (hT_j r col hrc (by omega))
    · intro r col hrc hcol
      by_cases hcj : col = j
      · subst hcj; exact hU_cur r hrc
      · unfold getH16 WtuMem.uEntry
        rw [hU_prev (colUpperIdx r col) (colUpperIdx_lt hrc (by omega))]
        exact hU_j r col hrc (by omega)
  obtain ⟨p2, rloop, _, hpp2, inv2, _, hx24_2, hT2, hU2⟩ :=
    GuardedRunsLe.loop_up (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) c.k hColStep hCol0
  have hge_k : (p2.getReg .x20).toNat ≤ (p2.getReg .x24).toNat := by rw [hx24_2, inv2.hs4]
  have hpp2' : p2.pc = pcAt (base + 24 + 0) := hpp2
  obtain ⟨p3, rp3, hpp3, hmp3, hrp3⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice ctx.sl_colInit (k := 0) (by decide) hpp2') hpp2' hge_k
      (pcAt_br base (by omega) (by decide) (by decide))
  have inv3 := inv2.preserve_mem_eq hmp3 (fun r _ => hrp3 r)
  obtain ⟨sf, rsf, hpf, hmf, hcsf⟩ := dualWtu_epilogue ctx inv3 hret hra hpp3
  have hmf_p2 : sf.mem = p2.mem := hmf.trans hmp3
  have hrun := ((rp1.thenDo rloop).thenDo (GuardedRunsLe.of_exact rp3)).thenDo rsf
  refine ⟨sf, hrun.mono (by unfold wtuTotalCyc; omega) (by unfold wtuTotalCyc; omega),
    hpf, hcsf, inv3.hmod.trans (MemExcept.of_mem_eq hmf _), ?_, ?_⟩
  · intro i j hij hj
    have hu : getU sf (m.tEntry c i j) c.L_inv = getU p2 (m.tEntry c i j) c.L_inv :=
      getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmf_p2]
    exact (by unfold getS; rw [hu] : getS sf _ _ = getS p2 _ _).trans (hT2 i j hij hj)
  · ext i j
    dsimp only [readUnitUpperH16Mat, Matrix.of_apply]
    by_cases heq : i.val = j.val
    · simp only [heq, ↓reduceIte, wtuURef]; rw [wtuPairRef_diag]
    · by_cases hlt : i.val < j.val
      · simp only [heq, hlt, ↓reduceIte]
        have hh : getH16 sf (m.uEntry i.val j.val) = getH16 p2 (m.uEntry i.val j.val) := by
          unfold getH16 rdH MachineState.getHalfword MachineState.getMem; rw [hmf_p2]
        exact hh.trans (hU2 i.val j.val hlt j.isLt)
      · simp only [heq, hlt, ↓reduceIte, wtuURef]; rw [wtuPairRef_of_gt c.w_inv W_fn (by omega)]

/-- **End-to-End Algebraic Matrix Spec for `dualWtuSolveCode`:**
Connects the RV64IM outputs `(T_hat, U)` directly to `Compressor.Dual.modeB_exact_backward_perturbation`
and `Compressor.Dual.modeB_single_exp_convolution_bound`, establishing:
- `T_hat` is unit upper-triangular with `|T_hat i j| ≤ 1/2` (unconditional zero-blowup!),
- `U` (`readUnitUpperH16Mat sf m.U_ptr c.k`) is unit upper-triangular with `U.det = 1`,
- `D'_true = (1 - G_inv) * D'_hat` with explicit single-exponential convolution bound on `M_rev⁻¹ * R * T_hat⁻¹`! -/
theorem dualWtuSolve_matrix_spec {regions : MemoryRegions} {image : Image}
    {base ret : Nat} {c : WtuCfg} {m : WtuMem} {s0 : State}
    (hslice : SliceAt image base dualWtuSolveCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualWtuSolveCode.length) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hW_bnd : ∀ r col, r < col → col < c.k →
      -(2 ^ (64 * c.w_inv - 1) : Int) ≤ getS s0 (m.wEntry c r col) c.L_inv ∧
      getS s0 (m.wEntry c r col) c.L_inv ≤ (2 ^ (64 * c.w_inv - 1) : Int))
    (A M_rev : Square c.k) (r_rev : Fin c.k → ℝ)
    (hr : ∀ i, r_rev i ≠ 0) (hMtri : M_rev.IsUpperTriangular) (hMdiag : ∀ i, M_rev i i = 1)
    (hMsize : ∀ i j : Fin c.k, i < j → |M_rev i j| ≤ 1 / 2)
    (hB : reversedTranspose A = M_rev * Matrix.diagonal r_rev)
    {ε_μ : ℝ} (hε : 0 ≤ ε_μ)
    (hW_err : ∀ i j : Fin c.k, i < j →
      |M_rev i j - (getS s0 (m.wEntry c i.val j.val) c.L_inv : ℝ) / ((2 : ℝ) ^ (64 * c.w_inv))| ≤ ε_μ) :
    let scale : ℝ := (2 : ℝ) ^ (64 * c.w_inv)
    let ε_R : ℝ := ((c.k : ℝ) / 2) * ε_μ + (1 / 2) / scale
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (wtuTotalCyc c) (wtuTotalCyc c) ∧
      sf.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      let T_hat : Square c.k := Matrix.of fun i j =>
        if i.val ≤ j.val then (getS sf (m.tEntry c i.val j.val) c.L_inv : ℝ) / scale else 0
      let U : IntMat c.k := readUnitUpperH16Mat sf m.U_ptr c.k
      let R : Square c.k := M_rev * T_hat - castBasis U
      let G_inv : Square c.k := Matrix.diagonal (fun i => (r_rev i)⁻¹) * (M_rev⁻¹ * R * T_hat⁻¹) * Matrix.diagonal r_rev
      T_hat.IsUpperTriangular ∧ (∀ i, T_hat i i = 1) ∧
      (∀ i j : Fin c.k, i < j → |T_hat i j| ≤ 1 / 2) ∧
      U.det = 1 ∧
      reversedDual A * castBasis U = (1 - G_inv) * (Matrix.diagonal (fun i => (r_rev i)⁻¹) * T_hat) ∧
      (∀ a b : Fin c.k, b ≤ a → G_inv a b = 0) ∧ (1 - G_inv).det = 1 ∧
      (∀ a b : Fin c.k, a < b →
        let d := b.val - a.val
        |(M_rev⁻¹ * R * T_hat⁻¹) a b| ≤ ε_R * (((d * (d + 1) : ℕ) : ℝ) / 2) * ((3 : ℝ) / 2) ^ (d - 1)) := by
  intro scale ε_R
  obtain ⟨sf, hrun, hpf, hcsf, hmod, hT_eq, hU_eq⟩ :=
    dualWtuSolve_spec hslice hc hm hdesc hbase hret hpc hra hx10 hW_bnd
  set W_fn := fun r col => getS s0 (m.wEntry c r col) c.L_inv
  have hT_mat : (Matrix.of fun i j : Fin c.k =>
      if i.val ≤ j.val then (getS sf (m.tEntry c i.val j.val) c.L_inv : ℝ) / scale else 0) =
      (Matrix.of fun i j : Fin c.k => (wtuTRef c.w_inv W_fn i.val j.val : ℝ) / scale) := by
    ext i j; dsimp only [Matrix.of_apply]
    by_cases hle : i.val ≤ j.val
    · simp only [hle, ↓reduceIte]; rw [hT_eq i.val j.val hle j.isLt]
    · simp only [hle, ↓reduceIte, wtuTRef]; rw [wtuPairRef_of_gt c.w_inv W_fn (by omega)]; simp only [Int.cast_zero, zero_div]
  obtain ⟨hTtri, hTdiag, hTsize, _, _, hUdet, hRstrict, hRbnd⟩ :=
    wtuRef_residual_bound hc.hw_pos M_rev hMtri hMdiag W_fn hε hW_err
  have hMdet : M_rev.det ≠ 0 := hMtri.det_ne_zero_iff.mpr fun i => by rw [Matrix.diag_apply, hMdiag i]; exact one_ne_zero
  have hTdet : (Matrix.of fun i j : Fin c.k => (wtuTRef c.w_inv W_fn i.val j.val : ℝ) / scale).det ≠ 0 :=
    hTtri.det_ne_zero_iff.mpr fun i => by rw [Matrix.diag_apply, hTdiag i]; exact one_ne_zero
  have hR_unif : ∀ i j : Fin c.k, i < j →
      |(M_rev * (Matrix.of fun a b : Fin c.k => (wtuTRef c.w_inv W_fn a.val b.val : ℝ) / scale) -
        castBasis (Matrix.of fun a b : Fin c.k => wtuURef c.w_inv W_fn a.val b.val)) i j| ≤ ε_R := fun i j hij => by
    have h1 := hRbnd i j hij
    have hji : ((j.val - i.val + 1 : Nat) : ℝ) ≤ (c.k : ℝ) := by
      have : j.val - i.val + 1 ≤ c.k := by have := j.isLt; omega
      exact_mod_cast this
    have h2 : (((j.val - i.val + 1 : Nat) : ℝ) / 2) * ε_μ ≤ ((c.k : ℝ) / 2) * ε_μ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hji (by norm_num)) hε
    dsimp only [ε_R]; linarith
  have hsc_pos : 0 < scale := by dsimp [scale]; positivity
  have hεR_nn : 0 ≤ ε_R := by dsimp [ε_R]; positivity
  obtain ⟨hconv_strict, hconv_bnd⟩ :=
    modeB_single_exp_convolution_bound M_rev _ _ hMtri hMdiag hTtri hTdiag
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) hεR_nn
      hMsize hTsize hRstrict hR_unif
  let T_ref : Square c.k := Matrix.of fun i j => (wtuTRef c.w_inv W_fn i.val j.val : ℝ) / scale
  let U_ref : IntMat c.k := Matrix.of fun i j => wtuURef c.w_inv W_fn i.val j.val
  let R_ref : Square c.k := M_rev * T_ref - castBasis U_ref
  obtain ⟨hback_eq, _, hback_tri⟩ :=
    modeB_exact_backward_perturbation A M_rev T_ref R_ref U_ref r_rev hr hMdet hTdet hB (add_sub_cancel (castBasis U_ref) (M_rev * T_ref)).symm
  obtain ⟨hG_strict, hG_det⟩ := hback_tri hconv_strict
  refine ⟨sf, hrun, hpf, hcsf, hmod, ?_⟩
  dsimp only
  rw [hT_mat, hU_eq]
  refine ⟨hTtri, hTdiag, hTsize, hUdet, hback_eq, hG_strict, hG_det, fun a b hab => ?_⟩
  have h2 := (hconv_bnd a b hab).2
  simpa only [max_self, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using h2

end Compressor.Dual
