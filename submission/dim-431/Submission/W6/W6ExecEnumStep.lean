import Submission.W6.W6ExecEnumEnter

/-!
# Wave-6 `FP128` Enumerator Step Lemmas (`W6ExecEnumStep`)

Certifies `w6_enum_test_term_at`, `w6_enum_copy_best_at`, and `w6_enum_advance_at`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecEnum

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellControl64 ControlLoop64 StraightExecution
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.AluFast HermiteSVP.W6.ExecFloat HermiteSVP.W6.ExecPrep
open HermiteSVP.W6.MathElem HermiteSVP.W6.MathBase

/-! ## Section 4: `w6_enum_test_term_at`, `w6_enum_copy_best_at`, and `w6_enum_advance_at` -/

private theorem rv64_mulhu_exact (a b : Word) :
    (rv64_mulhu a b).toNat * 2 ^ 64 + (a * b).toNat = a.toNat * b.toNat := by
  rw [rv64_mulhu_toNat, BitVec.toNat_mul, Nat.mul_comm _ (2 ^ 64), Nat.div_add_mod]

private theorem u128_mul_hi_exact (sq_hi sq_lo bm : Word) (hsq_lt : u128 sq_hi sq_lo < 2 ^ 126) :
    let t0 := rv64_mulhu sq_lo bm
    let p1 := sq_hi * bm + t0
    let cy : Word := if BitVec.ult p1 (sq_hi * bm) then 1#64 else 0#64
    let p2 := rv64_mulhu sq_hi bm + cy
    u128 p2 p1 = (u128 sq_hi sq_lo * bm.toNat) / 2 ^ 64 := by
  intro t0 p1 cy p2
  have hlo : (sq_lo.toNat * bm.toNat) / 2 ^ 64 = t0.toNat := (rv64_mulhu_toNat sq_lo bm).symm
  have hhi := rv64_mulhu_exact sq_hi bm
  have hadd := word_add_carry_left (sq_hi * bm) t0
  have hcy : cy.toNat = if BitVec.ult p1 (sq_hi * bm) then 1 else 0 := by dsimp only [cy, p1]; split_ifs <;> rfl
  rw [← hcy] at hadd
  -- Show no carry out of `p2`: `rv64_mulhu sq_hi bm + cy < 2^64` because `sq_hi < 2^62` and `bm < 2^64`!
  have hsqhi_lt : sq_hi.toNat < 2 ^ 62 := by
    unfold u128 at hsq_lt
    have h126 : 2 ^ 126 = 2 ^ 62 * 2 ^ 64 := (congrArg (2 ^ ·) (by decide : 126 = 62 + 64)).trans (Nat.pow_add 2 62 64)
    rw [h126] at hsq_lt; nlinarith
  have hp2_noov : (rv64_mulhu sq_hi bm).toNat + cy.toNat < 2 ^ 64 := by
    rw [rv64_mulhu_toNat]
    have hbm := bm.isLt
    have hcy_le : cy.toNat ≤ 1 := by rw [hcy]; split_ifs <;> decide
    have hprod : sq_hi.toNat * bm.toNat < (2 ^ 62) * (2 ^ 64) := Nat.mul_lt_mul_of_lt_of_lt hsqhi_lt hbm
    have hdiv : (sq_hi.toNat * bm.toNat) / 2 ^ 64 < 2 ^ 62 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ 64) (2 ^ 62)]; exact hprod)
    omega
  have hp2_nat : p2.toNat = (rv64_mulhu sq_hi bm).toNat + cy.toNat := by
    dsimp only [p2]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hp2_noov]
  have hu_eq : u128 p2 p1 = sq_hi.toNat * bm.toNat + t0.toNat := by
    unfold u128; rw [hp2_nat]; linarith
  rw [hu_eq, ← hlo]
  unfold u128
  have hrew : (sq_hi.toNat * 2 ^ 64 + sq_lo.toNat) * bm.toNat = sq_lo.toNat * bm.toNat + (sq_hi.toNat * bm.toNat) * 2 ^ 64 := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64), Nat.add_comm]

private theorem u128_shr_lt64_exact (p2 p1 : Word) (sh : Nat) (h1 : 1 ≤ sh) (h64 : sh < 64)
    (hhi0 : p2 >>> sh = 0#64) :
    ((p1 >>> sh) ||| (p2 <<< (64 - sh))).toNat = u128 p2 p1 / 2 ^ sh := by
  have hp2_lt : p2.toNat < 2 ^ sh := by
    have h := congrArg BitVec.toNat hhi0
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow] at h
    by_contra hge; push Not at hge
    have : 1 ≤ p2.toNat / 2 ^ sh := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr (by simpa using hge)
    omega
  have hdisj : (p1 >>> sh) &&& (p2 <<< (64 - sh)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt : i < 64 - sh
    · rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ 64 - sh ≤ i by omega]
    · rw [BitVec.getLsbD_ushiftRight]
      have hge64 : 64 ≤ sh + i := by omega
      rw [BitVec.getLsbD_eq_getElem?_getD]; simp [hge64]
  rw [word_or_disjoint_toNat hdisj, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmul_lt : p2.toNat * 2 ^ (64 - sh) < 2 ^ 64 := by
    have hpow : 2 ^ sh * 2 ^ (64 - sh) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    calc p2.toNat * 2 ^ (64 - sh) < 2 ^ sh * 2 ^ (64 - sh) := Nat.mul_lt_mul_of_pos_right hp2_lt (Nat.pow_pos (by decide))
      _ = 2 ^ 64 := hpow
  rw [Nat.mod_eq_of_lt hmul_lt]
  unfold u128
  have h64_eq : 2 ^ 64 = 2 ^ (64 - sh) * 2 ^ sh := by rw [← Nat.pow_add]; congr 1; omega
  rw [h64_eq, ← Nat.mul_assoc, Nat.add_comm (p2.toNat * 2 ^ (64 - sh) * 2 ^ sh) p1.toNat, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), Nat.add_comm]

private theorem word_abs_of_slt_63 (w : Word) (hlo : -(2 ^ 63 : Int) < w.toInt) :
    (if BitVec.slt w 0#64 then 0#64 - w else w).toNat = w.toInt.natAbs := by
  rw [BitVec.slt_eq_decide]
  have h0 : (0#64 : Word).toInt = 0 := rfl
  rw [h0]
  have hlt := w.isLt
  by_cases hneg : w.toInt < 0
  · rw [decide_eq_true hneg, if_pos rfl, BitVec.toNat_sub, BitVec.toNat_zero]
    rw [BitVec.toInt_eq_toNat_cond] at hneg hlo ⊢
    split_ifs at hneg hlo ⊢ with h
    · omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [decide_eq_false hneg, if_neg Bool.false_ne_true]
    rw [BitVec.toInt_eq_toNat_cond] at hneg ⊢
    split_ifs at hneg ⊢ with h <;> omega

/-- Exact zero-memory-write execution of `enum_test` Q56 term evaluation (`4501 → 4568` or `4602`)! -/
theorem w6_enum_test_term_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (kk : Nat) (hkk : kk < 180) (frac_c zig_delta Bk : Word)
    (hBk_ne : Bk ≠ 0#64) (hBm_ge : 2 ^ 63 ≤ ((Bk >>> 8) <<< 8).toNat)
    (hBe_lo : -25 ≤ unpackB56Exp Bk) (hBe_hi : unpackB56Exp Bk ≤ 45)
    (hfc_lo : -(2 ^ 61 : Int) ≤ frac_c.toInt) (hfc_hi : frac_c.toInt < 2 ^ 61) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∀ (u : State),
      u.pc = pcAt 4501 →
      u.getReg .x8 = frac_c →
      u.getReg .x16 = zig_delta →
      u.getReg .x21 = BitVec.ofNat 64 kk →
      u.getReg .x25 = w6Addr heap W6_B_OFF →
      u.getMem (w6BAddr heap kk) = Bk →
      ∃ (t : State) (st cy : Nat),
        Cps (w6Image cfg) regs u t st cy ∧
        t.mem = u.mem ∧
        (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        (match enumQ56Term frac_c zig_delta Bk with
         | none => t.pc = pcAt 4602
         | some term => t.pc = pcAt 4568 ∧ t.getReg .x8 = BitVec.ofNat 64 term ∧ t.getReg .x6 = BitVec.ofNat 64 (kk * 8)) ∧
        st ≤ 60 ∧ cy ≤ 70 := by
  intro heap regs u hupc hx8 hx16 hx21 hx25 hBk
  obtain ⟨Be, hBe_def⟩ : ∃ Be : Int, Be = unpackB56Exp Bk := ⟨_, rfl⟩
  rw [← hBe_def] at hBe_lo hBe_hi
  have hrw_b := hs.w6_rw hkp hp (off := W6_B_OFF + kk * 8) (by have := w6_extra_bytes_val; have : W6_B_OFF = 10928 := rfl; omega) (by have : W6_B_OFF = 10928 := rfl; omega)
  -- Helper for `4563..4567`: given `x8 = BitVec.ofNat 64 raw` (`raw < 2^64`), compare against `2^58`!
  have hchk58 : ∀ (v : State) (raw : Nat),
      v.pc = pcAt 4563 → v.mem = u.mem →
      (∀ r, r = .x6 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → v.getReg r = (if r = .x6 then BitVec.ofNat 64 (kk * 8) else u.getReg r)) →
      v.getReg .x8 = BitVec.ofNat 64 raw → raw < 2 ^ 64 →
      ∃ (t : State) (st cy : Nat),
        Cps (w6Image cfg) regs v t st cy ∧ t.mem = u.mem ∧
        (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        (if raw < 2 ^ 58 then t.pc = pcAt 4568 ∧ t.getReg .x8 = BitVec.ofNat 64 raw ∧ t.getReg .x6 = BitVec.ofNat 64 (kk * 8) else t.pc = pcAt 4602) ∧
        st = 5 ∧ cy = 5 := by
    intro v raw hvpc hvmem hvkeep hv8 hraw64
    have c1 := w6_cps_alu_slice (regions := regs) se_213_4 (by decide)
      (w6_code_slice_fp128Enum cfg 213 4 (by decide) se_213_4 se_213_4_eq) (by decide) v hvpc
    obtain ⟨v1, hv1_def⟩ : ∃ v1 : State, v1 = (execAluList v se_213_4).setPC (pcAt 4567) := ⟨_, rfl⟩
    change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4567)) _ _ at c1; rw [← hv1_def] at c1
    have hv1_12 : v1.getReg .x12 = BitVec.ofNat 64 (2 ^ 58) := by
      rw [hv1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte]; exact w6_2p58_const
    have hv1_keep : ∀ r, r ≠ .x12 → v1.getReg r = v.getReg r := fun r h12 => by
      rw [hv1_def, getReg_setPC]; exact getReg_execAluList_not_mem v se_213_4 r (by simp [se_213_4, aluDestReg, h12])
    have hult : BitVec.ult (v1.getReg .x8) (v1.getReg .x12) = decide (raw < 2 ^ 58) := by
      rw [hv1_keep .x8 (by decide), hv8, hv1_12]
      exact Bool.eq_iff_iff.mpr (by rw [BitVec.ult_iff_toNat_lt, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hraw64, Nat.mod_eq_of_lt (by decide : 2 ^ 58 < 2 ^ 64)])
    by_cases hlt58 : raw < 2 ^ 58
    · have cBr := w6_step_bgeu_lt (regions := regs) (by decide) .x8 .x12 _
        (w6_code_fp128Enum_at cfg 4567 217 rfl (by decide) _ rfl) v1 (by rw [hv1_def, pc_setPC]) (by rw [hult]; exact decide_eq_true hlt58)
      refine ⟨v1.setPC (pcAt 4568), _, _, c1.trans cBr, by rw [mem_setPC, hv1_def, mem_setPC, mem_execAluList]; exact hvmem,
        fun r hr => by rw [getReg_setPC, hv1_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hvkeep r (Or.inr hr), if_neg (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)],
        ?_, by decide, by decide⟩
      rw [if_pos hlt58]
      exact ⟨rfl, by rw [getReg_setPC, hv1_keep .x8 (by decide), hv8], by rw [getReg_setPC, hv1_keep .x6 (by decide), hvkeep .x6 (Or.inl rfl)]; rfl⟩
    · have cBr := w6_step_bgeu_ge (regions := regs) (target := 4602) (by decide) .x8 .x12 _
        (w6_code_fp128Enum_at cfg 4567 217 rfl (by decide) _ rfl) v1 (by rw [hv1_def, pc_setPC]) (by rw [hult]; exact decide_eq_false hlt58) (by decide)
      refine ⟨v1.setPC (pcAt 4602), _, _, c1.trans cBr, by rw [mem_setPC, hv1_def, mem_setPC, mem_execAluList]; exact hvmem,
        fun r hr => by rw [getReg_setPC, hv1_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hvkeep r (Or.inr hr), if_neg (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)],
        by rw [if_neg hlt58]; rfl, by decide, by decide⟩
  -- Helper for `4518..4568/4602` given `x4.toNat = d < 2^63` and `x11 = BitVec.ofNat 64 sc` (`sc ∈ {124, 88}`)!
  have hcommon : ∀ (w : State) (d sc : Nat),
      w.pc = pcAt 4518 → w.mem = u.mem →
      (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w.getReg r = u.getReg r) →
      w.getReg .x4 = BitVec.ofNat 64 d → d < 2 ^ 63 →
      w.getReg .x11 = BitVec.ofNat 64 sc → (sc = 124 ∨ sc = 88) →
      (sc = 88 → 2 ^ 43 ≤ d) →
      let B_m := ((Bk >>> 8) <<< 8).toNat
      let raw := (d * d * B_m) / 2 ^ ((((sc : Nat) : Int) + 7) - Be).toNat
      ∃ (t : State) (st cy : Nat),
        Cps (w6Image cfg) regs w t st cy ∧ t.mem = u.mem ∧
        (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        (if raw < 2 ^ 58 then t.pc = pcAt 4568 ∧ t.getReg .x8 = BitVec.ofNat 64 raw ∧ t.getReg .x6 = BitVec.ofNat 64 (kk * 8) else t.pc = pcAt 4602) ∧
        st ≤ 42 ∧ cy ≤ 50 := by
    intro w d sc hwpc hwmem hwkeep hw4 hd63 hw11 hsc hd_sc B_m raw
    have cS6 := w6_step_slli (regions := regs) (by decide) .x6 .x21 _ (w6_code_fp128Enum_at cfg 4518 168 rfl (by decide) _ rfl) w hwpc
      (val := BitVec.ofNat 64 (kk * 8)) (by rw [hwkeep .x21 (by simp), hx21]; exact bitvec_shl_ofNat kk 3 (by decide) (by omega))
    let w1 := (w.setReg .x6 (BitVec.ofNat 64 (kk * 8))).setPC (pcAt 4519)
    have hw1_keep : ∀ r, r = .x6 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 →
        w1.getReg r = (if r = .x6 then BitVec.ofNat 64 (kk * 8) else u.getReg r) := fun r hr => by
      rcases hr with rfl | hr
      · rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; rfl
      · rw [getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hwkeep r hr, if_neg (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    by_cases hd0 : d = 0
    · have hraw0 : raw = 0 := by dsimp only [raw]; rw [hd0]; simp
      have cBr := w6_step_beq_eq (regions := regs) (target := 4562) (by decide) .x4 .x0 _
        (w6_code_fp128Enum_at cfg 4519 169 rfl (by decide) _ rfl) w1 rfl
        (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hw4, hd0, getReg_x0]) (by decide)
      have cZ := w6_step_addi (regions := regs) (by decide) .x8 .x0 _
        (w6_code_fp128Enum_at cfg 4562 212 rfl (by decide) _ rfl) (w1.setPC (pcAt 4562)) rfl (val := 0#64) (by rw [getReg_setPC, getReg_x0]; decide)
      let w2 := ((w1.setPC (pcAt 4562)).setReg .x8 0#64).setPC (pcAt 4563)
      obtain ⟨t, stC, cyC, cC, htmem, htkeep, htres, hstC, hcyC⟩ :=
        hchk58 w2 0 rfl (by simp only [w2, w1, mem_setPC, mem_setReg_eq, hwmem])
          (fun r hr => by
            simp only [w2, getReg_setPC]
            rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), getReg_setPC]
            exact hw1_keep r hr)
          (by simp only [w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (by decide)
      rw [hraw0]; exact ⟨t, _, _, ((cS6.trans cBr).trans cZ).trans cC, htmem, htkeep, htres, by omega, by omega⟩
    · have hw4_ne0 : w1.getReg .x4 ≠ 0#64 := by
        rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hw4]
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)] at this; exact hd0 this
      have cBr := w6_step_beq_ne (regions := regs) (by decide) .x4 .x0 _ (w6_code_fp128Enum_at cfg 4519 169 rfl (by decide) _ rfl) w1 rfl (by rw [getReg_x0]; exact hw4_ne0)
      have cSq := w6_cps_alu_slice (regions := regs) se_170_3 (by decide) (w6_code_slice_fp128Enum cfg 170 3 (by decide) se_170_3 se_170_3_eq) (by decide) (w1.setPC (pcAt 4520)) rfl
      obtain ⟨w2, hw2_def⟩ : ∃ w2 : State, w2 = (execAluList (w1.setPC (pcAt 4520)) se_170_3).setPC (pcAt 4523) := ⟨_, rfl⟩
      change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4523)) _ _ at cSq; rw [← hw2_def] at cSq
      have hw2_mem : w2.mem = u.mem := by rw [hw2_def, mem_setPC, mem_execAluList, mem_setPC]; simp only [w1, mem_setPC, mem_setReg_eq, hwmem]
      have hw2_7 : w2.getReg .x7 = w6BAddr heap kk := by
        rw [hw2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
          hw1_keep .x25 (by simp), hw1_keep .x6 (by simp), if_neg (by decide : Reg.x25 ≠ .x6), if_pos rfl, hx25]
        unfold w6BAddr; rw [w6Addr_add_const]
      have hw2_5 : w2.getReg .x5 = BitVec.ofNat 64 d * BitVec.ofNat 64 d := by
        rw [hw2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
          w1, getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x4), hw4]
      have hw2_13 : w2.getReg .x13 = rv64_mulhu (BitVec.ofNat 64 d) (BitVec.ofNat 64 d) := by
        rw [hw2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
          w1, getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x4), hw4]
      have hw2_keep : ∀ r, r ≠ .x5 → r ≠ .x13 → r ≠ .x7 → w2.getReg r = w1.getReg r := fun r h5 h13 h7 => by
        rw [hw2_def, getReg_setPC, getReg_execAluList_not_mem _ se_170_3 r (by simp [se_170_3, aluDestReg, h5, h13, h7]), getReg_setPC]
      have cLdB := w6_step_ld (regions := regs) (by decide) .x7 .x7 _ (w6_code_fp128Enum_at cfg 4523 173 rfl (by decide) _ rfl)
        w2 (by rw [hw2_def, pc_setPC]) (addr := w6BAddr heap kk) (by rw [hw2_7, signExtend12_ofNat_small (by decide), BitVec.add_zero]) hrw_b (val := Bk)
        (by rw [enum_getMem_of_mem_eq hw2_mem]; exact hBk)
      let w3 := (w2.setReg .x7 Bk).setPC (pcAt 4524)
      have cBne := w6_step_beq_ne (regions := regs) (by decide) .x7 .x0 _ (w6_code_fp128Enum_at cfg 4524 174 rfl (by decide) _ rfl) w3 rfl
        (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide), getReg_x0]; exact hBk_ne)
      have cUnp := w6_cps_alu_slice (regions := regs) se_175_4 (by decide) (w6_code_slice_fp128Enum cfg 175 4 (by decide) se_175_4 se_175_4_eq) (by decide) (w3.setPC (pcAt 4525)) rfl
      obtain ⟨w4, hw4_def⟩ : ∃ w4 : State, w4 = (execAluList (w3.setPC (pcAt 4525)) se_175_4).setPC (pcAt 4529) := ⟨_, rfl⟩
      change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4529)) _ _ at cUnp; rw [← hw4_def] at cUnp
      have hw4_7 : w4.getReg .x7 = (Bk >>> 8) <<< 8 := by
        rw [hw4_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
          w3, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rfl
      have hw4_9 : w4.getReg .x9 = (Bk &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968) := by
        rw [hw4_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
          w3, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hw4_keep : ∀ r, r ≠ .x7 → r ≠ .x9 → w4.getReg r = w2.getReg r := fun r h7 h9 => by
        rw [hw4_def, getReg_setPC, getReg_execAluList_not_mem _ se_175_4 r (by simp [se_175_4, aluDestReg, h7, h9]), getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm h7)]
      have cMul := w6_cps_alu_slice (regions := regs) se_179_9 (by decide) (w6_code_slice_fp128Enum cfg 179 9 (by decide) se_179_9 se_179_9_eq) (by decide) w4 (by rw [hw4_def, pc_setPC])
      obtain ⟨w5, hw5_def⟩ : ∃ w5 : State, w5 = (execAluList w4 se_179_9).setPC (pcAt 4538) := ⟨_, rfl⟩
      change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4538)) _ _ at cMul; rw [← hw5_def] at cMul
      have hw5_mem : w5.mem = u.mem := by rw [hw5_def, mem_setPC, mem_execAluList, hw4_def, mem_setPC, mem_execAluList, mem_setPC]; simp only [w3, mem_setPC, mem_setReg_eq, hw2_mem]
      have hw5_keep : ∀ r, r = .x6 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 →
          w5.getReg r = (if r = .x6 then BitVec.ofNat 64 (kk * 8) else u.getReg r) := fun r hr => by
        rw [hw5_def, getReg_setPC, getReg_execAluList_not_mem w4 se_179_9 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          hw4_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          hw2_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
          hw1_keep r hr]
      -- Verify `u128 (w5.x10) (w5.x4) = (d * d * B_m) / 2^64` and `w5.x11 = BitVec.ofInt 64 sh_i` (`-9 ≤ sh_i ≤ 88`)!
      set sh_i : Int := (sc : Int) - 57 - Be
      have hshi_bds : -14 ≤ sh_i ∧ sh_i ≤ 92 := by dsimp only [sh_i]; rcases hsc with rfl | rfl <;> omega
      have hw5_12 : w5.getReg .x12 = BitVec.ofNat 64 128 := by
        rw [hw5_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
      have hw5_11_int : (w5.getReg .x11).toInt = sh_i := by
        have h11_w4 : w4.getReg .x11 = BitVec.ofNat 64 sc := by
          rw [hw4_keep .x11 (by decide) (by decide), hw2_keep .x11 (by decide) (by decide) (by decide)]
          simp only [w1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x11), hw11]
        have h11_eq : w5.getReg .x11 = (BitVec.ofNat 64 sc + signExtend12 (BitVec.ofNat 12 4039)) - ((Bk &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968)) := by
          rw [hw5_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, h11_w4, hw4_9]
        have hm57 : (signExtend12 (BitVec.ofNat 12 4039)).toInt = -57 := by decide
        have hsc_i : (BitVec.ofNat 64 sc).toInt = (sc : Int) := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rcases hsc with rfl|rfl <;> decide), if_pos (by rcases hsc with rfl|rfl <;> decide)]
        have hadd : (BitVec.ofNat 64 sc + signExtend12 (BitVec.ofNat 12 4039)).toInt = (sc : Int) - 57 := by
          rw [BitVec.toInt_add, hsc_i, hm57]; rw [w6_bmod64_eq (x := (sc : Int) + -57) (by rcases hsc with rfl|rfl <;> decide) (by rcases hsc with rfl|rfl <;> decide)]; ring
        have hBe_w : ((Bk &&& signExtend12 (BitVec.ofNat 12 255)) + signExtend12 (BitVec.ofNat 12 3968)).toInt = Be := hBe_def.symm
        rw [h11_eq, BitVec.toInt_sub, hadd, hBe_w]
        change sh_i.bmod (2 ^ 64) = sh_i
        exact w6_bmod64_eq (le_trans (by decide) hshi_bds.1) (lt_of_le_of_lt hshi_bds.2 (by decide))
      have hw5_p : u128 (w5.getReg .x10) (w5.getReg .x4) = (d * d * B_m) / 2 ^ 64 := by
        have h5_w4 : w4.getReg .x5 = BitVec.ofNat 64 d * BitVec.ofNat 64 d := (hw4_keep .x5 (by decide) (by decide)).trans hw2_5
        have h13_w4 : w4.getReg .x13 = rv64_mulhu (BitVec.ofNat 64 d) (BitVec.ofNat 64 d) := (hw4_keep .x13 (by decide) (by decide)).trans hw2_13
        have hsq_eq : u128 (w4.getReg .x13) (w4.getReg .x5) = d * d := by
          rw [h13_w4, h5_w4]; unfold u128
          have hx := rv64_mulhu_exact (BitVec.ofNat 64 d) (BitVec.ofNat 64 d)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)] at hx; exact hx
        have hsq_lt : u128 (w4.getReg .x13) (w4.getReg .x5) < 2 ^ 126 := by
          rw [hsq_eq]
          calc d * d < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_lt hd63 hd63
            _ = 2 ^ 126 := ((Nat.pow_add 2 63 63).symm).trans (congrArg (2 ^ ·) (by decide : 63 + 63 = 126))
        have hu128 := u128_mul_hi_exact (w4.getReg .x13) (w4.getReg .x5) ((Bk >>> 8) <<< 8) hsq_lt
        rw [hsq_eq] at hu128
        have hp1 : w5.getReg .x4 = w4.getReg .x13 * ((Bk >>> 8) <<< 8) + rv64_mulhu (w4.getReg .x5) ((Bk >>> 8) <<< 8) := by
          rw [hw5_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hw4_7]
        have hp2 : w5.getReg .x10 = rv64_mulhu (w4.getReg .x13) ((Bk >>> 8) <<< 8) + (if BitVec.ult (w4.getReg .x13 * ((Bk >>> 8) <<< 8) + rv64_mulhu (w4.getReg .x5) ((Bk >>> 8) <<< 8)) (w4.getReg .x13 * ((Bk >>> 8) <<< 8)) then 1#64 else 0#64) := by
          rw [hw5_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hw4_7]
        rw [hp2, hp1]; exact hu128
      -- Step `4538` (`sh_i < 128`!), `4539` (`x12 := 64`), `4540` (`BLT sh_i, 64`)
      have h128_i : (BitVec.ofNat 64 128).toInt = 128 := by decide
      have h64_i : (BitVec.ofNat 64 64).toInt = 64 := by decide
      have cGe128 := w6_step_bge_lt (regions := regs) (by decide) .x11 .x12 _ (w6_code_fp128Enum_at cfg 4538 188 rfl (by decide) _ rfl)
        w5 (by rw [hw5_def, pc_setPC]) (by rw [BitVec.slt_eq_decide, hw5_11_int, hw5_12, h128_i]; exact decide_eq_true (by omega))
      have cLi64 := w6_step_addi (regions := regs) (by decide) .x12 .x0 _ (w6_code_fp128Enum_at cfg 4539 189 rfl (by decide) _ rfl)
        (w5.setPC (pcAt 4539)) rfl (val := BitVec.ofNat 64 64) (by rw [getReg_setPC, getReg_x0]; decide)
      let w6 := ((w5.setPC (pcAt 4539)).setReg .x12 (BitVec.ofNat 64 64)).setPC (pcAt 4540)
      have cPre : Cps (w6Image cfg) regs w w6 (1 + 1 + se_170_3.length + 1 + 1 + se_175_4.length + se_179_9.length + 1 + 1)
          (1 + 1 + aluCycles se_170_3 + 1 + 1 + aluCycles se_175_4 + aluCycles se_179_9 + 1 + 1) :=
        (((((((cS6.trans cBr).trans cSq).trans cLdB).trans cBne).trans cUnp).trans cMul).trans cGe128).trans cLi64
      have hst_pre : 1 + 1 + se_170_3.length + 1 + 1 + se_175_4.length + se_179_9.length + 1 + 1 ≤ 25 := by decide
      have hcy_pre : 1 + 1 + aluCycles se_170_3 + 1 + 1 + aluCycles se_175_4 + aluCycles se_179_9 + 1 + 1 ≤ 35 := by decide
      by_cases hsh_pos : 1 ≤ sh_i
      · -- `1 ≤ sh_i ≤ 88` (`sh = sh_i.toNat`): identical to before!
        set sh : Nat := sh_i.toNat
        have hsh_bds : 1 ≤ sh ∧ sh ≤ 92 := by dsimp only [sh]; omega
        have hsh_i_eq : (sh : Int) = sh_i := by dsimp only [sh]; omega
        have hsh_raw : ((((sc : Nat) : Int) + 7) - Be).toNat = 64 + sh := by dsimp only [sh, sh_i]; omega
        have hw5_11 : w5.getReg .x11 = BitVec.ofNat 64 sh := by
          apply BitVec.eq_of_toInt_eq
          rw [hw5_11_int, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega), hsh_i_eq]
        have hraw_eq : raw = u128 (w5.getReg .x10) (w5.getReg .x4) / 2 ^ sh := by
          dsimp only [raw]; rw [hw5_p, Nat.div_div_eq_div_mul, ← Nat.pow_add, hsh_raw]
        by_cases hsh64 : sh < 64
        · -- `1 ≤ sh < 64`: `4540 → 4544 → 4545..4546` (prune if `p2 >>> sh ≠ 0`), else `se_197_5 → 4563`!
          have cLt64 := w6_step_blt_lt (regions := regs) (target := 4544) (by decide) .x11 .x12 _
            (w6_code_fp128Enum_at cfg 4540 190 rfl (by decide) _ rfl) w6 rfl
            (by simp only [w6, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x11), getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hw5_11]; rw [w6_enum_slt_small (by omega) (by decide)]; exact decide_eq_true hsh64) (by decide)
          have cGt0 := w6_step_bge_lt (regions := regs) (by decide) .x0 .x11 _
            (w6_code_fp128Enum_at cfg 4544 194 rfl (by decide) _ rfl) (w6.setPC (pcAt 4544)) rfl
            (by simp only [w6, getReg_setPC, getReg_x0, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x11), hw5_11]; rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, w6_enum_slt_small (by decide) (by omega)]; exact decide_eq_true (by omega))
          have cSrl := w6_step_srl (regions := regs) (by decide) .x12 .x10 .x11 (w6_code_fp128Enum_at cfg 4545 195 rfl (by decide) _ rfl)
            ((w6.setPC (pcAt 4544)).setPC (pcAt 4545)) rfl (val := w5.getReg .x10 >>> sh)
            (by simp only [w6, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x10), getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x11), hw5_11, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt hsh64])
          let w7 := (((w6.setPC (pcAt 4544)).setPC (pcAt 4545)).setReg .x12 (w5.getReg .x10 >>> sh)).setPC (pcAt 4546)
          by_cases hp2hi : w5.getReg .x10 >>> sh = 0#64
          · have cNoPr := w6_step_bne_eq (regions := regs) (by decide) .x12 .x0 _ (w6_code_fp128Enum_at cfg 4546 196 rfl (by decide) _ rfl)
              w7 rfl (by simp only [w7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0, hp2hi])
            have cComb := w6_cps_alu_slice (regions := regs) se_197_5 (by decide) (w6_code_slice_fp128Enum cfg 197 5 (by decide) se_197_5 se_197_5_eq) (by decide) (w7.setPC (pcAt 4547)) rfl
            obtain ⟨w8, hw8_def⟩ : ∃ w8 : State, w8 = (execAluList (w7.setPC (pcAt 4547)) se_197_5).setPC (pcAt 4552) := ⟨_, rfl⟩
            change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4552)) _ _ at cComb; rw [← hw8_def] at cComb
            have cJmp := w6_step_jal_x0 (regions := regs) (target := 4563) (by decide) _ (w6_code_fp128Enum_at cfg 4552 202 rfl (by decide) _ rfl) w8 (by rw [hw8_def, pc_setPC]) (by decide)
            have hw8_8 : w8.getReg .x8 = BitVec.ofNat 64 raw := by
              have hsh_sub : (0#64 + signExtend12 (BitVec.ofNat 12 64)) - BitVec.ofNat 64 sh = BitVec.ofNat 64 (64 - sh) := by
                apply BitVec.eq_of_toNat_eq
                rw [show (0#64 + signExtend12 (BitVec.ofNat 12 64)) = BitVec.ofNat 64 64 by decide, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by decide : 64 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 64 - sh < 2 ^ 64)]
                have : 2 ^ 64 - sh + 64 = 2 ^ 64 + (64 - sh) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              have h10 : w7.getReg .x10 = w5.getReg .x10 := by simp only [w7, w6, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x10)]
              have h4 : w7.getReg .x4 = w5.getReg .x4 := by simp only [w7, w6, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x4)]
              have h11 : w7.getReg .x11 = BitVec.ofNat 64 sh := by simp only [w7, w6, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x11), hw5_11]
              rw [hw8_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte, h10, h4, h11, hsh_sub]
              apply BitVec.eq_of_toNat_eq
              have hm1 : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
                have hlt : sh < 2 ^ 64 := by omega
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hsh64]
              have hm2 : (BitVec.ofNat 64 (64 - sh)).toNat % 64 = 64 - sh := by
                have hlt : 64 - sh < 2 ^ 64 := by omega
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
              rw [hm1, hm2, u128_shr_lt64_exact (w5.getReg .x10) (w5.getReg .x4) sh (by omega) hsh64 hp2hi, ← hraw_eq, BitVec.toNat_ofNat]
              have hraw64 : raw < 2 ^ 64 := by
                rw [hraw_eq, ← u128_shr_lt64_exact _ _ sh (by omega) hsh64 hp2hi]; exact BitVec.isLt _
              exact (Nat.mod_eq_of_lt hraw64).symm
            have hraw64 : raw < 2 ^ 64 := by
              rw [hraw_eq, ← u128_shr_lt64_exact _ _ sh (by omega) hsh64 hp2hi]; exact BitVec.isLt _
            obtain ⟨t, stC, cyC, cC, htmem, htkeep, htres, hstC, hcyC⟩ :=
              hchk58 (w8.setPC (pcAt 4563)) raw rfl
                (by rw [mem_setPC, hw8_def, mem_setPC, mem_execAluList]; simp only [w7, w6, mem_setPC, mem_setReg_eq, hw5_mem])
                (fun r hr => by
                  rw [getReg_setPC, hw8_def, getReg_setPC, getReg_execAluList_not_mem _ se_197_5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
                  simp only [w7, w6, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)])
                  exact hw5_keep r hr)
                (by rw [getReg_setPC]; exact hw8_8) hraw64
            have hst_c : se_197_5.length = 5 := rfl; have hcy_c : aluCycles se_197_5 = 5 := by decide
            exact ⟨t, _, _, (((((cPre.trans cLt64).trans cGt0).trans cSrl).trans cNoPr).trans (cComb.trans cJmp)).trans cC,
              htmem, htkeep, htres, by omega, by omega⟩
          · -- `p2 >>> sh ≠ 0` ⇒ `raw ≥ 2^64 ≥ 2^58`, branches directly to `4602` (`enum_prune`)!
            have hraw_ge : ¬ raw < 2 ^ 58 := by
              have hpos : 0 < (w5.getReg .x10).toNat / 2 ^ sh := by
                by_contra h0; apply hp2hi; apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
                exact Nat.eq_zero_of_not_pos h0
              have hge2sh : 2 ^ sh ≤ (w5.getReg .x10).toNat := by
                have h1 := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mp (Nat.succ_le_of_lt hpos)
                rw [Nat.one_mul] at h1; exact h1
              have hge64 : 2 ^ 64 ≤ raw := by
                rw [hraw_eq]; unfold u128
                have h1 : 2 ^ 64 * 2 ^ sh ≤ (w5.getReg .x10).toNat * 2 ^ 64 + (w5.getReg .x4).toNat := by
                  have h := Nat.mul_le_mul_right (2 ^ 64) hge2sh
                  rw [Nat.mul_comm (2 ^ sh) (2 ^ 64)] at h
                  exact h.trans (Nat.le_add_right _ _)
                exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mpr h1
              omega
            have cPr := w6_step_bne_ne (regions := regs) (target := 4602) (by decide) .x12 .x0 _ (w6_code_fp128Enum_at cfg 4546 196 rfl (by decide) _ rfl)
              w7 rfl (by simp only [w7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact hp2hi) (by decide)
            refine ⟨w7.setPC (pcAt 4602), _, _, ((((cPre.trans cLt64).trans cGt0).trans cSrl).trans cPr),
              by simp only [w7, w6, mem_setPC, mem_setReg_eq, hw5_mem],
              fun r hr => by
                have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                simp only [w7, w6, getReg_setPC]
                rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
                  getReg_setPC, getReg_setPC, getReg_setPC,
                  getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
                  getReg_setPC, hw5_keep r (Or.inr hr), if_neg hne6],
              by rw [if_neg hraw_ge]; rfl, by omega, by omega⟩
        · -- `64 ≤ sh ≤ 88`: `4540 → se_191_2 → 4543 → 4563`!
          have cGe64 := w6_step_blt_ge (regions := regs) (by decide) .x11 .x12 _
            (w6_code_fp128Enum_at cfg 4540 190 rfl (by decide) _ rfl) w6 rfl
            (by simp only [w6, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x11), getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hw5_11]; rw [w6_enum_slt_small (by omega) (by decide)]; exact decide_eq_false hsh64)
          have cSrl := w6_cps_alu_slice (regions := regs) se_191_2 (by decide) (w6_code_slice_fp128Enum cfg 191 2 (by decide) se_191_2 se_191_2_eq) (by decide) (w6.setPC (pcAt 4541)) rfl
          obtain ⟨w7, hw7_def⟩ : ∃ w7 : State, w7 = (execAluList (w6.setPC (pcAt 4541)) se_191_2).setPC (pcAt 4543) := ⟨_, rfl⟩
          change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4543)) _ _ at cSrl; rw [← hw7_def] at cSrl
          have cJmp := w6_step_jal_x0 (regions := regs) (target := 4563) (by decide) _ (w6_code_fp128Enum_at cfg 4543 193 rfl (by decide) _ rfl) w7 (by rw [hw7_def, pc_setPC]) (by decide)
          have hraw_p2 : raw = (w5.getReg .x10).toNat / 2 ^ (sh - 64) := by
            rw [hraw_eq]; unfold u128
            have hpow : 2 ^ sh = 2 ^ 64 * 2 ^ (sh - 64) := by rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
              Nat.div_eq_of_lt (w5.getReg .x4).isLt, Nat.zero_add]
          have hraw64 : raw < 2 ^ 64 := by rw [hraw_p2]; exact lt_of_le_of_lt (Nat.div_le_self _ _) (w5.getReg .x10).isLt
          have hw7_8 : w7.getReg .x8 = BitVec.ofNat 64 raw := by
            have hsub64 : BitVec.ofNat 64 sh + signExtend12 (BitVec.ofNat 12 4032) = BitVec.ofNat 64 (sh - 64) := by
              apply BitVec.eq_of_toNat_eq
              have hm64 : (signExtend12 (BitVec.ofNat 12 4032)).toNat = 2 ^ 64 - 64 := by decide
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh - 64 < 2 ^ 64)]
              have : sh + (2 ^ 64 - 64) = (sh - 64) + 2 ^ 64 := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hw7_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
              w6, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x11), getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x10), hw5_11, hsub64]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh - 64 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : sh - 64 < 64), Nat.shiftRight_eq_div_pow, ← hraw_p2, Nat.mod_eq_of_lt hraw64]
          obtain ⟨t, stC, cyC, cC, htmem, htkeep, htres, hstC, hcyC⟩ :=
            hchk58 (w7.setPC (pcAt 4563)) raw rfl
              (by rw [mem_setPC, hw7_def, mem_setPC, mem_execAluList]; simp only [w6, mem_setPC, mem_setReg_eq, hw5_mem])
              (fun r hr => by
                rw [getReg_setPC, hw7_def, getReg_setPC, getReg_execAluList_not_mem _ se_191_2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
                simp only [w6, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)])
                exact hw5_keep r hr)
              (by rw [getReg_setPC]; exact hw7_8) hraw64
          have hst_c : se_191_2.length = 2 := rfl; have hcy_c : aluCycles se_191_2 = 2 := by decide
          exact ⟨t, _, _, (((cPre.trans cGe64).trans cSrl).trans cJmp).trans cC, htmem, htkeep, htres, by omega, by omega⟩
      · -- `sh_i ≤ 0` (`sc = 88`, `31 ≤ B_e ≤ 40`): `d ≥ 2^43`, `B_m ≥ 2^63` ⇒ `p2 ≥ 2^21 ≠ 0` and `raw ≥ 2^85 ≥ 2^58`!
        have hsc88 : sc = 88 := by rcases hsc with rfl | rfl; omega; rfl
        have hd43 : 2 ^ 43 ≤ d := hd_sc hsc88
        have hprod149 : 2 ^ 149 ≤ d * d * B_m := by
          have h1 : 2 ^ 86 ≤ d * d := by
            calc 2 ^ 86 = 2 ^ 43 * 2 ^ 43 := (congrArg (2 ^ ·) (by decide : 86 = 43 + 43)).trans (Nat.pow_add 2 43 43)
              _ ≤ d * d := Nat.mul_le_mul hd43 hd43
          calc 2 ^ 149 = 2 ^ 86 * 2 ^ 63 := (congrArg (2 ^ ·) (by decide : 149 = 86 + 63)).trans (Nat.pow_add 2 86 63)
            _ ≤ d * d * B_m := Nat.mul_le_mul h1 hBm_ge
        have hp2_ge : 2 ^ 85 ≤ u128 (w5.getReg .x10) (w5.getReg .x4) := by
          rw [hw5_p]
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 64)).mpr
            (((Nat.pow_add 2 85 64).symm.trans (congrArg (2 ^ ·) (by decide : 85 + 64 = 149))).symm.le.trans hprod149)
        have hx10_ne0 : w5.getReg .x10 ≠ 0#64 := by
          intro h0; unfold u128 at hp2_ge; rw [h0, BitVec.toNat_zero, zero_mul, zero_add] at hp2_ge
          have := (w5.getReg .x4).isLt; omega
        have hraw_ge : ¬ raw < 2 ^ 58 := by
          have hsh_le64 : ((((sc : Nat) : Int) + 7) - Be).toNat ≤ 64 := by dsimp only [sh_i] at hsh_pos; omega
          have hge85 : 2 ^ 85 ≤ raw := by
            dsimp only [raw]
            have hdiv := Nat.div_le_div_left (a := d * d * B_m) (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsh_le64) (Nat.pow_pos (by decide : 0 < 2))
            exact hp2_ge.trans (hw5_p.symm ▸ hdiv)
          omega
        have cLt64 := w6_step_blt_lt (regions := regs) (target := 4544) (by decide) .x11 .x12 _
          (w6_code_fp128Enum_at cfg 4540 190 rfl (by decide) _ rfl) w6 rfl
          (by simp only [w6, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x11), getReg_setReg_ite, reduceCtorEq, ↓reduceIte, BitVec.slt_eq_decide, hw5_11_int, h64_i]; exact decide_eq_true (by omega)) (by decide)
        have cLe0 := w6_step_bge_ge (regions := regs) (target := 4553) (by decide) .x0 .x11 _
          (w6_code_fp128Enum_at cfg 4544 194 rfl (by decide) _ rfl) (w6.setPC (pcAt 4544)) rfl
          (by simp only [w6, getReg_setPC, getReg_x0, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x11), BitVec.slt_eq_decide, hw5_11_int, BitVec.toInt_zero]; exact decide_eq_false (by omega)) (by decide)
        have cPr := w6_step_bne_ne (regions := regs) (target := 4602) (by decide) .x10 .x0 _
          (w6_code_fp128Enum_at cfg 4553 203 rfl (by decide) _ rfl) ((w6.setPC (pcAt 4544)).setPC (pcAt 4553)) rfl
          (by simp only [w6, getReg_setPC, getReg_x0, getReg_setReg_ne _ _ _ (by decide : Reg.x12 ≠ .x10)]; exact hx10_ne0) (by decide)
        refine ⟨(((w6.setPC (pcAt 4544)).setPC (pcAt 4553)).setPC (pcAt 4602)), _, _, ((cPre.trans cLt64).trans cLe0).trans cPr,
          by simp only [w6, mem_setPC, mem_setReg_eq, hw5_mem],
          fun r hr => by
            have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            simp only [w6, getReg_setPC]
            rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
              getReg_setPC, hw5_keep r (Or.inr hr), if_neg hne6],
          by rw [if_neg hraw_ge]; rfl, by omega, by omega⟩
  -- Dispatch on `zig_delta = 0#64` (Branch A) vs `zig_delta ≠ 0#64` (Branch B)!
  by_cases hzd0 : zig_delta = 0#64
  · -- Branch A (`4501..4506 → 4518`)
    have cB0 := w6_step_bne_eq (regions := regs) (by decide) .x16 .x0 _ (w6_code_fp128Enum_at cfg 4501 151 rfl (by decide) _ rfl) u hupc (by rw [hx16, hzd0, getReg_x0])
    have cA1 := w6_step_addi (regions := regs) (by decide) .x4 .x8 _ (w6_code_fp128Enum_at cfg 4502 152 rfl (by decide) _ rfl) (u.setPC (pcAt 4502)) rfl
      (val := frac_c) (by rw [getReg_setPC, hx8, signExtend12_ofNat_small (by decide), BitVec.add_zero])
    let a1 := ((u.setPC (pcAt 4502)).setReg .x4 frac_c).setPC (pcAt 4503)
    let absFc : Word := if BitVec.slt frac_c 0#64 then 0#64 - frac_c else frac_c
    have habs : ∃ (a2 : State) (stA cyA : Nat), Cps (w6Image cfg) regs a1 a2 stA cyA ∧ a2.pc = pcAt 4505 ∧ a2.mem = u.mem ∧
        a2.getReg .x4 = absFc ∧ (∀ r, r ≠ .x4 → a2.getReg r = u.getReg r) ∧ stA ≤ 2 ∧ cyA ≤ 2 := by
      by_cases hneg : BitVec.slt frac_c 0#64 = true
      · have cBr := w6_step_bge_lt (regions := regs) (by decide) .x4 .x0 _ (w6_code_fp128Enum_at cfg 4503 153 rfl (by decide) _ rfl) a1 rfl
          (by simp only [a1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0, hneg])
        have cSub := w6_step_sub (regions := regs) (by decide) .x4 .x0 .x4 (w6_code_fp128Enum_at cfg 4504 154 rfl (by decide) _ rfl) (a1.setPC (pcAt 4504)) rfl
          (val := 0#64 - frac_c) (by simp only [a1, getReg_setPC, getReg_x0, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        exact ⟨((a1.setPC (pcAt 4504)).setReg .x4 (0#64 - frac_c)).setPC (pcAt 4505), 2, 2, cBr.trans cSub, rfl,
          by simp only [a1, mem_setPC, mem_setReg_eq], by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; simp [absFc, hneg],
          fun r hr => by simp only [a1, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm hr)], by omega, by omega⟩
      · have hf : BitVec.slt frac_c 0#64 = false := Bool.eq_false_iff.mpr hneg
        have cBr := w6_step_bge_ge (regions := regs) (target := 4505) (by decide) .x4 .x0 _ (w6_code_fp128Enum_at cfg 4503 153 rfl (by decide) _ rfl) a1 rfl
          (by simp only [a1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0, hf]) (by decide)
        exact ⟨a1.setPC (pcAt 4505), 1, 1, cBr, rfl, by simp only [a1, mem_setPC, mem_setReg_eq],
          by simp only [a1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, absFc, hf],
          fun r hr => by simp only [a1, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm hr)], by omega, by omega⟩
    obtain ⟨a2, stA, cyA, cAbs, ha2_pc, ha2_mem, ha2_4, ha2_keep, hstA, hcyA⟩ := habs
    have cLi := w6_step_addi (regions := regs) (by decide) .x11 .x0 _ (w6_code_fp128Enum_at cfg 4505 155 rfl (by decide) _ rfl) a2 ha2_pc (val := BitVec.ofNat 64 124) (by rw [getReg_x0]; decide)
    have cJmp := w6_step_jal_x0 (regions := regs) (target := 4518) (by decide) _ (w6_code_fp128Enum_at cfg 4506 156 rfl (by decide) _ rfl) ((a2.setReg .x11 (BitVec.ofNat 64 124)).setPC (pcAt 4506)) rfl (by decide)
    let a3 := ((a2.setReg .x11 (BitVec.ofNat 64 124)).setPC (pcAt 4506)).setPC (pcAt 4518)
    have habs_nat : absFc.toNat = frac_c.toInt.natAbs := word_abs_of_slt_63 frac_c (by omega)
    have habs_word : absFc = BitVec.ofNat 64 frac_c.toInt.natAbs := by
      apply BitVec.eq_of_toNat_eq; rw [habs_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨t, stM, cyM, cM, htmem, htkeep, htres, hstM, hcyM⟩ :=
      hcommon a3 frac_c.toInt.natAbs 124 rfl (by simp only [a3, mem_setPC, mem_setReg_eq, ha2_mem])
        (fun r hr => by simp only [a3, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]); exact ha2_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))
        (by simp only [a3, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x11 ≠ .x4), ha2_4, habs_word]) (by omega)
        (by simp only [a3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (Or.inl rfl) (fun h => by omega)
    have heq_opt : enumQ56Term frac_c zig_delta Bk =
        if (frac_c.toInt.natAbs * frac_c.toInt.natAbs * ((Bk >>> 8) <<< 8).toNat) / 2 ^ ((((124 : Nat) : Int) + 7) - Be).toNat < 2 ^ 58
        then some ((frac_c.toInt.natAbs * frac_c.toInt.natAbs * ((Bk >>> 8) <<< 8).toNat) / 2 ^ ((((124 : Nat) : Int) + 7) - Be).toNat)
        else none := by
      unfold enumQ56Term enumQ56RawTerm; rw [if_neg (fun h => h.1 hzd0), if_neg hBk_ne, if_pos hzd0, ← hBe_def]; rfl
    refine ⟨t, _, _, ((((cB0.trans cA1).trans cAbs).trans cLi).trans cJmp).trans cM, htmem, htkeep, ?_, by omega, by omega⟩
    rw [heq_opt]
    by_cases hlt58 : (frac_c.toInt.natAbs * frac_c.toInt.natAbs * ((Bk >>> 8) <<< 8).toNat) / 2 ^ ((((124 : Nat) : Int) + 7) - Be).toNat < 2 ^ 58
    · rw [if_pos hlt58] at htres ⊢; exact htres
    · rw [if_neg hlt58] at htres ⊢; exact htres
  · -- Branch B (`4501 → 4507..4517 → 4518` or `4602`)
    have cB0 := w6_step_bne_ne (regions := regs) (target := 4507) (by decide) .x16 .x0 _ (w6_code_fp128Enum_at cfg 4501 151 rfl (by decide) _ rfl) u hupc (by rw [hx16, getReg_x0]; exact hzd0) (by decide)
    have cLui := w6_step_lui (regions := regs) (by decide) .x2 _ (w6_code_fp128Enum_at cfg 4507 157 rfl (by decide) _ rfl) (u.setPC (pcAt 4507)) rfl
      (val := BitVec.ofNat 64 (2 ^ 18)) (by decide)
    let b1 := ((u.setPC (pcAt 4507)).setReg .x2 (BitVec.ofNat 64 (2 ^ 18))).setPC (pcAt 4508)
    have h218_i : (BitVec.ofNat 64 (2 ^ 18)).toInt = 2 ^ 18 := by decide
    have hm218_i : (0#64 - BitVec.ofNat 64 (2 ^ 18)).toInt = -(2 ^ 18 : Int) := by decide
    by_cases hhi18 : zig_delta.toInt < 2 ^ 18
    · have cLt1 := w6_step_blt_lt (regions := regs) (target := 4510) (by decide) .x16 .x2 _ (w6_code_fp128Enum_at cfg 4508 158 rfl (by decide) _ rfl) b1 rfl
        (by simp only [b1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x2 ≠ .x16), getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx16, BitVec.slt_eq_decide, h218_i]; exact decide_eq_true hhi18) (by decide)
      have cNeg2 := w6_step_sub (regions := regs) (by decide) .x3 .x0 .x2 (w6_code_fp128Enum_at cfg 4510 160 rfl (by decide) _ rfl) (b1.setPC (pcAt 4510)) rfl
        (val := 0#64 - BitVec.ofNat 64 (2 ^ 18)) (by simp only [b1, getReg_setPC, getReg_x0, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      let b2 := ((b1.setPC (pcAt 4510)).setReg .x3 (0#64 - BitVec.ofNat 64 (2 ^ 18))).setPC (pcAt 4511)
      by_cases hlo18 : -(2 ^ 18 : Int) ≤ zig_delta.toInt
      · have cGe2 := w6_step_blt_ge (regions := regs) (by decide) .x16 .x3 _ (w6_code_fp128Enum_at cfg 4511 161 rfl (by decide) _ rfl) b2 rfl
          (by simp only [b2, b1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x3 ≠ .x16), getReg_setReg_ne _ _ _ (by decide : Reg.x2 ≠ .x16), getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx16, BitVec.slt_eq_decide, hm218_i]; exact decide_eq_false (by omega))
        have cDiff := w6_cps_alu_slice (regions := regs) se_162_3 (by decide) (w6_code_slice_fp128Enum cfg 162 3 (by decide) se_162_3 se_162_3_eq) (by decide) (b2.setPC (pcAt 4512)) rfl
        obtain ⟨b3, hb3_def⟩ : ∃ b3 : State, b3 = (execAluList (b2.setPC (pcAt 4512)) se_162_3).setPC (pcAt 4515) := ⟨_, rfl⟩
        change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4515)) _ _ at cDiff; rw [← hb3_def] at cDiff
        set diffW : Word := (zig_delta <<< 44) - BitVec.sshiftRight frac_c 18
        have hb3_4 : b3.getReg .x4 = diffW := by
          rw [hb3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
            b2, b1, getReg_setReg_ne _ _ _ (by decide : Reg.x3 ≠ .x16), getReg_setReg_ne _ _ _ (by decide : Reg.x2 ≠ .x16),
            getReg_setReg_ne _ _ _ (by decide : Reg.x3 ≠ .x8), getReg_setReg_ne _ _ _ (by decide : Reg.x2 ≠ .x8), hx16, hx8]; rfl
        have hb3_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → b3.getReg r = u.getReg r := fun r hr => by
          rw [hb3_def, getReg_setPC, getReg_execAluList_not_mem _ se_162_3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
          simp only [b2, b1, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)])
        obtain ⟨q_fc, hq_fc⟩ : ∃ q : Int, q = frac_c.toInt / (2 ^ 18 : Int) := ⟨_, rfl⟩
        have hq_bds : -(2 ^ 43 : Int) ≤ q_fc ∧ q_fc < 2 ^ 43 := by rw [hq_fc]; exact ediv_2p18_bds hfc_lo hfc_hi
        have hsh_bds := shl44_sub_bds hlo18 hhi18 hq_bds.1 hq_bds.2
        have hdiff_int : diffW.toInt = zig_delta.toInt * (2 ^ 44 : Int) - q_fc := by
          have hsh44 : (zig_delta <<< 44).toInt = zig_delta.toInt * (2 ^ 44 : Int) := word_shl44_toInt zig_delta hlo18 hhi18
          have hsr18 : (BitVec.sshiftRight frac_c 18).toInt = q_fc := by rw [hq_fc]; exact word_sshiftRight_toInt frac_c 18 (by decide)
          dsimp only [diffW]
          rw [BitVec.toInt_sub, hsh44, hsr18]; exact w6_bmod64_eq hsh_bds.1.le hsh_bds.2.1
        let absD : Word := if BitVec.slt diffW 0#64 then 0#64 - diffW else diffW
        have habs : ∃ (b4 : State) (stA cyA : Nat), Cps (w6Image cfg) regs b3 b4 stA cyA ∧ b4.pc = pcAt 4517 ∧ b4.mem = u.mem ∧
            b4.getReg .x4 = absD ∧ (∀ r, r ≠ .x4 → b4.getReg r = b3.getReg r) ∧ stA ≤ 2 ∧ cyA ≤ 2 := by
          have hb3_mem : b3.mem = u.mem := by rw [hb3_def, mem_setPC, mem_execAluList]; simp only [b2, b1, mem_setPC, mem_setReg_eq]
          by_cases hneg : BitVec.slt diffW 0#64 = true
          · have cBr := w6_step_bge_lt (regions := regs) (by decide) .x4 .x0 _ (w6_code_fp128Enum_at cfg 4515 165 rfl (by decide) _ rfl) b3 (by rw [hb3_def, pc_setPC]) (by rw [hb3_4, getReg_x0, hneg])
            have cSub := w6_step_sub (regions := regs) (by decide) .x4 .x0 .x4 (w6_code_fp128Enum_at cfg 4516 166 rfl (by decide) _ rfl) (b3.setPC (pcAt 4516)) rfl
              (val := 0#64 - diffW) (by rw [getReg_setPC, getReg_setPC, getReg_x0, hb3_4])
            exact ⟨((b3.setPC (pcAt 4516)).setReg .x4 (0#64 - diffW)).setPC (pcAt 4517), 2, 2, cBr.trans cSub, rfl,
              by simp only [mem_setPC, mem_setReg_eq, hb3_mem], by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; simp [absD, hneg],
              fun r hr => by rw [getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm hr), getReg_setPC], by omega, by omega⟩
          · have hf : BitVec.slt diffW 0#64 = false := Bool.eq_false_iff.mpr hneg
            have cBr := w6_step_bge_ge (regions := regs) (target := 4517) (by decide) .x4 .x0 _ (w6_code_fp128Enum_at cfg 4515 165 rfl (by decide) _ rfl) b3 (by rw [hb3_def, pc_setPC]) (by rw [hb3_4, getReg_x0, hf]) (by decide)
            exact ⟨b3.setPC (pcAt 4517), 1, 1, cBr, rfl, by rw [mem_setPC]; exact hb3_mem,
              by rw [getReg_setPC, hb3_4]; simp [absD, hf], fun r _ => getReg_setPC _ _ _, by omega, by omega⟩
        obtain ⟨b4, stA, cyA, cAbs, hb4_pc, hb4_mem, hb4_4, hb4_keep, hstA, hcyA⟩ := habs
        have cLi := w6_step_addi (regions := regs) (by decide) .x11 .x0 _ (w6_code_fp128Enum_at cfg 4517 167 rfl (by decide) _ rfl) b4 hb4_pc (val := BitVec.ofNat 64 88) (by rw [getReg_x0]; decide)
        let b5 := (b4.setReg .x11 (BitVec.ofNat 64 88)).setPC (pcAt 4518)
        set d : Nat := (zig_delta.toInt * (2 ^ 44 : Int) - q_fc).natAbs
        have hd_lt63 : d < 2 ^ 63 := hsh_bds.2.2.1
        have habs_word : absD = BitVec.ofNat 64 d := by
          apply BitVec.eq_of_toNat_eq
          rw [word_abs_of_slt_63 diffW (hdiff_int.symm ▸ hsh_bds.1), hdiff_int, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hd_lt63 (by decide))]
        obtain ⟨t, stM, cyM, cM, htmem, htkeep, htres, hstM, hcyM⟩ :=
          hcommon b5 d 88 rfl (by simp only [b5, mem_setPC, mem_setReg_eq, hb4_mem])
            (fun r hr => by simp only [b5, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]); rw [hb4_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hb3_keep r hr])
            (by simp only [b5, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x11 ≠ .x4), hb4_4, habs_word]) hd_lt63
            (by simp only [b5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (Or.inr rfl)
            (fun _ => hsh_bds.2.2.2 (fun h => hzd0 (by apply BitVec.eq_of_toInt_eq; exact h)))
        have heq_opt : enumQ56Term frac_c zig_delta Bk =
            if (d * d * ((Bk >>> 8) <<< 8).toNat) / 2 ^ ((((88 : Nat) : Int) + 7) - Be).toNat < 2 ^ 58
            then some ((d * d * ((Bk >>> 8) <<< 8).toNat) / 2 ^ ((((88 : Nat) : Int) + 7) - Be).toNat)
            else none := by
          unfold enumQ56Term enumQ56RawTerm; rw [if_neg (fun h => h.2 ⟨hlo18, hhi18⟩), if_neg hBk_ne, if_neg hzd0, ← hBe_def, ← hq_fc]; rfl
        have hst_162 : se_162_3.length = 3 := rfl; have hcy_162 : aluCycles se_162_3 = 3 := by decide
        refine ⟨t, _, _, (((((((cB0.trans cLui).trans cLt1).trans cNeg2).trans cGe2).trans cDiff).trans cAbs).trans cLi).trans cM, htmem, htkeep, ?_, by omega, by omega⟩
        rw [heq_opt]
        by_cases hlt58 : (d * d * ((Bk >>> 8) <<< 8).toNat) / 2 ^ ((((88 : Nat) : Int) + 7) - Be).toNat < 2 ^ 58
        · rw [if_pos hlt58] at htres ⊢; exact htres
        · rw [if_neg hlt58] at htres ⊢; exact htres
      · -- `zig_delta < -2^18` ⇒ prune at `4511`!
        have cPr := w6_step_blt_lt (regions := regs) (target := 4602) (by decide) .x16 .x3 _ (w6_code_fp128Enum_at cfg 4511 161 rfl (by decide) _ rfl) b2 rfl
          (by simp only [b2, b1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x3 ≠ .x16), getReg_setReg_ne _ _ _ (by decide : Reg.x2 ≠ .x16), getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx16, BitVec.slt_eq_decide, hm218_i]; exact decide_eq_true (by omega)) (by decide)
        have hnone : enumQ56Term frac_c zig_delta Bk = none := by unfold enumQ56Term; rw [if_pos ⟨hzd0, fun h => hlo18 h.1⟩]
        refine ⟨b2.setPC (pcAt 4602), _, _, (((cB0.trans cLui).trans cLt1).trans cNeg2).trans cPr,
          by simp only [b2, b1, mem_setPC, mem_setReg_eq],
          fun r hr => by simp only [b2, b1, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]),
          by rw [hnone]; rfl, by omega, by omega⟩
    · -- `zig_delta ≥ 2^18` ⇒ prune at `4508..4509`!
      have cGe1 := w6_step_blt_ge (regions := regs) (by decide) .x16 .x2 _ (w6_code_fp128Enum_at cfg 4508 158 rfl (by decide) _ rfl) b1 rfl
        (by simp only [b1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x2 ≠ .x16), getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx16, BitVec.slt_eq_decide, h218_i]; exact decide_eq_false hhi18)
      have cPr := w6_step_jal_x0 (regions := regs) (target := 4602) (by decide) _ (w6_code_fp128Enum_at cfg 4509 159 rfl (by decide) _ rfl) (b1.setPC (pcAt 4509)) rfl (by decide)
      have hnone : enumQ56Term frac_c zig_delta Bk = none := by unfold enumQ56Term; rw [if_pos ⟨hzd0, fun h => hhi18 h.2⟩]
      refine ⟨(b1.setPC (pcAt 4509)).setPC (pcAt 4602), _, _, ((cB0.trans cLui).trans cGe1).trans cPr,
        by simp only [b1, mem_setPC, mem_setReg_eq],
        fun r hr => by simp only [b1, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]),
        by rw [hnone]; rfl, by omega, by omega⟩

/-- Exact execution of `enum_copy_best` (`4584 → 4591`): copies `x[i..s_eff-1]` → `bestX[i..s_eff-1]`. -/
theorem w6_enum_copy_best_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s_eff : Nat) (hs1 : 1 ≤ s_eff) (hs160 : s_eff ≤ 180) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∀ (rem i : Nat) (u : State),
      i + rem = s_eff → 1 ≤ rem →
      u.pc = pcAt 4584 →
      u.getReg .x3 = w6BestXAddr heap i 0 →
      u.getReg .x4 = w6XAddr heap i 0 →
      u.getReg .x5 = w6XAddr heap s_eff 0 →
      ∃ (t : State) (st cy : Nat),
        Cps (w6Image cfg) regs u t st cy ∧
        t.pc = pcAt 4591 ∧
        (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        W6OnlyWrites heap u t (fun off => ∃ q w, i ≤ q ∧ q < s_eff ∧ w < 2 ∧ off = W6_BESTX_OFF + (q * 2 + w) * 8) ∧
        (∀ q, i ≤ q → q < s_eff → readBestX128 t heap q = readX128 u heap q) ∧
        st = 7 * rem ∧ cy = 7 * rem := by
  intro heap regs rem
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2.1
  have hlt63 : heap + w6TotalScratchBytes < 2 ^ 63 := w6Heap_total_lt_2p63 hs hkp hp
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ r ih =>
    intro i u hsum _ hupc hx3 hx4 hx5
    have hi_lt : i < s_eff := by omega
    have hhev := w6_extra_bytes_val
    have hX_off : W6_X_OFF = 602288 := rfl
    have hBX_off : W6_BESTX_OFF = 605360 := rfl
    have hrw_x0 := hs.w6_rw hkp hp (off := W6_X_OFF + (i * 2 + 0) * 8) (by omega) (by omega)
    have hrw_x1 := hs.w6_rw hkp hp (off := W6_X_OFF + (i * 2 + 1) * 8) (by omega) (by omega)
    have hrw_b0 := hs.w6_rw hkp hp (off := W6_BESTX_OFF + (i * 2 + 0) * 8) (by omega) (by omega)
    have hrw_b1 := hs.w6_rw hkp hp (off := W6_BESTX_OFF + (i * 2 + 1) * 8) (by omega) (by omega)
    let v0 := u.getMem (w6XAddr heap i 0)
    let v1 := u.getMem (w6XAddr heap i 1)
    have c0 := w6_step_ld (regions := regs) (by decide) .x6 .x4 _ (w6_code_fp128Enum_at cfg 4584 234 rfl (by decide) _ rfl) u hupc
      (addr := w6XAddr heap i 0) (by rw [hx4, signExtend12_ofNat_small (by decide), BitVec.add_zero]) hrw_x0 (val := v0) rfl
    let u1 := (u.setReg .x6 v0).setPC (pcAt 4585)
    have c1 := w6_step_ld (regions := regs) (by decide) .x7 .x4 _ (w6_code_fp128Enum_at cfg 4585 235 rfl (by decide) _ rfl) u1 rfl
      (addr := w6XAddr heap i 1) (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx4]; exact w6_x_addr_hi heap i (by omega)) hrw_x1 (val := v1) (by simp only [u1, getMem_setPC, getMem_setReg]; rfl)
    let u2 := (u1.setReg .x7 v1).setPC (pcAt 4586)
    have c2 := w6_step_sd (regions := regs) (by decide) .x3 .x6 _ (w6_code_fp128Enum_at cfg 4586 236 rfl (by decide) _ rfl) u2 rfl
      (addr := w6BestXAddr heap i 0) (val := v0)
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x3), getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x3), hx3]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero])
      hrw_b0 (by simp only [u2, u1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x6), getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u3 := (u2.setMem (w6BestXAddr heap i 0) v0).setPC (pcAt 4587)
    have c3 := w6_step_sd (regions := regs) (by decide) .x3 .x7 _ (w6_code_fp128Enum_at cfg 4587 237 rfl (by decide) _ rfl) u3 rfl
      (addr := w6BestXAddr heap i 1) (val := v1)
      (by simp only [u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x3), getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x3), hx3]; rw [signExtend12_ofNat_small (by decide)]; unfold w6BestXAddr; rw [w6Addr_add_const]; congr 1; omega)
      hrw_b1 (by simp only [u3, u2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let u4 := (u3.setMem (w6BestXAddr heap i 1) v1).setPC (pcAt 4588)
    have c4 := w6_cps_alu_slice (regions := regs) se_238_2 (by decide) (w6_code_slice_fp128Enum cfg 238 2 (by decide) se_238_2 se_238_2_eq) (by decide) u4 rfl
    obtain ⟨u5, hu5_def⟩ : ∃ u5 : State, u5 = (execAluList u4 se_238_2).setPC (pcAt 4590) := ⟨_, rfl⟩
    change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4590)) _ _ at c4; rw [← hu5_def] at c4
    have hu5_4 : u5.getReg .x4 = w6XAddr heap (i + 1) 0 := by
      rw [hu5_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
        u4, u3, u2, u1, getReg_setMem, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x4), getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x4), hx4]; rw [signExtend12_ofNat_small (by decide)]
      unfold w6XAddr; rw [w6Addr_add_const]; congr 1; omega
    have hu5_3 : u5.getReg .x3 = w6BestXAddr heap (i + 1) 0 := by
      rw [hu5_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
        u4, u3, u2, u1, getReg_setMem, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x3), getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x3), hx3]; rw [signExtend12_ofNat_small (by decide)]
      unfold w6BestXAddr; rw [w6Addr_add_const]; congr 1; omega
    have hu5_5 : u5.getReg .x5 = w6XAddr heap s_eff 0 := by
      rw [hu5_def, getReg_setPC, getReg_execAluList_not_mem _ se_238_2 .x5 (by decide)]
      simp only [u4, u3, u2, u1, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x5), getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x5), hx5]
    have hu5_keep : ∀ reg, reg = .x20 ∨ reg = .x21 ∨ reg = .x22 ∨ reg = .x23 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x27 ∨ reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → u5.getReg reg = u.getReg reg := fun reg hreg => by
      rw [hu5_def, getReg_setPC, getReg_execAluList_not_mem _ se_238_2 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      simp only [u4, u3, u2, u1, getReg_setPC, getReg_setMem]
      repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)])
    have hfw_step : W6OnlyWrites heap u u5 (fun off => off = W6_BESTX_OFF + (i * 2 + 0) * 8 ∨ off = W6_BESTX_OFF + (i * 2 + 1) * 8) := by
      let P := fun off => off = W6_BESTX_OFF + (i * 2 + 0) * 8 ∨ off = W6_BESTX_OFF + (i * 2 + 1) * 8
      have ha : W6OnlyWrites heap u u2 P := W6OnlyWrites.of_mem_eq (by simp only [u2, u1, mem_setPC, mem_setReg_eq])
      have hb : W6OnlyWrites heap u2 u3 P :=
        (W6OnlyWrites.setMem_w6 (s := u2) (off := W6_BESTX_OFF + (i * 2 + 0) * 8) (v := v0) (by omega) (by omega) (Or.inl rfl)).trans
        (W6OnlyWrites.of_mem_eq (by simp only [u3, mem_setPC]; rfl))
      have hc : W6OnlyWrites heap u3 u4 P :=
        (W6OnlyWrites.setMem_w6 (s := u3) (off := W6_BESTX_OFF + (i * 2 + 1) * 8) (v := v1) (by omega) (by omega) (Or.inr rfl)).trans
        (W6OnlyWrites.of_mem_eq (by simp only [u4, mem_setPC]; rfl))
      have hd : W6OnlyWrites heap u4 u5 P := W6OnlyWrites.of_mem_eq (by rw [hu5_def, mem_setPC, mem_execAluList])
      exact ((ha.trans hb).trans hc).trans hd
    have hu5_bx : readBestX128 u5 heap i = readX128 u heap i := by
      unfold readBestX128 readX128
      have hu5_mem : u5.mem = u4.mem := by rw [hu5_def, mem_setPC, mem_execAluList]
      have h0 : u5.getMem (w6BestXAddr heap i 0) = v0 := by
        rw [enum_getMem_of_mem_eq hu5_mem]
        simp only [u4, u3, getMem_setPC]; unfold w6BestXAddr
        have hne_bx01 : w6Addr heap (W6_BESTX_OFF + (i * 2 + 0) * 8) ≠ w6Addr heap (W6_BESTX_OFF + (i * 2 + 1) * 8) :=
          w6Addr_ne_of_off_ne (by omega) (by omega) (by omega) hsp
        rw [getMem_setMem_ne _ _ _ _ hne_bx01, getMem_setPC]
        exact MachineState.getMem_setMem_eq
      have h1 : u5.getMem (w6BestXAddr heap i 1) = v1 := by
        rw [enum_getMem_of_mem_eq hu5_mem]
        simp only [u4, getMem_setPC]; exact MachineState.getMem_setMem_eq
      rw [h0, h1]
    have hslt : BitVec.slt (w6XAddr heap (i + 1) 0) (w6XAddr heap s_eff 0) = decide (i + 1 < s_eff) := by
      unfold w6XAddr
      rw [w6_enum_slt_addr (by have : W6_BASE_OFF = 297132359760 := rfl; have := w6_total_bytes_val; omega) (by have : W6_BASE_OFF = 297132359760 := rfl; have := w6_total_bytes_val; omega)]
      by_cases h : i + 1 < s_eff
      · rw [decide_eq_true (by omega), decide_eq_true h]
      · rw [decide_eq_false (by omega), decide_eq_false h]
    cases r with
    | zero =>
      have cBr := w6_step_blt_ge (regions := regs) (by decide) .x4 .x5 _ (w6_code_fp128Enum_at cfg 4590 240 rfl (by decide) _ rfl) u5 (by rw [hu5_def, pc_setPC])
        (by rw [hu5_4, hu5_5, hslt, decide_eq_false (by omega)])
      refine ⟨u5.setPC (pcAt 4591), 7, 7, (((((c0.trans c1).trans c2).trans c3).trans c4).trans cBr), rfl,
        fun reg hreg => by rw [getReg_setPC]; exact hu5_keep reg hreg,
        (hfw_step.trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _))).mono (fun off h => by rcases h with rfl | rfl; exact ⟨i, 0, le_rfl, hi_lt, by decide, rfl⟩; exact ⟨i, 1, le_rfl, hi_lt, by decide, rfl⟩),
        fun q hq1 hq2 => by have hqi : q = i := (by omega); rw [hqi]; unfold readBestX128; simp only [getMem_setPC]; exact hu5_bx,
        rfl, rfl⟩
    | succ r' =>
      have cBr := w6_step_blt_lt (regions := regs) (target := 4584) (by decide) .x4 .x5 _ (w6_code_fp128Enum_at cfg 4590 240 rfl (by decide) _ rfl) u5 (by rw [hu5_def, pc_setPC])
        (by rw [hu5_4, hu5_5, hslt, decide_eq_true (by omega)]) (by decide)
      obtain ⟨t, stR, cyR, cRest, ht_pc, ht_keep, hfwR, ht_bx, hstR, hcyR⟩ :=
        ih (i + 1) (u5.setPC (pcAt 4584)) (by omega) (by omega) rfl (by rw [getReg_setPC]; exact hu5_3) (by rw [getReg_setPC]; exact hu5_4) (by rw [getReg_setPC]; exact hu5_5)
      have hfw_tot : W6OnlyWrites heap u t (fun off => ∃ q w, i ≤ q ∧ q < s_eff ∧ w < 2 ∧ off = W6_BESTX_OFF + (q * 2 + w) * 8) :=
        ((hfw_step.trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _))).mono (fun off h => by rcases h with rfl | rfl; exact ⟨i, 0, le_rfl, hi_lt, by decide, rfl⟩; exact ⟨i, 1, le_rfl, hi_lt, by decide, rfl⟩)).trans
          (hfwR.mono (fun off ⟨q, w, h1, h2, h3, h4⟩ => ⟨q, w, by omega, h2, h3, h4⟩))
      refine ⟨t, 7 + stR, 7 + cyR, (((((c0.trans c1).trans c2).trans c3).trans c4).trans cBr).trans cRest, ht_pc,
        fun reg hreg => (ht_keep reg hreg).trans (by rw [getReg_setPC]; exact hu5_keep reg hreg), hfw_tot, ?_, by omega, by omega⟩
      intro q hq1 hq2
      by_cases hqi : q = i
      · rw [hqi]
        unfold readBestX128 w6BestXAddr
        rw [hfwR.read_w6 (off := W6_BESTX_OFF + (i * 2 + 1) * 8) (by omega) (by omega) (by rintro ⟨q', w', h1, _, _, h4⟩; omega) hsp,
          hfwR.read_w6 (off := W6_BESTX_OFF + (i * 2 + 0) * 8) (by omega) (by omega) (by rintro ⟨q', w', h1, _, _, h4⟩; omega) hsp]
        simp only [getMem_setPC]; exact hu5_bx
      · rw [ht_bx q (by omega) hq2]
        unfold readX128 w6XAddr; simp only [getMem_setPC]
        rw [hfw_step.read_w6 (off := W6_X_OFF + (q * 2 + 1) * 8) (by omega) (by omega) (by rintro (h | h) <;> omega) hsp,
          hfw_step.read_w6 (off := W6_X_OFF + (q * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | h) <;> omega) hsp]

private theorem word_xor_slt_zero_of_dir (w : Word) {dir : Int} (hdir : dir = 1 ∨ dir = -1)
    (hw_ne : w ≠ 0#64) :
    BitVec.slt (w ^^^ BitVec.ofInt 64 dir) 0#64 = decide (¬ ((0 ≤ w.toInt ∧ 0 ≤ dir) ∨ (w.toInt < 0 ∧ dir < 0))) := by
  have hbit63 : ∀ x : Word, BitVec.slt x 0#64 = x.getLsbD 63 := fun x => by
    rw [BitVec.slt_eq_decide]
    have h0 : (0#64 : Word).toInt = 0 := rfl
    rw [h0]
    show decide (x.toInt < 0) = x.toNat.testBit 63
    have hlt := x.isLt
    rw [BitVec.toInt_eq_toNat_cond]
    by_cases h : x.toNat < 2 ^ 63
    · rw [if_pos (by omega), decide_eq_false (by omega)]
      exact (Nat.testBit_lt_two_pow h).symm
    · rw [if_neg (by omega), decide_eq_true (by omega)]
      have hdiv : x.toNat / 2 ^ 63 = 1 := by omega
      have : x.toNat.testBit 63 = true := by rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
      exact this.symm
  rw [hbit63, BitVec.getLsbD_xor, ← hbit63]
  have hw_toInt_ne : w.toInt ≠ 0 := fun h => hw_ne (BitVec.eq_of_toInt_eq h)
  rcases hdir with rfl | rfl
  · have h1 : (BitVec.ofInt 64 1).getLsbD 63 = false := by decide
    rw [h1, Bool.xor_false, BitVec.slt_eq_decide]
    have h0 : (0#64 : Word).toInt = 0 := rfl
    rw [h0]; by_cases h : w.toInt < 0 <;> simp [h, show ¬ (0 ≤ w.toInt) ↔ w.toInt < 0 by omega]
  · have hm1 : (BitVec.ofInt 64 (-1)).getLsbD 63 = true := by decide
    rw [hm1, Bool.xor_true, BitVec.slt_eq_decide]
    have h0 : (0#64 : Word).toInt = 0 := rfl
    rw [h0]; by_cases h : w.toInt < 0 <;> simp [h, show ¬ (0 ≤ w.toInt) ↔ w.toInt < 0 by omega]

theorem zigzagDelta_inj {dir : Int} (hdir : dir = 1 ∨ dir = -1) {t1 t2 : Nat}
    (heq : zigzagDelta dir t1 = zigzagDelta dir t2) : t1 = t2 := by
  cases t1 with
  | zero =>
    cases t2 with
    | zero => rfl
    | succ m2 => unfold zigzagDelta at heq; dsimp only at heq; split_ifs at heq <;> (rcases hdir with rfl | rfl <;> omega)
  | succ m1 =>
    cases t2 with
    | zero => unfold zigzagDelta at heq; dsimp only at heq; split_ifs at heq <;> (rcases hdir with rfl | rfl <;> omega)
    | succ m2 =>
      unfold zigzagDelta at heq; dsimp only at heq
      split_ifs at heq <;> (rcases hdir with rfl | rfl <;> omega)

theorem symDelta_inj (k : Nat) {t1 t2 : Nat} (heq : symDelta k t1 = symDelta k t2) : t1 = t2 := by
  unfold symDelta at heq; split_ifs at heq <;> omega

/-- Exact execution of `enum_advance` (`4606 → 4501`): advances `zig_delta` to step `step_idx + 1`
(`symDelta` when `last_nz = s_eff`, `zigzagDelta` otherwise) and updates `step[kk].1` and `x[kk]`. -/
theorem w6_enum_advance_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (kk last_nz s_eff step_idx : Nat) (hkk : kk < s_eff) (hlnz : last_nz ≤ s_eff)
    (hs160 : s_eff ≤ 180) (hstep_lt : step_idx < 2 ^ 20)
    (x0 dir : Int) (hx0_abs : |x0| < 2 ^ 124) (hdir : dir = 1 ∨ dir = -1) (frac_c : Word) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    let curDelta : Int := if last_nz = s_eff then symDelta kk step_idx else zigzagDelta dir step_idx
    let nextDelta : Int := if last_nz = s_eff then symDelta kk (step_idx + 1) else zigzagDelta dir (step_idx + 1)
    ∀ (u : State),
      u.pc = pcAt 4606 →
      u.getReg .x20 = BitVec.ofNat 64 s_eff →
      u.getReg .x21 = BitVec.ofNat 64 kk →
      u.getReg .x23 = BitVec.ofNat 64 last_nz →
      u.getReg .x24 = w6Addr heap W6_X_OFF →
      u.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
      s128 (u.getMem (w6CenterAddr heap kk 1)) (u.getMem (w6CenterAddr heap kk 0)) = x0 →
      u.getMem (w6StepAddr heap kk 0) = frac_c →
      u.getMem (w6StepAddr heap kk 1) = BitVec.ofInt 64 curDelta →
      u.getMem (w6DirAddr heap kk) = BitVec.ofInt 64 dir →
      ∃ (t : State) (st cy : Nat),
        Cps (w6Image cfg) regs u t st cy ∧
        t.pc = pcAt 4501 ∧
        (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        t.getReg .x8 = frac_c ∧
        t.getReg .x16 = BitVec.ofInt 64 nextDelta ∧
        W6OnlyWrites heap u t (fun off =>
          off = W6_STEP_OFF + (kk * 2 + 1) * 8 ∨
          (∃ w < 2, off = W6_X_OFF + (kk * 2 + w) * 8)) ∧
        t.getMem (w6StepAddr heap kk 1) = BitVec.ofInt 64 nextDelta ∧
        readX128 t heap kk = x0 + nextDelta ∧
        st ≤ 38 ∧ cy ≤ 38 := by
  intro heap regs curDelta nextDelta u hupc hx20 hx21 hx23 hx24 hx28 hcen hfc hst1 hdir_m
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2.1
  have hhev := w6_extra_bytes_val
  have hX_off : W6_X_OFF = 602288 := rfl
  have hC_off : W6_CENTER_OFF = 608432 := rfl
  have hS_off : W6_STEP_OFF = 611504 := rfl
  have hD_off : W6_DIR_OFF = 614576 := rfl
  have hrw_c0 := hs.w6_rw hkp hp (off := W6_CENTER_OFF + (kk * 2 + 0) * 8) (by omega) (by omega)
  have hrw_c1 := hs.w6_rw hkp hp (off := W6_CENTER_OFF + (kk * 2 + 1) * 8) (by omega) (by omega)
  have hrw_s0 := hs.w6_rw hkp hp (off := W6_STEP_OFF + (kk * 2 + 0) * 8) (by omega) (by omega)
  have hrw_s1 := hs.w6_rw hkp hp (off := W6_STEP_OFF + (kk * 2 + 1) * 8) (by omega) (by omega)
  have hrw_dir := hs.w6_rw hkp hp (off := W6_DIR_OFF + kk * 8) (by omega) (by omega)
  have hrw_x0 := hs.w6_rw hkp hp (off := W6_X_OFF + (kk * 2 + 0) * 8) (by omega) (by omega)
  have hrw_x1 := hs.w6_rw hkp hp (off := W6_X_OFF + (kk * 2 + 1) * 8) (by omega) (by omega)
  let x0_lo := u.getMem (w6CenterAddr heap kk 0)
  let x0_hi := u.getMem (w6CenterAddr heap kk 1)
  let oldZd := BitVec.ofInt 64 curDelta
  let newZd := BitVec.ofInt 64 nextDelta
  -- Bound `|curDelta|, |nextDelta| ≤ 2^21`!
  have hcur_abs : |curDelta| ≤ 2 ^ 21 := by
    dsimp only [curDelta]; split_ifs
    · unfold symDelta; split_ifs <;> (rw [abs_le]; constructor <;> omega)
    · cases step_idx with
      | zero => simp [zigzagDelta]
      | succ m => unfold zigzagDelta; dsimp only; split_ifs <;> (rcases hdir with rfl | rfl <;> (rw [abs_le]; constructor <;> omega))
  have hnxt_abs : |nextDelta| ≤ 2 ^ 21 := by
    dsimp only [nextDelta]; split_ifs
    · unfold symDelta; split_ifs <;> (rw [abs_le]; constructor <;> omega)
    · unfold zigzagDelta; dsimp only; split_ifs <;> (rcases hdir with rfl | rfl <;> (rw [abs_le]; constructor <;> omega))
  have hold_int : oldZd.toInt = curDelta := by
    dsimp only [oldZd]; rw [BitVec.toInt_ofInt]; exact w6_bmod64_eq (by have := abs_le.mp hcur_abs; omega) (by have := abs_le.mp hcur_abs; omega)
  have hnew_int : newZd.toInt = nextDelta := by
    dsimp only [newZd]; rw [BitVec.toInt_ofInt]; exact w6_bmod64_eq (by have := abs_le.mp hnxt_abs; omega) (by have := abs_le.mp hnxt_abs; omega)
  -- `4606..4618`: load `x0_lo, x0_hi, frac_c, oldZd`
  have c0 := w6_cps_alu_slice (regions := regs) se_256_5 (by decide) (w6_code_slice_fp128Enum cfg 256 5 (by decide) se_256_5 se_256_5_eq) (by decide) u hupc
  obtain ⟨w0, hw0_def⟩ : ∃ w0 : State, w0 = (execAluList u se_256_5).setPC (pcAt 4611) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4611)) _ _ at c0; rw [← hw0_def] at c0
  have hw0_9 : w0.getReg .x9 = BitVec.ofNat 64 kk <<< 4 := by
    rw [hw0_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hx21]; rfl
  have hw0_14 : w0.getReg .x14 = w6CenterAddr heap kk 0 := by
    rw [hw0_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hx21, hx28, w6_center_off_const]
    rw [← w6Addr_eq_base_add, show (BitVec.ofNat 64 kk <<< (BitVec.ofNat 6 4).toNat) = BitVec.ofNat 64 kk <<< 4 from rfl]
    exact w6_center_addr_lo heap kk (by omega)
  have hw0_keep : ∀ r, r ≠ .x9 → r ≠ .x14 → w0.getReg r = u.getReg r := fun r h9 h14 => by
    rw [hw0_def, getReg_setPC]; exact getReg_execAluList_not_mem _ se_256_5 r (by simp [se_256_5, aluDestReg, h9, h14])
  have hw0_mem : w0.mem = u.mem := by rw [hw0_def, mem_setPC, mem_execAluList]
  have c1 := w6_step_ld (regions := regs) (by decide) .x6 .x14 _ (w6_code_fp128Enum_at cfg 4611 261 rfl (by decide) _ rfl) w0 (by rw [hw0_def, pc_setPC])
    (addr := w6CenterAddr heap kk 0) (by rw [hw0_14, signExtend12_ofNat_small (by decide), BitVec.add_zero]) hrw_c0 (val := x0_lo) (by rw [enum_getMem_of_mem_eq hw0_mem])
  let w1 := (w0.setReg .x6 x0_lo).setPC (pcAt 4612)
  have c2 := w6_step_ld (regions := regs) (by decide) .x7 .x14 _ (w6_code_fp128Enum_at cfg 4612 262 rfl (by decide) _ rfl) w1 rfl
    (addr := w6CenterAddr heap kk 1) (by simp only [w1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x14), hw0_14]; rw [signExtend12_ofNat_small (by decide)]; unfold w6CenterAddr; rw [w6Addr_add_const]; congr 1; omega)
    hrw_c1 (val := x0_hi) (by simp only [w1, getMem_setPC, getMem_setReg]; rw [enum_getMem_of_mem_eq hw0_mem])
  let w2 := (w1.setReg .x7 x0_hi).setPC (pcAt 4613)
  have c3 := w6_cps_alu_slice (regions := regs) se_263_4 (by decide) (w6_code_slice_fp128Enum cfg 263 4 (by decide) se_263_4 se_263_4_eq) (by decide) w2 rfl
  obtain ⟨w3, hw3_def⟩ : ∃ w3 : State, w3 = (execAluList w2 se_263_4).setPC (pcAt 4617) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4617)) _ _ at c3; rw [← hw3_def] at c3
  have hw3_15 : w3.getReg .x15 = w6StepAddr heap kk 0 := by
    have h9 : w2.getReg .x9 = BitVec.ofNat 64 kk <<< 4 := by simp only [w2, w1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x9), getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x9), hw0_9]
    have h28 : w2.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by simp only [w2, w1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x28), getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x28)]; rw [hw0_keep .x28 (by decide) (by decide), hx28]
    rw [hw3_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, h9, h28, w6_step_off_const]
    rw [← w6Addr_eq_base_add]; exact w6_step_addr_lo heap kk (by omega)
  have hw3_mem : w3.mem = u.mem := by rw [hw3_def, mem_setPC, mem_execAluList]; simp only [w2, w1, mem_setPC, mem_setReg_eq, hw0_mem]
  have hw3_6 : w3.getReg .x6 = x0_lo := by rw [hw3_def, getReg_setPC, getReg_execAluList_not_mem _ se_263_4 .x6 (by decide)]; simp only [w2, w1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x6), getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hw3_7 : w3.getReg .x7 = x0_hi := by rw [hw3_def, getReg_setPC, getReg_execAluList_not_mem _ se_263_4 .x7 (by decide)]; simp only [w2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hw3_9 : w3.getReg .x9 = BitVec.ofNat 64 kk <<< 4 := by rw [hw3_def, getReg_setPC, getReg_execAluList_not_mem _ se_263_4 .x9 (by decide)]; simp only [w2, w1, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x7 ≠ .x9), getReg_setReg_ne _ _ _ (by decide : Reg.x6 ≠ .x9), hw0_9]
  have hw3_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w3.getReg r = u.getReg r := fun r hr => by
    rw [hw3_def, getReg_setPC, getReg_execAluList_not_mem _ se_263_4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    simp only [w2, w1, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)])
    exact hw0_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have c4 := w6_step_ld (regions := regs) (by decide) .x8 .x15 _ (w6_code_fp128Enum_at cfg 4617 267 rfl (by decide) _ rfl) w3 (by rw [hw3_def, pc_setPC])
    (addr := w6StepAddr heap kk 0) (by rw [hw3_15, signExtend12_ofNat_small (by decide), BitVec.add_zero]) hrw_s0 (val := frac_c) (by rw [enum_getMem_of_mem_eq hw3_mem]; exact hfc)
  let w4 := (w3.setReg .x8 frac_c).setPC (pcAt 4618)
  have c5 := w6_step_ld (regions := regs) (by decide) .x16 .x15 _ (w6_code_fp128Enum_at cfg 4618 268 rfl (by decide) _ rfl) w4 rfl
    (addr := w6StepAddr heap kk 1) (by simp only [w4, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x8 ≠ .x15), hw3_15]; rw [signExtend12_ofNat_small (by decide)]; unfold w6StepAddr; rw [w6Addr_add_const]; congr 1; omega)
    hrw_s1 (val := oldZd) (by simp only [w4, getMem_setPC, getMem_setReg]; rw [enum_getMem_of_mem_eq hw3_mem]; exact hst1)
  obtain ⟨w5, hw5_def⟩ : ∃ w5 : State, w5 = (w4.setReg .x16 oldZd).setPC (pcAt 4619) := ⟨_, rfl⟩
  rw [← hw5_def] at c5
  have hw5_mem : w5.mem = u.mem := by rw [hw5_def]; simp only [w4, mem_setPC, mem_setReg_eq, hw3_mem]
  have hw5_6 : w5.getReg .x6 = x0_lo := by rw [hw5_def]; simp only [w4, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x6), getReg_setReg_ne _ _ _ (by decide : Reg.x8 ≠ .x6), hw3_6]
  have hw5_7 : w5.getReg .x7 = x0_hi := by rw [hw5_def]; simp only [w4, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x7), getReg_setReg_ne _ _ _ (by decide : Reg.x8 ≠ .x7), hw3_7]
  have hw5_8 : w5.getReg .x8 = frac_c := by rw [hw5_def]; simp only [w4, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x8), getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hw5_9 : w5.getReg .x9 = BitVec.ofNat 64 kk <<< 4 := by rw [hw5_def]; simp only [w4, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x9), getReg_setReg_ne _ _ _ (by decide : Reg.x8 ≠ .x9), hw3_9]
  have hw5_15 : w5.getReg .x15 = w6StepAddr heap kk 0 := by rw [hw5_def]; simp only [w4, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x15), getReg_setReg_ne _ _ _ (by decide : Reg.x8 ≠ .x15), hw3_15]
  have hw5_16 : w5.getReg .x16 = oldZd := by rw [hw5_def, getReg_setPC, getReg_setReg_self _ _ (by decide)]
  have hw5_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w5.getReg r = u.getReg r := fun r hr => by
    rw [hw5_def]; simp only [w4, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)])
    exact hw3_keep r hr
  -- `4619..4634 → 4635`: compute `x16 = newZd`, preserving `x6, x7, x8, x9, x15, x20..x30` and `mem`!
  have hupd : ∃ (w6 : State) (stU cyU : Nat), Cps (w6Image cfg) regs w5 w6 stU cyU ∧ w6.pc = pcAt 4635 ∧ w6.mem = u.mem ∧
      w6.getReg .x6 = x0_lo ∧ w6.getReg .x7 = x0_hi ∧ w6.getReg .x8 = frac_c ∧ w6.getReg .x9 = BitVec.ofNat 64 kk <<< 4 ∧
      w6.getReg .x15 = w6StepAddr heap kk 0 ∧ w6.getReg .x16 = newZd ∧
      (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w6.getReg r = u.getReg r) ∧
      stU ≤ 13 ∧ cyU ≤ 13 := by
    by_cases hsym : last_nz = s_eff
    · have cBr := w6_step_bne_eq (regions := regs) (by decide) .x23 .x20 _ (w6_code_fp128Enum_at cfg 4619 269 rfl (by decide) _ rfl) w5 (by rw [hw5_def, pc_setPC])
        (by rw [hw5_keep .x23 (by simp), hw5_keep .x20 (by simp), hx23, hx20, hsym])
      have hadd1 : oldZd + signExtend12 (BitVec.ofNat 12 1) = newZd := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_add, hold_int, hnew_int, show (signExtend12 (BitVec.ofNat 12 1)).toInt = 1 by decide]
        have hnxt_eq : nextDelta = curDelta + 1 := by dsimp only [curDelta, nextDelta]; rw [if_pos hsym, if_pos hsym]; unfold symDelta; split_ifs <;> omega
        rw [hnxt_eq]; exact w6_bmod64_eq (by have := abs_le.mp hcur_abs; omega) (by have := abs_le.mp hcur_abs; omega)
      have cAdd := w6_step_addi (regions := regs) (by decide) .x16 .x16 _ (w6_code_fp128Enum_at cfg 4620 270 rfl (by decide) _ rfl) (w5.setPC (pcAt 4620)) rfl
        (val := newZd) (by rw [getReg_setPC, hw5_16]; exact hadd1)
      have cJmp := w6_step_jal_x0 (regions := regs) (target := 4635) (by decide) _ (w6_code_fp128Enum_at cfg 4621 271 rfl (by decide) _ rfl)
        (((w5.setPC (pcAt 4620)).setReg .x16 newZd).setPC (pcAt 4621)) rfl (by decide)
      refine ⟨(((w5.setPC (pcAt 4620)).setReg .x16 newZd).setPC (pcAt 4621)).setPC (pcAt 4635), 3, 3, (cBr.trans cAdd).trans cJmp, rfl,
        by simp only [mem_setPC, mem_setReg_eq, hw5_mem],
        by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x6), hw5_6],
        by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x7), hw5_7],
        by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x8), hw5_8],
        by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x9), hw5_9],
        by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x15), hw5_15],
        by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        fun r hr => by simp only [getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]); exact hw5_keep r hr,
        by omega, by omega⟩
    · have hne_lnz : BitVec.ofNat 64 last_nz ≠ BitVec.ofNat 64 s_eff := fun h => hsym (by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this)
      have cBr := w6_step_bne_ne (regions := regs) (target := 4622) (by decide) .x23 .x20 _ (w6_code_fp128Enum_at cfg 4619 269 rfl (by decide) _ rfl) w5 (by rw [hw5_def, pc_setPC])
        (by rw [hw5_keep .x23 (by simp), hw5_keep .x20 (by simp), hx23, hx20]; exact hne_lnz) (by decide)
      have cD0 := w6_cps_alu_slice (regions := regs) se_272_5 (by decide) (w6_code_slice_fp128Enum cfg 272 5 (by decide) se_272_5 se_272_5_eq) (by decide) (w5.setPC (pcAt 4622)) rfl
      obtain ⟨z0, hz0_def⟩ : ∃ z0 : State, z0 = (execAluList (w5.setPC (pcAt 4622)) se_272_5).setPC (pcAt 4627) := ⟨_, rfl⟩
      change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4627)) _ _ at cD0; rw [← hz0_def] at cD0
      have hz0_13 : z0.getReg .x13 = w6DirAddr heap kk := by
        rw [hz0_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
          hw5_keep .x21 (by simp), hw5_keep .x28 (by simp), hx21, hx28, w6_dir_off_const]
        rw [← w6Addr_eq_base_add, show (BitVec.ofNat 64 kk <<< (BitVec.ofNat 6 3).toNat) = BitVec.ofNat 64 kk <<< 3 from rfl]
        exact w6_dir_addr_eq heap kk (by omega)
      have hz0_keep : ∀ r, r ≠ .x13 → r ≠ .x14 → z0.getReg r = w5.getReg r := fun r h13 h14 => by
        rw [hz0_def, getReg_setPC, getReg_execAluList_not_mem _ se_272_5 r (by simp [se_272_5, aluDestReg, h13, h14]), getReg_setPC]
      have hz0_mem : z0.mem = u.mem := by rw [hz0_def, mem_setPC, mem_execAluList, mem_setPC]; exact hw5_mem
      let dirW := BitVec.ofInt 64 dir
      have cLd := w6_step_ld (regions := regs) (by decide) .x17 .x13 _ (w6_code_fp128Enum_at cfg 4627 277 rfl (by decide) _ rfl) z0 (by rw [hz0_def, pc_setPC])
        (addr := w6DirAddr heap kk) (by rw [hz0_13, signExtend12_ofNat_small (by decide), BitVec.add_zero]) hrw_dir (val := dirW) (by rw [enum_getMem_of_mem_eq hz0_mem]; exact hdir_m)
      let z1 := (z0.setReg .x17 dirW).setPC (pcAt 4628)
      have hz1_keep : ∀ r, r ≠ .x13 → r ≠ .x14 → r ≠ .x17 → z1.getReg r = w5.getReg r := fun r h13 h14 h17 => by
        simp only [z1, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm h17)]; exact hz0_keep r h13 h14
      have hzz := zigzagDelta_step hdir step_idx
      have hcur_zz : curDelta = zigzagDelta dir step_idx := by dsimp only [curDelta]; rw [if_neg hsym]
      have hnxt_zz : nextDelta = zigzagDelta dir (step_idx + 1) := by dsimp only [nextDelta]; rw [if_neg hsym]
      by_cases hzd0 : oldZd = 0#64
      · have hc0 : curDelta = 0 := by rw [← hold_int, hzd0]; rfl
        have hnd : nextDelta = dir := by rw [hnxt_zz, hzz, ← hcur_zz, if_pos hc0]
        have hnew_dir : newZd = dirW := by dsimp only [newZd, dirW]; rw [hnd]
        have cEq := w6_step_bne_eq (regions := regs) (by decide) .x16 .x0 _ (w6_code_fp128Enum_at cfg 4628 278 rfl (by decide) _ rfl) z1 rfl
          (by rw [hz1_keep .x16 (by decide) (by decide) (by decide), hw5_16, hzd0, getReg_x0])
        have cMv := w6_step_addi (regions := regs) (by decide) .x16 .x17 _ (w6_code_fp128Enum_at cfg 4629 279 rfl (by decide) _ rfl) (z1.setPC (pcAt 4629)) rfl
          (val := newZd) (by simp only [z1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero, hnew_dir])
        have cJmp := w6_step_jal_x0 (regions := regs) (target := 4635) (by decide) _ (w6_code_fp128Enum_at cfg 4630 280 rfl (by decide) _ rfl)
          (((z1.setPC (pcAt 4629)).setReg .x16 newZd).setPC (pcAt 4630)) rfl (by decide)
        refine ⟨(((z1.setPC (pcAt 4629)).setReg .x16 newZd).setPC (pcAt 4630)).setPC (pcAt 4635), _, _, ((((cBr.trans cD0).trans cLd).trans cEq).trans cMv).trans cJmp, rfl,
          by simp only [z1, mem_setPC, mem_setReg_eq, hz0_mem],
          by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x6)]; rw [hz1_keep .x6 (by decide) (by decide) (by decide), hw5_6],
          by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x7)]; rw [hz1_keep .x7 (by decide) (by decide) (by decide), hw5_7],
          by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x8)]; rw [hz1_keep .x8 (by decide) (by decide) (by decide), hw5_8],
          by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x9)]; rw [hz1_keep .x9 (by decide) (by decide) (by decide), hw5_9],
          by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x15)]; rw [hz1_keep .x15 (by decide) (by decide) (by decide), hw5_15],
          by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          fun r hr => by rw [getReg_setPC, getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), getReg_setPC, hz1_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hw5_keep r hr],
          by decide, by decide⟩
      · have hc_ne : curDelta ≠ 0 := fun h => hzd0 (by apply BitVec.eq_of_toInt_eq; rw [hold_int, h]; rfl)
        have cNe := w6_step_bne_ne (regions := regs) (target := 4631) (by decide) .x16 .x0 _ (w6_code_fp128Enum_at cfg 4628 278 rfl (by decide) _ rfl) z1 rfl
          (by rw [hz1_keep .x16 (by decide) (by decide) (by decide), hw5_16, getReg_x0]; exact hzd0) (by decide)
        have cXor := w6_cps_alu_slice (regions := regs) se_281_2 (by decide) (w6_code_slice_fp128Enum cfg 281 2 (by decide) se_281_2 se_281_2_eq) (by decide) (z1.setPC (pcAt 4631)) rfl
        obtain ⟨z2, hz2_def⟩ : ∃ z2 : State, z2 = (execAluList (z1.setPC (pcAt 4631)) se_281_2).setPC (pcAt 4633) := ⟨_, rfl⟩
        change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4633)) _ _ at cXor; rw [← hz2_def] at cXor
        have hz2_2 : z2.getReg .x2 = oldZd ^^^ dirW := by
          rw [hz2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
            hz1_keep .x16 (by decide) (by decide) (by decide), hw5_16]; simp only [z1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        have hz2_16 : z2.getReg .x16 = 0#64 - oldZd := by
          rw [hz2_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte,
            hz1_keep .x16 (by decide) (by decide) (by decide), hw5_16]
        have hz2_17 : z2.getReg .x17 = dirW := by
          rw [hz2_def, getReg_setPC, getReg_execAluList_not_mem _ se_281_2 .x17 (by decide)]; simp only [z1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        have hz2_keep : ∀ r, r ≠ .x2 → r ≠ .x13 → r ≠ .x14 → r ≠ .x16 → r ≠ .x17 → z2.getReg r = w5.getReg r := fun r h2 h13 h14 h16 h17 => by
          rw [hz2_def, getReg_setPC, getReg_execAluList_not_mem _ se_281_2 r (by simp [se_281_2, aluDestReg, h2, h16]), getReg_setPC]
          exact hz1_keep r h13 h14 h17
        have hz2_mem : z2.mem = u.mem := by rw [hz2_def, mem_setPC, mem_execAluList, mem_setPC]; simp only [z1, mem_setPC, mem_setReg_eq, hz0_mem]
        have hxor_slt := word_xor_slt_zero_of_dir oldZd hdir hzd0
        rw [hold_int] at hxor_slt
        by_cases hsame : (0 ≤ curDelta ∧ 0 ≤ dir) ∨ (curDelta < 0 ∧ dir < 0)
        · have hneg_eq : 0#64 - oldZd = newZd := by
            apply BitVec.eq_of_toInt_eq
            have hnd : nextDelta = -curDelta := by rw [hnxt_zz, hzz, ← hcur_zz, if_neg hc_ne, if_pos hsame]
            rw [BitVec.toInt_sub, show (0#64 : Word).toInt = 0 from rfl, hold_int, hnew_int, hnd, zero_sub]; exact w6_bmod64_eq (by have := abs_le.mp hcur_abs; omega) (by have := abs_le.mp hcur_abs; omega)
          have cSame := w6_step_bge_ge (regions := regs) (target := 4635) (by decide) .x2 .x0 _ (w6_code_fp128Enum_at cfg 4633 283 rfl (by decide) _ rfl) z2 (by rw [hz2_def, pc_setPC])
            (by rw [hz2_2, getReg_x0, hxor_slt, decide_eq_false (not_not.mpr hsame)]) (by decide)
          refine ⟨z2.setPC (pcAt 4635), _, _, ((((cBr.trans cD0).trans cLd).trans cNe).trans cXor).trans cSame, rfl,
            by rw [mem_setPC]; exact hz2_mem,
            by rw [getReg_setPC, hz2_keep .x6 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_6],
            by rw [getReg_setPC, hz2_keep .x7 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_7],
            by rw [getReg_setPC, hz2_keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_8],
            by rw [getReg_setPC, hz2_keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_9],
            by rw [getReg_setPC, hz2_keep .x15 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_15],
            by rw [getReg_setPC, hz2_16, hneg_eq],
            fun r hr => by rw [getReg_setPC, hz2_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hw5_keep r hr],
            by decide, by decide⟩
        · have hopp_eq : (0#64 - oldZd) + dirW = newZd := by
            apply BitVec.eq_of_toInt_eq
            have hnd : nextDelta = -curDelta + dir := by rw [hnxt_zz, hzz, ← hcur_zz, if_neg hc_ne, if_neg hsame]
            have hneg_i : (0#64 - oldZd).toInt = -curDelta := by
              rw [BitVec.toInt_sub, show (0#64 : Word).toInt = 0 from rfl, hold_int, zero_sub]; exact w6_bmod64_eq (by have := abs_le.mp hcur_abs; omega) (by have := abs_le.mp hcur_abs; omega)
            have hdir_i : dirW.toInt = dir := by dsimp only [dirW]; rcases hdir with rfl | rfl <;> decide
            rw [BitVec.toInt_add, hneg_i, hdir_i, hnew_int, hnd]; exact w6_bmod64_eq (by have := abs_le.mp hcur_abs; rcases hdir with rfl | rfl <;> omega) (by have := abs_le.mp hcur_abs; rcases hdir with rfl | rfl <;> omega)
          have cOpp := w6_step_bge_lt (regions := regs) (by decide) .x2 .x0 _ (w6_code_fp128Enum_at cfg 4633 283 rfl (by decide) _ rfl) z2 (by rw [hz2_def, pc_setPC])
            (by rw [hz2_2, getReg_x0, hxor_slt, decide_eq_true hsame])
          have cAdd := w6_step_add (regions := regs) (by decide) .x16 .x16 .x17 (w6_code_fp128Enum_at cfg 4634 284 rfl (by decide) _ rfl) (z2.setPC (pcAt 4634)) rfl
            (val := newZd) (by rw [getReg_setPC, getReg_setPC, hz2_16, hz2_17]; exact hopp_eq)
          refine ⟨((z2.setPC (pcAt 4634)).setReg .x16 newZd).setPC (pcAt 4635), _, _, (((((cBr.trans cD0).trans cLd).trans cNe).trans cXor).trans cOpp).trans cAdd, rfl,
            by simp only [mem_setPC, mem_setReg_eq, hz2_mem],
            by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x6)]; rw [hz2_keep .x6 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_6],
            by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x7)]; rw [hz2_keep .x7 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_7],
            by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x8)]; rw [hz2_keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_8],
            by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x9)]; rw [hz2_keep .x9 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_9],
            by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x16 ≠ .x15)]; rw [hz2_keep .x15 (by decide) (by decide) (by decide) (by decide) (by decide), hw5_15],
            by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
            fun r hr => by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), getReg_setPC, hz2_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide), hw5_keep r hr],
            by decide, by decide⟩
  obtain ⟨w6, stU, cyU, cUpd, hw6_pc, hw6_mem, hw6_6, hw6_7, hw6_8, hw6_9, hw6_15, hw6_16, hw6_keep, hstU, hcyU⟩ := hupd
  -- `4635..4644`: store `step[kk].1 := newZd`, compute `x[kk] = x0 + newZd`, store `x[kk]`, jump `4501`!
  have cSdS := w6_step_sd (regions := regs) (by decide) .x15 .x16 _ (w6_code_fp128Enum_at cfg 4635 285 rfl (by decide) _ rfl) w6 hw6_pc
    (addr := w6StepAddr heap kk 1) (val := newZd)
    (by rw [hw6_15, signExtend12_ofNat_small (by decide)]; unfold w6StepAddr; rw [w6Addr_add_const]; congr 1; omega) hrw_s1 hw6_16
  let w7 := (w6.setMem (w6StepAddr heap kk 1) newZd).setPC (pcAt 4636)
  have cXadd := w6_cps_alu_slice (regions := regs) se_286_6 (by decide) (w6_code_slice_fp128Enum cfg 286 6 (by decide) se_286_6 se_286_6_eq) (by decide) w7 rfl
  obtain ⟨w8, hw8_def⟩ : ∃ w8 : State, w8 = (execAluList w7 se_286_6).setPC (pcAt 4642) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4642)) _ _ at cXadd; rw [← hw8_def] at cXadd
  set xk_lo : Word := x0_lo + newZd
  set xk_hi : Word := x0_hi + BitVec.sshiftRight newZd 63 + (if BitVec.ult xk_lo x0_lo then 1#64 else 0#64)
  have hw8_14 : w8.getReg .x14 = xk_lo := by
    rw [hw8_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
      w7, getReg_setMem, hw6_6, hw6_16]; rfl
  have hw8_15 : w8.getReg .x15 = xk_hi := by
    rw [hw8_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
      w7, getReg_setMem, hw6_6, hw6_7, hw6_16]; rfl
  have hw8_17 : w8.getReg .x17 = w6XAddr heap kk 0 := by
    rw [hw8_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
      w7, getReg_setMem, hw6_9, hw6_keep .x24 (by simp), hx24]; exact w6_x_addr_lo heap kk (by omega)
  have hw8_8 : w8.getReg .x8 = frac_c := by rw [hw8_def, getReg_setPC, getReg_execAluList_not_mem _ se_286_6 .x8 (by decide)]; simp only [w7, getReg_setPC, getReg_setMem, hw6_8]
  have hw8_16 : w8.getReg .x16 = newZd := by rw [hw8_def, getReg_setPC, getReg_execAluList_not_mem _ se_286_6 .x16 (by decide)]; simp only [w7, getReg_setPC, getReg_setMem, hw6_16]
  have hw8_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w8.getReg r = u.getReg r := fun r hr => by
    rw [hw8_def, getReg_setPC, getReg_execAluList_not_mem _ se_286_6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
    simp only [w7, getReg_setPC, getReg_setMem]; exact hw6_keep r hr
  have cSx0 := w6_step_sd (regions := regs) (by decide) .x17 .x14 _ (w6_code_fp128Enum_at cfg 4642 292 rfl (by decide) _ rfl) w8 (by rw [hw8_def, pc_setPC])
    (addr := w6XAddr heap kk 0) (val := xk_lo) (by rw [hw8_17, signExtend12_ofNat_small (by decide), BitVec.add_zero]) hrw_x0 hw8_14
  let w9 := (w8.setMem (w6XAddr heap kk 0) xk_lo).setPC (pcAt 4643)
  have cSx1 := w6_step_sd (regions := regs) (by decide) .x17 .x15 _ (w6_code_fp128Enum_at cfg 4643 293 rfl (by decide) _ rfl) w9 rfl
    (addr := w6XAddr heap kk 1) (val := xk_hi) (by simp only [w9, getReg_setPC, getReg_setMem, hw8_17]; exact w6_x_addr_hi heap kk (by omega)) hrw_x1
    (by simp only [w9, getReg_setPC, getReg_setMem, hw8_15])
  let w10 := (w9.setMem (w6XAddr heap kk 1) xk_hi).setPC (pcAt 4644)
  have cJmp := w6_step_jal_x0 (regions := regs) (target := 4501) (by decide) _ (w6_code_fp128Enum_at cfg 4644 294 rfl (by decide) _ rfl) w10 rfl (by decide)
  let tFin := w10.setPC (pcAt 4501)
  have h124_127 : (2 ^ 124 : Int) + 2 ^ 21 < 2 ^ 127 := by decide
  have hxk_val : s128 xk_hi xk_lo = x0 + nextDelta := by
    have hadd := s128_add_s64_exact x0_hi x0_lo newZd
      (by rw [hcen, hnew_int]; have := abs_lt.mp hx0_abs; have := abs_le.mp hnxt_abs; omega)
      (by rw [hcen, hnew_int]; have := abs_lt.mp hx0_abs; have := abs_le.mp hnxt_abs; omega)
    dsimp only [xk_hi, xk_lo]; rw [← hcen, ← hnew_int]; exact hadd
  have hfw : W6OnlyWrites heap u tFin (fun off => off = W6_STEP_OFF + (kk * 2 + 1) * 8 ∨ (∃ w < 2, off = W6_X_OFF + (kk * 2 + w) * 8)) := by
    let P := fun off => off = W6_STEP_OFF + (kk * 2 + 1) * 8 ∨ (∃ w < 2, off = W6_X_OFF + (kk * 2 + w) * 8)
    have ha : W6OnlyWrites heap u w6 P := W6OnlyWrites.of_mem_eq hw6_mem
    have hb : W6OnlyWrites heap w6 w7 P :=
      (W6OnlyWrites.setMem_w6 (s := w6) (off := W6_STEP_OFF + (kk * 2 + 1) * 8) (v := newZd) (by omega) (by omega) (Or.inl rfl)).trans
      (W6OnlyWrites.of_mem_eq (by simp only [w7, mem_setPC]; rfl))
    have hc : W6OnlyWrites heap w7 w8 P := W6OnlyWrites.of_mem_eq (by rw [hw8_def, mem_setPC, mem_execAluList])
    have hd : W6OnlyWrites heap w8 w9 P :=
      (W6OnlyWrites.setMem_w6 (s := w8) (off := W6_X_OFF + (kk * 2 + 0) * 8) (v := xk_lo) (by omega) (by omega) (Or.inr ⟨0, by decide, rfl⟩)).trans
      (W6OnlyWrites.of_mem_eq (by simp only [w9, mem_setPC]; rfl))
    have he : W6OnlyWrites heap w9 tFin P :=
      (W6OnlyWrites.setMem_w6 (s := w9) (off := W6_X_OFF + (kk * 2 + 1) * 8) (v := xk_hi) (by omega) (by omega) (Or.inr ⟨1, by decide, rfl⟩)).trans
      (W6OnlyWrites.of_mem_eq (by simp only [tFin, w10, mem_setPC]; rfl))
    exact (((ha.trans hb).trans hc).trans hd).trans he
  have hst_c : se_256_5.length + 2 + se_263_4.length + 2 + 1 + se_286_6.length + 3 ≤ 23 := by decide
  have hcy_c : aluCycles se_256_5 + 2 + aluCycles se_263_4 + 2 + 1 + aluCycles se_286_6 + 3 ≤ 23 := by decide
  refine ⟨tFin, _, _, (((((((((c0.trans c1).trans c2).trans c3).trans c4).trans c5).trans cUpd).trans cSdS).trans cXadd).trans cSx0).trans (cSx1.trans cJmp), rfl,
    fun r hr => by simp only [tFin, w10, w9, getReg_setPC, getReg_setMem]; exact hw8_keep r hr,
    by simp only [tFin, w10, w9, getReg_setPC, getReg_setMem]; exact hw8_8,
    by simp only [tFin, w10, w9, getReg_setPC, getReg_setMem]; exact hw8_16, hfw, ?_, ?_, by omega, by omega⟩
  · have hw8_mem : w8.mem = w7.mem := by rw [hw8_def, mem_setPC, mem_execAluList]
    have hne_s1_x1 : w6Addr heap (W6_STEP_OFF + (kk * 2 + 1) * 8) ≠ w6Addr heap (W6_X_OFF + (kk * 2 + 1) * 8) :=
      w6Addr_ne_of_off_ne (by omega) (by omega) (by omega) hsp
    have hne_s1_x0 : w6Addr heap (W6_STEP_OFF + (kk * 2 + 1) * 8) ≠ w6Addr heap (W6_X_OFF + (kk * 2 + 0) * 8) :=
      w6Addr_ne_of_off_ne (by omega) (by omega) (by omega) hsp
    simp only [tFin, w10, w9, getMem_setPC]; unfold w6StepAddr w6XAddr
    rw [getMem_setMem_ne _ _ _ _ hne_s1_x1, getMem_setPC, getMem_setMem_ne _ _ _ _ hne_s1_x0]
    rw [enum_getMem_of_mem_eq hw8_mem]; simp only [w7, getMem_setPC]; exact MachineState.getMem_setMem_eq
  · unfold readX128
    have h0 : tFin.getMem (w6XAddr heap kk 0) = xk_lo := by
      have hne_x01 : w6Addr heap (W6_X_OFF + (kk * 2 + 0) * 8) ≠ w6Addr heap (W6_X_OFF + (kk * 2 + 1) * 8) :=
        w6Addr_ne_of_off_ne (by omega) (by omega) (by omega) hsp
      simp only [tFin, w10, w9, getMem_setPC]; unfold w6XAddr
      rw [getMem_setMem_ne _ _ _ _ hne_x01, getMem_setPC]; exact MachineState.getMem_setMem_eq
    have h1 : tFin.getMem (w6XAddr heap kk 1) = xk_hi := by simp only [tFin, w10, getMem_setPC]; exact MachineState.getMem_setMem_eq
    rw [h0, h1]; exact hxk_val

end HermiteSVP.W6.ExecEnum
