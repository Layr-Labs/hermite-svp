import Submission.Input

section _mod_Submission_GenFPEnumFreshIv

/-!
# Verified `en_fresh` Interval Computation (`run_en_fresh_iv` 1515..1646)

Computes:
- `T_A (2*L_W) = remArr[r + 1] << 128`
- `T_Q = floor((remArr[r + 1] << 128) / D[a + r])`
- `T_G (4 limbs) = q128 = T_Q + 1`
- `T_H (2 limbs) = rad64 = bi_isqrt(T_G, L=2) + 1`
- `T_SE (3 limbs) = -sj64`, `T_SF (3 limbs) = rad64`
- `hiArr[r] = fpHi`, `xArr[r] = fpLo`

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`).
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private theorem getU_of_mem_eq {s s' : State} (h : s'.mem = s.mem) (ptr L : Nat) :
    getU s' ptr L = getU s ptr L :=
  getU_eq_of_rdW_eq fun t _ => rdW_of_mem_eq h (ptr + 8 * t)

theorem getU_trunc_eq_of_getS_nonneg {s : State} {ptr L M : Nat}
    (hML : M ≤ L) (hnn : 0 ≤ getS s ptr L) (hlt : getS s ptr L < 2 ^ (64 * M)) :
    getU s ptr M = (getS s ptr L).toNat := by
  have hU_eq : (getU s ptr L : Int) = getS s ptr L := by
    unfold getS at hnn ⊢; dsimp only at hnn ⊢
    split_ifs at hnn ⊢ with h
    · rfl
    · have := getU_lt s ptr L; omega
  have hU_lt : getU s ptr L < 2 ^ (64 * M) := by
    have h1 : (getU s ptr L : Int) < (2 ^ (64 * M) : Nat) := by simpa [hU_eq] using hlt
    exact Int.ofNat_lt.mp h1
  have hsp := getU_split s ptr M (L - M)
  rw [Nat.add_sub_of_le hML] at hsp
  have hhi0 : getU s (ptr + 8 * M) (L - M) = 0 := by
    by_contra hne
    have hge : 1 ≤ getU s (ptr + 8 * M) (L - M) := Nat.pos_of_ne_zero hne
    have : 2 ^ (64 * M) ≤ 2 ^ (64 * M) * getU s (ptr + 8 * M) (L - M) :=
      Nat.le_mul_of_pos_right _ hge
    omega
  rw [hhi0, mul_zero, add_zero] at hsp
  omega

private theorem ediv64_bounds {v : Int} (hlo : -(2 ^ 126 : Int) ≤ v) (hhi : v < 2 ^ 126) :
    -(2 ^ 63 : Int) ≤ v / (2 : Int) ^ 64 ∧ v / (2 : Int) ^ 64 < 2 ^ 63 := by
  have hm := Int.mul_ediv_add_emod v ((2 : Int) ^ 64)
  have hnn := Int.emod_nonneg v (by norm_num : ((2 : Int) ^ 64) ≠ 0)
  have hlt := Int.emod_lt_of_pos v (by norm_num : (0 : Int) < (2 : Int) ^ 64)
  have h1 : (2 : Int) ^ 64 * (2 : Int) ^ 63 = 2 ^ 127 := by norm_num
  have h2 : (2 : Int) ^ 126 + (2 : Int) ^ 64 < (2 : Int) ^ 127 := by norm_num
  constructor <;> nlinarith

private theorem getS_ediv_of_fdiv {a b q : Int} (hb : 0 < b)
    (h1 : b * q ≤ a) (h2 : a < b * (q + 1)) : q = a / b := by
  have hm := Int.mul_ediv_add_emod a b
  have hnn := Int.emod_nonneg a hb.ne'
  have hlt := Int.emod_lt_of_pos a hb
  nlinarith


theorem getS_low_eq_of_getS_twoL {s : State} {ptr L : Nat} {val : Int}
    (hLpos : 0 < L) (hnn : 0 ≤ val) (hlt : val < 2 ^ (64 * L - 1))
    (hfull : getS s ptr (2 * L) = val) : getS s ptr L = val := by
  have h2 : (2 : Int) ^ (64 * L - 1) < (2 : Int) ^ (64 * L) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  have hltpow : val < (2 : Int) ^ (64 * L) := hlt.trans h2
  have hU : getU s ptr L = val.toNat := by
    have h0 := getU_trunc_eq_of_getS_nonneg (s := s) (ptr := ptr) (M := L) (L := 2 * L) (by omega)
      (by rw [hfull]; exact hnn) (by rw [hfull]; exact hltpow)
    rwa [hfull] at h0
  unfold getS; dsimp only
  rw [hU]
  have hvlt : val.toNat < 2 ^ (64 * L - 1) := by
    have h1 : (val.toNat : Int) < ((2 ^ (64 * L - 1) : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hnn]
      push_cast
      exact hlt
    exact_mod_cast h1
  rw [if_pos hvlt]
  exact Int.toNat_of_nonneg hnn

theorem divMod_to_enumScratch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (hLW : 0 < FP_L_W) {a : Nat}
    (h : DivMod (elay.slot 4) (elay.tb + 6 * (8 * FP_L_W)) FP_L_W FP_L_W elay.sb a) :
    EnumScratchMod elay a := by
  unfold DivMod InRange at h
  unfold EnumScratchMod InRange
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- `en`'s short positive division: the trampoline at `1..8` tail-calls `bi_div_u`
with `M = L`, for numerators that fit in `L` limbs. -/
theorem run_en_div_small {regions : MemoryRegions} {s : State} {pq pa pb L sb tb ret : Nat}
    (hpq : BufOk regions pq (2 * L) true) (hpa : BufOk regions pa (2 * L) false)
    (hpb : BufOk regions pb L false)
    (hpr : BufOk regions (tb + 6 * (8 * L)) (L + 1) true)
    (hsc : BufOk regions (tb + 11 * (8 * L)) (2 * L) true)
    (hhdr : HdrOk regions sb)
    (hLpos : 0 < L) (hL : L < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hqr : pq + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 6 * (8 * L) + 8 * (L + 1) ≤ pq)
    (hqa : pq + 16 * L ≤ pa ∨ pa + 16 * L ≤ pq)
    (hqb : pq + 16 * L ≤ pb ∨ pb + 8 * L ≤ pq)
    (hra_d : tb + 6 * (8 * L) + 8 * (L + 1) ≤ pa ∨ pa + 16 * L ≤ tb + 6 * (8 * L))
    (hrb_d : tb + 6 * (8 * L) + 8 * (L + 1) ≤ pb ∨ pb + 8 * L ≤ tb + 6 * (8 * L))
    (hsc_q : tb + 11 * (8 * L) + 16 * L ≤ pq ∨ pq + 16 * L ≤ tb + 11 * (8 * L))
    (hsc_r : tb + 11 * (8 * L) + 16 * L ≤ tb + 6 * (8 * L) ∨ tb + 6 * (8 * L) + 8 * (L + 1) ≤ tb + 11 * (8 * L))
    (hsc_a : tb + 11 * (8 * L) + 16 * L ≤ pa ∨ pa + 16 * L ≤ tb + 11 * (8 * L))
    (hsc_b : tb + 11 * (8 * L) + 16 * L ≤ pb ∨ pb + 8 * L ≤ tb + 11 * (8 * L))
    (hqh : pq + 16 * L ≤ sb ∨ sb + 256 ≤ pq)
    (hrh : tb + 6 * (8 * L) + 8 * (L + 1) ≤ sb ∨ sb + 256 ≤ tb + 6 * (8 * L))
    (hah : pa + 16 * L ≤ sb ∨ sb + 256 ≤ pa)
    (hbh : pb + 8 * L ≤ sb ∨ sb + 256 ≤ pb)
    (hsch : tb + 11 * (8 * L) + 16 * L ≤ sb ∨ sb + 256 ≤ tb + 11 * (8 * L))
    (hbpos : 0 < getS s pb L)
    (hpa_nn : 0 ≤ getS s pa L) (hpa_fit : getS s pa L < 2 ^ (64 * L - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 pq)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 pa)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 pb)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 L)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (8 * L))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 sb)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 tb) :
    ∃ s' : State, GuardedRunsLe regions s s'
        (200 + 200 * L + 64 * L * (76 + 40 * L)) (200 + 200 * L + 64 * L * (76 + 40 * L)) ∧
      s'.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (DivMod pq (tb + 6 * (8 * L)) L L sb) ∧
      getS s pb L * getS s' pq L ≤ getS s pa L ∧
      getS s pa L < getS s pb L * (getS s' pq L + 1) := by
  let pr := tb + 6 * (8 * L)
  have hpr' : BufOk regions pr (L + 1) true := hpr
  obtain ⟨t1, r1, hpc1, hm1, hx13_1, hr1⟩ := step_addi_nat_ex (regions := regions) (s := s)
    (idx := 1) (rd := .x13) (off := 0) (by omega) hpc dec_1 hx12 (by decide) rfl (by decide)
  have hx13_1' : t1.getReg .x13 = BitVec.ofNat 64 pb := by simpa using hx13_1
  obtain ⟨t2, r2, hpc2, hm2, hx12_2, hr2⟩ := step_addi_nat_ex (regions := regions) (s := t1)
    (idx := 2) (rd := .x12) (off := 0) (by omega) hpc1 dec_2
    ((hr1 .x11 (by decide)).trans hx11) (by decide) rfl (by decide)
  have hx12_2' : t2.getReg .x12 = BitVec.ofNat 64 pa := by simpa using hx12_2
  obtain ⟨t3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := t2)
    (idx := 3) (rd := .x11) (rd_nat := 6) (by omega) hpc2 dec_3 (by decide) rfl (by decide)
  obtain ⟨t4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_mul_nat_ex (regions := regions) (s := t3)
    (idx := 4) (rd := .x11) (by omega) hpc3 dec_4 hx11_3
    ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hx18)))
    (by decide)
  obtain ⟨t5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_add_nat_ex (regions := regions) (s := t4)
    (idx := 5) (rd := .x11) (by omega) hpc4 dec_5 hx11_4
    ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans
      ((hr1 .x22 (by decide)).trans hx22)))) (by decide)
  have hx11_5v : t5.getReg .x11 = BitVec.ofNat 64 pr := by
    rw [hx11_5]; congr 1; simp only [pr]; ring
  obtain ⟨t6, r6, hpc6, hm6, hx14_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := t5)
    (idx := 6) (rd := .x14) (off := 0) (by omega) hpc5 dec_6
    ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans
      ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hx9))))) (by decide) rfl (by decide)
  have hx14_6' : t6.getReg .x14 = BitVec.ofNat 64 L := by simpa using hx14_6
  obtain ⟨t7, r7, hpc7, hm7', hx15_7, hr7⟩ := step_addi_nat_ex (regions := regions) (s := t6)
    (idx := 7) (rd := .x15) (off := 0) (by omega) hpc6 dec_7
    ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans
      ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hx9))))))
    (by decide) rfl (by decide)
  have hx15_7' : t7.getReg .x15 = BitVec.ofNat 64 L := by simpa using hx15_7
  obtain ⟨du, r8, hpc8, hm8, hr8⟩ := step_j_ex (regions := regions) (s := t7)
    (idx := 8) (target := lbl_bi_div_u) (by omega) hpc7 dec_8
    (pc_jal_fwd (off := 1316) (by decide) (by simp [lbl_bi_div_u]))
  have hm7 : t7.mem = s.mem := hm7'.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hmemdu : du.mem = s.mem := hm8.trans hm7
  have hx10_t7 : t7.getReg .x10 = BitVec.ofNat 64 pq :=
    (hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans
      ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans
        ((hr1 .x10 (by decide)).trans hx10))))))
  have hx11_t7 : t7.getReg .x11 = BitVec.ofNat 64 pr :=
    (hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans hx11_5v)
  have hx12_t7 : t7.getReg .x12 = BitVec.ofNat 64 pa :=
    (hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans
      ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans hx12_2'))))
  have hx13_t7 : t7.getReg .x13 = BitVec.ofNat 64 pb :=
    (hr7 .x13 (by decide)).trans ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans
      ((hr4 .x13 (by decide)).trans ((hr3 .x13 (by decide)).trans ((hr2 .x13 (by decide)).trans hx13_1')))))
  have hx14_t7 : t7.getReg .x14 = BitVec.ofNat 64 L :=
    (hr7 .x14 (by decide)).trans hx14_6'
  have hx15_t7 : t7.getReg .x15 = BitVec.ofNat 64 L := hx15_7'
  have hx9_t7 : t7.getReg .x9 = BitVec.ofNat 64 L :=
    (hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans
      ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans
        ((hr1 .x9 (by decide)).trans hx9))))))
  have hx18_t7 : t7.getReg .x18 = BitVec.ofNat 64 (8 * L) :=
    (hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans
      ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans
        ((hr1 .x18 (by decide)).trans hx18))))))
  have hx21_t7 : t7.getReg .x21 = BitVec.ofNat 64 sb :=
    (hr7 .x21 (by decide)).trans ((hr6 .x21 (by decide)).trans ((hr5 .x21 (by decide)).trans
      ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21 (by decide)).trans
        ((hr1 .x21 (by decide)).trans hx21))))))
  have hra_t7 : t7.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hr7 .x1 (by decide)).trans ((hr6 .x1 (by decide)).trans ((hr5 .x1 (by decide)).trans
      ((hr4 .x1 (by decide)).trans ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans
        ((hr1 .x1 (by decide)).trans hra))))))
  have hx10_du : du.getReg .x10 = BitVec.ofNat 64 pq := (hr8 .x10).trans hx10_t7
  have hx11_du : du.getReg .x11 = BitVec.ofNat 64 pr := (hr8 .x11).trans hx11_t7
  have hx12_du : du.getReg .x12 = BitVec.ofNat 64 pa := (hr8 .x12).trans hx12_t7
  have hx13_du : du.getReg .x13 = BitVec.ofNat 64 pb := (hr8 .x13).trans hx13_t7
  have hx14_du : du.getReg .x14 = BitVec.ofNat 64 L := (hr8 .x14).trans hx14_t7
  have hx15_du : du.getReg .x15 = BitVec.ofNat 64 L := (hr8 .x15).trans hx15_t7
  have hx21_du : du.getReg .x21 = BitVec.ofNat 64 sb := (hr8 .x21).trans hx21_t7
  have hra_du : du.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret) := (hr8 .x1).trans hra_t7
  have hpaU : getU s pa L = (getS s pa L).toNat := by
    have hltp : getS s pa L < 2 ^ (64 * L) := by
      have h3 : (2 : Int) ^ (64 * L - 1) < (2 : Int) ^ (64 * L) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    exact getU_trunc_eq_of_getS_nonneg (by omega) hpa_nn hltp
  have hpb_nonneg : 0 ≤ getS s pb L := le_of_lt hbpos
  have hpbU : getU s pb L = (getS s pb L).toNat := by
    have hsb := getS_abs_le (s := s) (ptr := pb) hLpos
    have hltb : getS s pb L < 2 ^ (64 * L) := by
      have h2 := (abs_le.mp hsb).2
      have h3 : (2 : Int) ^ (64 * L - 1) < (2 : Int) ^ (64 * L) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    exact getU_trunc_eq_of_getS_nonneg (by omega) hpb_nonneg hltb
  have hpbpos_du : 0 < getU du pb L := by
    rw [getU_of_mem_eq hmemdu pb L, hpbU]
    have h2 := Int.toNat_of_nonneg hpb_nonneg
    omega
  obtain ⟨sf, rdu, hpcsf, hcssf, hx1sf, hmemsf, hqu, hru⟩ := run_bi_div_u
    (regions := regions) (s := du) (pq := pq) (pr := pr) (pa := pa) (pb := pb)
    (sb := sb) (M := L) (L := L) (ret := ret)
    (hpq.sub (off := 0) (n := L) (by omega)) hpr'
    (hpa.sub (off := 0) (n := L) (by omega)) hpb hhdr
    (by rcases hqr with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rcases hqa with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rcases hqb with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rcases hra_d with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rcases hrb_d with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rcases hqh with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rcases hrh with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rcases hah with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    (by rcases hbh with h|h; exact Or.inl (by omega); exact Or.inr (by omega))
    hLpos hLpos (by omega) (by omega) hpbpos_du hret hpc8 hra_du hx10_du hx11_du hx12_du hx13_du hx14_du hx15_du hx21_du
  have hrun := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
    (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo rdu)
  have hq_nat : getU sf pq L = (getS s pa L).toNat / (getS s pb L).toNat := by
    rw [hqu, getU_of_mem_eq hmemdu pa L, getU_of_mem_eq hmemdu pb L, hpaU, hpbU]
  have hbN_pos : 0 < (getS s pb L).toNat := by
    have h2 := Int.toNat_of_nonneg hpb_nonneg
    omega
  have hq_fit : getU sf pq L < 2 ^ (64 * L - 1) := by
    rw [hq_nat]
    have hle := Nat.div_le_self (getS s pa L).toNat (getS s pb L).toNat
    have haN_lt : (getS s pa L).toNat < 2 ^ (64 * L - 1) := by
      have h1 : ((getS s pa L).toNat : Int) < ((2 ^ (64 * L - 1) : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hpa_nn]
        push_cast
        exact hpa_fit
      exact_mod_cast h1
    exact lt_of_le_of_lt hle haN_lt
  have hqS : getS sf pq L = (getU sf pq L : Int) := by
    unfold getS; dsimp only; rw [if_pos hq_fit]
  have hqS_nat : getS sf pq L = (((getS s pa L).toNat / (getS s pb L).toNat : Nat) : Int) := by
    rw [hqS, hq_nat]
  have haN_eq : getS s pa L = ((getS s pa L).toNat : Int) := (Int.toNat_of_nonneg hpa_nn).symm
  have hbN_eq : getS s pb L = ((getS s pb L).toNat : Int) := (Int.toNat_of_nonneg hpb_nonneg).symm
  have hdecomp := Nat.div_add_mod (getS s pa L).toNat (getS s pb L).toNat
  have hmodlt := Nat.mod_lt (getS s pa L).toNat hbN_pos
  have hq_le : getS s pb L * getS sf pq L ≤ getS s pa L := by
    rw [hqS_nat, haN_eq, hbN_eq]
    have hnat : (getS s pb L).toNat * ((getS s pa L).toNat / (getS s pb L).toNat) ≤ (getS s pa L).toNat := by
      have h := hdecomp
      have h1 : (getS s pb L).toNat * ((getS s pa L).toNat / (getS s pb L).toNat) ≤
          (getS s pb L).toNat * ((getS s pa L).toNat / (getS s pb L).toNat) +
            (getS s pa L).toNat % (getS s pb L).toNat := Nat.le_add_right _ _
      omega
    exact_mod_cast hnat
  have hq_hi : getS s pa L < getS s pb L * (getS sf pq L + 1) := by
    rw [hqS_nat, haN_eq, hbN_eq]
    have hnat : (getS s pa L).toNat <
        (getS s pb L).toNat * ((getS s pa L).toNat / (getS s pb L).toNat + 1) := by
      have h := hdecomp
      have hmod := hmodlt
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hcast := (Nat.cast_lt (α := Int)).mpr hnat
    push_cast at hcast ⊢
    exact hcast
  have hcs_all : ∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r := by
    intro r hr
    have hnot : r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have ht7r : t7.getReg r = s.getReg r :=
      (hr7 r hnot.2.2.2.2).trans ((hr6 r hnot.2.2.2.1).trans ((hr5 r hnot.1).trans
        ((hr4 r hnot.1).trans ((hr3 r hnot.1).trans ((hr2 r hnot.2.1).trans (hr1 r hnot.2.2.1))))))
    by_cases h1 : r = .x1
    · subst h1
      rw [hx1sf]; exact hra.symm
    · exact (hcssf r hr h1).trans ((hr8 r).trans ht7r)
  have hmem_all : MemExcept s sf (DivMod pq (tb + 6 * (8 * L)) L L sb) :=
    fun a ha h => (hmemsf a ha h).trans (rdW_of_mem_eq hmemdu a)
  refine ⟨sf, hrun.mono ?_ ?_, hpcsf, hcs_all, hmem_all, hq_le, hq_hi⟩
  · omega
  · omega

private theorem isqrtMod_to_enumScratch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (hLW : 4 ≤ FP_L_W) {a : Nat}
    (h : IsqrtMod (elay.slot 18) 2 elay.sb elay.tb a) : EnumScratchMod elay a := by
  unfold IsqrtMod InRange at h
  unfold EnumScratchMod InRange
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|h|h|h|h|h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

private theorem cdivMod_to_enumScratch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (hLW : 0 < FP_L_W) {a : Nat}
    (h : CdivMod (elay.slot 4) FP_L_W elay.sb elay.tb a) : EnumScratchMod elay a := by
  unfold CdivMod SdivHdr InRange at h
  unfold EnumScratchMod InRange
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|h|(h|h|h)|h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Part 2a of `en_fresh` (`1515..1585`): computes `T_SF (3 limbs) = fpRad64 rem D_r`. -/
private theorem run_en_fresh_rad64 {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    {rem D_r : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q)
    (hLW4 : 4 ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 49)
    (hrem_pos : 0 < rem) (hrem_lt : rem * (2 : Int) ^ 128 < 2 ^ (64 * FP_L_W - 1))
    (hDr_pos : 0 < D_r)
    (hq128_lt : (fpQ128 rem D_r : Nat) < 2 ^ 256)
    (hrad_lt : fpRad64 rem D_r < 2 ^ 128)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_sj_done))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEnFreshIv - 340) (cyEnFreshIv - 340) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1586) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 15) 3 = fpRad64 rem D_r := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have hta_ok := elay.slot_ok (idx := 0) (w := 2) (by decide)
  have htq_ok := elay.slot_ok (idx := 4) (w := 2) (by decide)
  have htr_ok : BufOk regions (elay.tb + 6 * (8 * FP_L_W)) (FP_L_W + 1) true :=
    (elay.slot_ok (idx := 6) (w := 3) (by decide)).sub (off := 0) (n := FP_L_W + 1) (by omega)
  have htsc_ok : BufOk regions (elay.tb + 11 * (8 * FP_L_W)) (2 * FP_L_W) true :=
    elay.slot_ok (idx := 11) (w := 2) (by decide)
  have htsf_ok : BufOk regions (elay.slot 15) FP_L_W true := by
    simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have htg_ok := elay.slot_ok (idx := 16) (w := 2) (by decide)
  have hth_ok := elay.slot_ok (idx := 18) (w := 2) (by decide)
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by
    simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  have hrem_ok := elay.remAddr_ok (r := r + 1) (by omega)
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hLW_pos : 0 < FP_L_W := by omega
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  -- 1515..1517: bi_zero(T_A, 2)
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_addi_nat_ex (idx := 1515) (rd := .x10) (off := 0)
    (by omega) hpc dec_1515 hregs.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_li_nat_ex (idx := 1516) (rd := .x11) (rd_nat := 2)
    (by omega) hpc1 dec_1516 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (regions := regions) (s := s2)
    (idx := 1517) (target := lbl_bi_zero) (by omega) hpc2 dec_1517
    (pc_jal_bwd (off := 2091448) (by decide) (by decide) (by omega) (by simp [lbl_bi_zero])) (by decide)
  have hta2_ok : BufOk regions (elay.slot 0) 2 true := hta_ok.sub (off := 0) (n := 2) (by omega)
  obtain ⟨s4, r4, hpc4, hreg4, hmem4, hz4⟩ := run_bi_zero hta2_ok (by decide) (by omega) hpc3 hx1_3
    (by rw [(hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans hx10_1), Nat.add_zero]; rfl)
    ((hr3 .x11 (by decide)).trans hx11_2)
  have hmem4_ex : MemExcept s s4 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _).trans ((MemExcept.of_memOnlyIn_range hmem4).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
  have hregs4 : FPRegs elay.toFPLayout s4 :=
    FPRegs.of_leaf hreg4 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1))) hregs)
  have hptrs4 : EnumPtrs elay a b s4 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem4_ex.mono fun _ h => Or.inl h)
  -- 1518..1529: bi_sext(T_A + 16, remArr[r + 1], FP_L_W, 2 * FP_L_W - 2)
  have hcur4 : rdW s4 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem4_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1518) (addr := elay.sb + 240) (by omega) hpc4 dec_1518
    (by rw [hregs4.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_5v : s5.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_5.trans hptrs4.heb
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1519) (addr := elay.eb + 24) (by omega) hpc5 dec_1519
    (by rw [hx5_5v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ := step_addi_nat_ex (idx := 1520) (rd := .x6) (off := 1)
    (by omega) hpc6 dec_1520 (by rw [hx6_6, rdW_of_mem_eq hm5, hcur4]) (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_mul_nat_ex (idx := 1521) (rd := .x6)
    (by omega) hpc7 dec_1521 hx6_7
    ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans hregs4.hx18))) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1522) (addr := elay.eb + 96) (by omega) hpc8 dec_1522
    (by rw [(hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans hx5_5v)),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (idx := 1523) (rd := .x11)
    (by omega) hpc9 dec_1523 (by rw [hx11_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hm5))), hptrs4.hprem])
    ((hr9 .x6 (by decide)).trans hx6_8) (by decide)
  have hregs10 : FPRegs elay.toFPLayout s10 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 reg hne.2.2).trans ((hr9 reg hne.2.2).trans ((hr8 reg hne.2.1).trans
        ((hr7 reg hne.2.1).trans ((hr6 reg hne.2.1).trans (hr5 reg hne.1)))))) hregs4
  obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_addi_nat_ex (idx := 1524) (rd := .x10) (off := 0)
    (by omega) hpc10 dec_1524 hregs10.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx10_12, hr12⟩ := step_addi_nat_ex (idx := 1525) (rd := .x10) (off := 16)
    (by omega) hpc11 dec_1525 (by rw [hx10_11, Nat.add_zero]) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_addi_nat_ex (idx := 1526) (rd := .x12) (off := 0)
    (by omega) hpc12 dec_1526 ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans hregs10.hx9))
    (by decide) (by decide) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_slli1_nat_ex (idx := 1527) (rd := .x13)
    (by omega) hpc13 dec_1527
    ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans hregs10.hx9)))
    (by omega) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_alu_ex (regions := regions) (s := s14)
    (idx := 1528) (rd := .x13) (val := BitVec.ofNat 64 (2 * FP_L_W - 2)) (by omega) hpc14 dec_1528
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx13_14]
        refine congrArg (fun v => (s14.setReg .x13 v).setPC (s14.pc + 4)) ?_
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            show (signExtend12 (4094 : BitVec 12)).toNat = 2 ^ 64 - 2 by decide,
            Nat.mod_eq_of_lt (show 2 * FP_L_W < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show 2 * FP_L_W - 2 < 2 ^ 64 by omega)]
        rw [show 2 * FP_L_W + (2 ^ 64 - 2) = (2 * FP_L_W - 2) + 2 ^ 64 by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (show 2 * FP_L_W - 2 < 2 ^ 64 by omega)]) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
    (idx := 1529) (target := lbl_bi_sext) (by omega) hpc15 dec_1529
    (pc_jal_bwd (off := 2094128) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
  have hm16_4 : s16.mem = s4.mem :=
    hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5))))))))))
  have hta_hi_ok : BufOk regions (elay.slot 0 + 16) (2 * FP_L_W - 2) true := by
    have h := hta_ok.sub (off := 2) (n := 2 * FP_L_W - 2) (by omega)
    rwa [show elay.slot 0 + 8 * 2 = elay.slot 0 + 16 by omega] at h
  have hdisj_ta_rem : elay.slot 0 + 16 + 8 * (2 * FP_L_W - 2) ≤ elay.remAddr (r + 1) ∨
      elay.remAddr (r + 1) + 8 * FP_L_W ≤ elay.slot 0 + 16 := Or.inl (by
    simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
      EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)
  obtain ⟨s17, r17, hpc17, hreg17, hmem17, hsext17⟩ := run_bi_sext hta_hi_ok hrem_ok.toRead (Or.inr hdisj_ta_rem)
    hLW_pos (by omega) (by omega) (by omega) (by omega) hpc16 hx1_16
    (by rw [(hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans hx10_12)))]; rfl)
    ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans
      ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10))))))
    (by rw [(hr16 .x12 (by decide)).trans ((hr15 .x12 (by decide)).trans ((hr14 .x12 (by decide)).trans hx12_13)), Nat.add_zero])
    ((hr16 .x13 (by decide)).trans hx13_15)
  have hrem_4 : getS s4 (elay.remAddr (r + 1)) FP_L_W = rem := by
    rw [hmem4_ex.getS_eq hrem_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega), hrem_mem]
  have hta_val : getS s17 (elay.slot 0) (2 * FP_L_W) = rem * (2 : Int) ^ 128 := by
    have hlo0 : getU s17 (elay.slot 0) 2 = 0 := by
      have heq : getU s17 (elay.slot 0) 2 = getU s16 (elay.slot 0) 2 :=
        getU_eq_of_rdW_eq fun w hw => hmem17 _ (by have := hta2_ok.lt_pow64; omega) (Or.inl (by omega))
      rw [heq, getU_of_mem_eq hm16_4, hz4]
    have hmul := getS_mul_pow2_eq (s := s17) (ptr := elay.slot 0) (P_words := 2) (L := 2 * FP_L_W) (by omega) hlo0
    rw [show 8 * 2 = 16 by decide, show 64 * 2 = 128 by decide] at hmul
    rw [hmul, hsext17.2.1 (by omega), getS_of_mem_eq hm16_4, hrem_4]
  have hmem17_ex : MemExcept s s17 (EnumScratchMod elay) :=
    hmem4_ex.trans ((MemExcept.of_mem_eq hm16_4 _).trans ((MemExcept.of_memOnlyIn_range hmem17).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hregs17 : FPRegs elay.toFPLayout s17 :=
    FPRegs.of_leaf hreg17 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 reg hne.2.2.2).trans ((hr15 reg hne.2.2.1).trans ((hr14 reg hne.2.2.1).trans
        ((hr13 reg hne.2.1).trans ((hr12 reg hne.1).trans (hr11 reg hne.1)))))) hregs10)
  have hptrs17 : EnumPtrs elay a b s17 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem17_ex.mono fun _ h => Or.inl h)
  -- 1530..1540: bi_fdiv_pos(T_Q, T_A, D[a + r])
  have hcur17 : rdW s17 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem17_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hDr_17 : getS s17 (elay.dAddr (a + r)) FP_L_W = D_r := by
    rw [hmem17_ex.getS_eq hd_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      simp only [FPLayout.dAddr, FPLayout.tb, FPLayout.slot] at h hge_d; rcases h with h|h|h|h <;> omega), hDr_mem]
  obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
    (idx := 1530) (addr := elay.sb + 240) (by omega) hpc17 dec_1530
    (by rw [hregs17.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_18v : s18.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_18.trans hptrs17.heb
  obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
    (idx := 1531) (addr := elay.eb + 8) (by omega) hpc18 dec_1531
    (by rw [hx5_18v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx7_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
    (idx := 1532) (addr := elay.eb + 24) (by omega) hpc19 dec_1532
    (by rw [(hr19 .x5 (by decide)).trans hx5_18v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx6_21, hr21⟩ := step_add_nat_ex (idx := 1533) (rd := .x6)
    (by omega) hpc20 dec_1533
    ((hr20 .x6 (by decide)).trans (by rw [hx6_19, rdW_of_mem_eq hm18, hptrs17.ha]))
    (by rw [hx7_20, rdW_of_mem_eq (hm19.trans hm18), hcur17]) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_mul_nat_ex (idx := 1534) (rd := .x6)
    (by omega) hpc21 dec_1534 hx6_21
    ((hr21 .x18 (by decide)).trans ((hr20 .x18 (by decide)).trans ((hr19 .x18 (by decide)).trans ((hr18 .x18 (by decide)).trans hregs17.hx18)))) (by decide)
  have hregs22 : FPRegs elay.toFPLayout s22 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr22 reg hne.2.1).trans ((hr21 reg hne.2.1).trans ((hr20 reg hne.2.2).trans
        ((hr19 reg hne.2.1).trans (hr18 reg hne.1))))) hregs17
  obtain ⟨s23, r23, hpc23, hm23, hx12_23, hr23⟩ := step_add_nat_ex (idx := 1535) (rd := .x12)
    (by omega) hpc22 dec_1535 hregs22.hx23 hx6_22 (by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx10_24, hr24⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1536) (slot := 4)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc23 ((hr23 .x18 (by decide)).trans hregs22.hx18) ((hr23 .x22 (by decide)).trans hregs22.hx22) dec_1536 dec_1537 dec_1538
  obtain ⟨s25, r25, hpc25, hm25, hx11_25, hr25⟩ := step_addi_nat_ex (idx := 1539) (rd := .x11) (off := 0)
    (by omega) hpc24 dec_1539 ((hr24 .x22 (by decide)).trans ((hr23 .x22 (by decide)).trans hregs22.hx22))
    (by decide) (by decide) (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (regions := regions) (s := s25)
    (idx := 1540) (target := 1) (by omega) hpc25 dec_1540
    (pc_jal_bwd (off := 2090996) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm26_17 : s26.mem = s17.mem :=
    hm26.trans (hm25.trans (hm24.trans (hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18)))))))
  have hregs26 : FPRegs elay.toFPLayout s26 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr26 reg hne.2.2.2).trans ((hr25 reg hne.2.1).trans ((hr24 reg hne.1).trans (hr23 reg hne.2.2.1)))) hregs22
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr (a + r) := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hta_val_L : getS s26 (elay.slot 0) FP_L_W = rem * (2 : Int) ^ 128 := by
    rw [getS_of_mem_eq hm26_17]
    exact getS_low_eq_of_getS_twoL hLW_pos (by exact (mul_pos hrem_pos (by positivity)).le) hrem_lt hta_val
  obtain ⟨s27, r27, hpc27, hreg27, hmem27, hfdiv_le, hfdiv_lt⟩ := run_en_div_small
    htq_ok hta_ok.toRead hd_ok.toRead htr_ok htsc_ok elay.hdr_ok hLW_pos hLW_lt (by omega)
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inr (by omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb] at hge_d ⊢; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
    (by rw [getS_of_mem_eq hm26_17, hDr_17]; exact hDr_pos)
    (by rw [hta_val_L]; exact (mul_pos hrem_pos (by positivity)).le)
    (by rw [hta_val_L]; exact hrem_lt)
    hpc26 hx1_26
    ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans hx10_24))
    (by rw [(hr26 .x11 (by decide)).trans hx11_25, Nat.add_zero]; rfl)
    ((hr26 .x12 (by decide)).trans ((hr25 .x12 (by decide)).trans ((hr24 .x12 (by decide)).trans hx12_23)))
    hregs26.hx9 hregs26.hx18 hregs26.hx21 hregs26.hx22
  have hDr_26 : getS s26 (elay.dAddr (a + r)) FP_L_W = D_r := by
    rw [getS_of_mem_eq hm26_17 (elay.dAddr (a + r)) FP_L_W, hDr_17]
  have htq_val : getS s27 (elay.slot 4) FP_L_W = (rem * (2 : Int) ^ 128) / D_r := by
    rw [hDr_26, hta_val_L] at hfdiv_le hfdiv_lt
    exact getS_ediv_of_fdiv hDr_pos hfdiv_le hfdiv_lt
  have hmem27_ex : MemExcept s s27 (EnumScratchMod elay) :=
    hmem17_ex.trans ((MemExcept.of_mem_eq hm26_17 _).trans (hmem27.mono fun _ h => divMod_to_enumScratch elay hLW_pos h))
  have hregs27 : FPRegs elay.toFPLayout s27 := FPRegs.of_calleeSaved hreg27 hregs26
  have htone_27 : getS s27 (elay.slot 20) FP_L_W = 1 := by
    rw [hmem27_ex.getS_eq htone_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega), htone]
  -- 1541..1551: bi_add(T_G, T_Q, T_ONE, 4) -> T_G (4 limbs) = fpQ128
  obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1541) (slot := 16)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc27 hregs27.hx18 hregs27.hx22 dec_1541 dec_1542 dec_1543
  obtain ⟨s29, r29, hpc29, hm29, hx11_29, hr29⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1544) (slot := 4)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc28 ((hr28 .x18 (by decide)).trans hregs27.hx18) ((hr28 .x22 (by decide)).trans hregs27.hx22) dec_1544 dec_1545 dec_1546
  obtain ⟨s30, r30, hpc30, hm30, hx12_30, hr30⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1547) (slot := 20)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc29 ((hr29 .x18 (by decide)).trans ((hr28 .x18 (by decide)).trans hregs27.hx18))
    ((hr29 .x22 (by decide)).trans ((hr28 .x22 (by decide)).trans hregs27.hx22)) dec_1547 dec_1548 dec_1549
  obtain ⟨s31, r31, hpc31, hm31, hx13_31, hr31⟩ := step_li_nat_ex (idx := 1550) (rd := .x13) (rd_nat := 4)
    (by omega) hpc30 dec_1550 (by decide) (by decide) (by decide)
  obtain ⟨s32, r32, hpc32, hm32, hx1_32, hr32⟩ := step_jal_ex (regions := regions) (s := s31)
    (idx := 1551) (target := lbl_bi_add) (by omega) hpc31 dec_1551
    (pc_jal_bwd (off := 2091480) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm32_27 : s32.mem = s27.mem := hm32.trans (hm31.trans (hm30.trans (hm29.trans hm28)))
  have htg4_ok : BufOk regions (elay.slot 16) 4 true := htg_ok.sub (off := 0) (n := 4) (by omega)
  have htq4_ok : BufOk regions (elay.slot 4) 4 false := (htq_ok.sub (off := 0) (n := 4) (by omega)).toRead
  have htone4_ok : BufOk regions (elay.slot 20) 4 false := (htone_ok.sub (off := 0) (n := 4) (by omega)).toRead
  obtain ⟨s33, r33, hpc33, hreg33, hmem33, hadd33⟩ := run_bi_add htg4_ok htq4_ok htone4_ok
    (Or.inr (Or.inr (by simp [FPLayout.slot]; omega))) (Or.inr (Or.inl (by simp [FPLayout.slot]; omega)))
    (by decide) (by omega) hpc32 hx1_32
    ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans ((hr30 .x10 (by decide)).trans ((hr29 .x10 (by decide)).trans hx10_28))))
    ((hr32 .x11 (by decide)).trans ((hr31 .x11 (by decide)).trans ((hr30 .x11 (by decide)).trans hx11_29)))
    ((hr32 .x12 (by decide)).trans ((hr31 .x12 (by decide)).trans hx12_30))
    ((hr32 .x13 (by decide)).trans hx13_31)
  have htg_val : getU s33 (elay.slot 16) 4 = fpQ128 rem D_r := by
    have hq_nn : 0 ≤ (rem * (2 : Int) ^ 128) / D_r := Int.ediv_nonneg (by positivity) hDr_pos.le
    have hq_u : getU s32 (elay.slot 4) 4 = ((rem * (2 : Int) ^ 128) / D_r).toNat := by
      have h1 := getU_trunc_eq_of_getS_nonneg (s := s32) (ptr := elay.slot 4) (L := FP_L_W) (M := 4)
        (by omega) (by rw [getS_of_mem_eq hm32_27, htq_val]; exact hq_nn)
        (by rw [getS_of_mem_eq hm32_27, htq_val]
            unfold fpQ128 at hq128_lt
            have hnat : ((rem * (2 : Int) ^ 128) / D_r).toNat < 2 ^ 256 := Nat.lt_of_succ_lt hq128_lt
            have hint : (((rem * (2 : Int) ^ 128) / D_r).toNat : Int) < (2 ^ 256 : Nat) := Int.ofNat_lt.mpr hnat
            rw [Int.toNat_of_nonneg hq_nn] at hint
            simpa using hint)
      rw [h1, getS_of_mem_eq hm32_27, htq_val]
    have h1_u : getU s32 (elay.slot 20) 4 = 1 := by
      have h1 := getU_trunc_eq_of_getS_nonneg (s := s32) (ptr := elay.slot 20) (L := FP_L_W) (M := 4)
        (by omega) (by rw [getS_of_mem_eq hm32_27, htone_27]; omega)
        (by rw [getS_of_mem_eq hm32_27, htone_27]; norm_num)
      rw [h1, getS_of_mem_eq hm32_27, htone_27]; rfl
    rw [hadd33, hq_u, h1_u, Nat.mod_eq_of_lt (by simpa [fpQ128] using hq128_lt)]; rfl
  have hmem33_ex : MemExcept s s33 (EnumScratchMod elay) :=
    hmem27_ex.trans ((MemExcept.of_mem_eq hm32_27 _).trans ((MemExcept.of_memOnlyIn_range hmem33).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hregs33 : FPRegs elay.toFPLayout s33 :=
    FPRegs.of_leaf hreg33 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr32 reg hne.2.2.2.2).trans ((hr31 reg hne.2.2.2.1).trans ((hr30 reg hne.2.2.1).trans
        ((hr29 reg hne.2.1).trans (hr28 reg hne.1))))) hregs27)
  -- 1552..1562: bi_isqrt(T_H, T_G) with s1=2, s2=16, then restore s1=FP_L_W, s2=8*FP_L_W
  obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1552) (slot := 18)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc33 hregs33.hx18 hregs33.hx22 dec_1552 dec_1553 dec_1554
  obtain ⟨s35, r35, hpc35, hm35, hx11_35, hr35⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1555) (slot := 16)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc34 ((hr34 .x18 (by decide)).trans hregs33.hx18) ((hr34 .x22 (by decide)).trans hregs33.hx22) dec_1555 dec_1556 dec_1557
  obtain ⟨s36, r36, hpc36, hm36, hx9_36, hr36⟩ := step_li_nat_ex (idx := 1558) (rd := .x9) (rd_nat := 2)
    (by omega) hpc35 dec_1558 (by decide) (by decide) (by decide)
  obtain ⟨s37, r37, hpc37, hm37, hx18_37, hr37⟩ := step_li_nat_ex (idx := 1559) (rd := .x18) (rd_nat := 16)
    (by omega) hpc36 dec_1559 (by decide) (by decide) (by decide)
  obtain ⟨s38, r38, hpc38, hm38, hx1_38, hr38⟩ := step_jal_ex (regions := regions) (s := s37)
    (idx := 1560) (target := lbl_bi_isqrt) (by omega) hpc37 dec_1560
    (pc_jal_bwd (off := 2093704) (by decide) (by decide) (by omega) (by simp [lbl_bi_isqrt])) (by decide)
  have hm38_33 : s38.mem = s33.mem := hm38.trans (hm37.trans (hm36.trans (hm35.trans hm34)))
  have hth2_ok : BufOk regions (elay.slot 18) 2 true := hth_ok.sub (off := 0) (n := 2) (by omega)
  obtain ⟨s39, r39, hpc39, hreg39, hmem39, hisq39⟩ := run_bi_isqrt
    hth2_ok htg4_ok.toRead (elay.isqrt_cand_ok hLW4) (elay.isqrt_c2_ok hLW4) elay.hdr_ok
    (by decide) (by decide) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inr (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
    hpc38 hx1_38
    ((hr38 .x10 (by decide)).trans ((hr37 .x10 (by decide)).trans ((hr36 .x10 (by decide)).trans ((hr35 .x10 (by decide)).trans hx10_34))))
    ((hr38 .x11 (by decide)).trans ((hr37 .x11 (by decide)).trans ((hr36 .x11 (by decide)).trans hx11_35)))
    ((hr38 .x9 (by decide)).trans ((hr37 .x9 (by decide)).trans hx9_36))
    ((hr38 .x18 (by decide)).trans hx18_37)
    ((hr38 .x21 (by decide)).trans ((hr37 .x21 (by decide)).trans ((hr36 .x21 (by decide)).trans ((hr35 .x21 (by decide)).trans ((hr34 .x21 (by decide)).trans hregs33.hx21)))))
    ((hr38 .x22 (by decide)).trans ((hr37 .x22 (by decide)).trans ((hr36 .x22 (by decide)).trans ((hr35 .x22 (by decide)).trans ((hr34 .x22 (by decide)).trans hregs33.hx22)))))
  -- 1561..1562: restore s1 = FP_L_W, s2 = 8 * FP_L_W
  obtain ⟨s40, r40, hpc40, hm40, hx9_40, hr40⟩ := step_li_nat_ex (idx := 1561) (rd := .x9) (rd_nat := FP_L_W)
    (by omega) hpc39 dec_1561 (by decide) (by decide) (by decide)
  obtain ⟨s41, r41, hpc41, hm41, hx18_41, hr41⟩ := step_li_nat_ex (idx := 1562) (rd := .x18) (rd_nat := 8 * FP_L_W)
    (by omega) hpc40 dec_1562 (by decide) (by decide) (by decide)
  have hcs41 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → reg ≠ .x9 → reg ≠ .x18 → s41.getReg reg = s33.getReg reg := fun reg hcs hne1 hne9 hne18 => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by
      rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr41 reg hne18).trans ((hr40 reg hne9).trans ((hreg39 reg hcs).trans
      ((hr38 reg hne1).trans ((hr37 reg hne18).trans ((hr36 reg hne9).trans ((hr35 reg hne.2).trans (hr34 reg hne.1)))))))
  have hregs41 : FPRegs elay.toFPLayout s41 := {
    hx8 := (hcs41 .x8 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx8
    hx9 := (hr41 .x9 (by decide)).trans hx9_40
    hx18 := hx18_41
    hx19 := (hcs41 .x19 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx19
    hx20 := (hcs41 .x20 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx20
    hx21 := (hcs41 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx21
    hx22 := (hcs41 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx22
    hx23 := (hcs41 .x23 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx23
    hx24 := (hcs41 .x24 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx24
    hx25 := (hcs41 .x25 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx25
    hx26 := (hcs41 .x26 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx26
    hx27 := (hcs41 .x27 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregs33.hx27
  }
  have hmem41_ex : MemExcept s s41 (EnumScratchMod elay) :=
    hmem33_ex.trans ((MemExcept.of_mem_eq hm38_33 _).trans ((hmem39.mono fun _ h => isqrtMod_to_enumScratch elay hLW4 h).trans
      (MemExcept.of_mem_eq (hm41.trans hm40) _)))
  have hth_41 : getU s41 (elay.slot 18) 2 = Nat.sqrt (fpQ128 rem D_r) := by
    rw [getU_of_mem_eq (hm41.trans hm40), hisq39, getU_of_mem_eq hm38_33, htg_val]
  have htone_41 : getS s41 (elay.slot 20) FP_L_W = 1 := by
    rw [hmem41_ex.getS_eq htone_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega), htone]
  -- 1563..1573: bi_add(T_H, T_H, T_ONE, 2) -> T_H (2 limbs) = rad64
  obtain ⟨s42, r42, hpc42, hm42, hx10_42, hr42⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1563) (slot := 18)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc41 hregs41.hx18 hregs41.hx22 dec_1563 dec_1564 dec_1565
  obtain ⟨s43, r43, hpc43, hm43, hx11_43, hr43⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1566) (slot := 18)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc42 ((hr42 .x18 (by decide)).trans hregs41.hx18) ((hr42 .x22 (by decide)).trans hregs41.hx22) dec_1566 dec_1567 dec_1568
  obtain ⟨s44, r44, hpc44, hm44, hx12_44, hr44⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1569) (slot := 20)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc43 ((hr43 .x18 (by decide)).trans ((hr42 .x18 (by decide)).trans hregs41.hx18))
    ((hr43 .x22 (by decide)).trans ((hr42 .x22 (by decide)).trans hregs41.hx22)) dec_1569 dec_1570 dec_1571
  obtain ⟨s45, r45, hpc45, hm45, hx13_45, hr45⟩ := step_li_nat_ex (idx := 1572) (rd := .x13) (rd_nat := 2)
    (by omega) hpc44 dec_1572 (by decide) (by decide) (by decide)
  obtain ⟨s46, r46, hpc46, hm46, hx1_46, hr46⟩ := step_jal_ex (regions := regions) (s := s45)
    (idx := 1573) (target := lbl_bi_add) (by omega) hpc45 dec_1573
    (pc_jal_bwd (off := 2091392) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm46_41 : s46.mem = s41.mem := hm46.trans (hm45.trans (hm44.trans (hm43.trans hm42)))
  have htone2_ok : BufOk regions (elay.slot 20) 2 false := (htone_ok.sub (off := 0) (n := 2) (by omega)).toRead
  obtain ⟨s47, r47, hpc47, hreg47, hmem47, hadd47⟩ := run_bi_add hth2_ok hth2_ok.toRead htone2_ok
    (Or.inl rfl) (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by decide) (by omega) hpc46 hx1_46
    ((hr46 .x10 (by decide)).trans ((hr45 .x10 (by decide)).trans ((hr44 .x10 (by decide)).trans ((hr43 .x10 (by decide)).trans hx10_42))))
    ((hr46 .x11 (by decide)).trans ((hr45 .x11 (by decide)).trans ((hr44 .x11 (by decide)).trans hx11_43)))
    ((hr46 .x12 (by decide)).trans ((hr45 .x12 (by decide)).trans hx12_44))
    ((hr46 .x13 (by decide)).trans hx13_45)
  have hth_47 : getU s47 (elay.slot 18) 2 = (fpRad64 rem D_r).toNat := by
    have h1_u : getU s46 (elay.slot 20) 2 = 1 := by
      have h1 := getU_trunc_eq_of_getS_nonneg (s := s46) (ptr := elay.slot 20) (L := FP_L_W) (M := 2)
        (by omega) (by rw [getS_of_mem_eq hm46_41, htone_41]; omega)
        (by rw [getS_of_mem_eq hm46_41, htone_41]; norm_num)
      rw [h1, getS_of_mem_eq hm46_41, htone_41]; rfl
    have hrad_nn : 0 ≤ fpRad64 rem D_r := by unfold fpRad64; omega
    have hrad_nat_lt : (fpRad64 rem D_r).toNat < 2 ^ 128 := by
      have h1 : ((fpRad64 rem D_r).toNat : Int) < (2 ^ 128 : Nat) := by
        rw [Int.toNat_of_nonneg hrad_nn]; simpa using hrad_lt
      exact Int.ofNat_lt.mp h1
    have hrad_eq_nat : Nat.sqrt (fpQ128 rem D_r) + 1 = (fpRad64 rem D_r).toNat := by
      unfold fpRad64; omega
    rw [hadd47, getU_of_mem_eq hm46_41, hth_41, h1_u, hrad_eq_nat, Nat.mod_eq_of_lt (by simpa using hrad_nat_lt)]
  have hregs47 : FPRegs elay.toFPLayout s47 :=
    FPRegs.of_leaf hreg47 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr46 reg hne.2.2.2.2).trans ((hr45 reg hne.2.2.2.1).trans ((hr44 reg hne.2.2.1).trans
        ((hr43 reg hne.2.1).trans (hr42 reg hne.1))))) hregs41)
  -- 1574..1585: bi_copy(T_SF, T_H, 2); SD zero, 16(T_SF)
  obtain ⟨s48, r48, hpc48, hm48, hx10_48, hr48⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1574) (slot := 15)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc47 hregs47.hx18 hregs47.hx22 dec_1574 dec_1575 dec_1576
  obtain ⟨s49, r49, hpc49, hm49, hx11_49, hr49⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1577) (slot := 18)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc48 ((hr48 .x18 (by decide)).trans hregs47.hx18) ((hr48 .x22 (by decide)).trans hregs47.hx22) dec_1577 dec_1578 dec_1579
  obtain ⟨s50, r50, hpc50, hm50, hx12_50, hr50⟩ := step_li_nat_ex (idx := 1580) (rd := .x12) (rd_nat := 2)
    (by omega) hpc49 dec_1580 (by decide) (by decide) (by decide)
  obtain ⟨s51, r51, hpc51, hm51, hx1_51, hr51⟩ := step_jal_ex (regions := regions) (s := s50)
    (idx := 1581) (target := lbl_bi_copy) (by omega) hpc50 dec_1581
    (pc_jal_bwd (off := 2091224) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm51_47 : s51.mem = s47.mem := hm51.trans (hm50.trans (hm49.trans hm48))
  have htsf2_ok : BufOk regions (elay.slot 15) 2 true := htsf_ok.sub (off := 0) (n := 2) (by omega)
  obtain ⟨s52, r52, hpc52, hreg52, hmem52, hcp52⟩ := run_bi_copy htsf2_ok hth2_ok.toRead
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by decide) (by omega) hpc51 hx1_51
    ((hr51 .x10 (by decide)).trans ((hr50 .x10 (by decide)).trans ((hr49 .x10 (by decide)).trans hx10_48)))
    ((hr51 .x11 (by decide)).trans ((hr50 .x11 (by decide)).trans hx11_49))
    ((hr51 .x12 (by decide)).trans hx12_50)
  have hregs52 : FPRegs elay.toFPLayout s52 :=
    FPRegs.of_leaf hreg52 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr51 reg hne.2.2.2).trans ((hr50 reg hne.2.2.1).trans ((hr49 reg hne.2.1).trans (hr48 reg hne.1)))) hregs47)
  obtain ⟨s53, r53, hpc53, hm53, hx5_53, hr53⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1582) (slot := 15)
    (rd := .x5) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc52 hregs52.hx18 hregs52.hx22 dec_1582 dec_1583 dec_1584
  have htsf_w2 := htsf_ok.word (show 2 < FP_L_W by omega)
  obtain ⟨s54, r54, hpc54, hwr54, hfr54, hr54⟩ := step_sd_ex (regions := regions) (s := s53)
    (idx := 1585) (addr := elay.slot 15 + 16) (by omega) hpc53 dec_1585
    (by rw [hx5_53, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    htsf_w2.1 htsf_w2.2.1 htsf_w2.2.2
  have htsf_54 : getS s54 (elay.slot 15) 3 = fpRad64 rem D_r := by
    have hU2 : getU s54 (elay.slot 15) 2 = (fpRad64 rem D_r).toNat := by
      have h1 : getU s54 (elay.slot 15) 2 = getU s52 (elay.slot 15) 2 :=
        getU_eq_of_rdW_eq fun w hw => by
          rw [hfr54 _ (by have := htsf2_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq hm53]
      rw [h1, hcp52.1, getU_of_mem_eq hm51_47, hth_47]
    have hU3 : getU s54 (elay.slot 15) 3 = (fpRad64 rem D_r).toNat := by
      rw [getU_succ, show 8 * 2 = 16 by decide, hU2, hwr54, getReg_x0]; simp
    unfold getS; dsimp only; rw [hU3]
    have hrad_nn : 0 ≤ fpRad64 rem D_r := by unfold fpRad64; omega
    have hlt_191 : (fpRad64 rem D_r).toNat < 2 ^ (64 * 3 - 1) := by
      have h1 : ((fpRad64 rem D_r).toNat : Int) < (2 ^ 128 : Nat) := by
        rw [Int.toNat_of_nonneg hrad_nn]; simpa using hrad_lt
      exact lt_trans (Int.ofNat_lt.mp h1) (by norm_num)
    simp only [hlt_191, ite_true]
    exact Int.toNat_of_nonneg hrad_nn
  have hmem54_ex : MemExcept s s54 (EnumScratchMod elay) :=
    ((hmem41_ex.trans ((MemExcept.of_mem_eq hm46_41 _).trans ((MemExcept.of_memOnlyIn_range hmem47).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))).trans
      ((MemExcept.of_mem_eq hm51_47 _).trans ((MemExcept.of_memOnlyIn_range hmem52).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))).trans
      (fun addr ha hnot => by
        rw [hfr54 addr ha (by intro heq; apply hnot; subst heq; exact Or.inr (Or.inr (Or.inr
          ⟨by simp only [FPLayout.slot]; omega, by simp only [FPLayout.slot]; omega⟩))), rdW_of_mem_eq hm53])
  have hregs54 : FPRegs elay.toFPLayout s54 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne5 : reg ≠ .x5 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr54 reg).trans (hr53 reg hne5)) hregs52
  have hrun_a := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4
  have hrun_b := (((((((((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
    (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
    (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
    ((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17)
  have hrun_c := ((((((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
    (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
    r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo ((GuardedRunsLe.of_exact r26).thenDo r27)
  have hrun_d := (((((r28.thenDo r29).thenDo r30).thenDo (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).thenDo r33).thenDo
    ((((((r34.thenDo r35).thenDo (GuardedRunsLe.of_exact r36)).thenDo (GuardedRunsLe.of_exact r37)).thenDo
      (GuardedRunsLe.of_exact r38)).thenDo r39).thenDo ((GuardedRunsLe.of_exact r40).thenDo (GuardedRunsLe.of_exact r41)))
  have hrun_e := (((((r42.thenDo r43).thenDo r44).thenDo (GuardedRunsLe.of_exact r45)).thenDo (GuardedRunsLe.of_exact r46)).thenDo r47).thenDo
    (((((r48.thenDo r49).thenDo (GuardedRunsLe.of_exact r50)).thenDo (GuardedRunsLe.of_exact r51)).thenDo r52).thenDo
    (r53.thenDo (GuardedRunsLe.of_exact r54)))
  exact ⟨s54, ((((hrun_a.thenDo hrun_b).thenDo hrun_c).thenDo hrun_d).thenDo hrun_e).mono
    (by unfold cyEnFreshIv; omega) (by unfold cyEnFreshIv; simp only [instructionCycles]; omega),
    hpc54, hregs54, hmem54_ex, htsf_54⟩

/-- Second half of `en_fresh` (`1515..1646` → `en_try` 1647): computes `hiArr[r] = fpHi` and `xArr[r] = fpLo`! -/
theorem run_en_fresh_iv {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    {rem D_r sj : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hPW_pos : 0 < FP_P_WORDS) (hPW_gap : FP_P_WORDS + 2 ≤ FP_L_W) (hP_eq : FP_P = 64 * FP_P_WORDS)
    (hLW4 : 4 ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 49)
    (hrem_pos : 0 < rem) (hrem_lt : rem * (2 : Int) ^ 128 < 2 ^ (64 * FP_L_W - 1))
    (hDr_pos : 0 < D_r)
    (hq128_lt : (fpQ128 rem D_r : Nat) < 2 ^ 256)
    (hrad_lt : fpRad64 rem D_r < 2 ^ 125)
    (hsj64_bnd : |fpSj64 FP_P sj| < 2 ^ 125)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_sj_done))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEnFreshIv cyEnFreshIv ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.hiAddr r ∨ addr = elay.xAddr r) ∧
      rdW sf (elay.hiAddr r) = BitVec.ofInt 64 (fpHi FP_P D_r rem sj) ∧
      rdW sf (elay.xAddr r) = BitVec.ofInt 64 (fpLo FP_P D_r rem sj) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hta3_ok : BufOk regions (elay.slot 0) 3 true := (elay.slot_ok (idx := 0) (w := 2) (by decide)).sub (off := 0) (n := 3) (by omega)
  have htse3_ok : BufOk regions (elay.slot 14) 3 true := (elay.slot_ok (idx := 14) (w := 1) (by decide)).sub (off := 0) (n := 3) (by omega)
  have htsf3_ok : BufOk regions (elay.slot 15) 3 false := ((elay.slot_ok (idx := 15) (w := 1) (by decide)).sub (off := 0) (n := 3) (by omega)).toRead
  have htone3_ok : BufOk regions (elay.slot 20) 3 false := ((elay.slot_ok (idx := 20) (w := 1) (by decide)).sub (off := 0) (n := 3) (by omega)).toRead
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hsj3_ok : BufOk regions (elay.sjAddr r + 8 * (FP_P_WORDS - 1)) 3 false :=
    (hsj_ok.sub (off := FP_P_WORDS - 1) (n := 3) (by omega)).toRead
  have hhi_w := elay.hiArr_ok.word (show r < FP_MAX_Q by omega)
  have hxr_w := elay.xArr_ok.word (show r < FP_MAX_Q by omega)
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by
    simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, htsf1⟩ := run_en_fresh_rad64 elay hrq hab hq_le hLW4 hLW_lt
    hrem_pos hrem_lt hDr_pos hq128_lt (lt_trans hrad_lt (by norm_num)) hpc hregs hptrs hcur htone hrem_mem hDr_mem
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem1.mono fun _ h => Or.inl h)
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hsj1 : getS s1 (elay.sjAddr r) FP_L_W = sj := by
    rw [hmem1.getS_eq hsj_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
        FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hsj_mem]
  have htone1 : getS s1 (elay.slot 20) FP_L_W = 1 := by
    rw [hmem1.getS_eq htone_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega), htone]
  -- 1586..1597: bi_copy(T_SE, sjArr[r] + 8*(FP_P_WORDS - 1), 3) -> T_SE (3 limbs) = fpSj64
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1586) (addr := elay.sb + 240) (by omega) hpc1 dec_1586
    (by rw [hregs1.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_2.trans hptrs1.heb
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1587) (addr := elay.eb + 24) (by omega) hpc2 dec_1587
    (by rw [hx5_2v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 1588) (rd := .x6)
    (by omega) hpc3 dec_1588 (by rw [hx6_3, rdW_of_mem_eq hm2, hcur1])
    ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hregs1.hx18)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx11_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1589) (addr := elay.eb + 120) (by omega) hpc4 dec_1589
    (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2v),
            show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_add_nat_ex (idx := 1590) (rd := .x11)
    (by omega) hpc5 dec_1590 (by rw [hx11_5, rdW_of_mem_eq (hm4.trans (hm3.trans hm2)), hptrs1.hpsj])
    ((hr5 .x6 (by decide)).trans hx6_4) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_li_nat_ex (idx := 1591) (rd := .x7) (rd_nat := 8 * (FP_P_WORDS - 1))
    (by omega) hpc6 dec_1591 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_add_nat_ex (idx := 1592) (rd := .x11)
    (by omega) hpc7 dec_1592 ((hr7 .x11 (by decide)).trans hx11_6) hx7_7 (by decide)
  have hregs8 : FPRegs elay.toFPLayout s8 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 reg hne.2.2.2).trans ((hr7 reg hne.2.2.1).trans ((hr6 reg hne.2.2.2).trans
        ((hr5 reg hne.2.2.2).trans ((hr4 reg hne.2.1).trans ((hr3 reg hne.2.1).trans (hr2 reg hne.1))))))) hregs1
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1593) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc8 hregs8.hx18 hregs8.hx22 dec_1593 dec_1594 dec_1595
  obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_li_nat_ex (idx := 1596) (rd := .x12) (rd_nat := 3)
    (by omega) hpc9 dec_1596 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx1_11, hr11⟩ := step_jal_ex (regions := regions) (s := s10)
    (idx := 1597) (target := lbl_bi_copy) (by omega) hpc10 dec_1597
    (pc_jal_bwd (off := 2091160) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm11_1 : s11.mem = s1.mem := hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))))))
  obtain ⟨s12, r12, hpc12, hreg12, hmem12, hcp12⟩ := run_bi_copy htse3_ok hsj3_ok
    (Or.inr (Or.inl (by
      simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
        FPLayout.slot] at hge_eb ⊢; omega)))
    (by decide) (by omega) hpc11 hx1_11
    ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_9))
    ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8)))
    ((hr11 .x12 (by decide)).trans hx12_10)
  have htse_12 : getS s12 (elay.slot 14) 3 = fpSj64 FP_P sj := by
    have hshift : 64 * (FP_P_WORDS - 1) = FP_P - 64 := by omega
    have h1 := getS_slice_ediv (s := s11) (s' := s12) (dst := elay.slot 14) (src := elay.sjAddr r)
      (shift := FP_P_WORDS - 1) (L := FP_L_W) (Ld := 3) (by decide) (by omega) (rdW_eq_of_getU_eq hcp12.1)
      (by rw [getS_of_mem_eq hm11_1, hsj1, hshift]; unfold fpSj64 at hsj64_bnd; exact (abs_lt.mp hsj64_bnd).1.le.trans' (by norm_num))
      (by rw [getS_of_mem_eq hm11_1, hsj1, hshift]; unfold fpSj64 at hsj64_bnd; exact (abs_lt.mp hsj64_bnd).2.trans (by norm_num))
    rw [h1, getS_of_mem_eq hm11_1, hsj1, hshift]; rfl
  have hregs12 : FPRegs elay.toFPLayout s12 :=
    FPRegs.of_leaf hreg12 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr11 reg hne.2.2).trans ((hr10 reg hne.2.1).trans (hr9 reg hne.1))) hregs8)
  -- 1598..1605: bi_neg(T_SE, T_SE, 3) -> T_SE (3 limbs) = -fpSj64
  obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1598) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc12 hregs12.hx18 hregs12.hx22 dec_1598 dec_1599 dec_1600
  obtain ⟨s14, r14, hpc14, hm14, hx11_14, hr14⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1601) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc13 ((hr13 .x18 (by decide)).trans hregs12.hx18) ((hr13 .x22 (by decide)).trans hregs12.hx22) dec_1601 dec_1602 dec_1603
  obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_li_nat_ex (idx := 1604) (rd := .x12) (rd_nat := 3)
    (by omega) hpc14 dec_1604 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
    (idx := 1605) (target := lbl_bi_neg) (by omega) hpc15 dec_1605
    (pc_jal_bwd (off := 2091208) (by decide) (by decide) (by omega) (by simp [lbl_bi_neg])) (by decide)
  have hm16_12 : s16.mem = s12.mem := hm16.trans (hm15.trans (hm14.trans hm13))
  obtain ⟨s17, r17, hpc17, hreg17, hmem17, hneg17⟩ := run_bi_neg htse3_ok htse3_ok.toRead (Or.inl rfl)
    (by decide) (by omega) hpc16 hx1_16
    ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans hx10_13)))
    ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans hx11_14))
    ((hr16 .x12 (by decide)).trans hx12_15)
  have htse_17 : getS s17 (elay.slot 14) 3 = -fpSj64 FP_P sj := by
    have h1 := getS_neg_eq (by decide) hneg17 (by rw [getS_of_mem_eq hm16_12, htse_12]; exact (abs_lt.mp hsj64_bnd).1.trans' (by norm_num))
    rw [h1, getS_of_mem_eq hm16_12, htse_12]
  have hmem17_ex : MemExcept s s17 (EnumScratchMod elay) :=
    (hmem1.trans ((MemExcept.of_mem_eq hm11_1 _).trans ((MemExcept.of_memOnlyIn_range hmem12).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))).trans
      ((MemExcept.of_mem_eq hm16_12 _).trans ((MemExcept.of_memOnlyIn_range hmem17).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hregs17 : FPRegs elay.toFPLayout s17 :=
    FPRegs.of_leaf hreg17 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 reg hne.2.2.2).trans ((hr15 reg hne.2.2.1).trans ((hr14 reg hne.2.1).trans (hr13 reg hne.1)))) hregs12)
  have htsf_17 : getS s17 (elay.slot 15) 3 = fpRad64 rem D_r := by
    rw [hmem17.getS_eq htsf3_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hm16_12,
        hmem12.getS_eq htsf3_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hm11_1, htsf1]
  have hptrs17 : EnumPtrs elay a b s17 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem17_ex.mono fun _ h => Or.inl h)
  have hcur17 : rdW s17 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem17_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  -- 1606..1622: bi_add(T_A, T_SE, T_SF, 3); LD x28, 8(T_A); SD x28, hiArr[r]
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_addi_nat_ex (idx := 1606) (rd := .x10) (off := 0)
    (by omega) hpc17 dec_1606 hregs17.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx11_19, hr19⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1607) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc18 ((hr18 .x18 (by decide)).trans hregs17.hx18) ((hr18 .x22 (by decide)).trans hregs17.hx22) dec_1607 dec_1608 dec_1609
  obtain ⟨s20, r20, hpc20, hm20, hx12_20, hr20⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1610) (slot := 15)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc19 ((hr19 .x18 (by decide)).trans ((hr18 .x18 (by decide)).trans hregs17.hx18))
    ((hr19 .x22 (by decide)).trans ((hr18 .x22 (by decide)).trans hregs17.hx22)) dec_1610 dec_1611 dec_1612
  obtain ⟨s21, r21, hpc21, hm21, hx13_21, hr21⟩ := step_li_nat_ex (idx := 1613) (rd := .x13) (rd_nat := 3)
    (by omega) hpc20 dec_1613 (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (regions := regions) (s := s21)
    (idx := 1614) (target := lbl_bi_add) (by omega) hpc21 dec_1614
    (pc_jal_bwd (off := 2091228) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm22_17 : s22.mem = s17.mem := hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18)))
  obtain ⟨s23, r23, hpc23, hreg23, hmem23, hadd23⟩ := run_bi_add hta3_ok htse3_ok.toRead htsf3_ok
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (Or.inr (Or.inl (by simp [FPLayout.slot]; omega)))
    (by decide) (by omega) hpc22 hx1_22
    (by rw [(hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans ((hr19 .x10 (by decide)).trans hx10_18))), Nat.add_zero]; rfl)
    ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans ((hr20 .x11 (by decide)).trans hx11_19)))
    ((hr22 .x12 (by decide)).trans ((hr21 .x12 (by decide)).trans hx12_20))
    ((hr22 .x13 (by decide)).trans hx13_21)
  have hrad_nn : 0 ≤ fpRad64 rem D_r := by unfold fpRad64; omega
  have hpow125_126 : (2 : Int) ^ 125 + (2 : Int) ^ 125 = 2 ^ 126 := by norm_num
  have hpow126_191 : (2 : Int) ^ 126 < 2 ^ (64 * 3 - 1) := by norm_num
  have hsj64_pair := abs_lt.mp hsj64_bnd
  have hta_23 : getS s23 (elay.slot 0) 3 = -fpSj64 FP_P sj + fpRad64 rem D_r := by
    have hsum_bnd : -(2 ^ (64 * 3 - 1) : Int) ≤ -fpSj64 FP_P sj + fpRad64 rem D_r ∧
        -fpSj64 FP_P sj + fpRad64 rem D_r < 2 ^ (64 * 3 - 1) := ⟨by linarith, by linarith⟩
    have h1 := getS_add_of_bi_add (by decide) hadd23
      (by rw [getS_of_mem_eq hm22_17, htse_17, getS_of_mem_eq hm22_17, htsf_17]; exact hsum_bnd.1)
      (by rw [getS_of_mem_eq hm22_17, htse_17, getS_of_mem_eq hm22_17, htsf_17]; exact hsum_bnd.2)
    rw [h1, getS_of_mem_eq hm22_17, htse_17, getS_of_mem_eq hm22_17, htsf_17]
  have hhi_w1 : rdW s23 (elay.slot 0 + 8) = BitVec.ofInt 64 (fpHi FP_P D_r rem sj) := by
    have hb := ediv64_bounds (v := -fpSj64 FP_P sj + fpRad64 rem D_r) (by linarith) (by linarith)
    have h1 := (rdW_word1_eq_ediv64 (s := s23) (ptr := elay.slot 0)
      (by rw [hta_23]; exact hb.1) (by rw [hta_23]; exact hb.2)).1
    rw [hta_23] at h1; exact h1
  have hregs23 : FPRegs elay.toFPLayout s23 :=
    FPRegs.of_leaf hreg23 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr22 reg hne.2.2.2.2).trans ((hr21 reg hne.2.2.2.1).trans ((hr20 reg hne.2.2.1).trans
        ((hr19 reg hne.2.1).trans (hr18 reg hne.1))))) hregs17)
  have hmem23_ex : MemExcept s s23 (EnumScratchMod elay) :=
    hmem17_ex.trans ((MemExcept.of_mem_eq hm22_17 _).trans ((MemExcept.of_memOnlyIn_range hmem23).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hptrs23 : EnumPtrs elay a b s23 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem23_ex.mono fun _ h => Or.inl h)
  have hcur23 : rdW s23 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem23_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  -- 1615..1622: load word 1 of T_A and store to hiArr[r]
  have hta_w1 := hta3_ok.toRead.word (show 1 < 3 by decide)
  obtain ⟨s24, r24, hpc24, hm24, hx5_24, hr24⟩ := step_addi_nat_ex (idx := 1615) (rd := .x5) (off := 0)
    (by omega) hpc23 dec_1615 hregs23.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s25, r25, hpc25, hm25, hx28_25, hr25⟩ := step_ld_ex (regions := regions) (s := s24)
    (idx := 1616) (addr := elay.slot 0 + 8) (by omega) hpc24 dec_1616
    (by rw [hx5_24, Nat.add_zero, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hta_w1.1 hta_w1.2.1 hta_w1.2.2 (by decide)
  have hx28_25v : s25.getReg .x28 = BitVec.ofInt 64 (fpHi FP_P D_r rem sj) := by
    rw [hx28_25, rdW_of_mem_eq hm24, hhi_w1]
  obtain ⟨s26, r26, hpc26, hm26, hx5_26, hr26⟩ := step_ld_ex (regions := regions) (s := s25)
    (idx := 1617) (addr := elay.sb + 240) (by omega) hpc25 dec_1617
    (by rw [(hr25 .x21 (by decide)).trans ((hr24 .x21 (by decide)).trans hregs23.hx21),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_26v : s26.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_26, rdW_of_mem_eq (hm25.trans hm24), hptrs23.heb]
  obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_ld_ex (regions := regions) (s := s26)
    (idx := 1618) (addr := elay.eb + 24) (by omega) hpc26 dec_1618
    (by rw [hx5_26v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx7_28, hr28⟩ := step_ld_ex (regions := regions) (s := s27)
    (idx := 1619) (addr := elay.eb + 80) (by omega) hpc27 dec_1619
    (by rw [(hr27 .x5 (by decide)).trans hx5_26v, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx29_29, hr29⟩ := step_slli3_nat_ex (idx := 1620) (rd := .x29)
    (by omega) hpc28 dec_1620 ((hr28 .x6 (by decide)).trans (by rw [hx6_27, rdW_of_mem_eq (hm26.trans (hm25.trans hm24)), hcur23])) (by omega) (by decide)
  obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_add_nat_ex (idx := 1621) (rd := .x7)
    (by omega) hpc29 dec_1621 ((hr29 .x7 (by decide)).trans (by rw [hx7_28, rdW_of_mem_eq (hm27.trans (hm26.trans (hm25.trans hm24))), hptrs23.hphi])) hx29_29 (by decide)
  obtain ⟨s31, r31, hpc31, hwr31, hfr31, hr31⟩ := step_sd_ex (regions := regions) (s := s30)
    (idx := 1622) (addr := elay.hiAddr r) (by omega) hpc30 dec_1622
    (by rw [hx7_30, sext12_zero, BitVec.add_zero]; rfl) hhi_w.1 hhi_w.2.1 hhi_w.2.2
  have hm30_23 : s30.mem = s23.mem := hm30.trans (hm29.trans (hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))))
  have hhi_31 : rdW s31 (elay.hiAddr r) = BitVec.ofInt 64 (fpHi FP_P D_r rem sj) := by
    rw [hwr31, (hr30 .x28 (by decide)).trans ((hr29 .x28 (by decide)).trans ((hr28 .x28 (by decide)).trans
      ((hr27 .x28 (by decide)).trans ((hr26 .x28 (by decide)).trans hx28_25v))))]
  have hregs31 : FPRegs elay.toFPLayout s31 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr31 reg).trans ((hr30 reg hne.2.2.1).trans ((hr29 reg hne.2.2.2.2).trans ((hr28 reg hne.2.2.1).trans
        ((hr27 reg hne.2.1).trans ((hr26 reg hne.1).trans ((hr25 reg hne.2.2.2.1).trans (hr24 reg hne.1)))))))) hregs23
  have hmem31_ex : MemExcept s s31 (fun addr => EnumScratchMod elay addr ∨ addr = elay.hiAddr r) :=
    (hmem23_ex.mono fun _ h => Or.inl h).trans fun addr ha hnot => by
      rw [hfr31 addr ha (by intro heq; apply hnot; exact Or.inr heq), rdW_of_mem_eq hm30_23]
  -- 1623..1646: bi_sub(T_A, T_SE, T_SF, 3); bi_sub(T_A, T_A, T_ONE, 3); LD x28, 8(T_A); SD x28, xArr[r]
  have htse_31 : getS s31 (elay.slot 14) 3 = -fpSj64 FP_P sj := by
    rw [show getS s31 (elay.slot 14) 3 = getS s23 (elay.slot 14) 3 from getS_congr fun w hw => by
          rw [hfr31 _ (by have := htse3_ok.lt_pow64; omega) (by
            simp only [EnumLayout.hiAddr, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega),
            rdW_of_mem_eq hm30_23],
        hmem23.getS_eq htse3_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hm22_17, htse_17]
  have htsf_31 : getS s31 (elay.slot 15) 3 = fpRad64 rem D_r := by
    rw [show getS s31 (elay.slot 15) 3 = getS s23 (elay.slot 15) 3 from getS_congr fun w hw => by
          rw [hfr31 _ (by have := htsf3_ok.lt_pow64; omega) (by
            simp only [EnumLayout.hiAddr, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega),
            rdW_of_mem_eq hm30_23],
        hmem23.getS_eq htsf3_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hm22_17, htsf_17]
  obtain ⟨s32, r32, hpc32, hm32, hx10_32, hr32⟩ := step_addi_nat_ex (idx := 1623) (rd := .x10) (off := 0)
    (by omega) hpc31 dec_1623 hregs31.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s33, r33, hpc33, hm33, hx11_33, hr33⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1624) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc32 ((hr32 .x18 (by decide)).trans hregs31.hx18) ((hr32 .x22 (by decide)).trans hregs31.hx22) dec_1624 dec_1625 dec_1626
  obtain ⟨s34, r34, hpc34, hm34, hx12_34, hr34⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1627) (slot := 15)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc33 ((hr33 .x18 (by decide)).trans ((hr32 .x18 (by decide)).trans hregs31.hx18))
    ((hr33 .x22 (by decide)).trans ((hr32 .x22 (by decide)).trans hregs31.hx22)) dec_1627 dec_1628 dec_1629
  obtain ⟨s35, r35, hpc35, hm35, hx13_35, hr35⟩ := step_li_nat_ex (idx := 1630) (rd := .x13) (rd_nat := 3)
    (by omega) hpc34 dec_1630 (by decide) (by decide) (by decide)
  obtain ⟨s36, r36, hpc36, hm36, hx1_36, hr36⟩ := step_jal_ex (regions := regions) (s := s35)
    (idx := 1631) (target := lbl_bi_sub) (by omega) hpc35 dec_1631
    (pc_jal_bwd (off := 2091232) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hm36_31 : s36.mem = s31.mem := hm36.trans (hm35.trans (hm34.trans (hm33.trans hm32)))
  obtain ⟨s37, r37, hpc37, hreg37, hmem37, hsub37⟩ := run_bi_sub hta3_ok htse3_ok.toRead htsf3_ok
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (Or.inr (Or.inl (by simp [FPLayout.slot]; omega)))
    (by decide) (by omega) hpc36 hx1_36
    (by rw [(hr36 .x10 (by decide)).trans ((hr35 .x10 (by decide)).trans ((hr34 .x10 (by decide)).trans ((hr33 .x10 (by decide)).trans hx10_32))), Nat.add_zero]; rfl)
    ((hr36 .x11 (by decide)).trans ((hr35 .x11 (by decide)).trans ((hr34 .x11 (by decide)).trans hx11_33)))
    ((hr36 .x12 (by decide)).trans ((hr35 .x12 (by decide)).trans hx12_34))
    ((hr36 .x13 (by decide)).trans hx13_35)
  have hta_37 : getS s37 (elay.slot 0) 3 = -fpSj64 FP_P sj - fpRad64 rem D_r := by
    have h1 := getS_sub_of_mod (by decide) hsub37
      (by rw [getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]; linarith)
      (by rw [getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]; linarith)
    rw [h1, getS_of_mem_eq hm36_31, htse_31, getS_of_mem_eq hm36_31, htsf_31]
  have hregs37 : FPRegs elay.toFPLayout s37 :=
    FPRegs.of_leaf hreg37 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr36 reg hne.2.2.2.2).trans ((hr35 reg hne.2.2.2.1).trans ((hr34 reg hne.2.2.1).trans
        ((hr33 reg hne.2.1).trans (hr32 reg hne.1))))) hregs31)
  have hmem37_ex : MemExcept s s37 (fun addr => EnumScratchMod elay addr ∨ addr = elay.hiAddr r) :=
    hmem31_ex.trans ((MemExcept.of_mem_eq hm36_31 _).trans ((MemExcept.of_memOnlyIn_range hmem37).mono fun addr ha =>
      Or.inl (Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))))
  -- 1632..1638: bi_sub(T_A, T_A, T_ONE, 3)
  obtain ⟨s38, r38, hpc38, hm38, hx10_38, hr38⟩ := step_addi_nat_ex (idx := 1632) (rd := .x10) (off := 0)
    (by omega) hpc37 dec_1632 hregs37.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s39, r39, hpc39, hm39, hx11_39, hr39⟩ := step_addi_nat_ex (idx := 1633) (rd := .x11) (off := 0)
    (by omega) hpc38 dec_1633 ((hr38 .x22 (by decide)).trans hregs37.hx22) (by decide) (by decide) (by decide)
  obtain ⟨s40, r40, hpc40, hm40, hx12_40, hr40⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1634) (slot := 20)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc39 ((hr39 .x18 (by decide)).trans ((hr38 .x18 (by decide)).trans hregs37.hx18))
    ((hr39 .x22 (by decide)).trans ((hr38 .x22 (by decide)).trans hregs37.hx22)) dec_1634 dec_1635 dec_1636
  obtain ⟨s41, r41, hpc41, hm41, hx13_41, hr41⟩ := step_li_nat_ex (idx := 1637) (rd := .x13) (rd_nat := 3)
    (by omega) hpc40 dec_1637 (by decide) (by decide) (by decide)
  obtain ⟨s42, r42, hpc42, hm42, hx1_42, hr42⟩ := step_jal_ex (regions := regions) (s := s41)
    (idx := 1638) (target := lbl_bi_sub) (by omega) hpc41 dec_1638
    (pc_jal_bwd (off := 2091204) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hm42_37 : s42.mem = s37.mem := hm42.trans (hm41.trans (hm40.trans (hm39.trans hm38)))
  obtain ⟨s43, r43, hpc43, hreg43, hmem43, hsub43⟩ := run_bi_sub hta3_ok hta3_ok.toRead htone3_ok
    (Or.inl rfl) (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by decide) (by omega) hpc42 hx1_42
    (by rw [(hr42 .x10 (by decide)).trans ((hr41 .x10 (by decide)).trans ((hr40 .x10 (by decide)).trans ((hr39 .x10 (by decide)).trans hx10_38))), Nat.add_zero]; rfl)
    (by rw [(hr42 .x11 (by decide)).trans ((hr41 .x11 (by decide)).trans ((hr40 .x11 (by decide)).trans hx11_39)), Nat.add_zero]; rfl)
    ((hr42 .x12 (by decide)).trans ((hr41 .x12 (by decide)).trans hx12_40))
    ((hr42 .x13 (by decide)).trans hx13_41)
  have htone3_42 : getS s42 (elay.slot 20) 3 = 1 := by
    have htone_37 : getS s37 (elay.slot 20) FP_L_W = 1 := by
      rw [hmem37_ex.getS_eq htone_ok.lt_pow64 (fun w hw h => by
        rcases h with h|h
        · unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega
        · simp only [EnumLayout.hiAddr, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at h hge_eb; omega), htone]
    have hU := getU_trunc_eq_of_getS_nonneg (s := s42) (ptr := elay.slot 20) (L := FP_L_W) (M := 3) (by omega)
      (by rw [getS_of_mem_eq hm42_37, htone_37]; omega) (by rw [getS_of_mem_eq hm42_37, htone_37]; norm_num)
    rw [getS_of_mem_eq hm42_37, htone_37] at hU
    unfold getS; rw [hU]; norm_num
  have hta_43 : getS s43 (elay.slot 0) 3 = -fpSj64 FP_P sj - fpRad64 rem D_r - 1 := by
    have h1 := getS_sub_of_mod (by decide) hsub43
      (by rw [getS_of_mem_eq hm42_37, hta_37, htone3_42]; linarith)
      (by rw [getS_of_mem_eq hm42_37, hta_37, htone3_42]; linarith)
    rw [h1, getS_of_mem_eq hm42_37, hta_37, htone3_42]
  have hlo_w1 : rdW s43 (elay.slot 0 + 8) = BitVec.ofInt 64 (fpLo FP_P D_r rem sj) := by
    have hb := ediv64_bounds (v := -fpSj64 FP_P sj - fpRad64 rem D_r - 1) (by linarith) (by linarith)
    have h1 := (rdW_word1_eq_ediv64 (s := s43) (ptr := elay.slot 0)
      (by rw [hta_43]; exact hb.1) (by rw [hta_43]; exact hb.2)).1
    rw [hta_43] at h1; exact h1
  have hregs43 : FPRegs elay.toFPLayout s43 :=
    FPRegs.of_leaf hreg43 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr42 reg hne.2.2.2.2).trans ((hr41 reg hne.2.2.2.1).trans ((hr40 reg hne.2.2.1).trans
        ((hr39 reg hne.2.1).trans (hr38 reg hne.1))))) hregs37)
  have hmem43_ex : MemExcept s s43 (fun addr => EnumScratchMod elay addr ∨ addr = elay.hiAddr r) :=
    hmem37_ex.trans ((MemExcept.of_mem_eq hm42_37 _).trans ((MemExcept.of_memOnlyIn_range hmem43).mono fun addr ha =>
      Or.inl (Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))))
  have hptrs43 : EnumPtrs elay a b s43 := enumPtrs_of_levelMod (r := r) (by omega) hptrs
    (hmem43_ex.mono fun addr h => by
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [EnumLayout.hiAddr] at h; omega, by simp [EnumLayout.hiAddr] at h; omega⟩)))))))
  have hcur43 : rdW s43 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem43_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.hiAddr, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), hcur]
  -- 1639..1646: load word 1 of T_A and store to xArr[r]
  obtain ⟨s44, r44, hpc44, hm44, hx5_44, hr44⟩ := step_addi_nat_ex (idx := 1639) (rd := .x5) (off := 0)
    (by omega) hpc43 dec_1639 hregs43.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s45, r45, hpc45, hm45, hx28_45, hr45⟩ := step_ld_ex (regions := regions) (s := s44)
    (idx := 1640) (addr := elay.slot 0 + 8) (by omega) hpc44 dec_1640
    (by rw [hx5_44, Nat.add_zero, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hta_w1.1 hta_w1.2.1 hta_w1.2.2 (by decide)
  have hx28_45v : s45.getReg .x28 = BitVec.ofInt 64 (fpLo FP_P D_r rem sj) := by
    rw [hx28_45, rdW_of_mem_eq hm44, hlo_w1]
  obtain ⟨s46, r46, hpc46, hm46, hx5_46, hr46⟩ := step_ld_ex (regions := regions) (s := s45)
    (idx := 1641) (addr := elay.sb + 240) (by omega) hpc45 dec_1641
    (by rw [(hr45 .x21 (by decide)).trans ((hr44 .x21 (by decide)).trans hregs43.hx21),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_46v : s46.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hx5_46, rdW_of_mem_eq (hm45.trans hm44), hptrs43.heb]
  obtain ⟨s47, r47, hpc47, hm47, hx6_47, hr47⟩ := step_ld_ex (regions := regions) (s := s46)
    (idx := 1642) (addr := elay.eb + 24) (by omega) hpc46 dec_1642
    (by rw [hx5_46v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s48, r48, hpc48, hm48, hx7_48, hr48⟩ := step_ld_ex (regions := regions) (s := s47)
    (idx := 1643) (addr := elay.eb + 64) (by omega) hpc47 dec_1643
    (by rw [(hr47 .x5 (by decide)).trans hx5_46v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s49, r49, hpc49, hm49, hx29_49, hr49⟩ := step_slli3_nat_ex (idx := 1644) (rd := .x29)
    (by omega) hpc48 dec_1644 ((hr48 .x6 (by decide)).trans (by rw [hx6_47, rdW_of_mem_eq (hm46.trans (hm45.trans hm44)), hcur43])) (by omega) (by decide)
  obtain ⟨s50, r50, hpc50, hm50, hx7_50, hr50⟩ := step_add_nat_ex (idx := 1645) (rd := .x7)
    (by omega) hpc49 dec_1645 ((hr49 .x7 (by decide)).trans (by rw [hx7_48, rdW_of_mem_eq (hm47.trans (hm46.trans (hm45.trans hm44))), hptrs43.hpx])) hx29_49 (by decide)
  obtain ⟨s51, r51, hpc51, hwr51, hfr51, hr51⟩ := step_sd_ex (regions := regions) (s := s50)
    (idx := 1646) (addr := elay.xAddr r) (by omega) hpc50 dec_1646
    (by rw [hx7_50, sext12_zero, BitVec.add_zero]; rfl) hxr_w.1 hxr_w.2.1 hxr_w.2.2
  have hm50_43 : s50.mem = s43.mem := hm50.trans (hm49.trans (hm48.trans (hm47.trans (hm46.trans (hm45.trans hm44)))))
  have hregs51 : FPRegs elay.toFPLayout s51 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr51 reg).trans ((hr50 reg hne.2.2.1).trans ((hr49 reg hne.2.2.2.2).trans ((hr48 reg hne.2.2.1).trans
        ((hr47 reg hne.2.1).trans ((hr46 reg hne.1).trans ((hr45 reg hne.2.2.2.1).trans (hr44 reg hne.1)))))))) hregs43
  have hmem51_ex : MemExcept s s51 (fun addr => EnumScratchMod elay addr ∨ addr = elay.hiAddr r ∨ addr = elay.xAddr r) :=
    (hmem43_ex.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)).trans fun addr ha hnot => by
      rw [hfr51 addr ha (by intro heq; apply hnot; exact Or.inr (Or.inr heq)), rdW_of_mem_eq hm50_43]
  have hhi_51 : rdW s51 (elay.hiAddr r) = BitVec.ofInt 64 (fpHi FP_P D_r rem sj) := by
    rw [hfr51 (elay.hiAddr r) (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (by
          simp only [EnumLayout.hiAddr, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xAddr]; omega),
        rdW_of_mem_eq hm50_43,
        hmem43 (elay.hiAddr r) (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (Or.inr (by
          simp only [EnumLayout.hiAddr, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)),
        rdW_of_mem_eq hm42_37,
        hmem37 (elay.hiAddr r) (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (Or.inr (by
          simp only [EnumLayout.hiAddr, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)),
        rdW_of_mem_eq hm36_31, hhi_31]
  have hxr_51 : rdW s51 (elay.xAddr r) = BitVec.ofInt 64 (fpLo FP_P D_r rem sj) := by
    rw [hwr51, (hr50 .x28 (by decide)).trans ((hr49 .x28 (by decide)).trans ((hr48 .x28 (by decide)).trans
      ((hr47 .x28 (by decide)).trans ((hr46 .x28 (by decide)).trans hx28_45v))))]
  have hrun_1 := (((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo
    (GuardedRunsLe.of_exact r8)).thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo ((GuardedRunsLe.of_exact r11).thenDo r12)
  have hrun_2 := ((((r13.thenDo r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo
    ((((((GuardedRunsLe.of_exact r18).thenDo r19).thenDo r20).thenDo (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23)
  have hrun_3 := (((((((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
    (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo
    (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)
  have hrun_4 := ((((((GuardedRunsLe.of_exact r32).thenDo r33).thenDo r34).thenDo (GuardedRunsLe.of_exact r35)).thenDo
    (GuardedRunsLe.of_exact r36)).thenDo r37).thenDo
    ((((((GuardedRunsLe.of_exact r38).thenDo (GuardedRunsLe.of_exact r39)).thenDo r40).thenDo (GuardedRunsLe.of_exact r41)).thenDo
      (GuardedRunsLe.of_exact r42)).thenDo r43)
  have hrun_5 := (((((((GuardedRunsLe.of_exact r44).thenDo (GuardedRunsLe.of_exact r45)).thenDo (GuardedRunsLe.of_exact r46)).thenDo
    (GuardedRunsLe.of_exact r47)).thenDo (GuardedRunsLe.of_exact r48)).thenDo (GuardedRunsLe.of_exact r49)).thenDo
    (GuardedRunsLe.of_exact r50)).thenDo (GuardedRunsLe.of_exact r51)
  have h340 : 340 ≤ cyEnFreshIv := by unfold cyEnFreshIv; omega
  have hrun_tail := (((hrun_1.thenDo hrun_2).thenDo hrun_3).thenDo hrun_4).thenDo hrun_5
  have hrun_tail' : GuardedRunsLe regions s1 s51 340 340 := hrun_tail.mono (by decide) (by decide)
  exact ⟨s51, (r1.thenDo hrun_tail').mono (by exact Nat.sub_add_cancel h340 |>.le) (by exact Nat.sub_add_cancel h340 |>.le),
    hpc51, hregs51, hmem51_ex, hhi_51, hxr_51⟩

end HermiteSVP.Gen

end _mod_Submission_GenFPEnumFreshIv

section _mod_Submission_GenFPEnumTry

/-!
# Verified `en_try` Step (`run_en_try_exit` 1647..1656 & `run_en_try_body` 1647..1772)

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`).
Computes `u = sj + x_r * 2^P`, `u2 = (u * u) / 2^P`, `term = (u2 * D[a + r]) / 2^P`,
`remArr[r] = remArr[r + 1] - term`, and dispatches cleanly to:
- `en_up (1812)` when `hi < x_r`,
- `en_next (1803)` when `remArr[r] ≤ 0`,
- `en_leaf (1773)` when `remArr[r] ≥ 1 ∧ r = 0`,
- `en_fresh (1425)` when `remArr[r] ≥ 1 ∧ r > 0`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def cyEnTryFail : Nat :=
  200 + (4 + 9 * FP_L_W) + (5 + 6 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS)) +
  2 * ((120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (4 + 9 * FP_L_W)) +
  (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)

def cyEnTryPass : Nat := cyEnTryFail + 40

private theorem mulsMod_to_enumScratch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a : Nat}
    (h : InRange a (elay.slot 16) (elay.slot 16 + 16 * FP_L_W) ∨ MulsHdr elay.sb a ∨
         InRange a (elay.tb + 9 * (8 * FP_L_W)) (elay.tb + 11 * (8 * FP_L_W))) :
    EnumScratchMod elay a := by
  unfold EnumScratchMod
  unfold MulsHdr at h
  unfold InRange at h ⊢
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|(h|h|h|h)|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- `en_try` exit (`1647..1656`): when `hi < xr`, jumps to `en_up (1812)` in `10` cycles with `sf.mem = s.mem`. -/
theorem run_en_try_exit {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi : Int} {s : State}
    (hr : r < FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63)
    (hgt : hi < xr)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (elay.hiAddr r) = BitVec.ofInt 64 hi) :
    ∃ sf : State, GuardedRunsLe regions s sf 10 10 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_up) ∧
      FPRegs elay.toFPLayout sf ∧
      sf.mem = s.mem := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have hxr_ok := elay.xArr_ok.toRead.word hr
  have hhi_ok := elay.hiArr_ok.toRead.word hr
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1647) (addr := elay.sb + 240) (by omega) hpc dec_1647
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1648) (addr := elay.eb + 24) (by omega) hpc1 dec_1648
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_slli3_nat_ex (idx := 1649) (rd := .x29)
    (by omega) hpc2 dec_1649 (by rw [hx6_2, rdW_of_mem_eq hm1, hcur]) (by omega) (by decide)
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 1650) (addr := elay.eb + 64) (by omega) hpc3 dec_1650
    (by rw [hx5_3, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 1651) (rd := .x7)
    (by omega) hpc4 dec_1651 (by rw [hx7_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpx])
    ((hr4 .x29 (by decide)).trans hx29_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1652) (addr := elay.xAddr r) (by omega) hpc5 dec_1652
    (by rw [hx7_5, sext12_zero, BitVec.add_zero]; rfl) hxr_ok.1 hxr_ok.2.1 hxr_ok.2.2 (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3))
  obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 1653) (addr := elay.eb + 80) (by omega) hpc6 dec_1653
    (by rw [hx5_6, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_add_nat_ex (idx := 1654) (rd := .x30)
    (by omega) hpc7 dec_1654 (by rw [hx30_7, rdW_of_mem_eq (hm6.trans hm5_s), hptrs.hphi])
    ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3)))) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1655) (addr := elay.hiAddr r) (by omega) hpc8 dec_1655
    (by rw [hx30_8, sext12_zero, BitVec.add_zero]; rfl) hhi_ok.1 hhi_ok.2.1 hhi_ok.2.2 (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
    (idx := 1656) (target := lbl_en_up) (by omega) hpc9 dec_1656
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]
        rw [hx30_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hm5_s))), hhi_mem,
            (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans (by rw [hx28_6, rdW_of_mem_eq hm5_s, hxr_mem]))),
            bv64_ofInt_slt_iff hhi_lo hhi_hi hxr_lo hxr_hi, decide_eq_true hgt]; simp only [ite_true, hpc9]
        exact congrArg s9.setPC (pc_branch_fwd (idx := 1656) (off := 624) (target := 1812) (by decide) (by omega)))
  have hregs10 : FPRegs elay.toFPLayout s10 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 reg).trans ((hr9 reg hne.2.2.2.2.2).trans ((hr8 reg hne.2.2.2.2.2).trans ((hr7 reg hne.2.2.2.2.2).trans
        ((hr6 reg hne.2.2.2.1).trans ((hr5 reg hne.2.2.1).trans ((hr4 reg hne.2.2.1).trans ((hr3 reg hne.2.2.2.2.1).trans
          ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))))))) hregs
  have hrun := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
  exact ⟨s10, hrun.mono le_rfl le_rfl, hpc10, hregs10, hm10.trans hm9_s⟩

/-- Opaque shorthands so `omega` never unfolds `(2 : Int) ^ FP_P` (`2^256`) in local hypotheses. -/
private def fpU (sj xr : Int) : Int := sj + xr * (2 : Int) ^ FP_P
private def fpU2 (sj xr : Int) : Int := (fpU sj xr * fpU sj xr) / (2 : Int) ^ FP_P

/-- Opaque bundle for `2 ^ (64 * FP_L_W - 1)` bounds so `omega` never scans giant powers of 2. -/
structure TryArithBounds (sj xr D_r rem : Int) : Prop where
  hu_bnd : |sj + xr * (2 : Int) ^ FP_P| < 2 ^ (64 * FP_L_W - 1)
  hu2_bnd : ((sj + xr * (2 : Int) ^ FP_P) * (sj + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P < 2 ^ (64 * FP_L_W - 1)
  hterm_bnd : fpTerm FP_P D_r sj xr < 2 ^ (64 * FP_L_W - 1)
  hrem_lo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ rem - fpTerm FP_P D_r sj xr
  hrem_hi : rem - fpTerm FP_P D_r sj xr < 2 ^ (64 * FP_L_W - 1)

/-- Part 1a of `en_try` body (`1647..1686`): when `xr ≤ hi`, computes `T_SE = sj + xr * 2^P`. -/
private theorem run_en_try_u {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    {xr hi sj D_r rem : Int} {s : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hPW_pos : 0 < FP_P_WORDS) (hPW_lt : FP_P_WORDS < FP_L_W) (hP_eq : FP_P = 64 * FP_P_WORDS)
    (hLW_lt : FP_L_W < 2 ^ 59)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63)
    (hle : xr ≤ hi)
    (hbnd : TryArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (elay.hiAddr r) = BitVec.ofInt 64 hi)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (75 + (4 + 9 * FP_L_W) + (5 + 6 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS)))
        (75 + (4 + 9 * FP_L_W) + (5 + 6 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1687) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 14) FP_L_W = fpU sj xr := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have hxr_ok := elay.xArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have hhi_ok := elay.hiArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have htsf_ok : BufOk regions (elay.slot 15) FP_L_W true := by
    simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hLW_pos : 0 < FP_L_W := by omega
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  -- 1647..1656: BLT not taken (xr <= hi)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1647) (addr := elay.sb + 240) (by omega) hpc dec_1647
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1648) (addr := elay.eb + 24) (by omega) hpc1 dec_1648
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_2, rdW_of_mem_eq hm1, hcur]
  obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_slli3_nat_ex (idx := 1649) (rd := .x29)
    (by omega) hpc2 dec_1649 hx6_2v (by omega) (by decide)
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v)
  have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 r := (hr3 .x6 (by decide)).trans hx6_2v
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 1650) (addr := elay.eb + 64) (by omega) hpc3 dec_1650
    (by rw [hx5_3, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 1651) (rd := .x7)
    (by omega) hpc4 dec_1651 (by rw [hx7_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpx])
    ((hr4 .x29 (by decide)).trans hx29_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
    (idx := 1652) (addr := elay.xAddr r) (by omega) hpc5 dec_1652
    (by rw [hx7_5, sext12_zero, BitVec.add_zero]; rfl) hxr_ok.1 hxr_ok.2.1 hxr_ok.2.2 (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3))
  obtain ⟨s7, r7, hpc7, hm7, hx30_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 1653) (addr := elay.eb + 80) (by omega) hpc6 dec_1653
    (by rw [hx5_6, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx30_8, hr8⟩ := step_add_nat_ex (idx := 1654) (rd := .x30)
    (by omega) hpc7 dec_1654 (by rw [hx30_7, rdW_of_mem_eq (hm6.trans hm5_s), hptrs.hphi])
    ((hr7 .x29 (by decide)).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans hx29_3)))) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx30_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1655) (addr := elay.hiAddr r) (by omega) hpc8 dec_1655
    (by rw [hx30_8, sext12_zero, BitVec.add_zero]; rfl) hhi_ok.1 hhi_ok.2.1 hhi_ok.2.2 (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5_s)))
  obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_br_ex (regions := regions) (s := s9)
    (idx := 1656) (target := 1657) (by omega) hpc9 dec_1656
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
    (by dsimp only [execInstrBr]
        rw [hx30_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans hm5_s))), hhi_mem,
            (hr9 .x28 (by decide)).trans ((hr8 .x28 (by decide)).trans ((hr7 .x28 (by decide)).trans (by rw [hx28_6, rdW_of_mem_eq hm5_s, hxr_mem]))),
            bv64_ofInt_slt_iff hhi_lo hhi_hi hxr_lo hxr_hi, decide_eq_false (by omega)]
        simp only [Bool.false_eq_true, ite_false, hpc9]; exact congrArg s9.setPC (pc_add4 1656))
  have hm10_s : s10.mem = s.mem := hm10.trans hm9_s
  have hregs10 : FPRegs elay.toFPLayout s10 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 reg).trans ((hr9 reg hne.2.2.2.2.2).trans ((hr8 reg hne.2.2.2.2.2).trans ((hr7 reg hne.2.2.2.2.2).trans
        ((hr6 reg hne.2.2.2.1).trans ((hr5 reg hne.2.2.1).trans ((hr4 reg hne.2.2.1).trans ((hr3 reg hne.2.2.2.2.1).trans
          ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))))))) hregs
  have hx5_10 : s10.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr10 .x5).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans hx5_6)))
  have hx6_10 : s10.getReg .x6 = BitVec.ofNat 64 r :=
    (hr10 .x6).trans ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans
      ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3))))))
  -- 1657..1664: bi_copy(T_SE, sjArr[r], L_W)
  obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ := step_mul_nat_ex (idx := 1657) (rd := .x7)
    (by omega) hpc10 dec_1657 hx6_10 hregs10.hx18 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11)
    (idx := 1658) (addr := elay.eb + 120) (by omega) hpc11 dec_1658
    (by rw [(hr11 .x5 (by decide)).trans hx5_10, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx11_13, hr13⟩ := step_add_nat_ex (idx := 1659) (rd := .x11)
    (by omega) hpc12 dec_1659 (by rw [hx11_12, rdW_of_mem_eq (hm11.trans hm10_s), hptrs.hpsj])
    ((hr12 .x7 (by decide)).trans hx7_11) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx10_14, hr14⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1660) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc13 ((hr13 .x18 (by decide)).trans ((hr12 .x18 (by decide)).trans ((hr11 .x18 (by decide)).trans hregs10.hx18)))
    ((hr13 .x22 (by decide)).trans ((hr12 .x22 (by decide)).trans ((hr11 .x22 (by decide)).trans hregs10.hx22))) dec_1660 dec_1661 dec_1662
  obtain ⟨s15, r15, hpc15, hm15, hx12_15, hr15⟩ := step_addi_nat_ex (idx := 1663) (rd := .x12) (off := 0)
    (by omega) hpc14 dec_1663 ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans hregs10.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
    (idx := 1664) (target := lbl_bi_copy) (by omega) hpc15 dec_1664
    (pc_jal_bwd (off := 2090892) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm16_s : s16.mem = s.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10_s)))))
  obtain ⟨s17, r17, hpc17, hreg17, hmem17, hcp17⟩ := run_bi_copy htse_ok hsj_ok.toRead
    (Or.inr (Or.inl (by
      simp only [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase,
        FPLayout.slot] at hge_eb ⊢; omega)))
    (by omega) (by omega) hpc16 hx1_16
    ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans hx10_14))
    ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans hx11_13)))
    (by rw [(hr16 .x12 (by decide)).trans hx12_15, Nat.add_zero])
  have htse_17 : getS s17 (elay.slot 14) FP_L_W = sj := by
    rw [hcp17.2, getS_of_mem_eq hm16_s, hsj_mem]
  have hmem17_ex : MemExcept s s17 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm16_s _).trans ((MemExcept.of_memOnlyIn_range hmem17).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
  have hregs17 : FPRegs elay.toFPLayout s17 :=
    FPRegs.of_leaf hreg17 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr16 reg hne.2.2.2.2).trans ((hr15 reg hne.2.2.2.1).trans ((hr14 reg hne.2.1).trans
        ((hr13 reg hne.2.2.1).trans ((hr12 reg hne.2.2.1).trans (hr11 reg hne.1)))))) hregs10)
  have hptrs17 : EnumPtrs elay a b s17 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem17_ex.mono fun _ h => Or.inl h)
  -- 1665..1675: bi_set_i64(T_SF, xArr[r], L_W - P_words)
  have hcur17 : rdW s17 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem17_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hxr17 : rdW s17 (elay.xAddr r) = BitVec.ofInt 64 xr := by
    rw [hmem17_ex (elay.xAddr r) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega), hxr_mem]
  obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
    (idx := 1665) (addr := elay.sb + 240) (by omega) hpc17 dec_1665
    (by rw [hregs17.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_18v : s18.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_18.trans hptrs17.heb
  obtain ⟨s19, r19, hpc19, hm19, hx6_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
    (idx := 1666) (addr := elay.eb + 24) (by omega) hpc18 dec_1666
    (by rw [hx5_18v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx29_20, hr20⟩ := step_slli3_nat_ex (idx := 1667) (rd := .x29)
    (by omega) hpc19 dec_1667 (by rw [hx6_19, rdW_of_mem_eq hm18, hcur17]) (by omega) (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_ld_ex (regions := regions) (s := s20)
    (idx := 1668) (addr := elay.eb + 64) (by omega) hpc20 dec_1668
    (by rw [(hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans hx5_18v),
            show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx7_22, hr22⟩ := step_add_nat_ex (idx := 1669) (rd := .x7)
    (by omega) hpc21 dec_1669 (by rw [hx7_21, rdW_of_mem_eq (hm20.trans (hm19.trans hm18)), hptrs17.hpx])
    ((hr21 .x29 (by decide)).trans hx29_20) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx11_23, hr23⟩ := step_ld_ex (regions := regions) (s := s22)
    (idx := 1670) (addr := elay.xAddr r) (by omega) hpc22 dec_1670
    (by rw [hx7_22, sext12_zero, BitVec.add_zero]; rfl) hxr_ok.1 hxr_ok.2.1 hxr_ok.2.2 (by decide)
  have hm23_17 : s23.mem = s17.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18))))
  have hregs23 : FPRegs elay.toFPLayout s23 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr23 reg hne.2.2.2.1).trans ((hr22 reg hne.2.2.1).trans ((hr21 reg hne.2.2.1).trans
        ((hr20 reg hne.2.2.2.2).trans ((hr19 reg hne.2.1).trans (hr18 reg hne.1)))))) hregs17
  obtain ⟨s24, r24, hpc24, hm24, hx10_24, hr24⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1671) (slot := 15)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc23 hregs23.hx18 hregs23.hx22 dec_1671 dec_1672 dec_1673
  obtain ⟨s25, r25, hpc25, hm25, hx12_25, hr25⟩ := step_li_nat_ex (idx := 1674) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
    (by omega) hpc24 dec_1674 (by decide) (by decide) (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx1_26, hr26⟩ := step_jal_ex (regions := regions) (s := s25)
    (idx := 1675) (target := lbl_bi_set_i64) (by omega) hpc25 dec_1675
    (pc_jal_bwd (off := 2090888) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64])) (by decide)
  have hm26_17 : s26.mem = s17.mem := hm26.trans (hm25.trans (hm24.trans hm23_17))
  have htsf_hi_ok : BufOk regions (elay.slot 15) (FP_L_W - FP_P_WORDS) true :=
    htsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)
  obtain ⟨s27, r27, hpc27, hreg27, hmem27, hset27⟩ := run_bi_set_i64 htsf_hi_ok (by omega) (by omega) (by omega) hpc26 hx1_26
    ((hr26 .x10 (by decide)).trans ((hr25 .x10 (by decide)).trans hx10_24))
    ((hr26 .x11 (by decide)).trans ((hr25 .x11 (by decide)).trans ((hr24 .x11 (by decide)).trans (by rw [hx11_23, rdW_of_mem_eq (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18)))), hxr17]))))
    ((hr26 .x12 (by decide)).trans hx12_25)
  have htsf_27 : getS s27 (elay.slot 15) (FP_L_W - FP_P_WORDS) = xr := by
    rw [hset27, bv64_toInt_ofInt hxr_lo hxr_hi]
  have hregs27 : FPRegs elay.toFPLayout s27 :=
    FPRegs.of_leaf hreg27 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr26 reg hne.2.2).trans ((hr25 reg hne.2.1).trans (hr24 reg hne.1))) hregs23)
  -- 1676..1686: bi_add(T_SE + 8*P_words, T_SE + 8*P_words, T_SF, L_W - P_words) -> T_SE = u
  obtain ⟨s28, r28, hpc28, hm28, hx10_28, hr28⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1676) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc27 hregs27.hx18 hregs27.hx22 dec_1676 dec_1677 dec_1678
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_li_nat_ex (idx := 1679) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc28 dec_1679 (by decide) (by decide) (by decide)
  obtain ⟨s30, r30, hpc30, hm30, hx10_30, hr30⟩ := step_add_nat_ex (idx := 1680) (rd := .x10)
    (by omega) hpc29 dec_1680 ((hr29 .x10 (by decide)).trans hx10_28) hx7_29 (by decide)
  obtain ⟨s31, r31, hpc31, hm31, hx11_31, hr31⟩ := step_addi_nat_ex (idx := 1681) (rd := .x11) (off := 0)
    (by omega) hpc30 dec_1681 hx10_30 (by decide) (by decide) (by decide)
  have hregs31 : FPRegs elay.toFPLayout s31 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr31 reg hne.2.2).trans ((hr30 reg hne.2.1).trans ((hr29 reg hne.1).trans (hr28 reg hne.2.1)))) hregs27
  obtain ⟨s32, r32, hpc32, hm32, hx12_32, hr32⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1682) (slot := 15)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc31 hregs31.hx18 hregs31.hx22 dec_1682 dec_1683 dec_1684
  obtain ⟨s33, r33, hpc33, hm33, hx13_33, hr33⟩ := step_li_nat_ex (idx := 1685) (rd := .x13) (rd_nat := FP_L_W - FP_P_WORDS)
    (by omega) hpc32 dec_1685 (by decide) (by decide) (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx1_34, hr34⟩ := step_jal_ex (regions := regions) (s := s33)
    (idx := 1686) (target := lbl_bi_add) (by omega) hpc33 dec_1686
    (pc_jal_bwd (off := 2090940) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm34_27 : s34.mem = s27.mem := hm34.trans (hm33.trans (hm32.trans (hm31.trans (hm30.trans (hm29.trans hm28)))))
  have htse_hi_ok : BufOk regions (elay.slot 14 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
    htse_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
  obtain ⟨s35, r35, hpc35, hreg35, hmem35, hadd35⟩ := run_bi_add htse_hi_ok htse_hi_ok.toRead htsf_hi_ok.toRead
    (Or.inl rfl) (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by omega) (by omega) hpc34 hx1_34
    ((hr34 .x10 (by decide)).trans ((hr33 .x10 (by decide)).trans ((hr32 .x10 (by decide)).trans ((hr31 .x10 (by decide)).trans hx10_30))))
    (by rw [(hr34 .x11 (by decide)).trans ((hr33 .x11 (by decide)).trans ((hr32 .x11 (by decide)).trans hx11_31)), Nat.add_zero])
    ((hr34 .x12 (by decide)).trans ((hr33 .x12 (by decide)).trans hx12_32))
    ((hr34 .x13 (by decide)).trans hx13_33)
  have htse_34 : getS s34 (elay.slot 14) FP_L_W = sj := by
    rw [getS_of_mem_eq hm34_27, hmem27.getS_eq htse_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hm26_17, htse_17]
  have htse_35 : getS s35 (elay.slot 14) FP_L_W = fpU sj xr := by
    have h1 := getS_add_high_limbs (s := s34) (s' := s35) (ptr := elay.slot 14) (pb := elay.slot 15)
      (P_words := FP_P_WORDS) (L := FP_L_W) hPW_lt
      (fun j hj => hmem35 _ (by have := htse_ok.lt_pow64; omega) (Or.inl (by omega)))
      hadd35
      (by rw [htse_34, getS_of_mem_eq hm34_27, htsf_27, ← hP_eq]; exact (abs_lt.mp hbnd.hu_bnd).1.le)
      (by rw [htse_34, getS_of_mem_eq hm34_27, htsf_27, ← hP_eq]; exact (abs_lt.mp hbnd.hu_bnd).2)
    rw [h1, htse_34, getS_of_mem_eq hm34_27, htsf_27, ← hP_eq]; rfl
  have hregs35 : FPRegs elay.toFPLayout s35 :=
    FPRegs.of_leaf hreg35 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr34 reg hne.2.2).trans ((hr33 reg hne.2.1).trans (hr32 reg hne.1))) hregs31)
  have hmem35_ex : MemExcept s s35 (EnumScratchMod elay) :=
    (hmem17_ex.trans ((MemExcept.of_mem_eq hm26_17 _).trans ((MemExcept.of_memOnlyIn_range hmem27).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))).trans
      ((MemExcept.of_mem_eq hm34_27 _).trans ((MemExcept.of_memOnlyIn_range hmem35).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hrun_1 := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
  have hrun_2 := ((((((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
    r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17
  have hrun_3 := (((((((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
    (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
    r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo r27
  have hrun_4 := (((((((r28.thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
    r32).thenDo (GuardedRunsLe.of_exact r33)).thenDo (GuardedRunsLe.of_exact r34)).thenDo r35)
  exact ⟨s35, (((hrun_1.thenDo hrun_2).thenDo hrun_3).thenDo hrun_4).mono
    (by omega) (by omega),
    hpc35, hregs35, hmem35_ex, htse_35⟩

/-- Part 1 of `en_try` body (`1647..1742`): when `xr ≤ hi`, computes `remArr[r] = rem - fpTerm P D_r sj xr`! -/
private theorem run_en_try_rem {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat}
    {xr hi sj rem D_r : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hPW_pos : 0 < FP_P_WORDS) (hPW_lt : FP_P_WORDS < FP_L_W) (hP_eq : FP_P = 64 * FP_P_WORDS)
    (hLW_lt : FP_L_W < 2 ^ 59)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63)
    (hle : xr ≤ hi) (hDr_pos : 0 < D_r)
    (hbnd : TryArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (elay.hiAddr r) = BitVec.ofInt 64 hi)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEnTryFail - (14 + 10 * FP_L_W) - 15) (cyEnTryFail - (14 + 10 * FP_L_W) - 15) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1743) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
      getS sf (elay.remAddr r) FP_L_W = rem - fpTerm FP_P D_r sj xr := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have htg_ok := elay.slot_ok (idx := 16) (w := 2) (by decide)
  have hsa_ok : BufOk regions (elay.slot 9) FP_L_W true := by
    simpa using elay.slot_ok (idx := 9) (w := 1) (by decide)
  have hsb_ok : BufOk regions (elay.slot 10) FP_L_W true := by
    simpa using elay.slot_ok (idx := 10) (w := 1) (by decide)
  have hremr_ok := elay.remAddr_ok (r := r) (by omega)
  have hremr1_ok := elay.remAddr_ok (r := r + 1) (by omega)
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hLW_pos : 0 < FP_L_W := by omega
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s35, hrun_u, hpc35, hregs35, hmem35_ex, htse_35⟩ := run_en_try_u elay hrq hq_le hmax_lt
    hPW_pos hPW_lt hP_eq hLW_lt hxr_lo hxr_hi hhi_lo hhi_hi hle hbnd hpc hregs hptrs hcur hxr_mem hhi_mem hsj_mem
  -- 1687..1707: bi_mul_s(T_G, T_SE, T_SE, L_W); bi_copy(T_SE, T_G + 8*P_words, L_W) -> T_SE = u2
  obtain ⟨s36, r36, hpc36, hm36, hx10_36, hr36⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1687) (slot := 16)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc35 hregs35.hx18 hregs35.hx22 dec_1687 dec_1688 dec_1689
  obtain ⟨s37, r37, hpc37, hm37, hx11_37, hr37⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1690) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc36 ((hr36 .x18 (by decide)).trans hregs35.hx18) ((hr36 .x22 (by decide)).trans hregs35.hx22) dec_1690 dec_1691 dec_1692
  obtain ⟨s38, r38, hpc38, hm38, hx12_38, hr38⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1693) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc37 ((hr37 .x18 (by decide)).trans ((hr36 .x18 (by decide)).trans hregs35.hx18))
    ((hr37 .x22 (by decide)).trans ((hr36 .x22 (by decide)).trans hregs35.hx22)) dec_1693 dec_1694 dec_1695
  obtain ⟨s39, r39, hpc39, hm39, hx13_39, hr39⟩ := step_addi_nat_ex (idx := 1696) (rd := .x13) (off := 0)
    (by omega) hpc38 dec_1696
    ((hr38 .x9 (by decide)).trans ((hr37 .x9 (by decide)).trans ((hr36 .x9 (by decide)).trans hregs35.hx9)))
    (by decide) (by decide) (by decide)
  obtain ⟨s40, r40, hpc40, hm40, hx1_40, hr40⟩ := step_jal_ex (regions := regions) (s := s39)
    (idx := 1697) (target := lbl_bi_mul_s) (by omega) hpc39 dec_1697
    (pc_jal_bwd (off := 2091440) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hm40_35 : s40.mem = s35.mem := hm40.trans (hm39.trans (hm38.trans (hm37.trans hm36)))
  have hregs40 : FPRegs elay.toFPLayout s40 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr40 reg hne.2.2.2.2).trans ((hr39 reg hne.2.2.2.1).trans ((hr38 reg hne.2.2.1).trans
        ((hr37 reg hne.2.1).trans (hr36 reg hne.1))))) hregs35
  obtain ⟨s41, r41, hpc41, hreg41, hmem41, hmul41⟩ := run_bi_mul_s htg_ok htse_ok.toRead htse_ok.toRead
    hsa_ok hsb_ok elay.hdr_ok hLW_pos hLW_lt (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega)) (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    hpc40 hx1_40
    ((hr40 .x10 (by decide)).trans ((hr39 .x10 (by decide)).trans ((hr38 .x10 (by decide)).trans ((hr37 .x10 (by decide)).trans hx10_36))))
    ((hr40 .x11 (by decide)).trans ((hr39 .x11 (by decide)).trans ((hr38 .x11 (by decide)).trans hx11_37)))
    ((hr40 .x12 (by decide)).trans ((hr39 .x12 (by decide)).trans hx12_38))
    (by rw [(hr40 .x13 (by decide)).trans hx13_39, Nat.add_zero])
    hregs40.hx18 hregs40.hx21 hregs40.hx22
  have hregs41 : FPRegs elay.toFPLayout s41 := FPRegs.of_calleeSaved hreg41 hregs40
  have htg_41 : getS s41 (elay.slot 16) (2 * FP_L_W) = fpU sj xr * fpU sj xr := by
    rw [hmul41, getS_of_mem_eq hm40_35, htse_35]
  -- 1698..1707: bi_copy(T_SE, T_G + 8*P_words, L_W)
  obtain ⟨s42, r42, hpc42, hm42, hx10_42, hr42⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1698) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc41 hregs41.hx18 hregs41.hx22 dec_1698 dec_1699 dec_1700
  obtain ⟨s43, r43, hpc43, hm43, hx11_43, hr43⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1701) (slot := 16)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc42 ((hr42 .x18 (by decide)).trans hregs41.hx18) ((hr42 .x22 (by decide)).trans hregs41.hx22) dec_1701 dec_1702 dec_1703
  obtain ⟨s44, r44, hpc44, hm44, hx7_44, hr44⟩ := step_li_nat_ex (idx := 1704) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc43 dec_1704 (by decide) (by decide) (by decide)
  obtain ⟨s45, r45, hpc45, hm45, hx11_45, hr45⟩ := step_add_nat_ex (idx := 1705) (rd := .x11)
    (by omega) hpc44 dec_1705 ((hr44 .x11 (by decide)).trans hx11_43) hx7_44 (by decide)
  obtain ⟨s46, r46, hpc46, hm46, hx12_46, hr46⟩ := step_addi_nat_ex (idx := 1706) (rd := .x12) (off := 0)
    (by omega) hpc45 dec_1706
    ((hr45 .x9 (by decide)).trans ((hr44 .x9 (by decide)).trans ((hr43 .x9 (by decide)).trans ((hr42 .x9 (by decide)).trans hregs41.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s47, r47, hpc47, hm47, hx1_47, hr47⟩ := step_jal_ex (regions := regions) (s := s46)
    (idx := 1707) (target := lbl_bi_copy) (by omega) hpc46 dec_1707
    (pc_jal_bwd (off := 2090720) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm47_41 : s47.mem = s41.mem := hm47.trans (hm46.trans (hm45.trans (hm44.trans (hm43.trans hm42))))
  have htg_sh_ok : BufOk regions (elay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
    (htg_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)).toRead
  obtain ⟨s48, r48, hpc48, hreg48, hmem48, hcp48⟩ := run_bi_copy htse_ok htg_sh_ok
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by omega) (by omega) hpc47 hx1_47
    ((hr47 .x10 (by decide)).trans ((hr46 .x10 (by decide)).trans ((hr45 .x10 (by decide)).trans ((hr44 .x10 (by decide)).trans ((hr43 .x10 (by decide)).trans hx10_42)))))
    ((hr47 .x11 (by decide)).trans ((hr46 .x11 (by decide)).trans hx11_45))
    (by rw [(hr47 .x12 (by decide)).trans hx12_46, Nat.add_zero])
  have htse_48 : getS s48 (elay.slot 14) FP_L_W = fpU2 sj xr := by
    have hu2_nn : 0 ≤ fpU2 sj xr :=
      Int.ediv_nonneg (mul_self_nonneg _) (pow_nonneg (by decide : (0 : Int) ≤ 2) _)
    have h1 := getS_slice_ediv (s := s47) (s' := s48) (dst := elay.slot 14) (src := elay.slot 16)
      (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W) hLW_pos (by omega) (rdW_eq_of_getU_eq hcp48.1)
      (by rw [getS_of_mem_eq hm47_41, htg_41, ← hP_eq]
          exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide : (0 : Int) ≤ 2) _)) hu2_nn)
      (by rw [getS_of_mem_eq hm47_41, htg_41, ← hP_eq]; exact hbnd.hu2_bnd)
    rw [h1, getS_of_mem_eq hm47_41, htg_41, ← hP_eq]; rfl
  have hregs48 : FPRegs elay.toFPLayout s48 :=
    FPRegs.of_leaf hreg48 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr47 reg hne.2.2.2.2).trans ((hr46 reg hne.2.2.2.1).trans ((hr45 reg hne.2.2.1).trans
        ((hr44 reg hne.1).trans ((hr43 reg hne.2.2.1).trans (hr42 reg hne.2.1)))))) hregs41)
  have hmem48_ex : MemExcept s s48 (EnumScratchMod elay) :=
    (hmem35_ex.trans ((MemExcept.of_mem_eq hm40_35 _).trans (hmem41.mono fun _ h => mulsMod_to_enumScratch elay h))).trans
      ((MemExcept.of_mem_eq hm47_41 _).trans ((MemExcept.of_memOnlyIn_range hmem48).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hptrs48 : EnumPtrs elay a b s48 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem48_ex.mono fun _ h => Or.inl h)
  have hcur48 : rdW s48 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem48_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hDr_48 : getS s48 (elay.dAddr (a + r)) FP_L_W = D_r := by
    rw [hmem48_ex.getS_eq hd_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      simp only [FPLayout.dAddr, FPLayout.tb, FPLayout.slot] at h hge_d; rcases h with h|h|h|h <;> omega), hDr_mem]
  -- 1708..1731: bi_mul_s(T_G, T_SE, D[a + r], L_W); bi_copy(T_SE, T_G + 8*P_words, L_W) -> T_SE = fpTerm
  obtain ⟨s49, r49, hpc49, hm49, hx5_49, hr49⟩ := step_ld_ex (regions := regions) (s := s48)
    (idx := 1708) (addr := elay.sb + 240) (by omega) hpc48 dec_1708
    (by rw [hregs48.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_49v : s49.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_49.trans hptrs48.heb
  obtain ⟨s50, r50, hpc50, hm50, hx6_50, hr50⟩ := step_ld_ex (regions := regions) (s := s49)
    (idx := 1709) (addr := elay.eb + 8) (by omega) hpc49 dec_1709
    (by rw [hx5_49v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s51, r51, hpc51, hm51, hx7_51, hr51⟩ := step_ld_ex (regions := regions) (s := s50)
    (idx := 1710) (addr := elay.eb + 24) (by omega) hpc50 dec_1710
    (by rw [(hr50 .x5 (by decide)).trans hx5_49v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s52, r52, hpc52, hm52, hx6_52, hr52⟩ := step_add_nat_ex (idx := 1711) (rd := .x6)
    (by omega) hpc51 dec_1711
    ((hr51 .x6 (by decide)).trans (by rw [hx6_50, rdW_of_mem_eq hm49, hptrs48.ha]))
    (by rw [hx7_51, rdW_of_mem_eq (hm50.trans hm49), hcur48]) (by decide)
  obtain ⟨s53, r53, hpc53, hm53, hx6_53, hr53⟩ := step_mul_nat_ex (idx := 1712) (rd := .x6)
    (by omega) hpc52 dec_1712 hx6_52
    ((hr52 .x18 (by decide)).trans ((hr51 .x18 (by decide)).trans ((hr50 .x18 (by decide)).trans ((hr49 .x18 (by decide)).trans hregs48.hx18)))) (by decide)
  have hregs53 : FPRegs elay.toFPLayout s53 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr53 reg hne.2.1).trans ((hr52 reg hne.2.1).trans ((hr51 reg hne.2.2).trans
        ((hr50 reg hne.2.1).trans (hr49 reg hne.1))))) hregs48
  obtain ⟨s54, r54, hpc54, hm54, hx12_54, hr54⟩ := step_add_nat_ex (idx := 1713) (rd := .x12)
    (by omega) hpc53 dec_1713 hregs53.hx23 hx6_53 (by decide)
  obtain ⟨s55, r55, hpc55, hm55, hx10_55, hr55⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1714) (slot := 16)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc54 ((hr54 .x18 (by decide)).trans hregs53.hx18) ((hr54 .x22 (by decide)).trans hregs53.hx22) dec_1714 dec_1715 dec_1716
  obtain ⟨s56, r56, hpc56, hm56, hx11_56, hr56⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1717) (slot := 14)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc55 ((hr55 .x18 (by decide)).trans ((hr54 .x18 (by decide)).trans hregs53.hx18))
    ((hr55 .x22 (by decide)).trans ((hr54 .x22 (by decide)).trans hregs53.hx22)) dec_1717 dec_1718 dec_1719
  obtain ⟨s57, r57, hpc57, hm57, hx13_57, hr57⟩ := step_addi_nat_ex (idx := 1720) (rd := .x13) (off := 0)
    (by omega) hpc56 dec_1720
    ((hr56 .x9 (by decide)).trans ((hr55 .x9 (by decide)).trans ((hr54 .x9 (by decide)).trans hregs53.hx9)))
    (by decide) (by decide) (by decide)
  obtain ⟨s58, r58, hpc58, hm58, hx1_58, hr58⟩ := step_jal_ex (regions := regions) (s := s57)
    (idx := 1721) (target := lbl_bi_mul_s) (by omega) hpc57 dec_1721
    (pc_jal_bwd (off := 2091344) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_s])) (by decide)
  have hm58_48 : s58.mem = s48.mem :=
    hm58.trans (hm57.trans (hm56.trans (hm55.trans (hm54.trans (hm53.trans (hm52.trans (hm51.trans (hm50.trans hm49))))))))
  have hregs58 : FPRegs elay.toFPLayout s58 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr58 reg hne.2.2.2.2).trans ((hr57 reg hne.2.2.2.1).trans ((hr56 reg hne.2.1).trans
        ((hr55 reg hne.1).trans (hr54 reg hne.2.2.1))))) hregs53
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr (a + r) := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s59, r59, hpc59, hreg59, hmem59, hmul59⟩ := run_bi_mul_s htg_ok htse_ok.toRead hd_ok.toRead
    hsa_ok hsb_ok elay.hdr_ok hLW_pos hLW_lt (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega)) (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega)) (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb] at hge_d ⊢; omega))
    hpc58 hx1_58
    ((hr58 .x10 (by decide)).trans ((hr57 .x10 (by decide)).trans ((hr56 .x10 (by decide)).trans hx10_55)))
    ((hr58 .x11 (by decide)).trans ((hr57 .x11 (by decide)).trans hx11_56))
    ((hr58 .x12 (by decide)).trans ((hr57 .x12 (by decide)).trans ((hr56 .x12 (by decide)).trans ((hr55 .x12 (by decide)).trans hx12_54))))
    (by rw [(hr58 .x13 (by decide)).trans hx13_57, Nat.add_zero])
    hregs58.hx18 hregs58.hx21 hregs58.hx22
  have hregs59 : FPRegs elay.toFPLayout s59 := FPRegs.of_calleeSaved hreg59 hregs58
  have htg_59 : getS s59 (elay.slot 16) (2 * FP_L_W) = fpU2 sj xr * D_r := by
    rw [hmul59, getS_of_mem_eq hm58_48 (elay.slot 14) FP_L_W, getS_of_mem_eq hm58_48 (elay.dAddr (a + r)) FP_L_W, htse_48, hDr_48]
  -- 1722..1731: bi_copy(T_SE, T_G + 8*P_words, L_W) -> T_SE = fpTerm
  obtain ⟨s60, r60, hpc60, hm60, hx10_60, hr60⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1722) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc59 hregs59.hx18 hregs59.hx22 dec_1722 dec_1723 dec_1724
  obtain ⟨s61, r61, hpc61, hm61, hx11_61, hr61⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1725) (slot := 16)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc60 ((hr60 .x18 (by decide)).trans hregs59.hx18) ((hr60 .x22 (by decide)).trans hregs59.hx22) dec_1725 dec_1726 dec_1727
  obtain ⟨s62, r62, hpc62, hm62, hx7_62, hr62⟩ := step_li_nat_ex (idx := 1728) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc61 dec_1728 (by decide) (by decide) (by decide)
  obtain ⟨s63, r63, hpc63, hm63, hx11_63, hr63⟩ := step_add_nat_ex (idx := 1729) (rd := .x11)
    (by omega) hpc62 dec_1729 ((hr62 .x11 (by decide)).trans hx11_61) hx7_62 (by decide)
  obtain ⟨s64, r64, hpc64, hm64, hx12_64, hr64⟩ := step_addi_nat_ex (idx := 1730) (rd := .x12) (off := 0)
    (by omega) hpc63 dec_1730
    ((hr63 .x9 (by decide)).trans ((hr62 .x9 (by decide)).trans ((hr61 .x9 (by decide)).trans ((hr60 .x9 (by decide)).trans hregs59.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s65, r65, hpc65, hm65, hx1_65, hr65⟩ := step_jal_ex (regions := regions) (s := s64)
    (idx := 1731) (target := lbl_bi_copy) (by omega) hpc64 dec_1731
    (pc_jal_bwd (off := 2090624) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm65_59 : s65.mem = s59.mem := hm65.trans (hm64.trans (hm63.trans (hm62.trans (hm61.trans hm60))))
  obtain ⟨s66, r66, hpc66, hreg66, hmem66, hcp66⟩ := run_bi_copy htse_ok htg_sh_ok
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by omega) (by omega) hpc65 hx1_65
    ((hr65 .x10 (by decide)).trans ((hr64 .x10 (by decide)).trans ((hr63 .x10 (by decide)).trans ((hr62 .x10 (by decide)).trans ((hr61 .x10 (by decide)).trans hx10_60)))))
    ((hr65 .x11 (by decide)).trans ((hr64 .x11 (by decide)).trans hx11_63))
    (by rw [(hr65 .x12 (by decide)).trans hx12_64, Nat.add_zero])
  have htse_66 : getS s66 (elay.slot 14) FP_L_W = fpTerm FP_P D_r sj xr := by
    have hnn : 0 ≤ fpTerm FP_P D_r sj xr := fpTerm_nonneg hDr_pos
    have h1 := getS_slice_ediv (s := s65) (s' := s66) (dst := elay.slot 14) (src := elay.slot 16)
      (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W) hLW_pos (by omega) (rdW_eq_of_getU_eq hcp66.1)
      (by rw [getS_of_mem_eq hm65_59, htg_59, ← hP_eq]; change -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpTerm FP_P D_r sj xr
          exact le_trans (neg_nonpos.mpr (pow_nonneg (by decide : (0 : Int) ≤ 2) _)) hnn)
      (by rw [getS_of_mem_eq hm65_59, htg_59, ← hP_eq]; exact hbnd.hterm_bnd)
    rw [h1, getS_of_mem_eq hm65_59, htg_59, ← hP_eq]; rfl
  have hregs66 : FPRegs elay.toFPLayout s66 :=
    FPRegs.of_leaf hreg66 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr65 reg hne.2.2.2.2).trans ((hr64 reg hne.2.2.2.1).trans ((hr63 reg hne.2.2.1).trans
        ((hr62 reg hne.1).trans ((hr61 reg hne.2.2.1).trans (hr60 reg hne.2.1)))))) hregs59)
  have hmem66_ex : MemExcept s s66 (EnumScratchMod elay) :=
    (hmem48_ex.trans ((MemExcept.of_mem_eq hm58_48 _).trans (hmem59.mono fun _ h => mulsMod_to_enumScratch elay h))).trans
      ((MemExcept.of_mem_eq hm65_59 _).trans ((MemExcept.of_memOnlyIn_range hmem66).mono fun addr ha =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  have hptrs66 : EnumPtrs elay a b s66 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem66_ex.mono fun _ h => Or.inl h)
  have hcur66 : rdW s66 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem66_ex (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hrem_66 : getS s66 (elay.remAddr (r + 1)) FP_L_W = rem := by
    rw [hmem66_ex.getS_eq hremr1_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega), hrem_mem]
  -- 1732..1742: bi_sub(remArr[r], remArr[r + 1], T_SE, L_W)
  obtain ⟨s67, r67, hpc67, hm67, hx5_67, hr67⟩ := step_ld_ex (regions := regions) (s := s66)
    (idx := 1732) (addr := elay.sb + 240) (by omega) hpc66 dec_1732
    (by rw [hregs66.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_67v : s67.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_67.trans hptrs66.heb
  obtain ⟨s68, r68, hpc68, hm68, hx6_68, hr68⟩ := step_ld_ex (regions := regions) (s := s67)
    (idx := 1733) (addr := elay.eb + 24) (by omega) hpc67 dec_1733
    (by rw [hx5_67v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s69, r69, hpc69, hm69, hx7_69, hr69⟩ := step_mul_nat_ex (idx := 1734) (rd := .x7)
    (by omega) hpc68 dec_1734 (by rw [hx6_68, rdW_of_mem_eq hm67, hcur66])
    ((hr68 .x18 (by decide)).trans ((hr67 .x18 (by decide)).trans hregs66.hx18)) (by decide)
  obtain ⟨s70, r70, hpc70, hm70, hx10_70, hr70⟩ := step_ld_ex (regions := regions) (s := s69)
    (idx := 1735) (addr := elay.eb + 96) (by omega) hpc69 dec_1735
    (by rw [(hr69 .x5 (by decide)).trans ((hr68 .x5 (by decide)).trans hx5_67v),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s71, r71, hpc71, hm71, hx10_71, hr71⟩ := step_add_nat_ex (idx := 1736) (rd := .x10)
    (by omega) hpc70 dec_1736 (by rw [hx10_70, rdW_of_mem_eq (hm69.trans (hm68.trans hm67)), hptrs66.hprem])
    ((hr70 .x7 (by decide)).trans hx7_69) (by decide)
  obtain ⟨s72, r72, hpc72, hm72, hx11_72, hr72⟩ := step_add_nat_ex (idx := 1737) (rd := .x11)
    (by omega) hpc71 dec_1737 hx10_71
    ((hr71 .x18 (by decide)).trans ((hr70 .x18 (by decide)).trans ((hr69 .x18 (by decide)).trans ((hr68 .x18 (by decide)).trans ((hr67 .x18 (by decide)).trans hregs66.hx18))))) (by decide)
  have hregs72 : FPRegs elay.toFPLayout s72 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr72 reg hne.2.2.2.2).trans ((hr71 reg hne.2.2.2.1).trans ((hr70 reg hne.2.2.2.1).trans
        ((hr69 reg hne.2.2.1).trans ((hr68 reg hne.2.1).trans (hr67 reg hne.1)))))) hregs66
  obtain ⟨s73, r73, hpc73, hm73, hx12_73, hr73⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1738) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc72 hregs72.hx18 hregs72.hx22 dec_1738 dec_1739 dec_1740
  obtain ⟨s74, r74, hpc74, hm74, hx13_74, hr74⟩ := step_addi_nat_ex (idx := 1741) (rd := .x13) (off := 0)
    (by omega) hpc73 dec_1741 ((hr73 .x9 (by decide)).trans hregs72.hx9) (by decide) (by decide) (by decide)
  obtain ⟨s75, r75, hpc75, hm75, hx1_75, hr75⟩ := step_jal_ex (regions := regions) (s := s74)
    (idx := 1742) (target := lbl_bi_sub) (by omega) hpc74 dec_1742
    (pc_jal_bwd (off := 2090788) (by decide) (by decide) (by omega) (by simp [lbl_bi_sub])) (by decide)
  have hm75_66 : s75.mem = s66.mem :=
    hm75.trans (hm74.trans (hm73.trans (hm72.trans (hm71.trans (hm70.trans (hm69.trans (hm68.trans hm67)))))))
  have hremr1_eq : elay.remAddr r + 8 * FP_L_W = elay.remAddr (r + 1) := by
    simp only [EnumLayout.remAddr]; rw [Nat.add_mul, Nat.one_mul]; ring
  obtain ⟨s76, r76, hpc76, hreg76, hmem76, hsub76⟩ := run_bi_sub hremr_ok hremr1_ok.toRead htse_ok.toRead
    (Or.inr (Or.inl (by rw [hremr1_eq])))
    (Or.inr (Or.inr (by
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (by omega) (by omega) hpc75 hx1_75
    ((hr75 .x10 (by decide)).trans ((hr74 .x10 (by decide)).trans ((hr73 .x10 (by decide)).trans ((hr72 .x10 (by decide)).trans hx10_71))))
    (by rw [(hr75 .x11 (by decide)).trans ((hr74 .x11 (by decide)).trans ((hr73 .x11 (by decide)).trans hx11_72)), ← hremr1_eq]; rfl)
    ((hr75 .x12 (by decide)).trans ((hr74 .x12 (by decide)).trans hx12_73))
    (by rw [(hr75 .x13 (by decide)).trans hx13_74, Nat.add_zero])
  have hremr_val : getS s76 (elay.remAddr r) FP_L_W = rem - fpTerm FP_P D_r sj xr := by
    have h1 := getS_sub_of_mod hLW_pos hsub76
      (by rw [getS_of_mem_eq hm75_66 (elay.remAddr (r + 1)) FP_L_W, getS_of_mem_eq hm75_66 (elay.slot 14) FP_L_W, hrem_66, htse_66]; exact hbnd.hrem_lo)
      (by rw [getS_of_mem_eq hm75_66 (elay.remAddr (r + 1)) FP_L_W, getS_of_mem_eq hm75_66 (elay.slot 14) FP_L_W, hrem_66, htse_66]; exact hbnd.hrem_hi)
    rw [h1, getS_of_mem_eq hm75_66 (elay.remAddr (r + 1)) FP_L_W, getS_of_mem_eq hm75_66 (elay.slot 14) FP_L_W, hrem_66, htse_66]
  have hregs76 : FPRegs elay.toFPLayout s76 :=
    FPRegs.of_leaf hreg76 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr75 reg hne.2.2).trans ((hr74 reg hne.2.1).trans (hr73 reg hne.1))) hregs72)
  have hmem76_ex : MemExcept s s76 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) :=
    (hmem66_ex.mono fun _ h => Or.inl h).trans ((MemExcept.of_mem_eq hm75_66 _).trans ((MemExcept.of_memOnlyIn_range hmem76).mono fun _ h => Or.inr h))
  have hrun_5 := (((((r36.thenDo r37).thenDo r38).thenDo (GuardedRunsLe.of_exact r39)).thenDo (GuardedRunsLe.of_exact r40)).thenDo r41).thenDo
    ((((((r42.thenDo r43).thenDo (GuardedRunsLe.of_exact r44)).thenDo (GuardedRunsLe.of_exact r45)).thenDo (GuardedRunsLe.of_exact r46)).thenDo (GuardedRunsLe.of_exact r47)).thenDo r48)
  have hrun_6 := (((((((((GuardedRunsLe.of_exact r49).thenDo (GuardedRunsLe.of_exact r50)).thenDo (GuardedRunsLe.of_exact r51)).thenDo
    (GuardedRunsLe.of_exact r52)).thenDo (GuardedRunsLe.of_exact r53)).thenDo (GuardedRunsLe.of_exact r54)).thenDo
    r55).thenDo r56).thenDo ((GuardedRunsLe.of_exact r57).thenDo ((GuardedRunsLe.of_exact r58).thenDo r59))).thenDo
    ((((((r60.thenDo r61).thenDo (GuardedRunsLe.of_exact r62)).thenDo (GuardedRunsLe.of_exact r63)).thenDo (GuardedRunsLe.of_exact r64)).thenDo (GuardedRunsLe.of_exact r65)).thenDo r66)
  have hrun_7 := (((((((((GuardedRunsLe.of_exact r67).thenDo (GuardedRunsLe.of_exact r68)).thenDo (GuardedRunsLe.of_exact r69)).thenDo
    (GuardedRunsLe.of_exact r70)).thenDo (GuardedRunsLe.of_exact r71)).thenDo (GuardedRunsLe.of_exact r72)).thenDo
    r73).thenDo (GuardedRunsLe.of_exact r74)).thenDo (GuardedRunsLe.of_exact r75)).thenDo r76
  exact ⟨s76, (((hrun_u.thenDo hrun_5).thenDo hrun_6).thenDo hrun_7).mono
    (by unfold cyEnTryFail; omega) (by unfold cyEnTryFail; omega),
    hpc76, hregs76, hmem76_ex, hremr_val⟩

/-- Part 3 (`1743..1772`): compares `remArr[r] = rem'` against `T_ONE = 1` and dispatches
with `rem'` completely atomic (never exposing `fpTerm` / `2 ^ 512` to `omega`). -/
private theorem run_en_try_dispatch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {nz : Bool}
    {xr rem' : Int} {s1 : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLW_pos : 0 < FP_L_W) (hLW_lt : FP_L_W < 2 ^ 59)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hpc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1743))
    (hregs1 : FPRegs elay.toFPLayout s1)
    (hptrs1 : EnumPtrs elay a b s1)
    (hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone1 : getS s1 (elay.slot 20) FP_L_W = 1)
    (hxr1 : rdW s1 (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hnz1 : rdW s1 (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0))
    (hrem1 : getS s1 (elay.remAddr r) FP_L_W = rem') :
    let nz' : Bool := nz || decide (xr ≠ 0)
    ∃ sf : State,
      FPRegs elay.toFPLayout sf ∧
      getS sf (elay.remAddr r) FP_L_W = rem' ∧
      (rem' < 1 →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 15) (14 + 10 * FP_L_W + 15) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
        sf.mem = s1.mem) ∧
      (1 ≤ rem' ∧ r = 0 →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 55) (14 + 10 * FP_L_W + 55) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_leaf) ∧
        sf.mem = s1.mem ∧
        sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
        sf.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0)) ∧
      (1 ≤ rem' ∧ 0 < r →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 55) (14 + 10 * FP_L_W + 55) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) ∧
        MemExcept s1 sf (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1)) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0)) := by
  intro nz'
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24r := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he24w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he88 := elay.ehdr_ok.toRead.word (show 11 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have hxr_ok := elay.xArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have hnzr_ok := elay.nzArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have hremr_ok := elay.remAddr_ok (r := r) (by omega)
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by
    simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  -- 1743..1752: bi_cmp_s(remArr[r], T_ONE, L_W)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1743) (addr := elay.sb + 240) (by omega) hpc1 dec_1743
    (by rw [hregs1.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_2.trans hptrs1.heb
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
    (idx := 1744) (addr := elay.eb + 24) (by omega) hpc2 dec_1744
    (by rw [hx5_2v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24r.1 he24r.2.1 he24r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (regions := regions) (idx := 1745) (rd := .x7)
    (by omega) hpc3 dec_1745 (by rw [hx6_3, rdW_of_mem_eq hm2, hcur1])
    ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hregs1.hx18)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 1746) (addr := elay.eb + 96) (by omega) hpc4 dec_1746
    (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2v),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (regions := regions) (idx := 1747) (rd := .x10)
    (by omega) hpc5 dec_1747 (by rw [hx10_5, rdW_of_mem_eq (hm4.trans (hm3.trans hm2)), hptrs1.hprem])
    ((hr5 .x7 (by decide)).trans hx7_4) (by decide)
  have hregs6 : FPRegs elay.toFPLayout s6 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne.2.2.2).trans ((hr5 reg hne.2.2.2).trans ((hr4 reg hne.2.2.1).trans
        ((hr3 reg hne.2.1).trans (hr2 reg hne.1))))) hregs1
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1748) (slot := 20)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc6 hregs6.hx18 hregs6.hx22 dec_1748 dec_1749 dec_1750
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (regions := regions) (idx := 1751) (rd := .x12) (off := 0)
    (by omega) hpc7 dec_1751 ((hr7 .x9 (by decide)).trans hregs6.hx9) (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 1752) (target := lbl_bi_cmp_s) (by omega) hpc8 dec_1752
    (pc_jal_bwd (off := 2090868) (by decide) (by decide) (by omega) (by simp [lbl_bi_cmp_s])) (by decide)
  have hm9_1 : s9.mem = s1.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))))
  obtain ⟨s10, r10, hpc10, hm10, hreg10, hcmp10⟩ := run_bi_cmp_s hremr_ok.toRead htone_ok.toRead
    hLW_pos (by omega) (by omega) hpc9 hx1_9
    ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6)))
    ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7))
    (by rw [(hr9 .x12 (by decide)).trans hx12_8, Nat.add_zero])
  have hm10_1 : s10.mem = s1.mem := hm10.trans hm9_1
  have hregs10 : FPRegs elay.toFPLayout s10 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hleaf : IsNotLeafTemp reg ∧ reg ≠ .x10 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩
      have hne : reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hreg10 reg hleaf.1 hleaf.2).trans ((hr9 reg hne.2.2).trans ((hr8 reg hne.2.1).trans (hr7 reg hne.1)))) hregs6
  have hcmp_v : s10.getReg .x10 = (if rem' < 1 then BitVec.ofInt 64 (-1) else if 1 < rem' then 1#64 else 0#64) := by
    rw [hcmp10, getS_of_mem_eq hm9_1 (elay.remAddr r) FP_L_W, getS_of_mem_eq hm9_1 (elay.slot 20) FP_L_W, hrem1, htone1]
  have hrun_to10 : GuardedRunsLe regions s1 s10 (14 + 10 * FP_L_W + 14) (14 + 10 * FP_L_W + 14) :=
    ((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      ((GuardedRunsLe.of_exact r9).thenDo r10)).mono (by omega) (by omega)
  by_cases hlt1 : rem' < 1
  · -- Prune! 1753 BLT taken -> en_next (1803)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_br_ex (regions := regions) (s := s10)
      (idx := 1753) (target := lbl_en_next) (by omega) hpc10 dec_1753
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hcmp_v]; simp only [hlt1, ite_true, getReg_x0]
          have : (BitVec.ofInt 64 (-1)).slt 0#64 = true := by decide
          rw [this]; simp only [ite_true, hpc10]
          exact congrArg s10.setPC (pc_branch_fwd (idx := 1753) (off := 200) (target := 1803) (by decide) (by omega)))
    refine ⟨s11, FPRegs.of_sregs (fun reg _ => hr11 reg) hregs10,
      by rw [getS_of_mem_eq (hm11.trans hm10_1), hrem1],
      fun _ => ⟨(hrun_to10.thenDo (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega),
                hpc11, hm11.trans hm10_1⟩,
      fun h => (not_le_of_gt hlt1 h.1).elim, fun h => (not_le_of_gt hlt1 h.1).elim⟩
  · -- Survives (`1 ≤ rem'`): 1753 BLT not taken -> 1754..1765 compute nz'
    have hslt_f : (s10.getReg .x10).slt 0#64 = false := by
      rw [hcmp_v]; simp only [hlt1, ite_false]; split_ifs <;> decide
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_br_ex (regions := regions) (s := s10)
      (idx := 1753) (target := 1754) (by omega) hpc10 dec_1753
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [getReg_x0, hslt_f]; simp only [Bool.false_eq_true, ite_false, hpc10]
          exact congrArg s10.setPC (pc_add4 1753))
    have hm11_1 : s11.mem = s1.mem := hm11.trans hm10_1
    -- 1754..1764: load eb, r, x_r, sltu, nzArr[r], or
    obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_ld_ex (regions := regions) (s := s11)
      (idx := 1754) (addr := elay.sb + 240) (by omega) hpc11 dec_1754
      (by rw [(hr11 .x21).trans hregs10.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_12v : s12.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_12, rdW_of_mem_eq hm11_1, hptrs1.heb]
    obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_ld_ex (regions := regions) (s := s12)
      (idx := 1755) (addr := elay.eb + 24) (by omega) hpc12 dec_1755
      (by rw [hx5_12v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
      he24r.1 he24r.2.1 he24r.2.2 (by decide)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_13, rdW_of_mem_eq (hm12.trans hm11_1), hcur1]
    obtain ⟨s14, r14, hpc14, hm14, hx29_14, hr14⟩ := step_slli3_nat_ex (regions := regions) (idx := 1756) (rd := .x29)
      (by omega) hpc13 dec_1756 hx6_13v (by omega) (by decide)
    have hx5_14 : s14.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans hx5_12v)
    obtain ⟨s15, r15, hpc15, hm15, hx7_15, hr15⟩ := step_ld_ex (regions := regions) (s := s14)
      (idx := 1757) (addr := elay.eb + 64) (by omega) hpc14 dec_1757
      (by rw [hx5_14, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      he64.1 he64.2.1 he64.2.2 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_add_nat_ex (regions := regions) (idx := 1758) (rd := .x7)
      (by omega) hpc15 dec_1758 (by rw [hx7_15, rdW_of_mem_eq (hm14.trans (hm13.trans (hm12.trans hm11_1))), hptrs1.hpx])
      ((hr15 .x29 (by decide)).trans hx29_14) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
      (idx := 1759) (addr := elay.xAddr r) (by omega) hpc16 dec_1759
      (by rw [hx7_16, sext12_zero, BitVec.add_zero]; rfl) hxr_ok.1 hxr_ok.2.1 hxr_ok.2.2 (by decide)
    have hm17_1 : s17.mem = s1.mem := hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_1)))))
    have hx28_17v : s17.getReg .x28 = BitVec.ofInt 64 xr := by
      rw [hx28_17, rdW_of_mem_eq (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_1))))), hxr1]
    obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_alu_ex (regions := regions) (s := s17)
      (idx := 1760) (rd := .x28) (val := BitVec.ofNat 64 (if xr ≠ 0 then 1 else 0)) (by omega) hpc17 dec_1760
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [getReg_x0, hx28_17v]
          refine congrArg (fun v => (s17.setReg .x28 v).setPC (s17.pc + 4)) ?_
          by_cases hxz : xr = 0
          · subst hxz; simp only [ne_eq, not_true_eq_false, ite_false]
            show (if (0#64 : BitVec 64).ult (BitVec.ofInt 64 0) then 1#64 else 0#64) = 0#64; decide
          · have hne0 : (BitVec.ofInt 64 xr).toNat ≠ 0 := by
              intro h0
              have hti : (BitVec.ofInt 64 xr).toInt = 0 := by rw [BitVec.toInt_eq_toNat_cond, h0]; decide
              rw [bv64_toInt_ofInt hxr_lo hxr_hi] at hti; exact hxz hti
            have hult : (0#64 : BitVec 64).ult (BitVec.ofInt 64 xr) = true := by
              rw [BitVec.ult_eq_decide]; simp; omega
            simp only [hult, ite_true, ne_eq, hxz, not_false_eq_true]; rfl) (by decide)
    have hx5_18 : s18.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans hx5_14)))
    obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 1761) (addr := elay.eb + 88) (by omega) hpc18 dec_1761
      (by rw [hx5_18, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      he88.1 he88.2.1 he88.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx7_20, hr20⟩ := step_add_nat_ex (regions := regions) (idx := 1762) (rd := .x7)
      (by omega) hpc19 dec_1762 (by rw [hx7_19, rdW_of_mem_eq (hm18.trans hm17_1), hptrs1.hpnz])
      ((hr19 .x29 (by decide)).trans ((hr18 .x29 (by decide)).trans ((hr17 .x29 (by decide)).trans
        ((hr16 .x29 (by decide)).trans ((hr15 .x29 (by decide)).trans hx29_14))))) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx30_21, hr21⟩ := step_ld_ex (regions := regions) (s := s20)
      (idx := 1763) (addr := elay.nzAddr r) (by omega) hpc20 dec_1763
      (by rw [hx7_20, sext12_zero, BitVec.add_zero]; rfl) hnzr_ok.1 hnzr_ok.2.1 hnzr_ok.2.2 (by decide)
    have hm21_1 : s21.mem = s1.mem := hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17_1)))
    obtain ⟨s22, r22, hpc22, hm22, hx28_22, hr22⟩ := step_alu_ex (regions := regions) (s := s21)
      (idx := 1764) (rd := .x28) (val := BitVec.ofNat 64 (if nz' then 1 else 0)) (by omega) hpc21 dec_1764
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]
          rw [(hr21 .x28 (by decide)).trans ((hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans hx28_18)),
              hx30_21, rdW_of_mem_eq (hm20.trans (hm19.trans (hm18.trans hm17_1))), hnz1]
          refine congrArg (fun v => (s21.setReg .x28 v).setPC (s21.pc + 4)) ?_
          dsimp only [nz']; cases nz <;> by_cases hxz : xr = 0 <;> simp only [hxz, ne_eq, not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.false_or, Bool.or_true, Bool.or_false, ite_true, ite_false] <;> decide) (by decide)
    have hm22_1 : s22.mem = s1.mem := hm22.trans hm21_1
    have hx5_22 : s22.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr22 .x5 (by decide)).trans ((hr21 .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans hx5_18)))
    have hx6_22 : s22.getReg .x6 = BitVec.ofNat 64 r :=
      (hr22 .x6 (by decide)).trans ((hr21 .x6 (by decide)).trans ((hr20 .x6 (by decide)).trans ((hr19 .x6 (by decide)).trans
        ((hr18 .x6 (by decide)).trans ((hr17 .x6 (by decide)).trans ((hr16 .x6 (by decide)).trans ((hr15 .x6 (by decide)).trans
          ((hr14 .x6 (by decide)).trans hx6_13v))))))))
    have hregs22 : FPRegs elay.toFPLayout s22 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr22 reg hne.2.2.2.1).trans ((hr21 reg hne.2.2.2.2.2).trans ((hr20 reg hne.2.2.1).trans
          ((hr19 reg hne.2.2.1).trans ((hr18 reg hne.2.2.2.1).trans ((hr17 reg hne.2.2.2.1).trans
            ((hr16 reg hne.2.2.1).trans ((hr15 reg hne.2.2.1).trans ((hr14 reg hne.2.2.2.2.1).trans
              ((hr13 reg hne.2.1).trans ((hr12 reg hne.1).trans (hr11 reg)))))))))))) hregs10
    have hrun_11_22 : GuardedRunsLe regions s10 s22 14 14 :=
      (((((((((((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo
        (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo
        (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo ((GuardedRunsLe.of_exact r21).thenDo (GuardedRunsLe.of_exact r22))).mono
        (by decide) (by simp only [instructionCycles]; decide)
    have hrun_to22 : GuardedRunsLe regions s1 s22 (14 + 10 * FP_L_W + 28) (14 + 10 * FP_L_W + 28) :=
      (hrun_to10.thenDo hrun_11_22).mono (by omega) (by omega)
    by_cases hr0 : r = 0
    · -- Leaf! 1765 BEQ taken -> en_leaf (1773)
      obtain ⟨s23, r23, hpc23, hm23, hr23⟩ := step_br_ex (regions := regions) (s := s22)
        (idx := 1765) (target := lbl_en_leaf) (by omega) hpc22 dec_1765
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx6_22, hr0, getReg_x0]; simp only [beq_self_eq_true, ite_true, hpc22]
            exact congrArg s22.setPC (pc_branch_fwd (idx := 1765) (off := 32) (target := 1773) (by decide) (by omega)))
      refine ⟨s23, FPRegs.of_sregs (fun reg _ => hr23 reg) hregs22,
        by rw [getS_of_mem_eq (hm23.trans hm22_1), hrem1],
        fun h => (hlt1 h).elim,
        fun _ => ⟨(hrun_to22.thenDo (GuardedRunsLe.of_exact r23)).mono (by omega) (by omega),
                  hpc23, hm23.trans hm22_1, (hr23 .x5).trans hx5_22, (hr23 .x28).trans hx28_22⟩,
        fun h => (Nat.lt_irrefl 0 (hr0 ▸ h.2)).elim⟩
    · -- Descend (`0 < r`): 1765 BEQ not taken -> 1766..1772
      have hbeq_f : (BitVec.ofNat 64 r == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; exact hr0 this
      obtain ⟨s23, r23, hpc23, hm23, hr23⟩ := step_br_ex (regions := regions) (s := s22)
        (idx := 1765) (target := 1766) (by omega) hpc22 dec_1765
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by dsimp only [execInstrBr]; rw [hx6_22, getReg_x0, hbeq_f]; simp only [Bool.false_eq_true, ite_false, hpc22]
            exact congrArg s22.setPC (pc_add4 1765))
      obtain ⟨s24, r24, hpc24, hm24, hx6_24, hr24⟩ := step_addi_neg1_ex (regions := regions) (idx := 1766) (rd := .x6)
        (by omega) hpc23 dec_1766 ((hr23 .x6).trans hx6_22) (by omega) (by omega) (by decide)
      obtain ⟨s25, r25, hpc25, hwr25, hfr25, hr25⟩ := step_sd_ex (regions := regions) (s := s24)
        (idx := 1767) (addr := elay.eb + 24) (by omega) hpc24 dec_1767
        (by rw [(hr24 .x5 (by decide)).trans ((hr23 .x5).trans hx5_22), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        he24w.1 he24w.2.1 he24w.2.2
      have hx5_25 : s25.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr25 .x5).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5).trans hx5_22))
      obtain ⟨s26, r26, hpc26, hm26, hx7_26, hr26⟩ := step_ld_ex (regions := regions) (s := s25)
        (idx := 1768) (addr := elay.eb + 88) (by omega) hpc25 dec_1768
        (by rw [hx5_25, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
        he88.1 he88.2.1 he88.2.2 (by decide)
      obtain ⟨s27, r27, hpc27, hm27, hx29_27, hr27⟩ := step_slli3_nat_ex (regions := regions) (idx := 1769) (rd := .x29)
        (by omega) hpc26 dec_1769 ((hr26 .x6 (by decide)).trans ((hr25 .x6).trans hx6_24)) (by omega) (by decide)
      obtain ⟨s28, r28, hpc28, hm28, hx7_28, hr28⟩ := step_add_nat_ex (regions := regions) (idx := 1770) (rd := .x7)
        (by omega) hpc27 dec_1770
        ((hr27 .x7 (by decide)).trans (by
          rw [hx7_26, hfr25 (elay.eb + 88) (by have := elay.ehdr_ok.lt_pow64; omega) (by omega),
              rdW_of_mem_eq (hm24.trans (hm23.trans hm22_1)), hptrs1.hpnz]))
        hx29_27 (by decide)
      have hnz_rm1_w := elay.nzArr_ok.word (show r - 1 < FP_MAX_Q by omega)
      obtain ⟨s29, r29, hpc29, hwr29, hfr29, hr29⟩ := step_sd_ex (regions := regions) (s := s28)
        (idx := 1771) (addr := elay.nzAddr (r - 1)) (by omega) hpc28 dec_1771
        (by rw [hx7_28, sext12_zero, BitVec.add_zero]; rfl) hnz_rm1_w.1 hnz_rm1_w.2.1 hnz_rm1_w.2.2
      obtain ⟨s30, r30, hpc30, hm30, hr30⟩ := step_j_ex (regions := regions) (s := s29)
        (idx := 1772) (target := lbl_en_fresh) (by omega) hpc29 dec_1772
        (pc_jal_bwd (off := 2095764) (by decide) (by decide) (by omega) (by simp [lbl_en_fresh]))
      have hregs30 : FPRegs elay.toFPLayout s30 :=
        FPRegs.of_sregs (fun reg hreg => by
          have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x29 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr30 reg).trans ((hr29 reg).trans ((hr28 reg hne.2.1).trans ((hr27 reg hne.2.2).trans
            ((hr26 reg hne.2.1).trans ((hr25 reg).trans ((hr24 reg hne.1).trans (hr23 reg)))))))) hregs22
      have hmem30_1 : MemExcept s1 s30 (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1)) := fun addr ha hnot => by
        rw [rdW_of_mem_eq hm30, hfr29 addr ha (fun heq => hnot (Or.inr heq)),
            rdW_of_mem_eq (hm28.trans (hm27.trans hm26)),
            hfr25 addr ha (fun heq => hnot (Or.inl heq)),
            rdW_of_mem_eq (hm24.trans (hm23.trans hm22_1))]
      have hrem_30 : getS s30 (elay.remAddr r) FP_L_W = rem' := by
        rw [hmem30_1.getS_eq hremr_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h
          · simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega
          · simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzAddr] at h; omega), hrem1]
      have hcur_30 : rdW s30 (elay.eb + 24) = BitVec.ofNat 64 (r - 1) := by
        rw [rdW_of_mem_eq hm30,
            hfr29 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (by
              simp only [EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega),
            rdW_of_mem_eq (hm28.trans (hm27.trans hm26)), hwr25, hx6_24]
      have hnz_30 : rdW s30 (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0) := by
        rw [rdW_of_mem_eq hm30, hwr29,
            (hr28 .x28 (by decide)).trans ((hr27 .x28 (by decide)).trans ((hr26 .x28 (by decide)).trans
              ((hr25 .x28).trans ((hr24 .x28 (by decide)).trans ((hr23 .x28).trans hx28_22)))))]
      have hrun_desc : GuardedRunsLe regions s22 s30 10 10 :=
        ((((((((GuardedRunsLe.of_exact r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo
          (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
          (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).mono (by decide) (by decide)
      exact ⟨s30, hregs30, hrem_30, fun h => (hlt1 h).elim, fun h => (hr0 h.2).elim,
        fun _ => ⟨(hrun_to22.thenDo hrun_desc).mono (by omega) (by omega),
                  hpc30, hmem30_1, hcur_30, hnz_30⟩⟩

/-- Full `en_try` body (`1647..1772`): computes `rem' = rem - fpTerm` and dispatches:
- if `rem' ≤ 0`: lands at `en_next (1803)` in `≤ cyEnTryFail` cycles!
- if `rem' ≥ 1 ∧ r = 0`: lands at `en_leaf (1773)` with `x5 = eb`, `x28 = nz'`, in `≤ cyEnTryPass` cycles!
- if `rem' ≥ 1 ∧ r > 0`: sets `cur_r := r - 1`, `nzArr[r - 1] := nz'`, lands at `en_fresh (1425)` in `≤ cyEnTryPass` cycles! -/
theorem run_en_try_body {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {nz : Bool}
    {xr hi sj rem D_r : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hPW_pos : 0 < FP_P_WORDS) (hPW_lt : FP_P_WORDS < FP_L_W) (hP_eq : FP_P = 64 * FP_P_WORDS)
    (hLW_lt : FP_L_W < 2 ^ 59)
    (hxr_lo : -(2 ^ 63 : Int) ≤ xr) (hxr_hi : xr < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63)
    (hle : xr ≤ hi) (hDr_pos : 0 < D_r)
    (hbnd : TryArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hxr_mem : rdW s (elay.xAddr r) = BitVec.ofInt 64 xr)
    (hhi_mem : rdW s (elay.hiAddr r) = BitVec.ofInt 64 hi)
    (hnz_mem : rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0))
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r) :
    let rem' := rem - fpTerm FP_P D_r sj xr
    let nz' : Bool := nz || decide (xr ≠ 0)
    ∃ sf : State,
      FPRegs elay.toFPLayout sf ∧
      getS sf (elay.remAddr r) FP_L_W = rem' ∧
      (rem' < 1 →
        GuardedRunsLe regions s sf cyEnTryFail cyEnTryFail ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W))) ∧
      (1 ≤ rem' ∧ r = 0 →
        GuardedRunsLe regions s sf cyEnTryPass cyEnTryPass ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_leaf) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
        sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
        sf.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0)) ∧
      (1 ≤ rem' ∧ 0 < r →
        GuardedRunsLe regions s sf cyEnTryPass cyEnTryPass ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1) ∨
          InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0)) := by
  intro rem' nz'
  have hLW_pos : 0 < FP_L_W := by omega
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by
    simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hrem1⟩ := run_en_try_rem elay hrq hab hq_le hmax_lt hPW_pos hPW_lt hP_eq hLW_lt
    hxr_lo hxr_hi hhi_lo hhi_hi hle hDr_pos hbnd hpc hregs hptrs hcur hxr_mem hhi_mem hsj_mem hrem_mem hDr_mem
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_levelMod (r := r) (by omega) hptrs
    (hmem1.mono fun addr h => by
      rcases h with h|h; exact Or.inl h
      unfold InRange at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by simp only [EnumLayout.remAddr] at h; omega, by simp only [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega⟩)))))))))
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), hcur]
  have htone1 : getS s1 (elay.slot 20) FP_L_W = 1 := by
    rw [hmem1.getS_eq htone_ok.lt_pow64 (fun w hw h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at h hge_eb; omega), htone]
  have hxr1 : rdW s1 (elay.xAddr r) = BitVec.ofInt 64 xr := by
    rw [hmem1 (elay.xAddr r) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase] at h; omega), hxr_mem]
  have hnz1 : rdW s1 (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0) := by
    rw [hmem1 (elay.nzAddr r) (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
      rcases h with h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.remAddr, EnumLayout.remBase] at h; omega), hnz_mem]
  have hsub_ge : 14 + 10 * FP_L_W + 15 ≤ cyEnTryFail := by unfold cyEnTryFail; omega
  have hcy_f : cyEnTryFail - (14 + 10 * FP_L_W + 15) + (14 + 10 * FP_L_W + 15) ≤ cyEnTryFail :=
    (Nat.sub_add_cancel hsub_ge).le
  have hcy_p : cyEnTryFail - (14 + 10 * FP_L_W + 15) + (14 + 10 * FP_L_W + 55) ≤ cyEnTryPass := by
    unfold cyEnTryPass; omega
  obtain ⟨sf, hregsf, hremf, hf_br, hl_br, hd_br⟩ := run_en_try_dispatch elay hrq hq_le hmax_lt hLW_pos hLW_lt
    hxr_lo hxr_hi hpc1 hregs1 hptrs1 hcur1 htone1 hxr1 hnz1 hrem1
  refine ⟨sf, hregsf, hremf, ?_, ?_, ?_⟩
  · intro hlt
    obtain ⟨r2, hpcf, hmf⟩ := hf_br hlt
    exact ⟨(r1.thenDo r2).mono hcy_f hcy_f, hpcf, hmem1.trans (MemExcept.of_mem_eq hmf _)⟩
  · intro hge
    obtain ⟨r2, hpcf, hmf, hx5f, hx28f⟩ := hl_br hge
    exact ⟨(r1.thenDo r2).mono hcy_p hcy_p, hpcf, hmem1.trans (MemExcept.of_mem_eq hmf _), hx5f, hx28f⟩
  · intro hge
    obtain ⟨r2, hpcf, hmf, hcurf, hnzf⟩ := hd_br hge
    exact ⟨(r1.thenDo r2).mono hcy_p hcy_p, hpcf,
      (hmem1.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))).trans
        (hmf.mono fun _ h => by rcases h with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))),
      hcurf, hnzf⟩

end HermiteSVP.Gen

end _mod_Submission_GenFPEnumTry
