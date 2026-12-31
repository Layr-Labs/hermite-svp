import Submission.Compressor.Adapters.DualEuclidCore

/-!
# Verified Relocatable RV64IM Row-Basis Sorting-GCD Dual Euclid (`dualEuclid_spec`, `dualEuclid_full_guarantees`)

Second half of the verified relocatable RV64IM Sorting-GCD Dual Euclid subroutine
(`dualEuclidCode`, 579 instrs, zero stack, 0 hardware `DIV`/`REM` ops):
- `dual_gcd_div_neg` (instrs 79..93) & `dual_gcd_row_update` (instrs 94..102): exact unsigned
  multi-limb division `u[i] = q * u[j] + rem`, `u[i] := rem`, `B[a+i] += (-q) * B[a+j]`,
  preserving `DualAlgState` (`sortingGcd_pair_inv`, `sortingGcd_step_M_le`) with strict drop
  `bitPot u' < bitPot u` and zero intermediate overflow under `2 * uMax y0 * blockMax B0 < 2^(64*L_B - 1)`.
- `dual_gcd_loop` (instrs 30..102): fuel induction on `bitPot u ≤ k * Bu`.
- `dual_finalize_swap` & `dual_finalize` (instrs 103..131): zero-vector handling (`a0 = 0`),
  swap unique nonzero index `i` to `last = k - 1`, return `g` (`< 2^64`) / `1` (`≥ 2^64`) in `a0`.
- `dualEuclid_spec` & `dualEuclid_full_guarantees`: full `JALR x0, ra, 0` return to any
  4-byte-aligned `retPC`, all 14 `IsFullCalleeSaved`, strict `MemExcept`, unimodular witness
  `W ∈ GL_k(ℤ)`, exact dual pairing (`0` for `< a+k-1`, `g` at `a+k-1`), Cauchy–Schwarz GS lower
  bound `g / ‖y_dual‖ ≤ ‖b*_{a+k-1}'‖`, linear entry bound `blockMax B' ≤ 2 * uMax y0 * blockMax B0`,
  and Euclidean squared-norm bound `‖rowVec B' (a+r)‖² ≤ (2 * uMax y0)² * R`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix InnerProductSpace
open scoped Matrix RealInnerProductSpace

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

private theorem dual_uElem_in_modBody {c : EuclidCfg} {m : EuclidMem} {r a : Nat} (hr : r < c.k)
    (h1 : m.uElemPtr c r ≤ a) (h2 : a < m.uElemPtr c r + 8 * c.L_z) : m.ModBody c a := by
  right; left
  have hle : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
  have h1' : 8 * r * c.L_z + 8 * c.L_z = 8 * ((r + 1) * c.L_z) := by ring
  have h2' : 8 * c.k * c.L_z = 8 * (c.k * c.L_z) := by ring
  unfold EuclidMem.uElemPtr at h1 h2; exact ⟨by omega, by omega⟩

private theorem dual_bRow_in_modBody {c : EuclidCfg} {m : EuclidMem} {r a : Nat}
    (hc : c.Valid) (hr : r < c.k)
    (h1 : m.bRowPtr c r ≤ a) (h2 : a < m.bRowPtr c r + 8 * (c.n * c.L_B)) : m.ModBody c a := by
  left
  have hb := bRowPtr_bounds hc (m := m) hr
  have hrb : 8 * (c.n * c.L_B) = c.rowBytes := by unfold EuclidCfg.rowBytes; ring
  exact ⟨by unfold EuclidMem.bRowPtr at h1; omega, by omega⟩

private theorem dual_scratch_tail_in_modBody {c : EuclidCfg} {m : EuclidMem} {lo hi a : Nat}
    (hlo : m.scratch_ptr + 184 ≤ lo) (hhi : hi ≤ m.scratch_ptr + 8 * c.scratchWords)
    (h1 : lo ≤ a) (h2 : a < hi) : m.ModBody c a :=
  Or.inr (Or.inr ⟨by omega, by omega⟩)

private theorem dual_uElem_disj_scratch {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {r : Nat} (hm : m.Ok regions image c) (hr : r < c.k) :
    m.uElemPtr c r + 8 * c.L_z ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.uElemPtr c r := by
  have h1 : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
  have h2 : 8 * r * c.L_z + 8 * c.L_z = 8 * ((r + 1) * c.L_z) := by ring
  have hdisj := hm.hdisj_us; unfold EuclidMem.uElemPtr at *; rcases hdisj with h | h <;> omega

private theorem dual_getU_of_state {c : EuclidCfg} {hc : c.Valid} {B0 : IntMat c.n} {y0 : Fin c.k → ℤ}
    {C : ℕ} {st : State} {m : EuclidMem} {W : IntMat c.k} {u M : Fin c.k → ℕ}
    (h : DualAlgState hc B0 y0 C st m W u M) :
    ∀ r : Fin c.k, getU st (m.uElemPtr c r.val) c.L_z = u r := by
  intro r
  have hs := congrFun h.hU r
  unfold readUBlock getS at hs; dsimp only at hs
  have hlt := getU_lt st (m.uElemPtr c r.val) c.L_z
  by_cases h1 : getU st (m.uElemPtr c r.val) c.L_z < 2 ^ (64 * c.L_z - 1)
  · rw [ite_eq_left h1] at hs; exact_mod_cast hs
  · rw [ite_eq_right h1] at hs; omega

-- =====================================================================
-- Section 1: Sorting-GCD Division & Row Update Step (instrs 79..102)
-- =====================================================================

/-- Instrs 79..93 -> 94: `biDivRemU(quot, rem, u[i], u[j])`, `u[i] := rem`, `quot := -q`. -/
private theorem dual_gcd_div_neg {regions : MemoryRegions} {image : Image}
    {bodyBase C : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {y0 : Fin c.k → ℤ} {W : IntMat c.k} {u M : Fin c.k → ℕ} {i j : Fin c.k}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (huy_fit : uMax y0 < 2 ^ (64 * c.L_z - 1))
    (hpc : st.pc = pcAt (bodyBase + 79)) (hf : EuclidFrameOk s0 st c m)
    (ht2 : DualTop2Regs st c m u i j c.k) (hinv : DualAlgState hc B0 y0 C st m W u M)
    (hj_pos : 0 < u j) :
    let cyc := 20 + (14 + 12 * c.L_z + 64 * c.L_z * (51 + 36 * c.L_z)) + (3 + 8 * c.L_z) + (4 + 11 * c.L_z)
    ∃ mid : State, GuardedRunsLe regions image st mid cyc cyc ∧
      mid.pc = pcAt (bodyBase + 94) ∧ EuclidFrameOk s0 mid c m ∧
      mid.getReg .x24 = BitVec.ofNat 64 i.val ∧ mid.getReg .x25 = BitVec.ofNat 64 j.val ∧
      MemExcept st mid (m.ModBody c) ∧
      readBasisMat mid c m = readBasisMat st c m ∧
      readUBlock mid c m = (fun r : Fin c.k => (Function.update u i (u i % u j) r : ℤ)) ∧
      getS mid (m.quotPtr c) c.L_z = -((u i / u j : ℕ) : ℤ) := by
  dsimp only
  have hsf := (dualBody_parts hbody).2.2
  have hLz_pos := hc.hLz; have hLz_lt := hc.hLz_lt; have hsr := hm.hscratch.toRead
  have hsw : 28 ≤ c.scratchWords := by unfold EuclidCfg.scratchWords; omega
  have hUi_st : getU st (m.uElemPtr c i.val) c.L_z = u i := dual_getU_of_state hinv i
  have hUj_st : getU st (m.uElemPtr c j.val) c.L_z = u j := dual_getU_of_state hinv j
  -- Instrs 79..85: biDivRemU(quot, rem, u_i, u_j, L_z, L_z)
  obtain ⟨a1, ra1, ha1, hma1, hx10_1, hra1⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 4) (by decide) hpc (by ring)) hpc hsr (i := 18) (by omega) (by rw [hf.rx8]; exact bv64_slot_addr m.scratch_ptr 18 (by decide)) (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx11_2, hra2⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 5) (by decide) ha1 (by ring)) ha1 hsr (i := 19) (by omega) (by rw [hra1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 19 (by decide)) (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx12_3, hra3⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 6) (by decide) ha2 (by ring)) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx13_4, hra4⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 7) (by decide) ha3 (by ring)) ha3 (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx14_5, hra5⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 8) (by decide) ha4 (by ring)) ha4 (by decide)
  obtain ⟨a6, ra6, ha6, hma6, hx15_6, hra6⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 9) (by decide) ha5 (by ring)) ha5 (by decide)
  obtain ⟨a7, ra7, ha7, hma7, hx1_7, hra7⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 10) (by decide) ha6 (by ring)) ha6 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma7_eq : a7.mem = st.mem := by rw [hma7, hma6, hma5, hma4, hma3, hma2, hma1]
  have hUi_7 : getU a7 (m.uElemPtr c i.val) c.L_z = u i := (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma7_eq]).trans hUi_st
  have hUj_7 : getU a7 (m.uElemPtr c j.val) c.L_z = u j := (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma7_eq]).trans hUj_st
  have hdisj_ui_s := dual_uElem_disj_scratch hm i.isLt
  have hdisj_uj_s := dual_uElem_disj_scratch hm j.isLt
  obtain ⟨d0, rd0, hd0, hcs_d0, hm_d0, hq_d0, _, hrem_d0⟩ :=
    biDivRemU_spec (ret := bodyBase + 86) (euclidLib_biDivRemU hlib) hm.quotBufOk hm.remBufOk
      (hm.uElemBufOk i.isLt).toRead (hm.uElemBufOk j.isLt).toRead
      (Or.inl (by unfold EuclidMem.quotPtr EuclidMem.remPtr; omega))
      (by unfold EuclidMem.quotPtr EuclidCfg.scratchWords at *; rcases hdisj_ui_s with h | h <;> [right; left] <;> omega)
      (by unfold EuclidMem.quotPtr EuclidCfg.scratchWords at *; rcases hdisj_uj_s with h | h <;> [right; left] <;> omega)
      (by unfold EuclidMem.remPtr EuclidCfg.scratchWords at *; rcases hdisj_ui_s with h | h <;> [right; left] <;> omega)
      (by unfold EuclidMem.remPtr EuclidCfg.scratchWords at *; rcases hdisj_uj_s with h | h <;> [right; left] <;> omega)
      hLz_pos hLz_lt hLz_pos hLz_lt (by rw [hUj_7]; exact hj_pos) (dbody_ret_lt hlib_lt (by decide))
      (by rw [ha7, ← Nat.add_assoc]) (by rw [hx1_7, show bodyBase + 79 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 86 by omega])
      (by rw [hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, hf.h_quot])
      (by rw [hra7 .x11 (by decide), hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_2, show rdW a1 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma1], hf.h_rem])
      (by rw [hra7 .x12 (by decide), hra6 .x12 (by decide), hra5 .x12 (by decide), hra4 .x12 (by decide), hx12_3, hra2 .x26 (by decide), hra1 .x26 (by decide), ht2.rx26])
      (by rw [hra7 .x13 (by decide), hra6 .x13 (by decide), hra5 .x13 (by decide), hx13_4, hra3 .x27 (by decide), hra2 .x27 (by decide), hra1 .x27 (by decide), ht2.rx27])
      (by rw [hra7 .x14 (by decide), hra6 .x14 (by decide), hx14_5, hra4 .x21 (by decide), hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21 (by decide), hf.rx21])
      (by rw [hra7 .x15 (by decide), hx15_6, hra5 .x21 (by decide), hra4 .x21 (by decide), hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21 (by decide), hf.rx21])
  rw [hUi_7, hUj_7] at hq_d0 hrem_d0
  have hcs_d0_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → d0.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs_d0 reg hcs, hra7 reg h1, hra6 reg hne.2.2.2.2.2, hra5 reg hne.2.2.2.2.1, hra4 reg hne.2.2.2.1, hra3 reg hne.2.2.1, hra2 reg hne.2.1, hra1 reg hne.1]
  have hm_st_d0 : MemExcept st d0 (m.ModBody c) := (MemExcept.of_mem_eq hma7_eq _).trans (hm_d0.mono fun _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact dual_scratch_tail_in_modBody (by unfold EuclidMem.quotPtr; omega) (by unfold EuclidMem.quotPtr EuclidCfg.scratchWords; omega) h1 h2
    · exact dual_scratch_tail_in_modBody (by unfold EuclidMem.remPtr; omega) (by unfold EuclidMem.remPtr EuclidCfg.scratchWords; omega) h1 h2)
  have hf_d0 : EuclidFrameOk s0 d0 c m := hf.preserve hc hm (fun reg hr => hcs_d0_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_st_d0
  have hB_d0 : readBasisMat d0 c m = readBasisMat st c m :=
    readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hma7_eq _).trans hm_d0) fun a ⟨ha1, ha2⟩ => by
      have hdisj := hm.hdisj_bs; unfold EuclidMem.quotPtr EuclidMem.remPtr EuclidCfg.scratchWords at *
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hdisj with h | h <;> omega
  have hU_d0 : readUBlock d0 c m = readUBlock st c m :=
    readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hma7_eq _).trans hm_d0) fun a ⟨ha1, ha2⟩ => by
      have hdisj := hm.hdisj_us; unfold EuclidMem.quotPtr EuclidMem.remPtr EuclidCfg.scratchWords at *
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hdisj with h | h <;> omega
  -- Instrs 86..89: biCopy(u_i, rem, L_z)
  obtain ⟨b1, rb1, hb1, hmb1, hx10_b1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 11) (by decide) hd0 (by ring)) hd0 (by decide)
  obtain ⟨b2, rb2, hb2, hmb2, hx11_b2, hrb2⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 12) (by decide) hb1 (by ring)) hb1 hsr (i := 19) (by omega) (by rw [hrb1 .x8 (by decide), hf_d0.rx8]; exact bv64_slot_addr m.scratch_ptr 19 (by decide)) (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx12_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 13) (by decide) hb2 (by ring)) hb2 (by decide)
  obtain ⟨b4, rb4, hb4, hmb4, hx1_b4, hrb4⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 14) (by decide) hb3 (by ring)) hb3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hmb4_eq : b4.mem = d0.mem := by rw [hmb4, hmb3, hmb2, hmb1]
  have hrem_buf_Lz : BufOk regions image (m.remPtr c) c.L_z false := by
    have hsub := hm.remBufOk.toRead.sub (off := 0) (n := c.L_z) (by omega); simpa only [Nat.mul_zero, Nat.add_zero] using hsub
  obtain ⟨b5, rb5, hb5, hnt_b5, hm_b5, hcp_b5⟩ :=
    biCopy_spec (ret := bodyBase + 90) (euclidLib_biCopy hlib) (hm.uElemBufOk i.isLt) hrem_buf_Lz
      (Or.inr (by unfold EuclidMem.remPtr EuclidCfg.scratchWords at *; rcases hdisj_ui_s with h | h <;> omega))
      (by omega) (dbody_ret_lt hlib_lt (by decide))
      (by rw [hb4, ← Nat.add_assoc]) (by rw [hx1_b4, show bodyBase + 86 + 1 + 1 + 1 + 1 = bodyBase + 90 by omega])
      (by rw [hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, hcs_d0_st .x26 (by decide) (by decide), ht2.rx26])
      (by rw [hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2, show rdW b1 _ = rdW d0 _ by unfold rdW MachineState.getMem; rw [hmb1], hf_d0.h_rem])
      (by rw [hrb4 .x12 (by decide), hx12_b3, hrb2 .x21 (by decide), hrb1 .x21 (by decide), hf_d0.rx21])
  have hcs_b5_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → b5.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : IsNotTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hnt_b5 reg hne.1, hrb4 reg h1, hrb3 reg hne.2.2.2, hrb2 reg hne.2.2.1, hrb1 reg hne.2.1, hcs_d0_st reg hcs h1]
  have hm_d0_b5 : MemExcept d0 b5 (m.ModBody c) :=
    (MemExcept.of_mem_eq hmb4_eq _).trans (MemExcept.of_memOnlyIn hm_b5 fun _ h1 h2 => dual_uElem_in_modBody i.isLt h1 h2)
  have hf_b5 : EuclidFrameOk s0 b5 c m := hf_d0.preserve hc hm (fun reg hr => (hcs_b5_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hcs_d0_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).symm) hm_d0_b5
  have hU_b5 : readUBlock b5 c m = fun r : Fin c.k => (Function.update u i (u i % u j) r : ℤ) := by
    have hrem_lt : u i % u j < 2 ^ (64 * c.L_z - 1) :=
      lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt (hinv.hu_le i) huy_fit)
    have hgu_i : getU b5 (m.uElemPtr c i.val) c.L_z = u i % u j := by
      rw [← hrem_d0]; refine getU_congr_ptr fun k hk => ?_
      rw [hcp_b5 k hk]; unfold rdW MachineState.getMem; rw [hmb4_eq]
    have hgs_i : getS b5 (m.uElemPtr c i.val) c.L_z = ((u i % u j : ℕ) : ℤ) := by
      rw [getS_of_getU_nonneg hLz_pos (by rw [hgu_i]; exact hrem_lt), hgu_i]
    have hupd := readUBlock_update hm i ((u i % u j : ℕ) : ℤ) hm_b5 hgs_i
    have hb4_u : readUBlock b4 c m = readUBlock st c m := (by ext t; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmb4_eq] : readUBlock b4 c m = readUBlock d0 c m).trans hU_d0
    rw [hupd, hb4_u, hinv.hU]; ext r
    by_cases hri : r = i
    · subst hri; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hri, Function.update_of_ne hri]
  have hB_b5 : readBasisMat b5 c m = readBasisMat st c m :=
    (readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hmb4_eq _).trans (dualMemExcept_range hm_b5)) fun a ⟨ha1, ha2⟩ ⟨u1, u2⟩ => by
      have h1 : (i.val + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have h2 : 8 * i.val * c.L_z + 8 * c.L_z = 8 * ((i.val + 1) * c.L_z) := by ring
      have hdisj := hm.hdisj_bu; unfold EuclidMem.uElemPtr at u1 u2; rcases hdisj with h | h <;> omega).trans hB_d0
  have hq_b5 : getU b5 (m.quotPtr c) c.L_z = u i / u j := by
    rw [hm_b5.getU_eq hm.quotBufOk.lt_pow64 (by unfold EuclidMem.quotPtr EuclidCfg.scratchWords at *; rcases hdisj_ui_s with h | h <;> [right; left] <;> omega)]
    exact (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmb4_eq]).trans hq_d0
  -- Instrs 90..93: biNeg(quot, quot, L_z)
  obtain ⟨c1, rc1, hc1, hmc1, hx10_c1, hrc1⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 15) (by decide) hb5 (by ring)) hb5 hsr (i := 18) (by omega) (by rw [hf_b5.rx8]; exact bv64_slot_addr m.scratch_ptr 18 (by decide)) (by decide)
  obtain ⟨c2, rc2, hc2, hmc2, hx11_c2, hrc2⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 16) (by decide) hc1 (by ring)) hc1 hsr (i := 18) (by omega) (by rw [hrc1 .x8 (by decide), hf_b5.rx8]; exact bv64_slot_addr m.scratch_ptr 18 (by decide)) (by decide)
  obtain ⟨c3, rc3, hc3, hmc3, hx12_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 17) (by decide) hc2 (by ring)) hc2 (by decide)
  obtain ⟨c4, rc4, hc4, hmc4, hx1_c4, hrc4⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 18) (by decide) hc3 (by ring)) hc3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hmc4_eq : c4.mem = b5.mem := by rw [hmc4, hmc3, hmc2, hmc1]
  obtain ⟨mid, rmid, hmid, hnt_mid, hm_mid, hneg_mid⟩ :=
    biNeg_spec (ret := bodyBase + 94) (euclidLib_biNeg hlib) hm.quotBufOk hm.quotBufOk.toRead (Or.inl rfl) (by omega) (dbody_ret_lt hlib_lt (by decide))
      (by rw [hc4, ← Nat.add_assoc]) (by rw [hx1_c4, show bodyBase + 90 + 1 + 1 + 1 + 1 = bodyBase + 94 by omega])
      (by rw [hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, hf_b5.h_quot])
      (by rw [hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2, show rdW c1 _ = rdW b5 _ by unfold rdW MachineState.getMem; rw [hmc1], hf_b5.h_quot])
      (by rw [hrc4 .x12 (by decide), hx12_c3, hrc2 .x21 (by decide), hrc1 .x21 (by decide), hf_b5.rx21])
  have hcs_mid_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → mid.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : IsNotTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hnt_mid reg hne.1, hrc4 reg h1, hrc3 reg hne.2.2.2, hrc2 reg hne.2.2.1, hrc1 reg hne.2.1, hcs_b5_st reg hcs h1]
  have hm_b5_mid : MemExcept b5 mid (m.ModBody c) :=
    (MemExcept.of_mem_eq hmc4_eq _).trans (MemExcept.of_memOnlyIn hm_mid fun _ h1 h2 =>
      dual_scratch_tail_in_modBody (by unfold EuclidMem.quotPtr; omega) (by unfold EuclidMem.quotPtr EuclidCfg.scratchWords; omega) h1 h2)
  have hm_tot : MemExcept st mid (m.ModBody c) := (hm_st_d0.trans hm_d0_b5).trans hm_b5_mid
  have hq_fit : u i / u j < 2 ^ (64 * c.L_z - 1) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (hinv.hu_le i) huy_fit)
  have hq_c4 : getS c4 (m.quotPtr c) c.L_z = ((u i / u j : ℕ) : ℤ) := by
    have hgu : getU c4 (m.quotPtr c) c.L_z = u i / u j := (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmc4_eq]).trans hq_b5
    rw [getS_of_getU_nonneg hLz_pos (by rw [hgu]; exact hq_fit), hgu]
  have hrun := (((((GuardedRunsLe.of_exact ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7)).thenDo rd0).thenDo
    (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4))).thenDo rb5).thenDo
    (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))).thenDo rmid
  refine ⟨mid, hrun.mono (by omega) (by omega), hmid,
    hf.preserve hc hm (fun reg hr => hcs_mid_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_tot,
    (hcs_mid_st .x24 (by decide) (by decide)).trans ht2.rx24, (hcs_mid_st .x25 (by decide) (by decide)).trans ht2.rx25, hm_tot,
    (readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hmc4_eq _).trans (dualMemExcept_range hm_mid)) fun a ⟨ha1, ha2⟩ ⟨q1, q2⟩ => by
      have hdisj := hm.hdisj_bs; unfold EuclidMem.quotPtr EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega).trans hB_b5,
    (readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hmc4_eq _).trans (dualMemExcept_range hm_mid)) fun a ⟨ha1, ha2⟩ ⟨q1, q2⟩ => by
      have hdisj := hm.hdisj_us; unfold EuclidMem.quotPtr EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega).trans hU_b5,
    by rw [← hq_c4]; exact getS_neg_of_biNeg hLz_pos hneg_mid (by rw [hq_c4, Int.natAbs_natCast]; exact hq_fit)⟩

/-- Instrs 94..102 -> 30: `B[a+i] += (-q) * B[a+j]` via `euclidRowAddmul`, preserving `DualAlgState`
with strict drop `bitPot u' < bitPot u` and zero intermediate overflow. -/
private theorem dual_gcd_row_update {regions : MemoryRegions} {image : Image}
    {bodyBase C : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {y0 : Fin c.k → ℤ} {W : IntMat c.k} {u M : Fin c.k → ℕ} {i j : Fin c.k}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (hC_fit : C * blockMax B0 c.a c.k hc.hak < 2 ^ (64 * c.L_B - 1))
    (hpc : st.pc = pcAt (bodyBase + 94)) (hf : EuclidFrameOk s0 st c m)
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 i.val) (hx25 : st.getReg .x25 = BitVec.ofNat 64 j.val)
    (hne : i ≠ j) (hj_pos : 0 < u j) (hle : u j ≤ u i)
    (htop2 : ∀ t : Fin c.k, t ≠ i → t ≠ j → u t ≤ u j)
    (hW : |W.det| = 1) (hB : readBasisMat st c m = embedBlock c.a c.k hc.hak W * B0)
    (hWy : W *ᵥ y0 = fun r : Fin c.k => (u r : ℤ))
    (hU : readUBlock st c m = fun r : Fin c.k => (Function.update u i (u i % u j) r : ℤ))
    (hu_le : ∀ r : Fin c.k, u r ≤ uMax y0)
    (hl1 : ∀ r : Fin c.k, ∑ t : Fin c.k, (W r t).natAbs ≤ M r)
    (hMC : ∀ r : Fin c.k, M r ≤ C)
    (hpair : ∀ r t : Fin c.k, r ≠ t → M r * u t + M t * u r ≤ C)
    (hq_mem : getS st (m.quotPtr c) c.L_z = -((u i / u j : ℕ) : ℤ)) :
    let q := u i / u j
    let u' := Function.update u i (u i % u j)
    let M' := Function.update M i (M i + q * M j)
    let W' := elemAddMul i j (-(q : ℤ)) * W
    ∃ sf : State, GuardedRunsLe regions image st sf (12 + euclidRowAddmulCyc c) (12 + euclidRowAddmulCyc c) ∧
      sf.pc = pcAt (bodyBase + 30) ∧ EuclidFrameOk s0 sf c m ∧ MemExcept st sf (m.ModBody c) ∧
      DualAlgState hc B0 y0 C sf m W' u' M' ∧ bitPot u' < bitPot u := by
  dsimp only
  set q := u i / u j
  set u' := Function.update u i (u i % u j)
  set M' := Function.update M i (M i + q * M j)
  set W' := elemAddMul i j (-(q : ℤ)) * W
  have hsf := (dualBody_parts hbody).2.2; have hsr := hm.hscratch.toRead
  have hsw : 28 ≤ c.scratchWords := by unfold EuclidCfg.scratchWords; omega
  obtain ⟨a1, ra1, ha1, hma1, hx7_1, hra1⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 19) (by decide) hpc (by ring)) hpc hsr (i := 15) (by omega) (by rw [hf.rx8]; exact bv64_slot_addr m.scratch_ptr 15 (by decide)) (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx6_2, hra2⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 20) (by decide) ha1 (by ring)) ha1 hsr (i := 14) (by omega) (by rw [hra1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 14 (by decide)) (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx5_3, hra3⟩ := step_mul_ex (regions := regions) (fetch_dual_stepFin hsf (k := 21) (by decide) ha2 (by ring)) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx10_4, hra4⟩ := step_add_ex (regions := regions) (fetch_dual_stepFin hsf (k := 22) (by decide) ha3 (by ring)) ha3 (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx5_5, hra5⟩ := step_mul_ex (regions := regions) (fetch_dual_stepFin hsf (k := 23) (by decide) ha4 (by ring)) ha4 (by decide)
  obtain ⟨a6, ra6, ha6, hma6, hx11_6, hra6⟩ := step_add_ex (regions := regions) (fetch_dual_stepFin hsf (k := 24) (by decide) ha5 (by ring)) ha5 (by decide)
  obtain ⟨a7, ra7, ha7, hma7, hx12_7, hra7⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 25) (by decide) ha6 (by ring)) ha6 hsr (i := 18) (by omega) (by rw [hra6 .x8 (by decide), hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 18 (by decide)) (by decide)
  obtain ⟨a8, ra8, ha8, hma8, hx1_8, hra8⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 26) (by decide) ha7 (by ring)) ha7 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma8_eq : a8.mem = st.mem := by rw [hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1]
  have hf8 : EuclidFrameOk s0 a8 c m := hf.preserve hc hm (fun reg hr => by
    have hne' : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hra8 reg hne'.1, hra7 reg hne'.2.2.2.2.2.2, hra6 reg hne'.2.2.2.2.2.1, hra5 reg hne'.2.1, hra4 reg hne'.2.2.2.2.1, hra3 reg hne'.2.1, hra2 reg hne'.2.2.1, hra1 reg hne'.2.2.2.1]) (MemExcept.of_mem_eq hma8_eq _)
  have hstepM : M i + q * M j ≤ C := sortingGcd_step_M_le hpair hne hj_pos hle htop2
  have hq_a8 : getS a8 (m.quotPtr c) c.L_z = -(q : ℤ) := (getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma8_eq]).trans hq_mem
  have hB_a8 : readBasisMat a8 c m = readBasisMat st c m := by ext r col; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma8_eq]
  have hcol_le : ∀ (rr : Fin c.k) (col : Nat) (hcol : col < c.n),
      (getS a8 (m.bRowPtr c rr.val + 8 * col * c.L_B) c.L_B).natAbs ≤ M rr * blockMax B0 c.a c.k hc.hak := by
    intro rr col hcol
    rw [bRowPtr_eq_entry]; change (readBasisMat a8 c m ⟨c.a + rr.val, by have := hc.hak; omega⟩ ⟨col, hcol⟩).natAbs ≤ _
    rw [hB_a8, hB]; exact (natAbs_le_rowMax _ _ _).trans (rowMax_le_of_l1_bound hc.hak B0 W rr (hl1 rr))
  have hprod_ok : ∀ col, col < c.n → (getS a8 (m.quotPtr c) c.L_z * getS a8 (m.bRowPtr c j.val + 8 * col * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1) := by
    intro col hcol; rw [hq_a8, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
    have h1 := Nat.mul_le_mul_left q (hcol_le j col hcol)
    have h2 : q * (M j * blockMax B0 c.a c.k hc.hak) = (q * M j) * blockMax B0 c.a c.k hc.hak := by ring
    have h3 : (q * M j) * blockMax B0 c.a c.k hc.hak ≤ C * blockMax B0 c.a c.k hc.hak := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum_ok : ∀ col, col < c.n → (getS a8 (m.bRowPtr c i.val + 8 * col * c.L_B) c.L_B +
      getS a8 (m.quotPtr c) c.L_z * getS a8 (m.bRowPtr c j.val + 8 * col * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1) := by
    intro col hcol
    rw [hq_a8]
    have htri := Int.natAbs_add_le (getS a8 (m.bRowPtr c i.val + 8 * col * c.L_B) c.L_B)
      (-(q : ℤ) * getS a8 (m.bRowPtr c j.val + 8 * col * c.L_B) c.L_B)
    rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at htri
    have hi_le := hcol_le i col hcol
    have hj_le := Nat.mul_le_mul_left q (hcol_le j col hcol)
    have hcomb : M i * blockMax B0 c.a c.k hc.hak + q * (M j * blockMax B0 c.a c.k hc.hak) = (M i + q * M j) * blockMax B0 c.a c.k hc.hak := by ring
    have hleC := Nat.mul_le_mul_right (blockMax B0 c.a c.k hc.hak) hstepM
    omega
  have hne_val : i.val ≠ j.val := fun h => hne (Fin.ext h)
  obtain ⟨c1, rc1, hc1, hcs_c1, hm_c1, hadd_c1⟩ :=
    euclidRowAddmul_spec (ret := bodyBase + 102) (r_dst := i.val) (r_src := j.val) hlib hc hm i.isLt j.isLt hne_val hf8 hlib_lt
      (dbody_ret_lt hlib_lt (by decide)) (by rw [ha8, ← Nat.add_assoc])
      (by rw [hx1_8, show bodyBase + 94 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 102 by omega])
      (by rw [hra8 .x10 (by decide), hra7 .x10 (by decide), hra6 .x10 (by decide), hra5 .x10 (by decide), hx10_4,
              hra3 .x6 (by decide), hx6_2, show rdW a1 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma1], hf.h_bBlock,
              hx5_3, hra2 .x24 (by decide), hra1 .x24 (by decide), hx24, hra2 .x7 (by decide), hx7_1, hf.h_rowB, bv64_mul_nat, bv64_add]; rfl)
      (by rw [hra8 .x11 (by decide), hra7 .x11 (by decide), hx11_6, hra5 .x6 (by decide), hra4 .x6 (by decide), hra3 .x6 (by decide),
              hx6_2, show rdW a1 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma1], hf.h_bBlock,
              hx5_5, hra4 .x25 (by decide), hra3 .x25 (by decide), hra2 .x25 (by decide), hra1 .x25 (by decide), hx25,
              hra4 .x7 (by decide), hra3 .x7 (by decide), hra2 .x7 (by decide), hx7_1, hf.h_rowB, bv64_mul_nat, bv64_add]; rfl)
      (by rw [hra8 .x12 (by decide), hx12_7, show rdW a6 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma6, hma5, hma4, hma3, hma2, hma1], hf.h_quot])
      hprod_ok hsum_ok
  obtain ⟨sf, r2, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_dual_stepFin hsf (k := 27) (by decide) hc1 (by ring)) hc1
    (pcAt_jl bodyBase (by omega) (by decide) (by decide))
  have hm_tot : MemExcept st sf (m.ModBody c) :=
    ((MemExcept.of_mem_eq hma8_eq _).trans (hm_c1.mono fun _ h => m.modAddmul_imp_modBody hc i.isLt h)).trans (MemExcept.of_mem_eq hmf _)
  have hB_f : readBasisMat sf c m = embedBlock c.a c.k hc.hak W' * B0 := by
    have hsf1 : readBasisMat sf c m = readBasisMat c1 c m := by ext r col; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmf]
    rw [hsf1, embedBlock_mul, Matrix.mul_assoc, ← hB, ← hB_a8]
    exact readBasisMat_elemAddMul hc hm i j hne (-(q : ℤ)) hm_c1 (fun col hcol => by rw [← hq_a8]; exact hadd_c1 col hcol)
  have hU_f : readUBlock sf c m = fun r : Fin c.k => (u' r : ℤ) := by
    have hsf1 : readUBlock sf c m = readUBlock c1 c m := by ext r; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmf]
    rw [hsf1, ← hU]
    exact readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hma8_eq _).trans hm_c1) fun a ⟨ha1, ha2⟩ => by
      have hb := bRowPtr_bounds hc (m := m) i.isLt; have hdbu := hm.hdisj_bu; have hdus := hm.hdisj_us
      unfold EuclidMem.ModAddmul EuclidMem.tmpAPtr EuclidMem.prodPtr EuclidCfg.scratchWords at *
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hdbu with h | h <;> omega
      · rcases hdus with h | h <;> omega
      · rcases hdus with h | h <;> omega
  have hWy' : W' *ᵥ y0 = fun r : Fin c.k => (u' r : ℤ) := by
    dsimp only [W', u']; rw [← Matrix.mulVec_mulVec, hWy]; ext r; rw [elemAddMul_mulVec hne]
    by_cases hri : r = i
    · rw [hri, ite_eq_left rfl, Function.update_self]
      have hdiv : q * u j + u i % u j = u i := by dsimp only [q]; rw [Nat.mul_comm]; exact Nat.div_add_mod (u i) (u j)
      have hdivZ : (q : ℤ) * (u j : ℤ) + ((u i % u j : ℕ) : ℤ) = (u i : ℤ) := by exact_mod_cast hdiv
      linarith
    · rw [ite_eq_right hri, Function.update_of_ne hri]
  have hrun := ((GuardedRunsLe.of_exact (((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8)).thenDo rc1).thenDo (GuardedRunsLe.of_exact r2)
  refine ⟨sf, hrun.mono (by omega) (by omega), hpf,
    hf8.preserve hc hm (fun reg hr => (hrf reg).trans (hcs_c1 reg (isCalleeSaved_of_persist hr))) ((hm_c1.mono fun _ h => m.modAddmul_imp_modBody hc i.isLt h).trans (MemExcept.of_mem_eq hmf _)),
    hm_tot,
    ⟨by rw [Matrix.det_mul, abs_mul, elemAddMul_abs_det hne, hW, one_mul], hB_f, hWy', hU_f,
     fun r => by
       dsimp only [u']; by_cases hri : r = i
       · subst hri; rw [Function.update_self]; exact (Nat.mod_le _ _).trans (hu_le r)
       · rw [Function.update_of_ne hri]; exact hu_le r,
     fun r => by
       have hrow : ∀ t : Fin c.k, W' r t = if r = i then W i t + -(q : ℤ) * W j t else W r t := fun t =>
         elemAddMul_mulVec hne (-(q : ℤ)) (fun s => W s t) r
       dsimp only [M']
       by_cases hri : r = i
       · subst hri; rw [Function.update_self]
         calc ∑ t : Fin c.k, (W' r t).natAbs
             ≤ ∑ t : Fin c.k, ((W r t).natAbs + q * (W j t).natAbs) := Finset.sum_le_sum fun t _ => by
                 rw [hrow t, ite_eq_left rfl]
                 have h1 := Int.natAbs_add_le (W r t) (-(q : ℤ) * W j t)
                 rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h1; exact h1
           _ = ∑ t : Fin c.k, (W r t).natAbs + q * ∑ t : Fin c.k, (W j t).natAbs := by
                 rw [Finset.sum_add_distrib, Finset.mul_sum]
           _ ≤ M r + q * M j := Nat.add_le_add (hl1 r) (Nat.mul_le_mul_left q (hl1 j))
       · rw [Function.update_of_ne hri]
         exact (le_of_eq (Finset.sum_congr rfl fun t _ => by rw [hrow t, ite_eq_right hri])).trans (hl1 r),
     fun r => by
       dsimp only [M']; by_cases hri : r = i
       · subst hri; rw [Function.update_self]; exact hstepM
       · rw [Function.update_of_ne hri]; exact hMC r,
     sortingGcd_pair_inv hpair hne hj_pos hle htop2⟩,
    bitPot_update_mod_lt u hj_pos hle⟩

-- =====================================================================
-- Section 2: Sorting-GCD Main Loop (instrs 30..102 -> 103, fuel induction)
-- =====================================================================

/-- Sorting-GCD main loop (`k ≥ 2`, instrs 30..102 -> 103): terminates in `≤ (fuel + 1) * dualGcdStepCyc c`
cycles when `bitPot u ≤ fuel`, leaving at most one nonzero coordinate at index `i` (`x24 = i`). -/
private theorem dual_gcd_loop {regions : MemoryRegions} {image : Image}
    {bodyBase C : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 : State}
    {B0 : IntMat c.n} {y0 : Fin c.k → ℤ}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hk2 : 2 ≤ c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (huy_fit : uMax y0 < 2 ^ (64 * c.L_z - 1))
    (hC_fit : C * blockMax B0 c.a c.k hc.hak < 2 ^ (64 * c.L_B - 1)) :
    ∀ (fuel : Nat) (st : State) (W : IntMat c.k) (u M : Fin c.k → ℕ),
      bitPot u ≤ fuel →
      st.pc = pcAt (bodyBase + 30) →
      EuclidFrameOk s0 st c m →
      DualAlgState hc B0 y0 C st m W u M →
      ∃ (sf : State) (Wf : IntMat c.k) (uf Mf : Fin c.k → ℕ) (i : Fin c.k),
        GuardedRunsLe regions image st sf ((fuel + 1) * dualGcdStepCyc c) ((fuel + 1) * dualGcdStepCyc c) ∧
        sf.pc = pcAt (bodyBase + 103) ∧ EuclidFrameOk s0 sf c m ∧ MemExcept st sf (m.ModBody c) ∧
        sf.getReg .x24 = BitVec.ofNat 64 i.val ∧
        DualAlgState hc B0 y0 C sf m Wf uf Mf ∧
        (∀ t : Fin c.k, t ≠ i → uf t = 0) := by
  have hsf := (dualBody_parts hbody).2.2; have hLz_lt := hc.hLz_lt
  intro fuel
  induction fuel with
  | zero =>
    intro st W u M hpot hpc hf hinv
    obtain ⟨t1, i, j, rt1, hp1, hm1, hf1, ht2⟩ :=
      dual_top2_find hbody hlib hc hm hk2 hlib_lt hpc hf (dual_getU_of_state hinv)
    have hinv1 : DualAlgState hc B0 y0 C t1 m W u M := hinv.of_mem_eq hm1
    have hu_zero : ∀ r : Fin c.k, u r = 0 := fun r => by
      by_contra hne0
      have hmem : r ∈ (Finset.univ : Finset (Fin c.k)) := Finset.mem_univ r
      have hterm : (if u r = 0 then 0 else Nat.log 2 (u r) + 1) ≤ bitPot u := by
        unfold bitPot
        exact Finset.single_le_sum (f := fun t => if u t = 0 then 0 else Nat.log 2 (u t) + 1) (fun _ _ => Nat.zero_le _) hmem
      rw [ite_eq_right hne0] at hterm; omega
    obtain ⟨a1, ra1, ha1, hma1, hx10_1, hra1⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 0) (by decide) hp1 (by ring)) hp1 (by decide)
    obtain ⟨a2, ra2, ha2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 1) (by decide) ha1 (by ring)) ha1 (by decide)
    obtain ⟨a3, ra3, ha3, hma3, hx1_3, hra3⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 2) (by decide) ha2 (by ring)) ha2 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
    have hma3_eq : a3.mem = st.mem := by rw [hma3, hma2, hma1, hm1]
    obtain ⟨a4, ra4, ha4, hma4, hcs4, hx10_4⟩ :=
      euclidIsZero_spec (ret := bodyBase + 78) (euclidLib_isZero hlib) (hm.uElemBufOk j.isLt).toRead (by omega) (dbody_ret_lt hlib_lt (by decide))
        (by rw [ha3, ← Nat.add_assoc]) (by rw [hx1_3, show bodyBase + 75 + 1 + 1 + 1 = bodyBase + 78 by omega])
        (by rw [hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, ht2.rx27])
        (by rw [hra3 .x11 (by decide), hx11_2, hra1 .x21 (by decide), hf1.rx21])
    have huj0 : getU a3 (m.uElemPtr c j.val) c.L_z = 0 :=
      ((getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma3_eq]).trans (dual_getU_of_state hinv j)).trans (hu_zero j)
    obtain ⟨sf, r5, hpf, hmf, hrf⟩ := step_bne_taken_ex (regions := regions) (fetch_dual_stepFin hsf (k := 3) (by decide) ha4 (by ring)) ha4
      (by rw [hx10_4, ite_eq_left huj0, getReg_x0]; decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
    have hmf_st : sf.mem = st.mem := by rw [hmf, hma4, hma3_eq]
    have hcs_sf : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = t1.getReg reg := fun reg hcs h1 => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hrf reg, hcs4 reg hcs, hra3 reg h1, hra2 reg hne.2, hra1 reg hne.1]
    have hrun := ((rt1.thenDo (GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3))).thenDo ra4).thenDo (GuardedRunsLe.of_exact r5)
    exact ⟨sf, W, u, M, i, hrun.mono (by unfold dualGcdStepCyc; omega) (by unfold dualGcdStepCyc; omega),
      hpf, hf1.preserve hc hm (fun reg hr => hcs_sf reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq (hmf_st.trans hm1.symm) _),
      MemExcept.of_mem_eq hmf_st _, (hcs_sf .x24 (by decide) (by decide)).trans ht2.rx24, hinv.of_mem_eq hmf_st, fun t _ => hu_zero t⟩
  | succ fuel' ih =>
    intro st W u M hpot hpc hf hinv
    obtain ⟨t1, i, j, rt1, hp1, hm1, hf1, ht2⟩ :=
      dual_top2_find hbody hlib hc hm hk2 hlib_lt hpc hf (dual_getU_of_state hinv)
    have hinv1 : DualAlgState hc B0 y0 C t1 m W u M := hinv.of_mem_eq hm1
    obtain ⟨a1, ra1, ha1, hma1, hx10_1, hra1⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 0) (by decide) hp1 (by ring)) hp1 (by decide)
    obtain ⟨a2, ra2, ha2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 1) (by decide) ha1 (by ring)) ha1 (by decide)
    obtain ⟨a3, ra3, ha3, hma3, hx1_3, hra3⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 2) (by decide) ha2 (by ring)) ha2 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
    have hma3_eq : a3.mem = st.mem := by rw [hma3, hma2, hma1, hm1]
    obtain ⟨a4, ra4, ha4, hma4, hcs4, hx10_4⟩ :=
      euclidIsZero_spec (ret := bodyBase + 78) (euclidLib_isZero hlib) (hm.uElemBufOk j.isLt).toRead (by omega) (dbody_ret_lt hlib_lt (by decide))
        (by rw [ha3, ← Nat.add_assoc]) (by rw [hx1_3, show bodyBase + 75 + 1 + 1 + 1 = bodyBase + 78 by omega])
        (by rw [hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, ht2.rx27])
        (by rw [hra3 .x11 (by decide), hx11_2, hra1 .x21 (by decide), hf1.rx21])
    have hma4_st : a4.mem = st.mem := hma4.trans hma3_eq
    have hcs4_t1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → a4.getReg reg = t1.getReg reg := fun reg hcs h1 => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hcs4 reg hcs, hra3 reg h1, hra2 reg hne.2, hra1 reg hne.1]
    have hUj_3 : getU a3 (m.uElemPtr c j.val) c.L_z = u j :=
      (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma3_eq]).trans (dual_getU_of_state hinv j)
    have hpre4 := (rt1.thenDo (GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3))).thenDo ra4
    have hmul_step : (fuel' + 1 + 1) * dualGcdStepCyc c = dualGcdStepCyc c + (fuel' + 1) * dualGcdStepCyc c := by ring
    by_cases hj0 : u j = 0
    · obtain ⟨sf, r5, hpf, hmf, hrf⟩ := step_bne_taken_ex (regions := regions) (fetch_dual_stepFin hsf (k := 3) (by decide) ha4 (by ring)) ha4
        (by rw [hx10_4, ite_eq_left (hUj_3.trans hj0), getReg_x0]; decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
      have hmf_st : sf.mem = st.mem := hmf.trans hma4_st
      refine ⟨sf, W, u, M, i, (hpre4.thenDo (GuardedRunsLe.of_exact r5)).mono (by unfold dualGcdStepCyc at hmul_step ⊢; omega) (by unfold dualGcdStepCyc at hmul_step ⊢; omega),
        hpf, hf1.preserve hc hm (fun reg hr => (hrf reg).trans (hcs4_t1 reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))) (MemExcept.of_mem_eq (hmf_st.trans hm1.symm) _),
        MemExcept.of_mem_eq hmf_st _, (hrf .x24).trans ((hcs4_t1 .x24 (by decide) (by decide)).trans ht2.rx24),
        hinv.of_mem_eq hmf_st, fun t hti => ?_⟩
      by_cases htj : t = j
      · subst htj; exact hj0
      · have := ht2.htop2 t t.isLt hti htj; omega
    · obtain ⟨b0, r5, hb0, hmb0, hrb0⟩ := step_bne_nt_ex (regions := regions) (fetch_dual_stepFin hsf (k := 3) (by decide) ha4 (by ring)) ha4
        (by rw [hx10_4, ite_eq_right (by rw [hUj_3]; exact hj0), getReg_x0])
      have hmb0_st : b0.mem = st.mem := hmb0.trans hma4_st
      have hf_b0 : EuclidFrameOk s0 b0 c m := hf1.preserve hc hm (fun reg hr => (hrb0 reg).trans (hcs4_t1 reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))) (MemExcept.of_mem_eq (hmb0_st.trans hm1.symm) _)
      have ht2_b0 : DualTop2Regs b0 c m u i j c.k :=
        ⟨(hrb0 .x24).trans ((hcs4_t1 .x24 (by decide) (by decide)).trans ht2.rx24),
         (hrb0 .x25).trans ((hcs4_t1 .x25 (by decide) (by decide)).trans ht2.rx25),
         (hrb0 .x26).trans ((hcs4_t1 .x26 (by decide) (by decide)).trans ht2.rx26),
         (hrb0 .x27).trans ((hcs4_t1 .x27 (by decide) (by decide)).trans ht2.rx27), ht2.hne, ht2.hle, ht2.hi_lt, ht2.htop2⟩
      have hj_pos : 0 < u j := Nat.pos_of_ne_zero hj0
      obtain ⟨mid, rdiv, hmid, hf_mid, hx24_mid, hx25_mid, hm_mid, hB_mid, hU_mid, hq_mid⟩ :=
        dual_gcd_div_neg hbody hlib hc hm hlib_lt huy_fit (by rw [hb0, show bodyBase + 78 + 1 = bodyBase + 79 by omega]) hf_b0 ht2_b0 (hinv.of_mem_eq hmb0_st) hj_pos
      obtain ⟨st1, rupd, hp_st1, hf_st1, hm_upd, hinv_st1, hpot_lt⟩ :=
        dual_gcd_row_update hbody hlib hc hm hlib_lt hC_fit hmid hf_mid hx24_mid hx25_mid ht2.hne hj_pos ht2.hle
          (fun t hti htj => ht2.htop2 t t.isLt hti htj) hinv.hW (hB_mid.trans (hinv.of_mem_eq hmb0_st).hB)
          hinv.hWy hU_mid hinv.hu_le hinv.hl1 hinv.hMC hinv.hpair hq_mid
      obtain ⟨sf, Wf, uf, Mf, ifin, rtail, hpf, hff, hm_tail, hx24f, hinvf, hzero_f⟩ :=
        ih st1 _ _ _ (by omega) hp_st1 hf_st1 hinv_st1
      have hrun := (((hpre4.thenDo (GuardedRunsLe.of_exact r5)).thenDo rdiv).thenDo rupd).thenDo rtail
      exact ⟨sf, Wf, uf, Mf, ifin, hrun.mono (by unfold dualGcdStepCyc at hmul_step ⊢; omega) (by unfold dualGcdStepCyc at hmul_step ⊢; omega),
        hpf, hff, (((MemExcept.of_mem_eq hmb0_st _).trans hm_mid).trans hm_upd).trans hm_tail, hx24f, hinvf, hzero_f⟩

-- =====================================================================
-- Section 3: Finalize (`dual_finalize_swap`, `dual_finalize`, instrs 103..131)
-- =====================================================================

/-- Instrs 117..128 -> 129: swaps `u[i] ↔ u[k-1]` and `B[a+i] ↔ B[a+k-1]` when `i ≠ k-1`. -/
private theorem dual_finalize_swap {regions : MemoryRegions} {image : Image}
    {bodyBase C : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {y0 : Fin c.k → ℤ} {W : IntMat c.k} {u M : Fin c.k → ℕ} {i : Fin c.k}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (hne : i ≠ ⟨c.k - 1, by have := hc.hk_pos; omega⟩)
    (hpc : st.pc = pcAt (bodyBase + 117)) (hf : EuclidFrameOk s0 st c m)
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (c.k - 1))
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 i.val)
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 (m.uElemPtr c i.val))
    (hx27 : st.getReg .x27 = BitVec.ofNat 64 (m.uElemPtr c (c.k - 1)))
    (hinv : DualAlgState hc B0 y0 C st m W u M)
    (hzero : ∀ t : Fin c.k, t ≠ i → u t = 0) :
    let last : Fin c.k := ⟨c.k - 1, by have := hc.hk_pos; omega⟩
    let W' := elemSwap i last * W
    let cyc := 16 + (3 + 10 * c.L_z) + (3 + 10 * c.rowWords)
    ∃ sf : State, GuardedRunsLe regions image st sf cyc cyc ∧
      sf.pc = pcAt (bodyBase + 129) ∧ EuclidFrameOk s0 sf c m ∧
      sf.getReg .x27 = BitVec.ofNat 64 (m.uElemPtr c (c.k - 1)) ∧
      MemExcept st sf (m.ModBody c) ∧
      |W'.det| = 1 ∧
      readBasisMat sf c m = embedBlock c.a c.k hc.hak W' * B0 ∧
      W' *ᵥ y0 = (fun r : Fin c.k => if r.val = c.k - 1 then (u i : ℤ) else 0) ∧
      readUBlock sf c m = (fun r : Fin c.k => if r.val = c.k - 1 then (u i : ℤ) else 0) ∧
      (∀ r : Fin c.k, ∑ t : Fin c.k, (W' r t).natAbs ≤ C) := by
  dsimp only
  set last : Fin c.k := ⟨c.k - 1, by have := hc.hk_pos; omega⟩
  set W' := elemSwap i last * W
  have hsf := (dualBody_parts hbody).2.2; have hsr := hm.hscratch.toRead
  have hLz_lt := hc.hLz_lt; have hrow_lt := hc.hrow_lt; have hne_val : i.val ≠ c.k - 1 := fun h => hne (Fin.ext h)
  have hu_disj : m.uElemPtr c i.val + 8 * c.L_z ≤ m.uElemPtr c (c.k - 1) := by
    have hi_lt : i.val + 1 ≤ c.k - 1 := by omega
    have h1 : (i.val + 1) * c.L_z ≤ (c.k - 1) * c.L_z := Nat.mul_le_mul_right _ hi_lt
    have h2 : 8 * i.val * c.L_z + 8 * c.L_z = 8 * ((i.val + 1) * c.L_z) := by ring
    have h3 : 8 * (c.k - 1) * c.L_z = 8 * ((c.k - 1) * c.L_z) := by ring
    unfold EuclidMem.uElemPtr; omega
  -- Instrs 117..120: euclidRowSwap(u_i, u_last, L_z)
  obtain ⟨a1, ra1, ha1, hma1, hx10_1, hra1⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 42) (by decide) hpc (by ring)) hpc (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 43) (by decide) ha1 (by ring)) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx12_3, hra3⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 44) (by decide) ha2 (by ring)) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx1_4, hra4⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 45) (by decide) ha3 (by ring)) ha3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma4_eq : a4.mem = st.mem := by rw [hma4, hma3, hma2, hma1]
  obtain ⟨u1, ru1, hu1, hnt_u1, hm_u1, hsw1_u1, hsw2_u1⟩ :=
    euclidRowSwap_spec (ret := bodyBase + 121) (euclidLib_rowSwap hlib) (hm.uElemBufOk i.isLt) (hm.uElemBufOk last.isLt)
      (Or.inr (Or.inl hu_disj)) (by omega) (dbody_ret_lt hlib_lt (by decide))
      (by rw [ha4, ← Nat.add_assoc]) (by rw [hx1_4, show bodyBase + 117 + 1 + 1 + 1 + 1 = bodyBase + 121 by omega])
      (by rw [hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, hx26])
      (by rw [hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_2, hra1 .x27 (by decide), hx27])
      (by rw [hra4 .x12 (by decide), hx12_3, hra2 .x21 (by decide), hra1 .x21 (by decide), hf.rx21])
  have hcs_u1 : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → u1.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne' : IsNotTemp reg ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hnt_u1 reg hne'.1, hra4 reg h1, hra3 reg hne'.2.2.2, hra2 reg hne'.2.2.1, hra1 reg hne'.2.1]
  have hm_st_u1 : MemExcept st u1 (m.ModBody c) :=
    (MemExcept.of_mem_eq hma4_eq _).trans (hm_u1.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact dual_uElem_in_modBody i.isLt h1 h2
      · exact dual_uElem_in_modBody last.isLt h1 h2)
  have hf_u1 : EuclidFrameOk s0 u1 c m := hf.preserve hc hm (fun reg hr => hcs_u1 reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_st_u1
  have hU_u1 : readUBlock u1 c m = elemSwap i last *ᵥ readUBlock st c m := by
    have h1 := readUBlock_elemSwap hm i last hm_u1 hsw1_u1 hsw2_u1
    rw [h1]; congr 1; ext t; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma4_eq]
  have hB_u1 : readBasisMat u1 c m = readBasisMat st c m :=
    readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hma4_eq _).trans hm_u1) fun a ⟨ha1, ha2⟩ => by
      have hdisj := hm.hdisj_bu
      have h1i : (i.val + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have h2i : 8 * i.val * c.L_z + 8 * c.L_z = 8 * ((i.val + 1) * c.L_z) := by ring
      have h1l : (last.val + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have h2l : 8 * last.val * c.L_z + 8 * c.L_z = 8 * ((last.val + 1) * c.L_z) := by ring
      unfold EuclidMem.uElemPtr at *
      rintro (⟨u1, u2⟩ | ⟨u1, u2⟩) <;> rcases hdisj with h | h <;> omega
  -- Instrs 121..128: euclidRowSwap(b_i, b_last, n * L_B)
  have hsw : 28 ≤ c.scratchWords := by unfold EuclidCfg.scratchWords; omega
  obtain ⟨b1, rb1, hb1, hmb1, hx7_1, hrb1⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 46) (by decide) hu1 (by ring)) hu1 hsr (i := 15) (by omega) (by rw [hf_u1.rx8]; exact bv64_slot_addr m.scratch_ptr 15 (by decide)) (by decide)
  obtain ⟨b2, rb2, hb2, hmb2, hx6_2, hrb2⟩ := step_ld_buf_ex (regions := regions) (fetch_dual_stepFin hsf (k := 47) (by decide) hb1 (by ring)) hb1 hsr (i := 14) (by omega) (by rw [hrb1 .x8 (by decide), hf_u1.rx8]; exact bv64_slot_addr m.scratch_ptr 14 (by decide)) (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx5_3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_dual_stepFin hsf (k := 48) (by decide) hb2 (by ring)) hb2 (by decide)
  obtain ⟨b4, rb4, hb4, hmb4, hx10_4, hrb4⟩ := step_add_ex (regions := regions) (fetch_dual_stepFin hsf (k := 49) (by decide) hb3 (by ring)) hb3 (by decide)
  obtain ⟨b5, rb5, hb5, hmb5, hx5_5, hrb5⟩ := step_mul_ex (regions := regions) (fetch_dual_stepFin hsf (k := 50) (by decide) hb4 (by ring)) hb4 (by decide)
  obtain ⟨b6, rb6, hb6, hmb6, hx11_6, hrb6⟩ := step_add_ex (regions := regions) (fetch_dual_stepFin hsf (k := 51) (by decide) hb5 (by ring)) hb5 (by decide)
  obtain ⟨b7, rb7, hb7, hmb7, hx12_7, hrb7⟩ := step_mul_ex (regions := regions) (fetch_dual_stepFin hsf (k := 52) (by decide) hb6 (by ring)) hb6 (by decide)
  obtain ⟨b8, rb8, hb8, hmb8, hx1_8, hrb8⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 53) (by decide) hb7 (by ring)) hb7 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hmb8_eq : b8.mem = u1.mem := by rw [hmb8, hmb7, hmb6, hmb5, hmb4, hmb3, hmb2, hmb1]
  have hb_disj : m.bRowPtr c i.val + 8 * (c.n * c.L_B) ≤ m.bRowPtr c (c.k - 1) := by
    have hi_lt : i.val + 1 ≤ c.k - 1 := by omega
    have h1 : (i.val + 1) * c.rowBytes ≤ (c.k - 1) * c.rowBytes := Nat.mul_le_mul_right _ hi_lt
    have h2 : i.val * c.rowBytes + c.rowBytes = (i.val + 1) * c.rowBytes := by ring
    have hrb : 8 * (c.n * c.L_B) = c.rowBytes := by unfold EuclidCfg.rowBytes; ring
    unfold EuclidMem.bRowPtr; omega
  obtain ⟨sf, rsf, hpf, hnt_sf, hm_sf, hsw1_sf, hsw2_sf⟩ :=
    euclidRowSwap_spec (ret := bodyBase + 129) (euclidLib_rowSwap hlib) (hm.bRowBufOk hc i.isLt) (hm.bRowBufOk hc last.isLt)
      (Or.inr (Or.inl hb_disj)) (by unfold EuclidCfg.rowWords; omega) (dbody_ret_lt hlib_lt (by decide))
      (by rw [hb8, ← Nat.add_assoc]) (by rw [hx1_8, show bodyBase + 121 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 129 by omega])
      (by rw [hrb8 .x10 (by decide), hrb7 .x10 (by decide), hrb6 .x10 (by decide), hrb5 .x10 (by decide), hx10_4,
              hrb3 .x6 (by decide), hx6_2, show rdW b1 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmb1], hf_u1.h_bBlock,
              hx5_3, hrb2 .x24 (by decide), hrb1 .x24 (by decide), hcs_u1 .x24 (by decide) (by decide), hx24,
              hrb2 .x7 (by decide), hx7_1, hf_u1.h_rowB, bv64_mul_nat, bv64_add]; rfl)
      (by rw [hrb8 .x11 (by decide), hrb7 .x11 (by decide), hx11_6, hrb5 .x6 (by decide), hrb4 .x6 (by decide), hrb3 .x6 (by decide),
              hx6_2, show rdW b1 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmb1], hf_u1.h_bBlock,
              hx5_5, hrb4 .x23 (by decide), hrb3 .x23 (by decide), hrb2 .x23 (by decide), hrb1 .x23 (by decide), hcs_u1 .x23 (by decide) (by decide), hx23,
              hrb4 .x7 (by decide), hrb3 .x7 (by decide), hrb2 .x7 (by decide), hx7_1, hf_u1.h_rowB, bv64_mul_nat, bv64_add]; rfl)
      (by rw [hrb8 .x12 (by decide), hx12_7, hrb6 .x19 (by decide), hrb5 .x19 (by decide), hrb4 .x19 (by decide), hrb3 .x19 (by decide),
              hrb2 .x19 (by decide), hrb1 .x19 (by decide), hf_u1.rx19, hrb6 .x20 (by decide), hrb5 .x20 (by decide), hrb4 .x20 (by decide),
              hrb3 .x20 (by decide), hrb2 .x20 (by decide), hrb1 .x20 (by decide), hf_u1.rx20, bv64_mul_nat]; rfl)
  have hcs_sf : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = u1.getReg reg := fun reg hcs h1 => by
    have hne' : IsNotTemp reg ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hnt_sf reg hne'.1, hrb8 reg h1, hrb7 reg hne'.2.2.2.2.2.2, hrb6 reg hne'.2.2.2.2.2.1, hrb5 reg hne'.2.1,
        hrb4 reg hne'.2.2.2.2.1, hrb3 reg hne'.2.1, hrb2 reg hne'.2.2.1, hrb1 reg hne'.2.2.2.1]
  have hm_u1_sf : MemExcept u1 sf (m.ModBody c) :=
    (MemExcept.of_mem_eq hmb8_eq _).trans (hm_sf.mono fun _ h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact dual_bRow_in_modBody hc i.isLt h1 h2
      · exact dual_bRow_in_modBody hc last.isLt h1 h2)
  have hB_f : readBasisMat sf c m = embedBlock c.a c.k hc.hak W' * B0 := by
    have h1 := readBasisMat_elemSwap hc hm i last hm_sf hsw1_sf hsw2_sf
    have hb8_B : readBasisMat b8 c m = readBasisMat st c m := (by ext r col; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmb8_eq] : readBasisMat b8 c m = readBasisMat u1 c m).trans hB_u1
    rw [h1, hb8_B, hinv.hB, embedBlock_mul, Matrix.mul_assoc]
  have hU_f : readUBlock sf c m = fun r : Fin c.k => if r.val = c.k - 1 then (u i : ℤ) else 0 := by
    have h1 : readUBlock sf c m = readUBlock u1 c m :=
      readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hmb8_eq _).trans hm_sf) fun a ⟨ha1, ha2⟩ => by
        have hbi := bRowPtr_bounds hc (m := m) i.isLt; have hbl := bRowPtr_bounds hc (m := m) last.isLt
        have hrb : 8 * c.rowWords = c.rowBytes := by unfold EuclidCfg.rowWords EuclidCfg.rowBytes; ring
        have hdisj := hm.hdisj_bu
        rintro (⟨b1, b2⟩ | ⟨b1, b2⟩) <;> rcases hdisj with h | h <;> omega
    rw [h1, hU_u1, hinv.hU]; ext r; rw [elemSwap_mulVec]
    by_cases hrl : r.val = c.k - 1
    · have hreq : r = last := Fin.ext hrl
      subst hreq; rw [ite_eq_left rfl, Equiv.swap_apply_right]
    · rw [ite_eq_right hrl]
      have hne_l : r ≠ last := fun h => hrl (congrArg Fin.val h)
      have hne_sw : Equiv.swap i last r ≠ i := fun h => by
        have hsw : r = Equiv.swap i last i := (Equiv.swap_apply_self i last r).symm.trans (congrArg (Equiv.swap i last) h)
        rw [Equiv.swap_apply_left] at hsw; exact hne_l hsw
      rw [hzero _ hne_sw]; rfl
  have hWy' : W' *ᵥ y0 = fun r : Fin c.k => if r.val = c.k - 1 then (u i : ℤ) else 0 := by
    dsimp only [W']; rw [← Matrix.mulVec_mulVec, hinv.hWy, ← hinv.hU, ← hU_u1]
    have h1 : readUBlock sf c m = readUBlock u1 c m :=
      readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hmb8_eq _).trans hm_sf) fun a ⟨ha1, ha2⟩ => by
        have hbi := bRowPtr_bounds hc (m := m) i.isLt; have hbl := bRowPtr_bounds hc (m := m) last.isLt
        have hrb : 8 * c.rowWords = c.rowBytes := by unfold EuclidCfg.rowWords EuclidCfg.rowBytes; ring
        have hdisj := hm.hdisj_bu
        rintro (⟨b1, b2⟩ | ⟨b1, b2⟩) <;> rcases hdisj with h | h <;> omega
    rw [← h1, hU_f]
  have hrun := (((GuardedRunsLe.of_exact (((ra1.thenDo ra2).thenDo ra3).thenDo ra4)).thenDo ru1).thenDo
    (GuardedRunsLe.of_exact (((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8))).thenDo rsf
  refine ⟨sf, hrun.mono (by omega) (by omega), hpf,
    hf_u1.preserve hc hm (fun reg hr => hcs_sf reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_u1_sf,
    (hcs_sf .x27 (by decide) (by decide)).trans ((hcs_u1 .x27 (by decide) (by decide)).trans hx27),
    hm_st_u1.trans hm_u1_sf, by rw [Matrix.det_mul, abs_mul, elemSwap_abs_det, hinv.hW, one_mul], hB_f, hWy', hU_f,
    fun r => by
      have hrow : ∀ t : Fin c.k, W' r t = W (Equiv.swap i last r) t := fun t => elemSwap_mulVec i last (fun s => W s t) r
      exact (le_of_eq (Finset.sum_congr rfl fun t _ => by rw [hrow t])).trans ((hinv.hl1 _).trans (hinv.hMC _))⟩

/-- Finalize (instrs 103..131 -> 132): handles `y0 = 0` (`a0 = 0`), swaps unique nonzero `u[i]` to
index `k - 1`, and returns `g = vecGcd y0` (or `1` if `g ≥ 2^64`) in `a0`. -/
private theorem dual_finalize {regions : MemoryRegions} {image : Image}
    {bodyBase C : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {y0 : Fin c.k → ℤ} {W : IntMat c.k} {u M : Fin c.k → ℕ} {i : Fin c.k}
    (hbody : SliceAt image bodyBase dualEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + DUAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + DUAL_LIB_OFF + 384) < 2 ^ 64)
    (hpc : st.pc = pcAt (bodyBase + 103)) (hf : EuclidFrameOk s0 st c m)
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 i.val)
    (hinv : DualAlgState hc B0 y0 C st m W u M)
    (hzero : ∀ t : Fin c.k, t ≠ i → u t = 0) :
    let g := vecGcd y0
    let cyc := 35 + 2 * (4 + 7 * c.L_z) + (3 + 10 * c.L_z) + (3 + 10 * c.rowWords)
    ∃ (sf : State) (Wf : IntMat c.k),
      GuardedRunsLe regions image st sf cyc cyc ∧
      sf.pc = pcAt (bodyBase + 132) ∧ EuclidFrameOk s0 sf c m ∧ MemExcept st sf (m.ModBody c) ∧
      |Wf.det| = 1 ∧
      readBasisMat sf c m = embedBlock c.a c.k hc.hak Wf * B0 ∧
      Wf *ᵥ y0 = (fun r : Fin c.k => if r.val = c.k - 1 then (g : ℤ) else 0) ∧
      readUBlock sf c m = (fun r : Fin c.k => if r.val = c.k - 1 then (g : ℤ) else 0) ∧
      (∀ r : Fin c.k, ∑ t : Fin c.k, (Wf r t).natAbs ≤ C) ∧
      sf.getReg .x10 = (if g = 0 then 0#64 else if g < 2 ^ 64 then BitVec.ofNat 64 g else 1#64) := by
  dsimp only
  have hsf := (dualBody_parts hbody).2.2
  have hLz_pos := hc.hLz; have hLz_lt := hc.hLz_lt; have hk_lt := hc.hk_lt; have hz_lt := hc.hz_lt
  have hiLz : i.val * c.L_z < 2 ^ 61 := by have : i.val * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega); omega
  have hgcd_eq : u i = vecGcd y0 := by
    rw [← vecGcd_mulVec_unimodular hinv.hW y0, hinv.hWy]
    have hs := vecGcd_single i (fun r : Fin c.k => (u r : ℤ)) (fun t ht => by rw [hzero t ht]; rfl)
    rw [Int.natAbs_natCast] at hs; exact hs.symm
  -- Instrs 103..108: x26 = u[i], euclidIsZero(u_i, L_z)
  obtain ⟨a1, ra1, ha1, hma1, hx5_1, hra1⟩ := step_mul_ex (regions := regions) (fetch_dual_stepFin hsf (k := 28) (by decide) hpc (by ring)) hpc (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx5_2, hra2⟩ := step_slli_ex (regions := regions) (fetch_dual_stepFin hsf (k := 29) (by decide) ha1 (by ring)) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx26_3, hra3⟩ := step_add_ex (regions := regions) (fetch_dual_stepFin hsf (k := 30) (by decide) ha2 (by ring)) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx10_4, hra4⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 31) (by decide) ha3 (by ring)) ha3 (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx11_5, hra5⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 32) (by decide) ha4 (by ring)) ha4 (by decide)
  obtain ⟨a6, ra6, ha6, hma6, hx1_6, hra6⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 33) (by decide) ha5 (by ring)) ha5 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma6_eq : a6.mem = st.mem := by rw [hma6, hma5, hma4, hma3, hma2, hma1]
  have h26_val : a3.getReg .x26 = BitVec.ofNat 64 (m.uElemPtr c i.val) := by
    rw [hx26_3, hra2 .x9 (by decide), hra1 .x9 (by decide), hf.rx9, hx5_2, hx5_1, hx24, hf.rx21, bv64_mul_nat, slli3_eq_mul8 hiLz, bv64_add]
    unfold EuclidMem.uElemPtr; congr 1; ring
  obtain ⟨a7, ra7, ha7, hma7, hcs7, hx10_7⟩ :=
    euclidIsZero_spec (ret := bodyBase + 109) (euclidLib_isZero hlib) (hm.uElemBufOk i.isLt).toRead (by omega) (dbody_ret_lt hlib_lt (by decide))
      (by rw [ha6, ← Nat.add_assoc]) (by rw [hx1_6, show bodyBase + 103 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 109 by omega])
      (by rw [hra6 .x10 (by decide), hra5 .x10 (by decide), hx10_4, h26_val])
      (by rw [hra6 .x11 (by decide), hx11_5, hra4 .x21 (by decide), hra3 .x21 (by decide), hra2 .x21 (by decide), hra1 .x21 (by decide), hf.rx21])
  have hma7_st : a7.mem = st.mem := hma7.trans hma6_eq
  have hcs7_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → reg ≠ .x26 → a7.getReg reg = st.getReg reg := fun reg hcs h1 h26 => by
    have hne' : reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs7 reg hcs, hra6 reg h1, hra5 reg hne'.2.2, hra4 reg hne'.2.1, hra3 reg h26, hra2 reg hne'.1, hra1 reg hne'.1]
  have hf7 : EuclidFrameOk s0 a7 c m := hf.preserve hc hm (fun reg hr => hcs7_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq hma7_st _)
  have hUi_6 : getU a6 (m.uElemPtr c i.val) c.L_z = u i := (getU_congr fun k _ => by unfold rdW MachineState.getMem; rw [hma6_eq]).trans (dual_getU_of_state hinv i)
  have hpre7 := (GuardedRunsLe.of_exact (((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6)).thenDo ra7
  by_cases hg0 : vecGcd y0 = 0
  · have hui0 : u i = 0 := hgcd_eq.trans hg0
    obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_beq_nt_ex (regions := regions) (fetch_dual_stepFin hsf (k := 34) (by decide) ha7 (by ring)) ha7
      (by rw [hx10_7, ite_eq_left (hUi_6.trans hui0), getReg_x0]; decide)
    obtain ⟨b2, rb2, hb2, hmb2, hx10_b2, hrb2⟩ := step_li12_ex (regions := regions) (fetch_dual_stepFin hsf (k := 35) (by decide) hb1 (by ring)) hb1 (by decide)
    obtain ⟨sf, rb3, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_dual_stepFin hsf (k := 36) (by decide) hb2 (by ring)) hb2 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
    have hmf_st : sf.mem = st.mem := by rw [hmf, hmb2, hmb1, hma7_st]
    have hall0 : ∀ r : Fin c.k, (u r : ℤ) = if r.val = c.k - 1 then (vecGcd y0 : ℤ) else 0 := fun r => by
      have hur : u r = 0 := by
        by_cases hri : r = i
        · subst hri; exact hui0
        · exact hzero r hri
      rw [hur, hg0]; split_ifs <;> rfl
    refine ⟨sf, W, (hpre7.thenDo (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3))).mono (by omega) (by omega),
      hpf, hf7.preserve hc hm (fun reg hr => (hrf reg).trans ((hrb2 reg (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hrb1 reg))) (MemExcept.of_mem_eq (hmf.trans (hmb2.trans hmb1)) _),
      MemExcept.of_mem_eq hmf_st _, hinv.hW, (hinv.of_mem_eq hmf_st).hB,
      hinv.hWy.trans (funext hall0), (hinv.of_mem_eq hmf_st).hU.trans (funext hall0),
      fun r => (hinv.hl1 r).trans (hinv.hMC r), by rw [hrf .x10, hx10_b2, sext12_zero, ite_eq_left hg0]⟩
  · have hunz : getU a6 (m.uElemPtr c i.val) c.L_z ≠ 0 := by rw [hUi_6, hgcd_eq]; exact hg0
    obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_beq_taken_ex (regions := regions) (fetch_dual_stepFin hsf (k := 34) (by decide) ha7 (by ring)) ha7
      (by rw [hx10_7, ite_eq_right hunz, getReg_x0]) (pcAt_br bodyBase (by omega) (by decide) (by decide))
    obtain ⟨b2, rb2, hb2, hmb2, hx23_b2, hrb2⟩ := step_addi_ex (regions := regions) (fetch_dual_stepFin hsf (k := 37) (by decide) hb1 (by ring)) hb1 (by decide)
    obtain ⟨b3, rb3, hb3, hmb3, hx5_b3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_dual_stepFin hsf (k := 38) (by decide) hb2 (by ring)) hb2 (by decide)
    obtain ⟨b4, rb4, hb4, hmb4, hx5_b4, hrb4⟩ := step_slli_ex (regions := regions) (fetch_dual_stepFin hsf (k := 39) (by decide) hb3 (by ring)) hb3 (by decide)
    obtain ⟨b5, rb5, hb5, hmb5, hx27_b5, hrb5⟩ := step_add_ex (regions := regions) (fetch_dual_stepFin hsf (k := 40) (by decide) hb4 (by ring)) hb4 (by decide)
    have hmb5_st : b5.mem = st.mem := by rw [hmb5, hmb4, hmb3, hmb2, hmb1, hma7_st]
    have hlastLz : (c.k - 1) * c.L_z < 2 ^ 61 := by have : (c.k - 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega); omega
    have h23_b5 : b5.getReg .x23 = BitVec.ofNat 64 (c.k - 1) := by
      rw [hrb5 .x23 (by decide), hrb4 .x23 (by decide), hrb3 .x23 (by decide), hx23_b2, hrb1 .x18, hf7.rx18]
      exact bv64_sub_one hc.hk_pos (by omega)
    have h24_b5 : b5.getReg .x24 = BitVec.ofNat 64 i.val := by
      rw [hrb5 .x24 (by decide), hrb4 .x24 (by decide), hrb3 .x24 (by decide), hrb2 .x24 (by decide), hrb1 .x24, hcs7_st .x24 (by decide) (by decide) (by decide), hx24]
    have h26_b5 : b5.getReg .x26 = BitVec.ofNat 64 (m.uElemPtr c i.val) := by
      rw [hrb5 .x26 (by decide), hrb4 .x26 (by decide), hrb3 .x26 (by decide), hrb2 .x26 (by decide), hrb1 .x26,
          hcs7 .x26 (by decide), hra6 .x26 (by decide), hra5 .x26 (by decide), hra4 .x26 (by decide), h26_val]
    have h27_b5 : b5.getReg .x27 = BitVec.ofNat 64 (m.uElemPtr c (c.k - 1)) := by
      rw [hx27_b5, hrb4 .x9 (by decide), hrb3 .x9 (by decide), hrb2 .x9 (by decide), hrb1 .x9, hf7.rx9,
          hx5_b4, hx5_b3, hx23_b2, hrb1 .x18, hf7.rx18, bv64_sub_one hc.hk_pos (by omega),
          hrb2 .x21 (by decide), hrb1 .x21, hf7.rx21, bv64_mul_nat, slli3_eq_mul8 hlastLz, bv64_add]
      unfold EuclidMem.uElemPtr; congr 1; ring
    have hf_b5 : EuclidFrameOk s0 b5 c m := hf7.preserve hc hm (fun reg hr => by
      have hne' : reg ≠ .x5 ∧ reg ≠ .x23 ∧ reg ≠ .x27 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hrb5 reg hne'.2.2, hrb4 reg hne'.1, hrb3 reg hne'.1, hrb2 reg hne'.2.1, hrb1 reg]) (MemExcept.of_mem_eq (by rw [hmb5, hmb4, hmb3, hmb2, hmb1]) _)
    set last : Fin c.k := ⟨c.k - 1, by have := hc.hk_pos; omega⟩
    have hsw_branch : ∃ (u1 : State) (Wf : IntMat c.k),
        GuardedRunsLe regions image b5 u1 (17 + (3 + 10 * c.L_z) + (3 + 10 * c.rowWords)) (17 + (3 + 10 * c.L_z) + (3 + 10 * c.rowWords)) ∧
        u1.pc = pcAt (bodyBase + 129) ∧ EuclidFrameOk s0 u1 c m ∧
        u1.getReg .x27 = BitVec.ofNat 64 (m.uElemPtr c (c.k - 1)) ∧ MemExcept b5 u1 (m.ModBody c) ∧
        |Wf.det| = 1 ∧ readBasisMat u1 c m = embedBlock c.a c.k hc.hak Wf * B0 ∧
        Wf *ᵥ y0 = (fun r : Fin c.k => if r.val = c.k - 1 then (vecGcd y0 : ℤ) else 0) ∧
        readUBlock u1 c m = (fun r : Fin c.k => if r.val = c.k - 1 then (vecGcd y0 : ℤ) else 0) ∧
        (∀ r : Fin c.k, ∑ t : Fin c.k, (Wf r t).natAbs ≤ C) := by
      by_cases hil : i = last
      · obtain ⟨u1, rsw, hu1, hmu1, hru1⟩ := step_beq_taken_ex (regions := regions) (fetch_dual_stepFin hsf (k := 41) (by decide) hb5 (by ring)) hb5
          (by rw [h24_b5, h23_b5, hil]) (pcAt_br bodyBase (by omega) (by decide) (by decide))
        have hmu1_st : u1.mem = st.mem := hmu1.trans hmb5_st
        have hvec_eq : (fun r : Fin c.k => (u r : ℤ)) = (fun r : Fin c.k => if r.val = c.k - 1 then (vecGcd y0 : ℤ) else 0) := by
          ext r; by_cases hrl : r.val = c.k - 1
          · have hri : r = i := (Fin.ext hrl).trans hil.symm
            rw [ite_eq_left hrl, hri, hgcd_eq]
          · have hri : r ≠ i := fun h => hrl (by rw [h, hil])
            rw [ite_eq_right hrl, hzero r hri]; rfl
        exact ⟨u1, W, (GuardedRunsLe.of_exact rsw).mono (by omega) (by omega), hu1,
          hf_b5.preserve hc hm (fun reg _ => hru1 reg) (MemExcept.of_mem_eq hmu1 _), (hru1 .x27).trans h27_b5,
          MemExcept.of_mem_eq hmu1 _, hinv.hW, (hinv.of_mem_eq hmu1_st).hB, hinv.hWy.trans hvec_eq,
          (hinv.of_mem_eq hmu1_st).hU.trans hvec_eq, fun r => (hinv.hl1 r).trans (hinv.hMC r)⟩
      · have hne_bv : b5.getReg .x24 ≠ b5.getReg .x23 := by
          rw [h24_b5, h23_b5]; intro h; have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; exact hil (Fin.ext this)
        obtain ⟨c0, rc0, hc0, hmc0, hrc0⟩ := step_beq_nt_ex (regions := regions) (fetch_dual_stepFin hsf (k := 41) (by decide) hb5 (by ring)) hb5 hne_bv
        obtain ⟨u1, rsw, hu1, hf_u1, hx27_u1, hm_u1, hWf, hBf, hWyf, hUf, hl1f⟩ :=
          dual_finalize_swap hbody hlib hc hm hlib_lt hil (by rw [hc0, show bodyBase + 112 + 1 + 1 + 1 + 1 + 1 = bodyBase + 117 by omega])
            (hf_b5.preserve hc hm (fun reg _ => hrc0 reg) (MemExcept.of_mem_eq hmc0 _))
            ((hrc0 .x23).trans h23_b5) ((hrc0 .x24).trans h24_b5) ((hrc0 .x26).trans h26_b5) ((hrc0 .x27).trans h27_b5)
            (hinv.of_mem_eq (hmc0.trans hmb5_st)) hzero
        rw [hgcd_eq] at hWyf hUf
        exact ⟨u1, _, ((GuardedRunsLe.of_exact rc0).thenDo rsw).mono (by omega) (by omega), hu1, hf_u1, hx27_u1,
          (MemExcept.of_mem_eq hmc0 _).trans hm_u1, hWf, hBf, hWyf, hUf, hl1f⟩
    obtain ⟨u1, Wf, rsw, hu1, hf_u1, hx27_u1, hm_u1, hWf, hBf, hWyf, hUf, hl1f⟩ := hsw_branch
    obtain ⟨e1, re1, he1, hme1, hx10_e1, hre1⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 54) (by decide) hu1 (by ring)) hu1 (by decide)
    obtain ⟨e2, re2, he2, hme2, hx11_e2, hre2⟩ := step_mv_ex (regions := regions) (fetch_dual_stepFin hsf (k := 55) (by decide) he1 (by ring)) he1 (by decide)
    obtain ⟨e3, re3, he3, hme3, hx1_e3, hre3⟩ := step_jal_ex (regions := regions) (fetch_dual_stepFin hsf (k := 56) (by decide) he2 (by ring)) he2 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
    have hme3_eq : e3.mem = u1.mem := by rw [hme3, hme2, hme1]
    obtain ⟨sf, rsf, hpf, hmf, hcsf, hx10f⟩ :=
      euclidRetGcd_spec (ret := bodyBase + 132) (euclidLib_retGcd hlib) (hm.uElemBufOk last.isLt).toRead hLz_pos (by omega) (dbody_ret_lt hlib_lt (by decide))
        (by rw [he3, ← Nat.add_assoc]) (by rw [hx1_e3, show bodyBase + 129 + 1 + 1 + 1 = bodyBase + 132 by omega])
        (by rw [hre3 .x10 (by decide), hre2 .x10 (by decide), hx10_e1, hx27_u1])
        (by rw [hre3 .x11 (by decide), hx11_e2, hre1 .x21 (by decide), hf_u1.rx21])
    have hmf_u1 : sf.mem = u1.mem := hmf.trans hme3_eq
    have hu_e3 : getU e3 (m.uElemPtr c (c.k - 1)) c.L_z = vecGcd y0 := by
      have h1 : getS e3 (m.uElemPtr c (c.k - 1)) c.L_z = (vecGcd y0 : ℤ) := by
        have hlast := congrFun hUf last; rw [ite_eq_left rfl] at hlast
        exact (getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hme3_eq]).trans hlast
      unfold getS at h1; dsimp only at h1; have hlt := getU_lt e3 (m.uElemPtr c (c.k - 1)) c.L_z
      by_cases h : getU e3 (m.uElemPtr c (c.k - 1)) c.L_z < 2 ^ (64 * c.L_z - 1)
      · rw [ite_eq_left h] at h1; exact_mod_cast h1
      · rw [ite_eq_right h] at h1; omega
    have hrun := (((hpre7.thenDo (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))).thenDo rsw).thenDo
      (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))).thenDo rsf
    refine ⟨sf, Wf, hrun.mono (by omega) (by omega), hpf,
      hf_u1.preserve hc hm (fun reg hr => by
        have hne' : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hcsf reg (isCalleeSaved_of_persist hr), hre3 reg hne'.1, hre2 reg hne'.2.2, hre1 reg hne'.2.1]) (MemExcept.of_mem_eq hmf_u1 _),
      ((MemExcept.of_mem_eq hmb5_st _).trans hm_u1).trans (MemExcept.of_mem_eq hmf_u1 _),
      hWf, (by ext r col; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmf_u1] : readBasisMat sf c m = readBasisMat u1 c m).trans hBf,
      hWyf, (by ext r; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmf_u1] : readUBlock sf c m = readUBlock u1 c m).trans hUf,
      hl1f, by rw [hx10f, hu_e3, ite_eq_right hg0]⟩

-- =====================================================================
-- Section 4: Full Relocatable `dualEuclid_spec` & `dualEuclid_full_guarantees`
-- =====================================================================

/-- **Full RV64IM Specification for `dualEuclidCode` (579 instrs, zero stack, 0 `DIV`/`REM`):**
Runs from `pcAt base` to any 4-byte-aligned `retPC : BitVec 64` within `dualEuclidCyc c Bu` cycles,
preserves ALL 14 `IsFullCalleeSaved` registers (`sp + ra, s0..s11`), modifies ONLY `m.ModP c`,
returns exact `g = vecGcd y0` (or `1` if `g ≥ 2^64`, `0` if `y0 = 0`) in `a0`, and exhibits an
exact unimodular witness `W ∈ GL_k(ℤ)` with `B' = embedBlock a k hak W * B0`,
`W *ᵥ y0 = (0, ..., 0, g)`, and zero-blowup `L_1` row-norm bound `∀ r, ∑ t, |W r t| ≤ max (2 * uMax y0) 1`. -/
theorem dualEuclid_spec {regions : MemoryRegions} {image : Image}
    {base Bu : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 : State} {retPC : BitVec 64}
    (hcode : SliceAt image base dualEuclidCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hd : EuclidMem.DescMatches s0 c m)
    (hcode_lt : 0x1000 + 4 * (base + 579) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hu_bu : uMax (readZBlock s0 c m) < 2 ^ Bu)
    (huy_fit : uMax (readZBlock s0 c m) < 2 ^ (64 * c.L_z - 1))
    (hC_fit : max (2 * uMax (readZBlock s0 c m)) 1 * blockMax (readBasisMat s0 c m) c.a c.k hc.hak < 2 ^ (64 * c.L_B - 1)) :
    let B0 := readBasisMat s0 c m
    let y0 := readZBlock s0 c m
    let g := vecGcd y0
    ∃ (sf : State) (W : IntMat c.k),
      GuardedRunsLe regions image s0 sf (dualEuclidCyc c Bu) (dualEuclidCyc c Bu) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModP c) ∧
      |W.det| = 1 ∧
      readBasisMat sf c m = embedBlock c.a c.k hc.hak W * B0 ∧
      W *ᵥ y0 = (fun r : Fin c.k => if r.val = c.k - 1 then (g : ℤ) else 0) ∧
      readUBlock sf c m = (fun r : Fin c.k => if r.val = c.k - 1 then (g : ℤ) else 0) ∧
      (∀ r : Fin c.k, ∑ t : Fin c.k, (W r t).natAbs ≤ max (2 * uMax y0) 1) ∧
      sf.getReg .x10 = (if g = 0 then 0#64 else if g < 2 ^ 64 then BitVec.ofNat 64 g else 1#64) := by
  dsimp only
  set B0 := readBasisMat s0 c m
  set y0 := readZBlock s0 c m
  set C := max (2 * uMax y0) 1
  obtain ⟨hsl_pro, hsl_body, hsl_epi, hsl_lib⟩ := dual_slices hcode
  have hinit := (dualBody_parts hsl_body).1
  have hlib_lt := dbody_lt_of_code hcode_lt
  obtain ⟨s1, r1, hp1, hf1, hx23_1, hm1⟩ := euclidPrologue_spec hsl_pro hc hm hd hpc hx10
  have hm_01 : MemExcept s0 s1 (m.ModP c) :=
    MemExcept.of_memOnlyIn hm1 fun _ h1 h2 => Or.inr (Or.inr ⟨h1, by unfold EuclidCfg.scratchWords; omega⟩)
  -- Instrs 0..3: biCopy(u, z, k * L_z)
  obtain ⟨b1, rb1, hb1, hmb1, hx10_1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 0) (by decide) hp1) hp1 (by decide)
  obtain ⟨b2, rb2, hb2, hmb2, hx11_2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hinit (k := 1) (by decide) hb1) hb1 (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx12_3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hinit (k := 2) (by decide) hb2) hb2 (by decide)
  obtain ⟨b4, rb4, hb4, hmb4, hx1_4, hrb4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hinit (k := 3) (by decide) hb3) hb3 (pcAt_jl (base + 48) (by omega) (by decide) (by decide)) (by decide)
  have hmb4_eq : b4.mem = s1.mem := by rw [hmb4, hmb3, hmb2, hmb1]
  obtain ⟨b5, rb5, hb5, hnt5, hm5, hcp5⟩ :=
    biCopy_spec (ret := base + 48 + 4) (euclidLib_biCopy hsl_lib) hm.hu hm.hz (Or.inr hm.hdisj_zu.symm) (by have := hc.hz_lt; omega) (dbody_ret_lt hlib_lt (by decide))
      (by rw [hb4, ← Nat.add_assoc]) (by rw [hx1_4, show base + 48 + 0 + 1 + 1 + 1 + 1 = base + 48 + 4 by omega])
      (by rw [hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_1, hf1.rx9])
      (by rw [hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_2, hrb1 .x23 (by decide), hx23_1])
      (by rw [hrb4 .x12 (by decide), hx12_3, hrb2 .x18 (by decide), hrb1 .x18 (by decide), hf1.rx18,
              hrb2 .x21 (by decide), hrb1 .x21 (by decide), hf1.rx21, bv64_mul_nat])
  have hm_s1_b5 : MemExcept s1 b5 (m.ModBody c) :=
    (MemExcept.of_mem_eq hmb4_eq _).trans (MemExcept.of_memOnlyIn hm5 fun _ h1 h2 => Or.inr (Or.inl ⟨h1, by
      have : 8 * (c.k * c.L_z) = 8 * c.k * c.L_z := by ring
      omega⟩))
  have hf_b5 : EuclidFrameOk s0 b5 c m := hf1.preserve hc hm (fun reg hr => by
    have hne : IsNotTemp reg ∧ reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hnt5 reg hne.1, hrb4 reg hne.2.1, hrb3 reg hne.2.2.2.2, hrb2 reg hne.2.2.2.1, hrb1 reg hne.2.2.1]) hm_s1_b5
  have hB_b5 : readBasisMat b5 c m = B0 :=
    (readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hmb4_eq _).trans (dualMemExcept_range hm5)) fun a ⟨ha1, ha2⟩ ⟨u1, u2⟩ => by
      have hdisj := hm.hdisj_bu; rcases hdisj with h | h <;> omega).trans
    (readBasisMat_eq_of_not_B hm (dualMemExcept_range hm1) fun a ⟨ha1, ha2⟩ ⟨s1', s2'⟩ => by
      have hdisj := hm.hdisj_bs; unfold EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega)
  have hU_b5 : readUBlock b5 c m = y0 := by
    ext r; refine getS_congr_ptr fun j hj => ?_
    have hidx : r.val * c.L_z + j < c.k * c.L_z := by
      have h1 : (r.val + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have h2 : r.val * c.L_z + c.L_z = (r.val + 1) * c.L_z := by ring
      omega
    have hu_eq : m.uElemPtr c r.val + 8 * j = m.u_ptr + 8 * (r.val * c.L_z + j) := by unfold EuclidMem.uElemPtr; ring
    have hz_eq : m.zElemPtr c r.val + 8 * j = m.z_ptr + 8 * (r.val * c.L_z + j) := by unfold EuclidMem.zElemPtr; ring
    rw [hu_eq, hz_eq, hcp5 _ hidx, show rdW b4 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hmb4_eq]]
    exact hm1.rdW_eq (by have := hm.hz.lt_pow64; omega) (by have hdisj := hm.hdisj_zs; unfold EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega)
  have hbm_fit : blockMax B0 c.a c.k hc.hak < 2 ^ (64 * c.L_B - 1) := by
    have h1 : 1 * blockMax B0 c.a c.k hc.hak ≤ C * blockMax B0 c.a c.k hc.hak := Nat.mul_le_mul_right _ (le_max_right _ _)
    omega
  -- Instrs 4..26: dual_sign_norm_loop
  obtain ⟨n1, rn1, hn1, hf_n1, hm_n1, Wn, un, Mn, hinv_n1⟩ :=
    dual_sign_norm_loop hsl_body hsl_lib hc hm hlib_lt huy_fit hbm_fit hb5 hf_b5 hB_b5 hU_b5
  -- Instrs 27..29: x24 = 0, if k < 2 goto 103 else dual_gcd_loop
  obtain ⟨g1, rg1, hg1, hmg1, hx24_g1, hrg1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hinit (k := 27) (by decide) hn1) hn1 (by decide)
  obtain ⟨g2, rg2, hg2, hmg2, hx5_g2, hrg2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hinit (k := 28) (by decide) hg1) hg1 (by decide)
  have hmg2_eq : g2.mem = n1.mem := hmg2.trans hmg1
  have hf_g2 : EuclidFrameOk s0 g2 c m := hf_n1.preserve hc hm (fun reg hr => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x24 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrg2 reg hne.1, hrg1 reg hne.2]) (MemExcept.of_mem_eq hmg2_eq _)
  have hk_lt := hc.hk_lt
  have hloop_res : ∃ (l1 : State) (Wl : IntMat c.k) (ul Ml : Fin c.k → ℕ) (i : Fin c.k),
      GuardedRunsLe regions image g2 l1 (1 + (c.k * Bu + 1) * dualGcdStepCyc c) (1 + (c.k * Bu + 1) * dualGcdStepCyc c) ∧
      l1.pc = pcAt (base + 48 + 103) ∧ EuclidFrameOk s0 l1 c m ∧ MemExcept g2 l1 (m.ModBody c) ∧
      l1.getReg .x24 = BitVec.ofNat 64 i.val ∧ DualAlgState hc B0 y0 C l1 m Wl ul Ml ∧
      (∀ t : Fin c.k, t ≠ i → ul t = 0) := by
    by_cases hk2 : 2 ≤ c.k
    · have hge2 : (g2.getReg .x5).toNat ≤ (g2.getReg .x18).toNat := by
        rw [hx5_g2, hf_g2.rx18, bv64_toNat_eq (by omega)]; change (2#64).toNat ≤ c.k; exact hk2
      obtain ⟨g3, rg3, hg3, hmg3, hrg3⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hinit (k := 29) (by decide) hg2) hg2 hge2
      have hpot : bitPot un ≤ c.k * Bu := bitPot_le_mul_bits un (fun t => lt_of_le_of_lt (hinv_n1.hu_le t) hu_bu)
      obtain ⟨l1, Wl, ul, Ml, i, rloop, hl1, hf_l1, hm_l1, hx24_l1, hinv_l1, hzero_l1⟩ :=
        dual_gcd_loop hsl_body hsl_lib hc hm hk2 hlib_lt huy_fit hC_fit (c.k * Bu) g3 Wn un Mn hpot
          (by rw [hg3, show base + 48 + 27 + 1 + 1 + 1 = base + 48 + 30 by omega])
          (hf_g2.preserve hc hm (fun reg _ => hrg3 reg) (MemExcept.of_mem_eq hmg3 _)) (hinv_n1.of_mem_eq (hmg3.trans hmg2_eq))
      exact ⟨l1, Wl, ul, Ml, i, ((GuardedRunsLe.of_exact rg3).thenDo rloop).mono (by omega) (by omega),
        hl1, hf_l1, (MemExcept.of_mem_eq hmg3 _).trans hm_l1, hx24_l1, hinv_l1, hzero_l1⟩
    · have hlt2 : (g2.getReg .x18).toNat < (g2.getReg .x5).toNat := by
        rw [hx5_g2, hf_g2.rx18, bv64_toNat_eq (by omega)]
        change c.k < (2#64).toNat; rw [show (2#64).toNat = 2 from rfl]; omega
      obtain ⟨l1, rg3, hl1, hmg3, hrg3⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hinit (k := 29) (by decide) hg2) hg2 hlt2
        (pcAt_br (base + 48) (by omega) (by decide) (by decide))
      exact ⟨l1, Wn, un, Mn, ⟨0, hc.hk_pos⟩, (GuardedRunsLe.of_exact rg3).mono (by omega) (by omega), hl1,
        hf_g2.preserve hc hm (fun reg _ => hrg3 reg) (MemExcept.of_mem_eq hmg3 _), MemExcept.of_mem_eq hmg3 _,
        by rw [hrg3 .x24, hrg2 .x24 (by decide), hx24_g1, sext12_zero], hinv_n1.of_mem_eq (hmg3.trans hmg2_eq),
        fun t hne => absurd (Fin.ext (by omega)) hne⟩
  obtain ⟨l1, Wl, ul, Ml, i, rloop, hl1, hf_l1, hm_l1, hx24_l1, hinv_l1, hzero_l1⟩ := hloop_res
  obtain ⟨f1, Wf, rf1, hp_f1, hf_f1, hm_f1, hWf, hBf, hWyf, hUf, hl1f, hx10_f1⟩ :=
    dual_finalize hsl_body hsl_lib hc hm hlib_lt hl1 hf_l1 hx24_l1 hinv_l1 hzero_l1
  obtain ⟨sf, repi, hpf, hmf_epi, hx10_sf, hfull_sf⟩ :=
    euclidEpilogue_spec hsl_epi hm hf_f1 hra halign (by rw [hp_f1, show base + 48 + 132 = base + 180 by omega])
  have hm_body : MemExcept s1 f1 (m.ModBody c) :=
    (((hm_s1_b5.trans hm_n1).trans (MemExcept.of_mem_eq hmg2_eq _)).trans hm_l1).trans hm_f1
  have hm_tot : MemExcept s0 sf (m.ModP c) :=
    (hm_01.trans (hm_body.mono fun _ h => m.modBody_imp_modP h)).trans (MemExcept.of_mem_eq hmf_epi _)
  have hrun := ((((((r1.thenDo (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4))).thenDo rb5).thenDo rn1).thenDo
    (GuardedRunsLe.of_exact (rg1.thenDo rg2))).thenDo rloop).thenDo rf1).thenDo repi
  have h8 : 8 * (c.k * c.L_z) = 8 * c.k * c.L_z := by ring
  refine ⟨sf, Wf, hrun.mono (by unfold dualEuclidCyc; omega) (by unfold dualEuclidCyc; omega),
    hpf, hfull_sf, hm_tot, hWf,
    (by ext r col; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmf_epi] : readBasisMat sf c m = readBasisMat f1 c m).trans hBf,
    hWyf,
    (by ext r; exact getS_congr fun k _ => by unfold rdW MachineState.getMem; rw [hmf_epi] : readUBlock sf c m = readUBlock f1 c m).trans hUf,
    hl1f, hx10_sf.trans hx10_f1⟩

/-- **End-to-End Mathematical & RV64IM Guarantees for Sorting-GCD `dualEuclidCode` (nonzero `y`):**
Combines `dualEuclid_spec` with `dual_euclid_of_witness`, `rowMax_le_of_l1_bound`, and
`rowVec_norm_sq_le_of_l1_bound` (`EuclidMathCore`/`EuclidMath`) to deliver:
- Exact RV64IM execution, `JALR` return to `retPC`, all 14 `IsFullCalleeSaved`, strict `MemExcept`,
- Exact `a0` return (`g` if `< 2^64` else `1`) and `g = vecGcd y ≥ 1`,
- Unimodular witness `W ∈ GL_k(ℤ)` with `rowLattice B' = rowLattice B0`, `dualLattice` preserved,
  `|det B'| = |det B0|`, prefix `< a` and suffix `≥ a + k` unchanged,
- Exact dual pairing (`⟪y_dual, B'[j]⟫ = 0` for `j < a+k-1`, `= g` at `a+k-1`) and Cauchy–Schwarz
  dual GS lower bounds `g / ‖y_dual‖ ≤ ‖b*_{a+k-1}'‖` and `1 / ‖y_dual‖ ≤ ‖b*_{a+k-1}'‖`,
- Zero-blowup `L_1` row-norm bound `∀ r, ∑ t, |W r t| ≤ 2 * uMax y0`,
- Linear `L_∞` entry bound `blockMax B' ≤ 2 * uMax y0 * blockMax B0`,
- Euclidean squared-norm bound `‖rowVec B' (a+r)‖² ≤ (2 * uMax y0)² * R` (zero factor of `k`!). -/
theorem dualEuclid_full_guarantees {regions : MemoryRegions} {image : Image}
    {base Bu : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 : State} {retPC : BitVec 64}
    (hcode : SliceAt image base dualEuclidCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hd : EuclidMem.DescMatches s0 c m)
    (hcode_lt : 0x1000 + 4 * (base + 579) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hy_nz : readZBlock s0 c m ≠ 0)
    (hu_bu : uMax (readZBlock s0 c m) < 2 ^ Bu)
    (huy_fit : uMax (readZBlock s0 c m) < 2 ^ (64 * c.L_z - 1))
    (hC_fit : 2 * uMax (readZBlock s0 c m) * blockMax (readBasisMat s0 c m) c.a c.k hc.hak < 2 ^ (64 * c.L_B - 1)) :
    let B0 := readBasisMat s0 c m
    let y0 := readZBlock s0 c m
    let g := vecGcd y0
    let hlast : c.a + c.k - 1 < c.n := by have := hc.hak; have := hc.hk_pos; omega
    ∃ (sf : State) (W : IntMat c.k),
      let B' := readBasisMat sf c m
      GuardedRunsLe regions image s0 sf (dualEuclidCyc c Bu) (dualEuclidCyc c Bu) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModP c) ∧
      1 ≤ g ∧ |W.det| = 1 ∧ B' = embedBlock c.a c.k hc.hak W * B0 ∧
      sf.getReg .x10 = (if g < 2 ^ 64 then BitVec.ofNat 64 g else 1#64) ∧
      rowLattice B' = rowLattice B0 ∧
      dualLattice (rowLattice B') = dualLattice (rowLattice B0) ∧
      |B'.det| = |B0.det| ∧
      (∀ i : Fin c.n, i.val < c.a → B' i = B0 i) ∧
      (∀ i : Fin c.n, c.a + c.k ≤ i.val → B' i = B0 i) ∧
      (∀ y_dual : Compressor.Primal.Space c.n,
        (∀ j : Fin c.n, j.val < c.a → ⟪y_dual, rowVec B0 j⟫ = 0) →
        (∀ r : Fin c.k, ⟪y_dual, rowVec B0 ⟨c.a + r.val, by have := hc.hak; omega⟩⟫ = (y0 r : ℝ)) →
        (∀ j : Fin c.n, j.val < c.a + c.k - 1 → ⟪y_dual, rowVec B' j⟫ = 0) ∧
        ⟪y_dual, rowVec B' ⟨c.a + c.k - 1, hlast⟩⟫ = (g : ℝ) ∧
        0 < ‖y_dual‖ ∧
        (g : ℝ) / ‖y_dual‖ ≤ ‖gramSchmidt ℝ (rowVec B') ⟨c.a + c.k - 1, hlast⟩‖ ∧
        1 / ‖y_dual‖ ≤ ‖gramSchmidt ℝ (rowVec B') ⟨c.a + c.k - 1, hlast⟩‖) ∧
      (∀ r : Fin c.k, ∑ t : Fin c.k, (W r t).natAbs ≤ 2 * uMax y0) ∧
      blockMax B' c.a c.k hc.hak ≤ 2 * uMax y0 * blockMax B0 c.a c.k hc.hak ∧
      (∀ R : ℝ, 0 ≤ R →
        (∀ t : Fin c.k, ‖rowVec B0 ⟨c.a + t.val, by have := hc.hak; omega⟩‖ ^ 2 ≤ R) →
        ∀ r : Fin c.k, ‖rowVec B' ⟨c.a + r.val, by have := hc.hak; omega⟩‖ ^ 2 ≤ ((2 * uMax y0 : ℕ) : ℝ) ^ 2 * R) := by
  dsimp only
  have hu_pos : 1 ≤ uMax (readZBlock s0 c m) := by
    by_contra h0
    apply hy_nz; ext r
    have hle := natAbs_le_uMax (readZBlock s0 c m) r
    exact Int.natAbs_eq_zero.mp (by omega)
  have hmax_eq : max (2 * uMax (readZBlock s0 c m)) 1 = 2 * uMax (readZBlock s0 c m) :=
    Nat.max_eq_left (by omega)
  obtain ⟨sf, W, hrun, hpf, hcs, hmem, hW, hB, hWy, _, hl1, hx10f⟩ :=
    dualEuclid_spec hcode hc hm hd hcode_lt hpc hra halign hx10 hu_bu huy_fit (by rwa [hmax_eq])
  rw [hmax_eq] at hl1
  have hg_pos : 1 ≤ vecGcd (readZBlock s0 c m) := vecGcd_pos_of_ne_zero hy_nz
  have hg_ne0 : vecGcd (readZBlock s0 c m) ≠ 0 := by omega
  obtain ⟨_, hlat, hdlat, hdet, hpre, hsuf, hdual_pair⟩ :=
    dual_euclid_of_witness hc.hak hc.hk_pos (readBasisMat s0 c m) (readZBlock s0 c m) W (vecGcd (readZBlock s0 c m)) hW hg_pos hWy
  rw [← hB] at hlat hdlat hdet hpre hsuf hdual_pair
  rw [ite_eq_right hg_ne0] at hx10f
  refine ⟨sf, W, hrun, hpf, hcs, hmem, hg_pos, hW, hB, hx10f, hlat, hdlat, hdet, hpre, hsuf, hdual_pair, hl1, ?_, ?_⟩
  · rw [hB]; exact Finset.sup_le fun r _ => rowMax_le_of_l1_bound hc.hak (readBasisMat s0 c m) W r (hl1 r)
  · intro R hR0 hR r; rw [hB]; exact rowVec_norm_sq_le_of_l1_bound hc.hak (readBasisMat s0 c m) W r (hl1 r) hR0 hR

end Compressor.Adapters
