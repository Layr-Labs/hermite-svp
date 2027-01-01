import Submission.Compressor.Adapters.PrimalEuclidCore

/-!
# Verified Relocatable RV64IM Row-Basis Primal Euclid (`primalEuclid_spec`, `primalEuclid_full_guarantees`)

Second half of the verified relocatable RV64IM Primal Euclid subroutine (`primalEuclidCode`,
551 instrs, zero stack, 0 hardware `DIV`/`REM` ops):
- `primal_inner_abs_cmp` (instrs 24..42) & `primal_inner_loop` (instrs 16..79, fuel induction
  on `euclidMeasure u[r-1] u[r]`).
- `primal_outer_step` (instrs 5..15 + inner loop + 80..81).
- `primal_finalize_sign` & `primal_finalize` (instrs 82..103).
- `primalEuclid_spec` & `primalEuclid_full_guarantees`: full `JALR x0, ra, 0` return to any
  4-byte-aligned `retPC`, all 14 `IsFullCalleeSaved`, strict `MemExcept`, unimodular witness
  `W ∈ GL_k(ℤ)`, exact `B'[a] = (1/g) ∑ z_i B[a+i]`, exact GS norm identity
  `‖b_a^*'‖ = ‖π_a(B z)‖ / g ≤ ‖π_a(B z)‖`, and `blockMax B' ≤ max (primalPhi B z) (blockMax B)`.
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

-- =====================================================================
-- Section 1: Inner Loop (`inner_loop`, instrs 16..42 + fuel induction)
-- =====================================================================

/-- Instrs 24..42: computes `absA = |u[r]|`, `absB = |u[r-1]|`, `spill0 = flags`, compares `|u[r]|` vs `|u[r-1]|`. -/
private theorem primal_inner_abs_cmp {regions : MemoryRegions} {image : Image}
    {bodyBase r : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr1 : 1 ≤ r) (hrk : r < c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (hpc : st.pc = pcAt (bodyBase + 24))
    (hf : EuclidFrameOk s0 st c m) (hir : PrimalInnerRegs st c m r)
    (hur_fit : (readUBlock st c m ⟨r, hrk⟩).natAbs < 2 ^ (64 * c.L_z - 1))
    (hum_fit : (readUBlock st c m ⟨r - 1, by omega⟩).natAbs < 2 ^ (64 * c.L_z - 1)) :
    let ur := readUBlock st c m ⟨r, hrk⟩
    let um := readUBlock st c m ⟨r - 1, by omega⟩
    let cyc := 20 + 2 * (16 + 11 * c.L_z) + (4 + 11 * c.L_z)
    ∃ t : State, GuardedRunsLe regions image st t cyc cyc ∧
      t.pc = pcAt (if ur.natAbs < um.natAbs then bodyBase + 71 else bodyBase + 43) ∧
      EuclidFrameOk s0 t c m ∧ PrimalInnerRegs t c m r ∧
      MemExcept st t (m.ModBody c) ∧
      readBasisMat t c m = readBasisMat st c m ∧ readUBlock t c m = readUBlock st c m ∧
      getU t m.absAPtr c.L_z = ur.natAbs ∧ getU t (m.absBPtr c) c.L_z = um.natAbs ∧
      rdW t (m.scratch_ptr + 184) =
        let sr : BitVec 64 := if decide (ur < 0) then 1#64 else 0#64
        let sm : BitVec 64 := if decide (um < 0) then 1#64 else 0#64
        (sr <<< (1 : BitVec 6).toNat) ||| (sr ^^^ sm) := by
  dsimp only
  set ur := readUBlock st c m ⟨r, hrk⟩
  set um := readUBlock st c m ⟨r - 1, by omega⟩
  have hrm_lt : r - 1 < c.k := by omega
  have hsr := hm.hscratch.toRead; have hLz_lt := hc.hLz_lt; have hLz_pos := hc.hLz
  have hsw : 28 ≤ c.scratchWords := by unfold EuclidCfg.scratchWords; omega
  have hdisj_us := hm.hdisj_us
  have hdisj_u_s : ∀ {idx : Nat}, idx < c.k → m.uElemPtr c idx + 8 * c.L_z ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.uElemPtr c idx := by
    intro idx hidx
    have h1 : (idx + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * idx * c.L_z + 8 * c.L_z = 8 * ((idx + 1) * c.L_z) := by ring
    unfold EuclidMem.uElemPtr; rcases hdisj_us with h | h <;> omega
  obtain ⟨a1, ra1, ha1, hma1, hx10_1, hra1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 24) (by decide) hpc) hpc hsr (i := 16) (by omega) (by rw [hf.rx8]; exact bv64_slot_addr m.scratch_ptr 16 (by decide)) (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 25) (by decide) ha1) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx12_3, hra3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 26) (by decide) ha2) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx1_4, hra4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 27) (by decide) ha3) ha3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma4_eq : a4.mem = st.mem := by rw [hma4, hma3, hma2, hma1]
  have hgs_ur4 : getS a4 (m.uElemPtr c r) c.L_z = ur := getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma4_eq]
  obtain ⟨a5, ra5, ha5, hcs5, hm5, habsA5, hx10_5⟩ :=
    euclidAbs_spec (ret := bodyBase + 28) hlib hm.absABufOk (hm.uElemBufOk hrk).toRead
      (Or.inr (by unfold EuclidMem.absAPtr EuclidCfg.scratchWords at *; rcases hdisj_u_s hrk with h | h <;> omega))
      hLz_pos (by omega) (by rw [hgs_ur4]; exact hur_fit) hlib_lt (pbody_ret_lt hlib_lt (by decide))
      (by rw [ha4, ← Nat.add_assoc]) (by rw [hx1_4, show bodyBase + 24 + 1 + 1 + 1 + 1 = bodyBase + 28 by omega])
      (by rw [hra4 .x10 (by decide), hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, hf.h_absA])
      (by rw [hra4 .x11 (by decide), hra3 .x11 (by decide), hx11_2, hra1 .x24 (by decide), hir.rx24])
      (by rw [hra4 .x12 (by decide), hx12_3, hra2 .x21 (by decide), hra1 .x21 (by decide), hf.rx21])
  rw [hgs_ur4] at habsA5 hx10_5
  have hcs5_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → a5.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs5 reg hcs, hra4 reg h1, hra3 reg hne.2.2, hra2 reg hne.2.1, hra1 reg hne.1]
  have hm_st5 : MemExcept st a5 (m.ModBody c) :=
    (MemExcept.of_mem_eq hma4_eq _).trans (MemExcept.of_memOnlyIn hm5 fun _ h1 h2 => scratch_tail_in_modBody (by unfold EuclidMem.absAPtr; omega) (by unfold EuclidMem.absAPtr EuclidCfg.scratchWords; omega) h1 h2)
  have hf5 : EuclidFrameOk s0 a5 c m := hf.preserve hc hm (fun reg hr => hcs5_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_st5
  obtain ⟨a6, ra6, ha6, hwa6, hna6, hra6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hbody (k := 28) (by decide) ha5) ha5 hm.hscratch (i := 23) (by omega) (by rw [hf5.rx8]; exact bv64_slot_addr m.scratch_ptr 23 (by decide))
  have hm_56 : MemOnlyIn a5 a6 (m.scratch_ptr + 184) (m.scratch_ptr + 192) := fun a ha hd => hna6 a ha (by omega)
  have hf6 : EuclidFrameOk s0 a6 c m := hf5.preserve hc hm (fun reg _ => hra6 reg) (MemExcept.of_memOnlyIn hm_56 fun _ h1 h2 => scratch_tail_in_modBody le_rfl (by omega) h1 h2)
  obtain ⟨b1, rb1, hb1, hmb1, hx10_b1, hrb1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 29) (by decide) ha6) ha6 hsr (i := 17) (by omega) (by rw [hf6.rx8]; exact bv64_slot_addr m.scratch_ptr 17 (by decide)) (by decide)
  obtain ⟨b2, rb2, hb2, hmb2, hx11_b2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 30) (by decide) hb1) hb1 (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx12_b3, hrb3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 31) (by decide) hb2) hb2 (by decide)
  obtain ⟨b4, rb4, hb4, hmb4, hx1_b4, hrb4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 32) (by decide) hb3) hb3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hmb4_eq : b4.mem = a6.mem := by rw [hmb4, hmb3, hmb2, hmb1]
  have hm_st_a6 : MemOnlyIn st a6 (m.scratch_ptr + 184) (m.absAPtr + 8 * c.L_z) :=
    ((MemOnlyIn.of_mem_eq hma4_eq _ _).trans (hm5.mono (by unfold EuclidMem.absAPtr; omega) le_rfl)).trans
      (hm_56.mono le_rfl (by unfold EuclidMem.absAPtr; omega))
  have hgs_um4 : getS b4 (m.uElemPtr c (r - 1)) c.L_z = um := by
    rw [show getS b4 _ c.L_z = getS a6 _ c.L_z from getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmb4_eq]]
    exact hm_st_a6.getS_eq (hm.uElemBufOk hrm_lt).lt_pow64 (by unfold EuclidMem.absAPtr EuclidCfg.scratchWords at *; rcases hdisj_u_s hrm_lt with h | h <;> omega)
  obtain ⟨b5, rb5, hb5, hcs_b5, hm_b5, habsB5, hx10_b5⟩ :=
    euclidAbs_spec (ret := bodyBase + 33) hlib hm.absBBufOk (hm.uElemBufOk hrm_lt).toRead
      (Or.inr (by unfold EuclidMem.absBPtr EuclidCfg.scratchWords at *; rcases hdisj_u_s hrm_lt with h | h <;> omega))
      hLz_pos (by omega) (by rw [hgs_um4]; exact hum_fit) hlib_lt (pbody_ret_lt hlib_lt (by decide))
      (by rw [hb4, ← Nat.add_assoc]) (by rw [hx1_b4, show bodyBase + 28 + 1 + 1 + 1 + 1 + 1 = bodyBase + 33 by omega])
      (by rw [hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, hf6.h_absB])
      (by rw [hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2, hrb1 .x25 (by decide), hra6 .x25, hcs5_st .x25 (by decide) (by decide), hir.rx25])
      (by rw [hrb4 .x12 (by decide), hx12_b3, hrb2 .x21 (by decide), hrb1 .x21 (by decide), hf6.rx21])
  rw [hgs_um4] at habsB5 hx10_b5
  have hcs_b5_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → b5.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs_b5 reg hcs, hrb4 reg h1, hrb3 reg hne.2.2, hrb2 reg hne.2.1, hrb1 reg hne.1, hra6 reg, hcs5_st reg hcs h1]
  have hm_st_b5 : MemOnlyIn st b5 (m.scratch_ptr + 184) (m.absBPtr c + 8 * c.L_z) :=
    ((hm_st_a6.mono le_rfl (by unfold EuclidMem.absAPtr EuclidMem.absBPtr; omega)).trans
      (MemOnlyIn.of_mem_eq hmb4_eq _ _)).trans (hm_b5.mono (by unfold EuclidMem.absBPtr; omega) le_rfl)
  have hf_b5 : EuclidFrameOk s0 b5 c m := hf.preserve hc hm
    (fun reg hr => hcs_b5_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (MemExcept.of_memOnlyIn hm_st_b5 fun _ h1 h2 => scratch_tail_in_modBody le_rfl (by unfold EuclidMem.absBPtr EuclidCfg.scratchWords; omega) h1 h2)
  obtain ⟨c1, rc1, hc1, hmc1, hx5_c1, hrc1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 33) (by decide) hb5) hb5 hsr (i := 23) (by omega) (by rw [hf_b5.rx8]; exact bv64_slot_addr m.scratch_ptr 23 (by decide)) (by decide)
  obtain ⟨c2, rc2, hc2, hmc2, hx6_c2, hrc2⟩ := step_xor_ex (regions := regions) (fetch_of_slice hbody (k := 34) (by decide) hc1) hc1 (by decide)
  obtain ⟨c3, rc3, hc3, hmc3, hx5_c3, hrc3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hbody (k := 35) (by decide) hc2) hc2 (by decide)
  obtain ⟨c4, rc4, hc4, hmc4, hx5_c4, hrc4⟩ := step_or_ex (regions := regions) (fetch_of_slice hbody (k := 36) (by decide) hc3) hc3 (by decide)
  obtain ⟨c5, rc5, hc5, hwc5, hnc5, hrc5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hbody (k := 37) (by decide) hc4) hc4 hm.hscratch (i := 23) (by omega) (by rw [hrc4 .x8 (by decide), hrc3 .x8 (by decide), hrc2 .x8 (by decide), hrc1 .x8 (by decide), hf_b5.rx8]; exact bv64_slot_addr m.scratch_ptr 23 (by decide))
  have hm_c4 : c4.mem = b5.mem := by rw [hmc4, hmc3, hmc2, hmc1]
  have hm_b5_c5 : MemOnlyIn b5 c5 (m.scratch_ptr + 184) (m.scratch_ptr + 192) :=
    (MemOnlyIn.of_mem_eq hm_c4 _ _).trans (fun a ha hd => hnc5 a ha (by omega))
  have hm_st_c5 : MemOnlyIn st c5 (m.scratch_ptr + 184) (m.absBPtr c + 8 * c.L_z) :=
    hm_st_b5.trans (hm_b5_c5.mono le_rfl (by unfold EuclidMem.absBPtr; omega))
  have hcs_c5_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → c5.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrc5 reg, hrc4 reg hne.1, hrc3 reg hne.1, hrc2 reg hne.2, hrc1 reg hne.1, hcs_b5_st reg hcs h1]
  have hf_c5 : EuclidFrameOk s0 c5 c m := hf.preserve hc hm
    (fun reg hr => hcs_c5_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (MemExcept.of_memOnlyIn hm_st_c5 fun _ h1 h2 => scratch_tail_in_modBody le_rfl (by unfold EuclidMem.absBPtr EuclidCfg.scratchWords; omega) h1 h2)
  have hsr_b5 : rdW b5 (m.scratch_ptr + 184) = if ur < 0 then 1#64 else 0#64 := by
    have hlt := hm.hscratch.lt_pow64
    rw [hm_b5.rdW_eq (by omega) (Or.inl (by unfold EuclidMem.absBPtr; omega)),
        show rdW b4 _ = rdW a6 _ by unfold rdW MachineState.getMem; rw [hmb4_eq],
        show m.scratch_ptr + 184 = m.scratch_ptr + 8 * 23 by omega, hwa6, hx10_5]
  have hfl_c5 : rdW c5 (m.scratch_ptr + 184) =
      ((if decide (ur < 0) then 1#64 else 0#64) <<< (1 : BitVec 6).toNat) |||
      ((if decide (ur < 0) then 1#64 else 0#64) ^^^ (if decide (um < 0) then 1#64 else 0#64)) := by
    rw [show m.scratch_ptr + 184 = m.scratch_ptr + 8 * 23 by omega, hwc5, hx5_c4, hx5_c3, hrc3 .x6 (by decide),
        hrc2 .x5 (by decide), hx6_c2, hx5_c1, hrc1 .x10 (by decide), hx10_b5,
        show m.scratch_ptr + 8 * 23 = m.scratch_ptr + 184 by omega, hsr_b5]
    by_cases h1 : ur < 0 <;> by_cases h2 : um < 0 <;> simp only [h1, h2, decide_true, decide_false, ↓reduceIte] <;> rfl
  have habsA_c5 : getU c5 m.absAPtr c.L_z = ur.natAbs := by
    rw [hm_b5_c5.getU_eq hm.absABufOk.lt_pow64 (Or.inr (by unfold EuclidMem.absAPtr; omega)),
        hm_b5.getU_eq hm.absABufOk.lt_pow64 (Or.inl (by unfold EuclidMem.absAPtr EuclidMem.absBPtr; omega)),
        show getU b4 _ c.L_z = getU a6 _ c.L_z from getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmb4_eq],
        hm_56.getU_eq hm.absABufOk.lt_pow64 (Or.inr (by unfold EuclidMem.absAPtr; omega)), habsA5]
  have habsB_c5 : getU c5 (m.absBPtr c) c.L_z = um.natAbs :=
    (hm_b5_c5.getU_eq hm.absBBufOk.lt_pow64 (Or.inr (by unfold EuclidMem.absBPtr; omega))).trans habsB5
  obtain ⟨d1, rd1, hd1, hmd1, hx10_d1, hrd1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 38) (by decide) hc5) hc5 hsr (i := 16) (by omega) (by rw [hf_c5.rx8]; exact bv64_slot_addr m.scratch_ptr 16 (by decide)) (by decide)
  obtain ⟨d2, rd2, hd2, hmd2, hx11_d2, hrd2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 39) (by decide) hd1) hd1 hsr (i := 17) (by omega) (by rw [hrd1 .x8 (by decide), hf_c5.rx8]; exact bv64_slot_addr m.scratch_ptr 17 (by decide)) (by decide)
  obtain ⟨d3, rd3, hd3, hmd3, hx12_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 40) (by decide) hd2) hd2 (by decide)
  obtain ⟨d4, rd4, hd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 41) (by decide) hd3) hd3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hmd4_eq : d4.mem = c5.mem := by rw [hmd4, hmd3, hmd2, hmd1]
  obtain ⟨d5, rd5, hd5, hmd5, hcs_d5, hx10_d5⟩ :=
    biCmpU_spec (ret := bodyBase + 42) (euclidLib_biCmpU hlib) hm.absABufOk.toRead hm.absBBufOk.toRead (by omega) (pbody_ret_lt hlib_lt (by decide))
      (by rw [hd4, ← Nat.add_assoc]) (by rw [hx1_d4, show bodyBase + 33 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 42 by omega])
      (by rw [hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide), hx10_d1, hf_c5.h_absA])
      (by rw [hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2, show rdW d1 _ = rdW c5 _ by unfold rdW MachineState.getMem; rw [hmd1], hf_c5.h_absB])
      (by rw [hrd4 .x12 (by decide), hx12_d3, hrd2 .x21 (by decide), hrd1 .x21 (by decide), hf_c5.rx21])
  have hmd5_eq : d5.mem = c5.mem := hmd5.trans hmd4_eq
  have hcmp_val : d5.getReg .x10 = cmpValU ur.natAbs um.natAbs := by
    rw [hx10_d5, show getU d4 m.absAPtr c.L_z = ur.natAbs from (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmd4_eq]).trans habsA_c5,
        show getU d4 (m.absBPtr c) c.L_z = um.natAbs from (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmd4_eq]).trans habsB_c5]
  have hbr : ∃ tf : State, GuardedRuns regions image d5 tf 1 1 ∧ tf.mem = c5.mem ∧ (∀ reg, tf.getReg reg = d5.getReg reg) ∧
      tf.pc = pcAt (if ur.natAbs < um.natAbs then bodyBase + 71 else bodyBase + 43) := by
    by_cases hlt : ur.natAbs < um.natAbs
    · obtain ⟨tf, rtf, hpf, hmf, hrf⟩ := step_blt_taken_ex (regions := regions) (fetch_of_slice hbody (k := 42) (by decide) hd5) hd5
        (by rw [hcmp_val, cmpValU, ite_eq_left hlt, getReg_x0]; decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
      exact ⟨tf, rtf, hmf.trans hmd5_eq, hrf, by rw [hpf, ite_eq_left hlt]⟩
    · obtain ⟨tf, rtf, hpf, hmf, hrf⟩ := step_blt_nt_ex (regions := regions) (fetch_of_slice hbody (k := 42) (by decide) hd5) hd5
        (by rw [hcmp_val, cmpValU, ite_eq_right hlt, getReg_x0]; by_cases heq : ur.natAbs = um.natAbs <;> simp only [heq, ↓reduceIte] <;> decide)
      exact ⟨tf, rtf, hmf.trans hmd5_eq, hrf, by rw [hpf, ite_eq_right hlt]⟩
  obtain ⟨tf, rtf, hmtf, hrtf, hptf⟩ := hbr
  have hm_st_tf : MemOnlyIn st tf (m.scratch_ptr + 184) (m.absBPtr c + 8 * c.L_z) := hm_st_c5.trans (MemOnlyIn.of_mem_eq hmtf _ _)
  have hm_body_tf : MemExcept st tf (m.ModBody c) :=
    MemExcept.of_memOnlyIn hm_st_tf fun _ h1 h2 => scratch_tail_in_modBody le_rfl (by unfold EuclidMem.absBPtr EuclidCfg.scratchWords; omega) h1 h2
  have hcs_tf : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → tf.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrtf reg, hcs_d5 reg hcs, hrd4 reg h1, hrd3 reg hne.2.2, hrd2 reg hne.2.1, hrd1 reg hne.1, hcs_c5_st reg hcs h1]
  have hrun := (((((((GuardedRunsLe.of_exact (((ra1.thenDo ra2).thenDo ra3).thenDo ra4)).thenDo ra5).thenDo
    (GuardedRunsLe.of_exact ((((ra6.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4))).thenDo rb5).thenDo
    (GuardedRunsLe.of_exact ((((((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5).thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4))).thenDo rd5).thenDo
    (GuardedRunsLe.of_exact rtf))
  refine ⟨tf, hrun.mono (by omega) (by omega), hptf,
    hf.preserve hc hm (fun reg hr => hcs_tf reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) hm_body_tf,
    ⟨(hcs_tf .x23 (by decide) (by decide)).trans hir.rx23, (hcs_tf .x24 (by decide) (by decide)).trans hir.rx24,
     (hcs_tf .x25 (by decide) (by decide)).trans hir.rx25, (hcs_tf .x26 (by decide) (by decide)).trans hir.rx26,
     (hcs_tf .x27 (by decide) (by decide)).trans hir.rx27⟩,
    hm_body_tf,
    readBasisMat_eq_of_not_B hm (memExcept_range_of_onlyIn hm_st_tf) (fun a ⟨ha1, ha2⟩ ⟨s1, s2⟩ => by
      have hdisj := hm.hdisj_bs; unfold EuclidMem.absBPtr EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega),
    readUBlock_eq_of_not_U hm (memExcept_range_of_onlyIn hm_st_tf) (fun a ⟨ha1, ha2⟩ ⟨s1, s2⟩ => by
      unfold EuclidMem.absBPtr EuclidCfg.scratchWords at *; rcases hdisj_us with h | h <;> omega),
    (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmtf]).trans habsA_c5,
    (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmtf]).trans habsB_c5,
    (show rdW tf (m.scratch_ptr + 184) = rdW c5 (m.scratch_ptr + 184) by unfold rdW MachineState.getMem; rw [hmtf]).trans hfl_c5⟩

/-- Inner loop termination & correctness by induction on `fuel ≥ euclidMeasure u[r-1] u[r]`. -/
private theorem primal_inner_loop {regions : MemoryRegions} {image : Image}
    {bodyBase r : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 : State}
    {B0 : IntMat c.n} {z0 : Fin c.k → ℤ} {Phi0 : ℕ}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr1 : 1 ≤ r) (hrk : r < c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (huz_fit : uMax z0 < 2 ^ (64 * c.L_z - 1))
    (hphi_fit : Phi0 < 2 ^ (64 * c.L_B - 1)) :
    ∀ (fuel : Nat) (st : State),
      euclidMeasure (readUBlock st c m ⟨r - 1, by omega⟩) (readUBlock st c m ⟨r, hrk⟩) ≤ fuel →
      st.pc = pcAt (bodyBase + 16) →
      EuclidFrameOk s0 st c m → PrimalInnerRegs st c m r →
      PrimalAlgInv hc B0 z0 Phi0 st m r →
      ∃ sf : State, GuardedRunsLe regions image st sf ((fuel + 1) * primalStepCyc c) ((fuel + 1) * primalStepCyc c) ∧
        sf.pc = pcAt (bodyBase + 80) ∧
        EuclidFrameOk s0 sf c m ∧ sf.getReg .x23 = BitVec.ofNat 64 r ∧
        MemExcept st sf (m.ModBody c) ∧
        PrimalAlgInv hc B0 z0 Phi0 sf m (r - 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hmeas hpc hf hir halg
    obtain ⟨W, ha⟩ := halg
    have hur0 : readUBlock st c m ⟨r, hrk⟩ = 0 := by
      by_contra hne
      unfold euclidMeasure at hmeas; rw [ite_eq_right hne] at hmeas; split_ifs at hmeas <;> omega
    have hu0 : getU st (m.uElemPtr c r) c.L_z = 0 := (getS_eq_zero_iff_getU_zero hc.hLz).mp hur0
    obtain ⟨t1, r1, hp1, hm1, hx10_1, hr1_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 16) (by decide) hpc) hpc (by decide)
    obtain ⟨t2, r2, hp2, hm2, hx11_2, hr2_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 17) (by decide) hp1) hp1 (by decide)
    obtain ⟨t3, r3, hp3, hm3, hx1_3, hr3_t⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 18) (by decide) hp2) hp2 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
    have hm3_eq : t3.mem = st.mem := by rw [hm3, hm2, hm1]
    obtain ⟨t4, r4, hp4, hm4, hcs4, hx10_4⟩ :=
      euclidIsZero_spec (ret := bodyBase + 19) (euclidLib_isZero hlib) (hm.uElemBufOk hrk).toRead (by have := hc.hLz_lt; omega) (pbody_ret_lt hlib_lt (by decide))
        (by rw [hp3, ← Nat.add_assoc]) (by rw [hx1_3, show bodyBase + 16 + 1 + 1 + 1 = bodyBase + 19 by omega])
        (by rw [hr3_t .x10 (by decide), hr2_t .x10 (by decide), hx10_1, hir.rx24])
        (by rw [hr3_t .x11 (by decide), hx11_2, hr1_t .x21 (by decide), hf.rx21])
    have hu0_3 : getU t3 (m.uElemPtr c r) c.L_z = 0 := (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm3_eq]).trans hu0
    obtain ⟨sf, r5, hpf, hmf, hrf⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hbody (k := 19) (by decide) hp4) hp4
      (by rw [hx10_4, ite_eq_left hu0_3, getReg_x0]; decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
    have hmf_eq : sf.mem = st.mem := by rw [hmf, hm4, hm3_eq]
    have hcsf : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → sf.getReg reg = st.getReg reg := fun reg hcs h1 => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hrf reg, hcs4 reg hcs, hr3_t reg h1, hr2_t reg hne.2, hr1_t reg hne.1]
    have hrun := ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo r4).thenDo (GuardedRunsLe.of_exact r5)
    have hBf : readBasisMat sf c m = readBasisMat st c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_eq]
    have hUf : readUBlock sf c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_eq]
    refine ⟨sf, hrun.mono (by unfold primalStepCyc; omega) (by unfold primalStepCyc; omega), hpf,
      hf.preserve hc hm (fun reg hr => hcsf reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq hmf_eq _),
      (hcsf .x23 (by decide) (by decide)).trans hir.rx23, MemExcept.of_mem_eq hmf_eq _,
      ⟨W, ha.hW, hBf.trans ha.hB, by rw [hUf]; exact ha.hWt, fun t ht => by
        rw [hUf]; by_cases htr : t.val = r
        · exact (congrArg (readUBlock st c m) (Fin.ext htr)).trans hur0
        · exact ha.hzero t (by omega),
        by rw [hBf, hUf]; exact ha.hphi, by rw [hBf]; exact ha.hbm, fun t => by rw [hUf]; exact ha.hu_le t⟩⟩
  | succ fuel' ih =>
    intro st hmeas hpc hf hir halg
    obtain ⟨W, ha⟩ := halg
    set rf : Fin c.k := ⟨r, hrk⟩
    set rmf : Fin c.k := ⟨r - 1, by omega⟩
    have hrm_lt : r - 1 < c.k := by omega
    obtain ⟨t1, r1, hp1, hm1, hx10_1, hr1_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 16) (by decide) hpc) hpc (by decide)
    obtain ⟨t2, r2, hp2, hm2, hx11_2, hr2_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 17) (by decide) hp1) hp1 (by decide)
    obtain ⟨t3, r3, hp3, hm3, hx1_3, hr3_t⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 18) (by decide) hp2) hp2 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
    have hm3_eq : t3.mem = st.mem := by rw [hm3, hm2, hm1]
    obtain ⟨t4, r4, hp4, hm4, hcs4, hx10_4⟩ :=
      euclidIsZero_spec (ret := bodyBase + 19) (euclidLib_isZero hlib) (hm.uElemBufOk hrk).toRead (by have := hc.hLz_lt; omega) (pbody_ret_lt hlib_lt (by decide))
        (by rw [hp3, ← Nat.add_assoc]) (by rw [hx1_3, show bodyBase + 16 + 1 + 1 + 1 = bodyBase + 19 by omega])
        (by rw [hr3_t .x10 (by decide), hr2_t .x10 (by decide), hx10_1, hir.rx24])
        (by rw [hr3_t .x11 (by decide), hx11_2, hr1_t .x21 (by decide), hf.rx21])
    have hm4_eq : t4.mem = st.mem := hm4.trans hm3_eq
    have hcs4_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → t4.getReg reg = st.getReg reg := fun reg hcs h1 => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hcs4 reg hcs, hr3_t reg h1, hr2_t reg hne.2, hr1_t reg hne.1]
    have hrun_19 : GuardedRunsLe regions image st t4 (3 + (4 + 7 * c.L_z)) (3 + (4 + 7 * c.L_z)) :=
      ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo r4).mono (by omega) (by omega)
    by_cases hur0 : readUBlock st c m rf = 0
    · have hu0_3 : getU t3 (m.uElemPtr c r) c.L_z = 0 :=
        (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm3_eq]).trans ((getS_eq_zero_iff_getU_zero hc.hLz).mp hur0)
      obtain ⟨sf, r5, hpf, hmf, hrf⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hbody (k := 19) (by decide) hp4) hp4
        (by rw [hx10_4, ite_eq_left hu0_3, getReg_x0]; decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
      have hmf_eq : sf.mem = st.mem := hmf.trans hm4_eq
      have hBf : readBasisMat sf c m = readBasisMat st c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_eq]
      have hUf : readUBlock sf c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_eq]
      have hstep_pos : 4 + (4 + 7 * c.L_z) ≤ (fuel' + 1 + 1) * primalStepCyc c := by
        have h1 : 1 * primalStepCyc c ≤ (fuel' + 1 + 1) * primalStepCyc c := Nat.mul_le_mul_right _ (by omega)
        unfold primalStepCyc at h1 ⊢; omega
      refine ⟨sf, (hrun_19.thenDo (GuardedRunsLe.of_exact r5)).mono (by omega) (by omega), hpf,
        hf.preserve hc hm (fun reg hr => (hrf reg).trans (hcs4_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))) (MemExcept.of_mem_eq hmf_eq _),
        (hrf .x23).trans ((hcs4_st .x23 (by decide) (by decide)).trans hir.rx23), MemExcept.of_mem_eq hmf_eq _,
        ⟨W, ha.hW, hBf.trans ha.hB, by rw [hUf]; exact ha.hWt, fun t ht => by
          rw [hUf]; by_cases htr : t.val = r
          · exact (congrArg (readUBlock st c m) (Fin.ext htr)).trans hur0
          · exact ha.hzero t (by omega),
          by rw [hBf, hUf]; exact ha.hphi, by rw [hBf]; exact ha.hbm, fun t => by rw [hUf]; exact ha.hu_le t⟩⟩
    · have hunz_3 : getU t3 (m.uElemPtr c r) c.L_z ≠ 0 := fun hz =>
        hur0 ((getS_eq_zero_iff_getU_zero hc.hLz).mpr ((getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm3_eq]).symm.trans hz))
      obtain ⟨t5, r5, hp5, hm5, hr5_t⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hbody (k := 19) (by decide) hp4) hp4
        (by rw [hx10_4, ite_eq_right hunz_3, getReg_x0])
      obtain ⟨t6, r6, hp6, hm6, hx10_6, hr6_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 20) (by decide) hp5) hp5 (by decide)
      obtain ⟨t7, r7, hp7, hm7, hx11_7, hr7_t⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 21) (by decide) hp6) hp6 (by decide)
      obtain ⟨t8, r8, hp8, hm8, hx1_8, hr8_t⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 22) (by decide) hp7) hp7 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
      have hm8_eq : t8.mem = st.mem := by rw [hm8, hm7, hm6, hm5, hm4_eq]
      obtain ⟨t9, r9, hp9, hm9, hcs9, hx10_9⟩ :=
        euclidIsZero_spec (ret := bodyBase + 23) (euclidLib_isZero hlib) (hm.uElemBufOk hrm_lt).toRead (by have := hc.hLz_lt; omega) (pbody_ret_lt hlib_lt (by decide))
          (by rw [hp8, ← Nat.add_assoc]) (by rw [hx1_8, show bodyBase + 19 + 1 + 1 + 1 + 1 = bodyBase + 23 by omega])
          (by rw [hr8_t .x10 (by decide), hr7_t .x10 (by decide), hx10_6, hr5_t .x25, hcs4_st .x25 (by decide) (by decide), hir.rx25])
          (by rw [hr8_t .x11 (by decide), hx11_7, hr6_t .x21 (by decide), hr5_t .x21, hcs4_st .x21 (by decide) (by decide), hf.rx21])
      have hm9_eq : t9.mem = st.mem := hm9.trans hm8_eq
      have hcs9_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → t9.getReg reg = st.getReg reg := fun reg hcs h1 => by
        have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hcs9 reg hcs, hr8_t reg h1, hr7_t reg hne.2, hr6_t reg hne.1, hr5_t reg, hcs4_st reg hcs h1]
      have hrun_23 := (hrun_19.thenDo (GuardedRunsLe.of_exact (((r5.thenDo r6).thenDo r7).thenDo r8))).thenDo r9
      have hmul_step : primalStepCyc c + (fuel' + 1) * primalStepCyc c = (fuel' + 1 + 1) * primalStepCyc c := by ring
      by_cases hum0 : readUBlock st c m rmf = 0
      · have hum0_8 : getU t8 (m.uElemPtr c (r - 1)) c.L_z = 0 :=
          (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm8_eq]).trans ((getS_eq_zero_iff_getU_zero hc.hLz).mp hum0)
        obtain ⟨t10, r10, hp10, hm10, hr10_t⟩ := step_bne_taken_ex (regions := regions) (fetch_of_slice hbody (k := 23) (by decide) hp9) hp9
          (by rw [hx10_9, ite_eq_left hum0_8, getReg_x0]; decide) (pcAt_br bodyBase (by omega) (by decide) (by decide))
        have hm10_eq : t10.mem = st.mem := hm10.trans hm9_eq
        obtain ⟨t11, r11, hp11, hf11, hir11, hm11, halg11, hU11⟩ :=
          primal_do_swap_step hbody hlib hc hm hr1 hrk hlib_lt hp10
            (hf.preserve hc hm (fun reg hr => (hr10_t reg).trans (hcs9_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))) (MemExcept.of_mem_eq hm10_eq _))
            ⟨(hr10_t .x23).trans ((hcs9_st .x23 (by decide) (by decide)).trans hir.rx23), (hr10_t .x24).trans ((hcs9_st .x24 (by decide) (by decide)).trans hir.rx24),
             (hr10_t .x25).trans ((hcs9_st .x25 (by decide) (by decide)).trans hir.rx25), (hr10_t .x26).trans ((hcs9_st .x26 (by decide) (by decide)).trans hir.rx26),
             (hr10_t .x27).trans ((hcs9_st .x27 (by decide) (by decide)).trans hir.rx27)⟩ (PrimalAlgInv.of_mem_eq ⟨W, ha⟩ hm10_eq)
        have hmeas11 : euclidMeasure (readUBlock t11 c m rmf) (readUBlock t11 c m rf) ≤ fuel' := by
          have hU10 : readUBlock t10 c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm10_eq]
          rw [hU11, hU10, elemSwap_mulVec, elemSwap_mulVec, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact Nat.lt_succ_iff.mp ((euclidMeasure_swap_lt hur0 (Or.inl hum0)).trans_le hmeas)
        obtain ⟨sf, rsf, hpf, hff, hx23f, hmsf, halgf⟩ := ih t11 hmeas11 hp11 hf11 hir11 halg11
        have hrun := ((hrun_23.thenDo (GuardedRunsLe.of_exact r10)).thenDo r11).thenDo rsf
        exact ⟨sf, hrun.mono (by unfold primalStepCyc at hmul_step ⊢; omega) (by unfold primalStepCyc at hmul_step ⊢; omega),
          hpf, hff, hx23f, ((MemExcept.of_mem_eq hm10_eq _).trans hm11).trans hmsf, halgf⟩
      · have humnz_8 : getU t8 (m.uElemPtr c (r - 1)) c.L_z ≠ 0 := fun hz =>
          hum0 ((getS_eq_zero_iff_getU_zero hc.hLz).mpr ((getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm8_eq]).symm.trans hz))
        obtain ⟨t10, r10, hp10, hm10, hr10_t⟩ := step_bne_nt_ex (regions := regions) (fetch_of_slice hbody (k := 23) (by decide) hp9) hp9
          (by rw [hx10_9, ite_eq_right humnz_8, getReg_x0])
        have hm10_eq : t10.mem = st.mem := hm10.trans hm9_eq
        have hU10 : readUBlock t10 c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm10_eq]
        have hB10 : readBasisMat t10 c m = readBasisMat st c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm10_eq]
        obtain ⟨t11, r11, hp11, hf11, hir11, hm11, hB11, hU11, habsA11, habsB11, hfl11⟩ :=
          primal_inner_abs_cmp hbody hlib hc hm hr1 hrk hlib_lt hp10
            (hf.preserve hc hm (fun reg hr => (hr10_t reg).trans (hcs9_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))) (MemExcept.of_mem_eq hm10_eq _))
            ⟨(hr10_t .x23).trans ((hcs9_st .x23 (by decide) (by decide)).trans hir.rx23), (hr10_t .x24).trans ((hcs9_st .x24 (by decide) (by decide)).trans hir.rx24),
             (hr10_t .x25).trans ((hcs9_st .x25 (by decide) (by decide)).trans hir.rx25), (hr10_t .x26).trans ((hcs9_st .x26 (by decide) (by decide)).trans hir.rx26),
             (hr10_t .x27).trans ((hcs9_st .x27 (by decide) (by decide)).trans hir.rx27)⟩
            (by rw [hU10]; exact lt_of_le_of_lt (ha.hu_le rf) huz_fit) (by rw [hU10]; exact lt_of_le_of_lt (ha.hu_le rmf) huz_fit)
        have hU11_st : readUBlock t11 c m = readUBlock st c m := hU11.trans hU10
        have hB11_st : readBasisMat t11 c m = readBasisMat st c m := hB11.trans hB10
        have halg11 : PrimalAlgInv hc B0 z0 Phi0 t11 m r :=
          ⟨W, ha.hW, hB11_st.trans ha.hB, by rw [hU11_st]; exact ha.hWt,
           fun t ht => by rw [hU11_st]; exact ha.hzero t ht, by rw [hB11_st, hU11_st]; exact ha.hphi,
           by rw [hB11_st]; exact ha.hbm, fun t => by rw [hU11_st]; exact ha.hu_le t⟩
        have hm_st11 : MemExcept st t11 (m.ModBody c) := (MemExcept.of_mem_eq hm10_eq _).trans hm11
        by_cases hlt : (readUBlock st c m rf).natAbs < (readUBlock st c m rmf).natAbs
        · rw [hU10, ite_eq_left hlt] at hp11
          obtain ⟨t12, r12, hp12, hf12, hir12, hm12, halg12, hU12⟩ :=
            primal_do_swap_step hbody hlib hc hm hr1 hrk hlib_lt hp11 hf11 hir11 halg11
          have hmeas12 : euclidMeasure (readUBlock t12 c m rmf) (readUBlock t12 c m rf) ≤ fuel' := by
            rw [hU12, hU11_st, elemSwap_mulVec, elemSwap_mulVec, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact Nat.lt_succ_iff.mp ((euclidMeasure_swap_lt hur0 (Or.inr hlt)).trans_le hmeas)
          obtain ⟨sf, rsf, hpf, hff, hx23f, hmsf, halgf⟩ := ih t12 hmeas12 hp12 hf12 hir12 halg12
          have hrun := (((hrun_23.thenDo (GuardedRunsLe.of_exact r10)).thenDo r11).thenDo r12).thenDo rsf
          exact ⟨sf, hrun.mono (by unfold primalStepCyc at hmul_step ⊢; omega) (by unfold primalStepCyc at hmul_step ⊢; omega),
            hpf, hff, hx23f, (hm_st11.trans hm12).trans hmsf, halgf⟩
        · rw [hU10, ite_eq_right hlt] at hp11
          have hle : (readUBlock t11 c m rmf).natAbs ≤ (readUBlock t11 c m rf).natAbs := by rw [hU11_st]; omega
          obtain ⟨t12, r12, hp12, hf12, hir12, hm12, halg12, hU12⟩ :=
            primal_do_div_step hbody hlib hc hm hr1 hrk hlib_lt huz_fit hphi_fit hp11 hf11 hir11 halg11
              (by rw [hU11_st]; exact hum0) hle (by rw [hU11]; exact habsA11) (by rw [hU11]; exact habsB11) (by rw [hU11]; exact hfl11)
          have hmeas12 : euclidMeasure (readUBlock t12 c m rmf) (readUBlock t12 c m rf) ≤ fuel' := by
            have hne' : rf ≠ rmf := fun h => by have := congrArg Fin.val h; dsimp only [rf, rmf] at this; omega
            rw [hU12, elemAddMul_mulVec hne', ite_eq_right hne'.symm, elemAddMul_mulVec hne', ite_eq_left rfl, hU11_st]
            have hrew : readUBlock st c m rf + -truncQ (readUBlock st c m rf) (readUBlock st c m rmf) * readUBlock st c m rmf =
                readUBlock st c m rf - truncQ (readUBlock st c m rf) (readUBlock st c m rmf) * readUBlock st c m rmf := by ring
            rw [hrew]; have := euclidMeasure_div_lt hum0 hur0 (by omega); omega
          obtain ⟨sf, rsf, hpf, hff, hx23f, hmsf, halgf⟩ := ih t12 hmeas12 hp12 hf12 hir12 halg12
          have hrun := (((hrun_23.thenDo (GuardedRunsLe.of_exact r10)).thenDo r11).thenDo r12).thenDo rsf
          exact ⟨sf, hrun.mono (by unfold primalStepCyc at hmul_step ⊢; omega) (by unfold primalStepCyc at hmul_step ⊢; omega),
            hpf, hff, hx23f, (hm_st11.trans hm12).trans hmsf, halgf⟩

-- =====================================================================
-- Section 2: Outer Loop (`outer_loop`, instrs 5..15 + 80..81) & Finalize (82..103)
-- =====================================================================

/-- One outer-loop iteration for `r = rem + 1`: sets up pointers (5..15), runs `primal_inner_loop`, decrements `r` (80..81). -/
private theorem primal_outer_step {regions : MemoryRegions} {image : Image}
    {bodyBase Bu rem : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {z0 : Fin c.k → ℤ} {Phi0 : ℕ}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hrem : rem + 1 < c.k)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (hu_bu : uMax z0 < 2 ^ Bu) (huz_fit : uMax z0 < 2 ^ (64 * c.L_z - 1))
    (hphi_fit : Phi0 < 2 ^ (64 * c.L_B - 1))
    (hpc : st.pc = pcAt (bodyBase + 5))
    (hf : EuclidFrameOk s0 st c m)
    (hx23 : st.getReg .x23 = BitVec.ofNat 64 (rem + 1))
    (halg : PrimalAlgInv hc B0 z0 Phi0 st m (rem + 1)) :
    ∃ st' : State, GuardedRunsLe regions image st st' (30 + (4 * Bu + 6) * primalStepCyc c) (30 + (4 * Bu + 6) * primalStepCyc c) ∧
      st'.pc = pcAt (bodyBase + 5) ∧
      EuclidFrameOk s0 st' c m ∧ st'.getReg .x23 = BitVec.ofNat 64 rem ∧
      MemExcept st st' (m.ModBody c) ∧
      PrimalAlgInv hc B0 z0 Phi0 st' m rem := by
  set r := rem + 1
  have hsr := hm.hscratch.toRead; have hk_lt := hc.hk_lt; have hLz_lt := hc.hLz_lt; have hz_lt := hc.hz_lt
  have hne0 : st.getReg .x23 ≠ st.getReg .x0 := by
    rw [hx23, getReg_x0]; intro h; have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨a1, ra1, ha1, hma1, hra1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hbody (k := 5) (by decide) hpc) hpc hne0
  obtain ⟨a2, ra2, ha2, hma2, hx5_2, hra2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hbody (k := 6) (by decide) ha1) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx5_3, hra3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hbody (k := 7) (by decide) ha2) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx24_4, hra4⟩ := step_add_ex (regions := regions) (fetch_of_slice hbody (k := 8) (by decide) ha3) ha3 (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx6_5, hra5⟩ := step_slli_ex (regions := regions) (fetch_of_slice hbody (k := 9) (by decide) ha4) ha4 (by decide)
  obtain ⟨a6, ra6, ha6, hma6, hx25_6, hra6⟩ := step_sub_ex (regions := regions) (fetch_of_slice hbody (k := 10) (by decide) ha5) ha5 (by decide)
  obtain ⟨a7, ra7, ha7, hma7, hx7_7, hra7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 11) (by decide) ha6) ha6 hsr (i := 15) (by unfold EuclidCfg.scratchWords; omega) (by rw [hra6 .x8 (by decide), hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hf.rx8]; exact bv64_slot_addr m.scratch_ptr 15 (by decide)) (by decide)
  obtain ⟨a8, ra8, ha8, hma8, hx5_8, hra8⟩ := step_mul_ex (regions := regions) (fetch_of_slice hbody (k := 12) (by decide) ha7) ha7 (by decide)
  obtain ⟨a9, ra9, ha9, hma9, hx6_9, hra9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 13) (by decide) ha8) ha8 hsr (i := 14) (by unfold EuclidCfg.scratchWords; omega) (by rw [hra8 .x8 (by decide), hra7 .x8 (by decide), hra6 .x8 (by decide), hra5 .x8 (by decide), hra4 .x8 (by decide), hra3 .x8 (by decide), hra2 .x8 (by decide), hra1 .x8, hf.rx8]; exact bv64_slot_addr m.scratch_ptr 14 (by decide)) (by decide)
  obtain ⟨a10, ra10, ha10, hma10, hx26_10, hra10⟩ := step_add_ex (regions := regions) (fetch_of_slice hbody (k := 14) (by decide) ha9) ha9 (by decide)
  obtain ⟨a11, ra11, ha11, hma11, hx27_11, hra11⟩ := step_sub_ex (regions := regions) (fetch_of_slice hbody (k := 15) (by decide) ha10) ha10 (by decide)
  have hma11_eq : a11.mem = st.mem := by rw [hma11, hma10, hma9, hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1]
  have hrLz : r * c.L_z < 2 ^ 61 := by have : r * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega); omega
  have h24_val : a4.getReg .x24 = BitVec.ofNat 64 (m.uElemPtr c r) := by
    rw [hx24_4, hra3 .x9 (by decide), hra2 .x9 (by decide), hra1 .x9, hf.rx9,
        hx5_3, hx5_2, hra1 .x23, hx23, hra1 .x21, hf.rx21, bv64_mul_nat, slli3_eq_mul8 hrLz, bv64_add]
    unfold EuclidMem.uElemPtr; congr 1; ring
  have h25_val : a6.getReg .x25 = BitVec.ofNat 64 (m.uElemPtr c (r - 1)) := by
    rw [hx25_6, hra5 .x24 (by decide), h24_val, hx6_5, hra4 .x21 (by decide), hra3 .x21 (by decide),
        hra2 .x21 (by decide), hra1 .x21, hf.rx21, slli3_eq_mul8 (by omega)]
    unfold EuclidMem.uElemPtr
    have hsub : m.u_ptr + 8 * (r - 1) * c.L_z + 8 * c.L_z = m.u_ptr + 8 * r * c.L_z := by
      have : r - 1 + 1 = r := by omega
      have h1 : 8 * (r - 1) * c.L_z + 8 * c.L_z = 8 * ((r - 1 + 1) * c.L_z) := by ring
      rw [this] at h1; linarith
    rw [← hsub, ← bv64_add, BitVec.add_sub_cancel]
  have h7_val : a7.getReg .x7 = BitVec.ofNat 64 c.rowBytes := by
    rw [hx7_7, show rdW a6 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma6, hma5, hma4, hma3, hma2, hma1], hf.h_rowB]
  have h26_val : a10.getReg .x26 = BitVec.ofNat 64 (m.bRowPtr c r) := by
    rw [hx26_10, hx6_9, show rdW a8 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma8, hma7, hma6, hma5, hma4, hma3, hma2, hma1],
        hf.h_bBlock, hra9 .x5 (by decide), hx5_8, hra7 .x23 (by decide), hra6 .x23 (by decide), hra5 .x23 (by decide),
        hra4 .x23 (by decide), hra3 .x23 (by decide), hra2 .x23 (by decide), hra1 .x23, hx23, h7_val, bv64_mul_nat, bv64_add]
    rfl
  have h27_val : a11.getReg .x27 = BitVec.ofNat 64 (m.bRowPtr c (r - 1)) := by
    rw [hx27_11, h26_val, hra10 .x7 (by decide), hra9 .x7 (by decide), hra8 .x7 (by decide), h7_val]
    unfold EuclidMem.bRowPtr
    have hsub : m.bBlockPtr c + (r - 1) * c.rowBytes + c.rowBytes = m.bBlockPtr c + r * c.rowBytes := by
      have : r - 1 + 1 = r := by omega
      have h1 : (r - 1) * c.rowBytes + c.rowBytes = (r - 1 + 1) * c.rowBytes := by ring
      rw [this] at h1; linarith
    rw [← hsub, ← bv64_add, BitVec.add_sub_cancel]
  have hf11 : EuclidFrameOk s0 a11 c m := hf.preserve hc hm (fun reg hr => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x24 ∧ reg ≠ .x25 ∧ reg ≠ .x26 ∧ reg ≠ .x27 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hra11 reg hne.2.2.2.2.2.2, hra10 reg hne.2.2.2.2.2.1, hra9 reg hne.2.1, hra8 reg hne.1, hra7 reg hne.2.2.1,
        hra6 reg hne.2.2.2.2.1, hra5 reg hne.2.1, hra4 reg hne.2.2.2.1, hra3 reg hne.1, hra2 reg hne.1, hra1 reg])
    (MemExcept.of_mem_eq hma11_eq _)
  have hir11 : PrimalInnerRegs a11 c m r :=
    ⟨by rw [hra11 .x23 (by decide), hra10 .x23 (by decide), hra9 .x23 (by decide), hra8 .x23 (by decide), hra7 .x23 (by decide), hra6 .x23 (by decide), hra5 .x23 (by decide), hra4 .x23 (by decide), hra3 .x23 (by decide), hra2 .x23 (by decide), hra1 .x23, hx23],
     by rw [hra11 .x24 (by decide), hra10 .x24 (by decide), hra9 .x24 (by decide), hra8 .x24 (by decide), hra7 .x24 (by decide), hra6 .x24 (by decide), hra5 .x24 (by decide), h24_val],
     by rw [hra11 .x25 (by decide), hra10 .x25 (by decide), hra9 .x25 (by decide), hra8 .x25 (by decide), hra7 .x25 (by decide), h25_val],
     by rw [hra11 .x26 (by decide), h26_val], h27_val⟩
  have halg11 : PrimalAlgInv hc B0 z0 Phi0 a11 m r := halg.of_mem_eq hma11_eq
  have hmeas : euclidMeasure (readUBlock a11 c m ⟨r - 1, by omega⟩) (readUBlock a11 c m ⟨r, hrem⟩) ≤ 4 * Bu + 5 := by
    obtain ⟨_, ha11⟩ := halg11; exact euclidMeasure_le (lt_of_le_of_lt (ha11.hu_le _) hu_bu) (lt_of_le_of_lt (ha11.hu_le _) hu_bu)
  obtain ⟨u1, ru1, hu1, hf_u1, hx23_u1, hm_u1, halg_u1⟩ :=
    primal_inner_loop hbody hlib hc hm (by omega) hrem hlib_lt huz_fit hphi_fit (4 * Bu + 5) a11 hmeas
      (by rw [ha11, show bodyBase + 5 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 16 by omega]) hf11 hir11 halg11
  obtain ⟨u2, ru2, hu2, hmu2, hx23_u2, hru2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hbody (k := 80) (by decide) hu1) hu1 (by decide)
  obtain ⟨sf, ru3, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_of_slice hbody (k := 81) (by decide) hu2) hu2 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
  have hpre_r :=
    (((((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11
  have hrun := ((GuardedRunsLe.of_exact hpre_r).thenDo ru1).thenDo (GuardedRunsLe.of_exact (ru2.thenDo ru3))
  have hmf_u1 : sf.mem = u1.mem := hmf.trans hmu2
  have hmul_bu : (4 * Bu + 5 + 1) * primalStepCyc c = (4 * Bu + 6) * primalStepCyc c := by ring
  refine ⟨sf, hrun.mono (by omega) (by omega), hpf,
    hf_u1.preserve hc hm (fun reg hr => (hrf reg).trans (hru2 reg (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))) (MemExcept.of_mem_eq hmf_u1 _),
    by rw [hrf .x23, hx23_u2, hx23_u1]; exact bv64_sub_one (by omega) (by omega),
    ((MemExcept.of_mem_eq hma11_eq _).trans hm_u1).trans (MemExcept.of_mem_eq hmf_u1 _),
    by have := halg_u1.of_mem_eq hmf_u1; rwa [show r - 1 = rem by omega] at this⟩

/-- Instrs 88..100: sign-normalizes `u[0]` and `B[a]` so `u[0] = vecGcd z0 > 0`. -/
private theorem primal_finalize_sign {regions : MemoryRegions} {image : Image}
    {bodyBase : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {z0 : Fin c.k → ℤ} {Phi0 : ℕ}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (huz_fit : uMax z0 < 2 ^ (64 * c.L_z - 1))
    (hphi_fit : Phi0 < 2 ^ (64 * c.L_B - 1))
    (hpc : st.pc = pcAt (bodyBase + 88))
    (hf : EuclidFrameOk s0 st c m)
    (halg : PrimalAlgInv hc B0 z0 Phi0 st m 0) :
    let cyc := 15 + (4 + 11 * c.L_z) + (7 + c.n * (11 + 11 * c.L_B))
    ∃ u1 : State, GuardedRunsLe regions image st u1 cyc cyc ∧
      u1.pc = pcAt (bodyBase + 101) ∧ EuclidFrameOk s0 u1 c m ∧
      MemExcept st u1 (m.ModBody c) ∧ PrimalAlgInv hc B0 z0 Phi0 u1 m 0 ∧
      readUBlock u1 c m ⟨0, hc.hk_pos⟩ = (vecGcd z0 : ℤ) := by
  dsimp only
  obtain ⟨W, ha⟩ := halg
  set z0idx : Fin c.k := ⟨0, hc.hk_pos⟩
  have hLz_pos := hc.hLz; have hLz_lt := hc.hLz_lt; have hLB_pos := hc.hLB; have hLB_lt := hc.hLB_lt; have hsr := hm.hscratch.toRead
  have hu0_ptr : m.u_ptr = m.uElemPtr c 0 := by unfold EuclidMem.uElemPtr; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have hu0_buf : BufOk regions image m.u_ptr c.L_z true := by rw [hu0_ptr]; exact hm.uElemBufOk hc.hk_pos
  have hgcd_eq : (readUBlock st c m z0idx).natAbs = vecGcd z0 := by
    rw [← ha.hWt, vecGcd_transpose_mulVec_unimodular ha.hW]
    exact (vecGcd_single z0idx (readUBlock st c m) fun t ht => ha.hzero t (by have : t.val ≠ 0 := fun hv => ht (Fin.ext hv); omega)).symm
  obtain ⟨b2, rb2, hb2, hmb2, hx5_b2, hrb2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hbody (k := 88) (by decide) hpc) hpc (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx5_b3, hrb3⟩ := step_slli_ex (regions := regions) (fetch_of_slice hbody (k := 89) (by decide) hb2) hb2 (by decide)
  obtain ⟨b4, rb4, hb4, hmb4, hx5_b4, hrb4⟩ := step_add_ex (regions := regions) (fetch_of_slice hbody (k := 90) (by decide) hb3) hb3 (by decide)
  have haddr5 : b4.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (m.u_ptr + 8 * (c.L_z - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_b4, hrb3 .x9 (by decide), hrb2 .x9 (by decide), hf.rx9,
        hx5_b3, hx5_b2, hf.rx21, bv64_sub_one hLz_pos (by omega), slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨b5, rb5, hb5, hmb5, hx5_b5, hrb5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 91) (by decide) hb4) hb4
    (by rw [hu0_ptr]; exact (hm.uElemBufOk hc.hk_pos).toRead) (by omega) haddr5 (by decide)
  have hmb5_eq : b5.mem = st.mem := by rw [hmb5, hmb4, hmb3, hmb2]
  have hf_b5 : EuclidFrameOk s0 b5 c m := hf.preserve hc hm (fun reg hr => by
    have h5 : reg ≠ .x5 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrb5 reg h5, hrb4 reg h5, hrb3 reg h5, hrb2 reg h5]) (MemExcept.of_mem_eq hmb5_eq _)
  have htop_val : b5.getReg .x5 = rdW st (m.uElemPtr c 0 + 8 * (c.L_z - 1)) := by
    rw [hx5_b5, ← hu0_ptr]; unfold rdW MachineState.getMem; rw [hmb4, hmb3, hmb2]
  have rpre := ((rb2.thenDo rb3).thenDo rb4).thenDo rb5
  by_cases hneg : readUBlock st c m z0idx < 0
  · have hlt0 : (b5.getReg .x5).toInt < (b5.getReg .x0).toInt := by
      rw [htop_val, getReg_x0, show (0#64).toInt = 0 from rfl]; exact (getS_lt_zero_iff_top_toInt hLz_pos).mp hneg
    obtain ⟨c1, rc1, hc1, hmc1, hrc1⟩ := step_bge_nt_ex (regions := regions) (fetch_of_slice hbody (k := 92) (by decide) hb5) hb5 hlt0
    obtain ⟨c2, rc2, hc2, hmc2, hx10_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 93) (by decide) hc1) hc1 (by decide)
    obtain ⟨c3, rc3, hc3, hmc3, hx11_c3, hrc3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 94) (by decide) hc2) hc2 (by decide)
    obtain ⟨c4, rc4, hc4, hmc4, hx12_c4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 95) (by decide) hc3) hc3 (by decide)
    obtain ⟨c5, rc5, hc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 96) (by decide) hc4) hc4 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
    have hmc5_eq : c5.mem = st.mem := by rw [hmc5, hmc4, hmc3, hmc2, hmc1, hmb5_eq]
    obtain ⟨c6, rc6, hc6, hnt_c6, hm_c6, hneg_c6⟩ :=
      biNeg_spec (ret := bodyBase + 97) (euclidLib_biNeg hlib) hu0_buf hu0_buf.toRead (Or.inl rfl) (by omega) (pbody_ret_lt hlib_lt (by decide))
        (by rw [hc5, ← Nat.add_assoc]) (by rw [hx1_c5, show bodyBase + 88 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = bodyBase + 97 by omega])
        (by rw [hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hx10_c2, hrc1 .x9, hf_b5.rx9])
        (by rw [hrc5 .x11 (by decide), hrc4 .x11 (by decide), hx11_c3, hrc2 .x9 (by decide), hrc1 .x9, hf_b5.rx9])
        (by rw [hrc5 .x12 (by decide), hx12_c4, hrc3 .x21 (by decide), hrc2 .x21 (by decide), hrc1 .x21, hf_b5.rx21])
    have hm_st_c6 : MemExcept st c6 (m.ModBody c) :=
      (MemExcept.of_mem_eq hmc5_eq _).trans (MemExcept.of_memOnlyIn hm_c6 fun _ h1 h2 => uElem_in_modBody hc.hk_pos (by rwa [← hu0_ptr]) (by rwa [← hu0_ptr]))
    have hf_c6 : EuclidFrameOk s0 c6 c m := hf_b5.preserve hc hm (fun reg hr => by
      have hne : IsNotTemp reg ∧ reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hnt_c6 reg hne.1, hrc5 reg hne.2.1, hrc4 reg hne.2.2.2.2, hrc3 reg hne.2.2.2.1, hrc2 reg hne.2.2.1, hrc1 reg]) ((MemExcept.of_mem_eq hmb5_eq.symm _).trans hm_st_c6)
    obtain ⟨d1, rd1, hd1, hmd1, hx10_d1, hrd1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hbody (k := 97) (by decide) hc6) hc6 hsr (i := 14) (by unfold EuclidCfg.scratchWords; omega) (by rw [hf_c6.rx8]; exact bv64_slot_addr m.scratch_ptr 14 (by decide)) (by decide)
    obtain ⟨d2, rd2, hd2, hmd2, hx11_d2, hrd2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 98) (by decide) hd1) hd1 (by decide)
    obtain ⟨d3, rd3, hd3, hmd3, hx12_d3, hrd3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 99) (by decide) hd2) hd2 (by decide)
    obtain ⟨d4, rd4, hd4, hmd4, hx1_d4, hrd4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 100) (by decide) hd3) hd3 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
    have hmd4_eq : d4.mem = c6.mem := by rw [hmd4, hmd3, hmd2, hmd1]
    have hb0_ptr : m.bBlockPtr c = m.bRowPtr c 0 := by unfold EuclidMem.bRowPtr; rw [Nat.zero_mul, Nat.add_zero]
    have hb0_buf : BufOk regions image (m.bBlockPtr c) (c.n * c.L_B) true := by rw [hb0_ptr]; exact hm.bRowBufOk hc hc.hk_pos
    have hB_d4 : readBasisMat d4 c m = readBasisMat st c m := by
      have h1 : readBasisMat d4 c m = readBasisMat c6 c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmd4_eq]
      rw [h1]; exact readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hmc5_eq _).trans (memExcept_range_of_onlyIn hm_c6)) fun a ⟨ha1, ha2⟩ ⟨u1, u2⟩ => by
        have h1' : 1 * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ hc.hk_pos
        have hdisj := hm.hdisj_bu; rcases hdisj with h | h <;> omega
    obtain ⟨u1, ru1, hu1, hcs_u1, hm_u1, hneg_u1⟩ :=
      euclidRowNeg_spec (ret := bodyBase + 101) hlib hb0_buf hLB_pos (by omega) (by have := hc.hrow_lt; omega)
        (fun col hcol => by
          rw [hb0_ptr, bRowPtr_eq_entry]; change (readBasisMat d4 c m ⟨c.a + 0, by have := hc.hak; have := hc.hk_pos; omega⟩ ⟨col, hcol⟩).natAbs < _
          rw [hB_d4]; exact lt_of_le_of_lt ((natAbs_le_rowMax _ _ _).trans ((rowMax_le_blockMax _ hc.hak z0idx).trans ha.hbm)) hphi_fit)
        hlib_lt (pbody_ret_lt hlib_lt (by decide)) (by rw [hd4, ← Nat.add_assoc]) (by rw [hx1_d4, show bodyBase + 97 + 1 + 1 + 1 + 1 = bodyBase + 101 by omega])
        (by rw [hrd4 .x10 (by decide), hrd3 .x10 (by decide), hrd2 .x10 (by decide), hx10_d1, hf_c6.h_bBlock])
        (by rw [hrd4 .x11 (by decide), hrd3 .x11 (by decide), hx11_d2, hrd1 .x19 (by decide), hf_c6.rx19])
        (by rw [hrd4 .x12 (by decide), hx12_d3, hrd2 .x20 (by decide), hrd1 .x20 (by decide), hf_c6.rx20])
    have hm_c6_u1 : MemExcept c6 u1 (m.ModBody c) :=
      (MemExcept.of_mem_eq hmd4_eq _).trans (MemExcept.of_memOnlyIn hm_u1 fun _ h1 h2 => bRow_in_modBody hc hc.hk_pos (by rwa [← hb0_ptr]) (by rwa [← hb0_ptr]))
    have hU_c6 : readUBlock c6 c m = elemNegRow z0idx *ᵥ readUBlock st c m := by
      have hval0 : getS c6 (m.uElemPtr c 0) c.L_z = -(readUBlock st c m z0idx) := by
        rw [← hu0_ptr]
        have hst5 : getS c5 m.u_ptr c.L_z = readUBlock st c m z0idx := by rw [hu0_ptr]; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc5_eq]
        rw [← hst5]; exact getS_neg_of_biNeg hLz_pos hneg_c6 (by rw [hst5]; exact lt_of_le_of_lt (ha.hu_le z0idx) huz_fit)
      have hupd := readUBlock_update hm z0idx (-(readUBlock st c m z0idx)) (by rw [← hu0_ptr]; exact hm_c6) hval0
      have hc5_u : readUBlock c5 c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc5_eq]
      rw [hupd, hc5_u]; ext t; rw [elemNegRow_mulVec]
      by_cases ht : t = z0idx
      · subst ht; rw [Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne ht, ite_eq_right ht]
    have hU_u1 : readUBlock u1 c m = elemNegRow z0idx *ᵥ readUBlock st c m := by
      rw [← hU_c6]; exact readUBlock_eq_of_not_U hm ((MemExcept.of_mem_eq hmd4_eq _).trans (memExcept_range_of_onlyIn hm_u1)) fun a ⟨ha1, ha2⟩ ⟨b1, b2⟩ => by
        have hb := bRowPtr_bounds hc (m := m) hc.hk_pos; have hrb : 8 * (c.n * c.L_B) = c.rowBytes := by unfold EuclidCfg.rowBytes; ring
        have hdisj := hm.hdisj_bu; rw [hb0_ptr] at b1 b2; rcases hdisj with h | h <;> omega
    have hB_u1 : readBasisMat u1 c m = embedBlock c.a c.k hc.hak (elemNegRow z0idx) * readBasisMat st c m := by
      rw [← hB_d4]; exact readBasisMat_elemNegRow hc hm z0idx (by rwa [← hb0_ptr]) (fun col hcol => by rw [← hb0_ptr]; exact hneg_u1 col hcol)
    have hrun := ((((GuardedRunsLe.of_exact rpre).thenDo (GuardedRunsLe.of_exact ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5))).thenDo rc6).thenDo
      (GuardedRunsLe.of_exact (((rd1.thenDo rd2).thenDo rd3).thenDo rd4))).thenDo ru1
    refine ⟨u1, hrun.mono (by omega) (by omega), hu1,
      hf_c6.preserve hc hm (fun reg hr => by
        have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hcs_u1 reg (isCalleeSaved_of_persist hr), hrd4 reg hne.1, hrd3 reg hne.2.2.2, hrd2 reg hne.2.2.1, hrd1 reg hne.2.1]) hm_c6_u1,
      hm_st_c6.trans hm_c6_u1,
      ⟨elemNegRow z0idx * W, by rw [Matrix.det_mul, abs_mul, elemNegRow_abs_det, ha.hW, one_mul],
       by rw [hB_u1, ha.hB, embedBlock_mul, Matrix.mul_assoc],
       by rw [hU_u1, Matrix.transpose_mul, elemNegRow_transpose, Matrix.mulVec_mulVec, Matrix.mul_assoc Wᵀ, elemNegRow_mul_self, Matrix.mul_one, ha.hWt],
       fun t ht => by rw [hU_u1, elemNegRow_mulVec, ite_eq_right (fun h => by subst h; dsimp only [z0idx] at ht; omega)]; exact ha.hzero t ht,
       by rw [hB_u1, hU_u1]; unfold primalPhi
          refine le_of_eq (Finset.sum_congr rfl fun t _ => ?_) |>.trans ha.hphi
          rw [rowMax_elemNegRow_mul, elemNegRow_mulVec]
          by_cases ht : t = z0idx
          · subst ht; rw [ite_eq_left rfl, Int.natAbs_neg]
          · rw [ite_eq_right ht],
       by rw [hB_u1]; refine Finset.sup_le fun t _ => ?_; rw [rowMax_elemNegRow_mul]; exact (rowMax_le_blockMax _ hc.hak t).trans ha.hbm,
       fun t => by
         rw [hU_u1, elemNegRow_mulVec]
         by_cases ht : t = z0idx
         · rw [ite_eq_left ht, Int.natAbs_neg]; exact ha.hu_le z0idx
         · rw [ite_eq_right ht]; exact ha.hu_le t⟩, ?_⟩
    rw [hU_u1, elemNegRow_mulVec, ite_eq_left rfl, ← hgcd_eq]; omega
  · have hge0 : (b5.getReg .x0).toInt ≤ (b5.getReg .x5).toInt := by
      rw [htop_val, getReg_x0, show (0#64).toInt = 0 from rfl]
      have htop_ge : ¬ (rdW st (m.uElemPtr c 0 + 8 * (c.L_z - 1))).toInt < 0 :=
        (getS_lt_zero_iff_top_toInt hLz_pos).not.mp hneg
      omega
    obtain ⟨u1, rc1, hu1, hmc1, hrc1⟩ := step_bge_taken_ex (regions := regions) (fetch_of_slice hbody (k := 92) (by decide) hb5) hb5 hge0 (pcAt_br bodyBase (by omega) (by decide) (by decide))
    have hmu1 : u1.mem = st.mem := hmc1.trans hmb5_eq
    have hUu1 : readUBlock u1 c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmu1]
    refine ⟨u1, (GuardedRunsLe.of_exact (rpre.thenDo rc1)).mono (by omega) (by omega), hu1,
      hf_b5.preserve hc hm (fun reg _ => hrc1 reg) (MemExcept.of_mem_eq hmc1 _), MemExcept.of_mem_eq hmu1 _,
      PrimalAlgInv.of_mem_eq ⟨W, ha⟩ hmu1, by rw [hUu1, ← hgcd_eq]; omega⟩

/-- Finalize (instrs 82..103): handles `z0 = 0` (`a0 = 0`), sign-normalizes `u[0]` & `B[a]`, returns `g` in `a0`. -/
private theorem primal_finalize {regions : MemoryRegions} {image : Image}
    {bodyBase : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State}
    {B0 : IntMat c.n} {z0 : Fin c.k → ℤ} {Phi0 : ℕ}
    (hbody : SliceAt image bodyBase primalEuclidBodyCode)
    (hlib : SliceAt image (bodyBase + PRIMAL_LIB_OFF) euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hlib_lt : 0x1000 + 4 * (bodyBase + PRIMAL_LIB_OFF + 384) < 2 ^ 64)
    (huz_fit : uMax z0 < 2 ^ (64 * c.L_z - 1))
    (hphi_fit : Phi0 < 2 ^ (64 * c.L_B - 1))
    (hpc : st.pc = pcAt (bodyBase + 82))
    (hf : EuclidFrameOk s0 st c m)
    (halg : PrimalAlgInv hc B0 z0 Phi0 st m 0) :
    let cyc := 25 + 2 * (4 + 7 * c.L_z) + (4 + 11 * c.L_z) + (7 + c.n * (11 + 11 * c.L_B))
    ∃ sf : State, GuardedRunsLe regions image st sf cyc cyc ∧
      sf.pc = pcAt (bodyBase + 104) ∧
      EuclidFrameOk s0 sf c m ∧ MemExcept st sf (m.ModBody c) ∧
      PrimalAlgInv hc B0 z0 Phi0 sf m 0 ∧
      readUBlock sf c m ⟨0, hc.hk_pos⟩ = (vecGcd z0 : ℤ) ∧
      sf.getReg .x10 = (if vecGcd z0 = 0 then 0#64 else if vecGcd z0 < 2 ^ 64 then BitVec.ofNat 64 (vecGcd z0) else 1#64) := by
  dsimp only
  obtain ⟨W, ha⟩ := halg
  set z0idx : Fin c.k := ⟨0, hc.hk_pos⟩
  have hLz_pos := hc.hLz; have hLz_lt := hc.hLz_lt
  have hu0_ptr : m.u_ptr = m.uElemPtr c 0 := by unfold EuclidMem.uElemPtr; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have hu0_buf : BufOk regions image m.u_ptr c.L_z true := by rw [hu0_ptr]; exact hm.uElemBufOk hc.hk_pos
  have hgcd_eq : (readUBlock st c m z0idx).natAbs = vecGcd z0 := by
    rw [← ha.hWt, vecGcd_transpose_mulVec_unimodular ha.hW]
    exact (vecGcd_single z0idx (readUBlock st c m) fun t ht => ha.hzero t (by have : t.val ≠ 0 := fun hv => ht (Fin.ext hv); omega)).symm
  obtain ⟨a1, ra1, ha1, hma1, hx10_1, hra1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 82) (by decide) hpc) hpc (by decide)
  obtain ⟨a2, ra2, ha2, hma2, hx11_2, hra2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 83) (by decide) ha1) ha1 (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx1_3, hra3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 84) (by decide) ha2) ha2 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
  have hma3_eq : a3.mem = st.mem := by rw [hma3, hma2, hma1]
  obtain ⟨a4, ra4, ha4, hma4, hcs4, hx10_4⟩ :=
    euclidIsZero_spec (ret := bodyBase + 85) (euclidLib_isZero hlib) hu0_buf.toRead (by omega) (pbody_ret_lt hlib_lt (by decide))
      (by rw [ha3, ← Nat.add_assoc]) (by rw [hx1_3, show bodyBase + 82 + 1 + 1 + 1 = bodyBase + 85 by omega])
      (by rw [hra3 .x10 (by decide), hra2 .x10 (by decide), hx10_1, hf.rx9])
      (by rw [hra3 .x11 (by decide), hx11_2, hra1 .x21 (by decide), hf.rx21])
  have hma4_eq : a4.mem = st.mem := hma4.trans hma3_eq
  have hcs4_st : ∀ reg, IsCalleeSaved reg → reg ≠ .x1 → a4.getReg reg = st.getReg reg := fun reg hcs h1 => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs4 reg hcs, hra3 reg h1, hra2 reg hne.2, hra1 reg hne.1]
  have hf4 : EuclidFrameOk s0 a4 c m := hf.preserve hc hm (fun reg hr => hcs4_st reg (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (MemExcept.of_mem_eq hma4_eq _)
  have hrun_85 := (GuardedRunsLe.of_exact ((ra1.thenDo ra2).thenDo ra3)).thenDo ra4
  by_cases hg0 : vecGcd z0 = 0
  · have hu0 : getU a3 m.u_ptr c.L_z = 0 := by
      rw [hu0_ptr]; exact (getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma3_eq]).trans
        ((getS_eq_zero_iff_getU_zero hLz_pos).mp (Int.natAbs_eq_zero.mp (hgcd_eq.trans hg0)))
    obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hbody (k := 85) (by decide) ha4) ha4 (by rw [hx10_4, ite_eq_left hu0, getReg_x0]; decide)
    obtain ⟨b2, rb2, hb2, hmb2, hx10_b2, hrb2⟩ := step_li12_ex (regions := regions) (fetch_of_slice hbody (k := 86) (by decide) hb1) hb1 (by decide)
    obtain ⟨sf, rb3, hpf, hmf, hrf⟩ := step_j_ex (regions := regions) (fetch_of_slice hbody (k := 87) (by decide) hb2) hb2 (pcAt_jl bodyBase (by omega) (by decide) (by decide))
    have hmf_eq : sf.mem = st.mem := by rw [hmf, hmb2, hmb1, hma4_eq]
    have hUf : readUBlock sf c m = readUBlock st c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_eq]
    refine ⟨sf, (hrun_85.thenDo (GuardedRunsLe.of_exact ((rb1.thenDo rb2).thenDo rb3))).mono (by omega) (by omega), hpf,
      hf4.preserve hc hm (fun reg hr => (hrf reg).trans ((hrb2 reg (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hrb1 reg))) (MemExcept.of_mem_eq (hmf.trans (hmb2.trans hmb1)) _),
      MemExcept.of_mem_eq hmf_eq _, PrimalAlgInv.of_mem_eq ⟨W, ha⟩ hmf_eq,
      by rw [hUf, Int.natAbs_eq_zero.mp (hgcd_eq.trans hg0), hg0]; rfl,
      by rw [hrf .x10, hx10_b2, sext12_zero, ite_eq_left hg0]⟩
  · have hunz : getU a3 m.u_ptr c.L_z ≠ 0 := fun hz => hg0 (by
      have h0 : getS st (m.uElemPtr c 0) c.L_z = 0 :=
        (getS_eq_zero_iff_getU_zero hLz_pos).mpr ((getU_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma3_eq]).symm.trans (by rwa [← hu0_ptr]))
      rw [← hgcd_eq]; change (getS st (m.uElemPtr c 0) c.L_z).natAbs = 0; rw [h0, Int.natAbs_zero])
    obtain ⟨b1, rb1, hb1, hmb1, hrb1⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hbody (k := 85) (by decide) ha4) ha4
      (by rw [hx10_4, ite_eq_right hunz, getReg_x0]) (pcAt_br bodyBase (by omega) (by decide) (by decide))
    have hmb1_st : b1.mem = st.mem := hmb1.trans hma4_eq
    obtain ⟨u1, ru1, hu1, hf_u1, hm_u1, halg_u1, hu1_gcd⟩ :=
      primal_finalize_sign hbody hlib hc hm hlib_lt huz_fit hphi_fit hb1
        (hf4.preserve hc hm (fun reg _ => hrb1 reg) (MemExcept.of_mem_eq hmb1 _)) (PrimalAlgInv.of_mem_eq ⟨W, ha⟩ hmb1_st)
    obtain ⟨e1, re1, he1, hme1, hx10_e1, hre1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 101) (by decide) hu1) hu1 (by decide)
    obtain ⟨e2, re2, he2, hme2, hx11_e2, hre2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hbody (k := 102) (by decide) he1) he1 (by decide)
    obtain ⟨e3, re3, he3, hme3, hx1_e3, hre3⟩ := step_jal_ex (regions := regions) (fetch_of_slice hbody (k := 103) (by decide) he2) he2 (pcAt_jl bodyBase (by omega) (by decide) (by decide)) (by decide)
    have hme3_eq : e3.mem = u1.mem := by rw [hme3, hme2, hme1]
    obtain ⟨sf, rsf, hpf, hmf, hcsf, hx10f⟩ :=
      euclidRetGcd_spec (ret := bodyBase + 104) (euclidLib_retGcd hlib) hu0_buf.toRead hLz_pos (by omega) (pbody_ret_lt hlib_lt (by decide))
        (by rw [he3, ← Nat.add_assoc]) (by rw [hx1_e3, show bodyBase + 101 + 1 + 1 + 1 = bodyBase + 104 by omega])
        (by rw [hre3 .x10 (by decide), hre2 .x10 (by decide), hx10_e1, hf_u1.rx9])
        (by rw [hre3 .x11 (by decide), hx11_e2, hre1 .x21 (by decide), hf_u1.rx21])
    have hmf_u1 : sf.mem = u1.mem := hmf.trans hme3_eq
    have hu_e3 : getU e3 m.u_ptr c.L_z = vecGcd z0 := by
      have h1 : getS e3 m.u_ptr c.L_z = (vecGcd z0 : ℤ) := by
        rw [hu0_ptr]; exact (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hme3_eq]).trans hu1_gcd
      unfold getS at h1; dsimp only at h1; have hlt := getU_lt e3 m.u_ptr c.L_z
      by_cases h : getU e3 m.u_ptr c.L_z < 2 ^ (64 * c.L_z - 1)
      · rw [ite_eq_left h] at h1; exact_mod_cast h1
      · rw [ite_eq_right h] at h1; omega
    have hrun := (((hrun_85.thenDo (GuardedRunsLe.of_exact rb1)).thenDo ru1).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))).thenDo rsf
    refine ⟨sf, hrun.mono (by omega) (by omega), hpf,
      hf_u1.preserve hc hm (fun reg hr => by
        have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hcsf reg (isCalleeSaved_of_persist hr), hre3 reg hne.1, hre2 reg hne.2.2, hre1 reg hne.2.1]) (MemExcept.of_mem_eq hmf_u1 _),
      ((MemExcept.of_mem_eq hmb1_st _).trans hm_u1).trans (MemExcept.of_mem_eq hmf_u1 _),
      halg_u1.of_mem_eq hmf_u1,
      (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_u1]).trans hu1_gcd,
      by rw [hx10f, hu_e3, ite_eq_right hg0]⟩

-- =====================================================================
-- Section 3: Master Relocatable Specs (`primalEuclid_spec`, `primalEuclid_full_guarantees`)
-- =====================================================================

/-- **Master Relocatable Spec for `primalEuclidCode` (551 instrs, `JALR x0, ra, 0`):**
Runs from `pcAt base` to any 4-byte-aligned `retPC : BitVec 64` within `primalEuclidCyc c Bu` cycles,
preserves ALL 14 `IsFullCalleeSaved` registers (`sp + ra, s0..s11`), modifies ONLY `m.ModP c`,
returns exact `g` (or `1` if `g ≥ 2^64`, `0` if `z = 0`) in `a0`, and exhibits an exact unimodular
witness `W ∈ GL_k(ℤ)` with `B' = embedBlock a k hak W * B0`, `Wᵀ *ᵥ u' = z0`, `u' = (g, 0, ..., 0)`,
and `blockMax B' ≤ max (primalPhi B0 a k hak z0) (blockMax B0 a k hak)`. -/
theorem primalEuclid_spec {regions : MemoryRegions} {image : Image}
    {base Bu : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 : State} {retPC : BitVec 64}
    (hcode : SliceAt image base primalEuclidCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hd : EuclidMem.DescMatches s0 c m)
    (hcode_lt : 0x1000 + 4 * (base + 551) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hu_bu : uMax (readZBlock s0 c m) < 2 ^ Bu)
    (huz_fit : uMax (readZBlock s0 c m) < 2 ^ (64 * c.L_z - 1))
    (hphi_fit : max (primalPhi (readBasisMat s0 c m) c.a c.k hc.hak (readZBlock s0 c m))
        (blockMax (readBasisMat s0 c m) c.a c.k hc.hak) < 2 ^ (64 * c.L_B - 1)) :
    let B0 := readBasisMat s0 c m
    let z0 := readZBlock s0 c m
    let g := vecGcd z0
    ∃ (sf : State) (W : IntMat c.k),
      GuardedRunsLe regions image s0 sf (primalEuclidCyc c Bu) (primalEuclidCyc c Bu) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModP c) ∧
      |W.det| = 1 ∧
      readBasisMat sf c m = embedBlock c.a c.k hc.hak W * B0 ∧
      Wᵀ *ᵥ (fun r : Fin c.k => if r.val = 0 then (g : ℤ) else 0) = z0 ∧
      readUBlock sf c m = (fun r : Fin c.k => if r.val = 0 then (g : ℤ) else 0) ∧
      blockMax (readBasisMat sf c m) c.a c.k hc.hak ≤ max (primalPhi B0 c.a c.k hc.hak z0) (blockMax B0 c.a c.k hc.hak) ∧
      sf.getReg .x10 = (if g = 0 then 0#64 else if g < 2 ^ 64 then BitVec.ofNat 64 g else 1#64) := by
  dsimp only
  set B0 := readBasisMat s0 c m
  set z0 := readZBlock s0 c m
  set Phi0 := max (primalPhi B0 c.a c.k hc.hak z0) (blockMax B0 c.a c.k hc.hak)
  obtain ⟨hsl_pro, hsl_body, hsl_epi, hsl_lib⟩ := primal_slices hcode
  have hlib_lt := pbody_lt_of_code hcode_lt
  obtain ⟨s1, r1, hp1, hf1, hx23_1, hm1⟩ := euclidPrologue_spec hsl_pro hc hm hd hpc hx10
  have hm_01 : MemExcept s0 s1 (m.ModP c) :=
    MemExcept.of_memOnlyIn hm1 fun _ h1 h2 => Or.inr (Or.inr ⟨h1, by unfold EuclidCfg.scratchWords; omega⟩)
  obtain ⟨b1, rb1, hb1, hmb1, hx10_1, hrb1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_body (k := 0) (by decide) hp1) hp1 (by decide)
  obtain ⟨b2, rb2, hb2, hmb2, hx11_2, hrb2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_body (k := 1) (by decide) hb1) hb1 (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx12_3, hrb3⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl_body (k := 2) (by decide) hb2) hb2 (by decide)
  obtain ⟨b4, rb4, hb4, hmb4, hx1_4, hrb4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_body (k := 3) (by decide) hb3) hb3 (pcAt_jl (base + 48) (by omega) (by decide) (by decide)) (by decide)
  have hmb4_eq : b4.mem = s1.mem := by rw [hmb4, hmb3, hmb2, hmb1]
  obtain ⟨b5, rb5, hb5, hnt5, hm5, hcp5⟩ :=
    biCopy_spec (ret := base + 48 + 4) (euclidLib_biCopy hsl_lib) hm.hu hm.hz (Or.inr hm.hdisj_zu.symm) (by have := hc.hz_lt; omega) (pbody_ret_lt hlib_lt (by decide))
      (by rw [hb4, ← Nat.add_assoc]) (by rw [hx1_4, show base + 48 + 0 + 1 + 1 + 1 + 1 = base + 48 + 4 by omega])
      (by rw [hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_1, hf1.rx9])
      (by rw [hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_2, hrb1 .x23 (by decide), hx23_1])
      (by rw [hrb4 .x12 (by decide), hx12_3, hrb2 .x18 (by decide), hrb1 .x18 (by decide), hf1.rx18,
              hrb2 .x21 (by decide), hrb1 .x21 (by decide), hf1.rx21, bv64_mul_nat])
  obtain ⟨b6, rb6, hb6, hmb6, hx23_6, hrb6⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl_body (k := 4) (by decide) hb5) hb5 (by decide)
  have hm_s1_b6 : MemExcept s1 b6 (m.ModBody c) :=
    ((MemExcept.of_mem_eq hmb4_eq _).trans (MemExcept.of_memOnlyIn hm5 fun _ h1 h2 => Or.inr (Or.inl ⟨h1, by
      have : 8 * (c.k * c.L_z) = 8 * c.k * c.L_z := by ring
      omega⟩))).trans
      (MemExcept.of_mem_eq hmb6 _)
  have hf_b6 : EuclidFrameOk s0 b6 c m := hf1.preserve hc hm (fun reg hr => by
    have hne : IsNotTemp reg ∧ reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x23 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrb6 reg hne.2.2.2.2.2, hnt5 reg hne.1, hrb4 reg hne.2.1, hrb3 reg hne.2.2.2.2.1, hrb2 reg hne.2.2.2.1, hrb1 reg hne.2.2.1]) hm_s1_b6
  have hx23_b6 : b6.getReg .x23 = BitVec.ofNat 64 (c.k - 1) := by
    rw [hx23_6, hnt5 .x18 (by decide), hrb4 .x18 (by decide), hrb3 .x18 (by decide), hrb2 .x18 (by decide), hrb1 .x18 (by decide), hf1.rx18]
    exact bv64_sub_one hc.hk_pos (by have := hc.hk_lt; omega)
  have hB_b6 : readBasisMat b6 c m = B0 := by
    have h1 : readBasisMat b6 c m = readBasisMat s1 c m :=
      readBasisMat_eq_of_not_B hm ((MemExcept.of_mem_eq hmb4_eq _).trans ((memExcept_range_of_onlyIn hm5).trans (MemExcept.of_mem_eq hmb6 _)))
        (fun a ⟨ha1, ha2⟩ ⟨u1, u2⟩ => by have hdisj := hm.hdisj_bu; rcases hdisj with h | h <;> omega)
    have h2 : readBasisMat s1 c m = B0 :=
      readBasisMat_eq_of_not_B hm (memExcept_range_of_onlyIn hm1)
        (fun a ⟨ha1, ha2⟩ ⟨s1', s2'⟩ => by have hdisj := hm.hdisj_bs; unfold EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega)
    exact h1.trans h2
  have hU_b6 : readUBlock b6 c m = z0 := by
    ext r; refine getS_congr_ptr fun j hj => ?_
    have hidx : r.val * c.L_z + j < c.k * c.L_z := by
      have h1 : (r.val + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have h2 : r.val * c.L_z + c.L_z = (r.val + 1) * c.L_z := by ring
      omega
    have hu_eq : m.uElemPtr c r.val + 8 * j = m.u_ptr + 8 * (r.val * c.L_z + j) := by unfold EuclidMem.uElemPtr; ring
    have hz_eq : m.zElemPtr c r.val + 8 * j = m.z_ptr + 8 * (r.val * c.L_z + j) := by unfold EuclidMem.zElemPtr; ring
    rw [hu_eq, hz_eq, show rdW b6 _ = rdW b5 _ by unfold rdW MachineState.getMem; rw [hmb6], hcp5 _ hidx,
        show rdW b4 _ = rdW s1 _ by unfold rdW MachineState.getMem; rw [hmb4_eq]]
    exact hm1.rdW_eq (by have := hm.hz.lt_pow64; omega) (by have hdisj := hm.hdisj_zs; unfold EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega)
  have halg_0 : PrimalAlgInv hc B0 z0 Phi0 b6 m (c.k - 1) :=
    ⟨1, by rw [Matrix.det_one]; norm_num, by rw [hB_b6, embedBlock_one, Matrix.one_mul],
     by rw [hU_b6, Matrix.transpose_one, Matrix.one_mulVec], fun t ht => by omega,
     by rw [hB_b6, hU_b6]; exact le_max_left _ _, by rw [hB_b6]; exact le_max_right _ _,
     fun t => by rw [hU_b6]; exact natAbs_le_uMax z0 t⟩
  let OuterInv : Nat → State → Prop := fun rem st =>
    rem ≤ c.k - 1 ∧ st.pc = pcAt (base + 48 + 5) ∧ EuclidFrameOk s0 st c m ∧
    st.getReg .x23 = BitVec.ofNat 64 rem ∧ PrimalAlgInv hc B0 z0 Phi0 st m rem
  obtain ⟨o1, ro1, hm_o1, _, hpc_o1, hf_o1, hx23_o1, halg_o1⟩ :=
    GuardedRunsLe.loop_down (Inv := OuterInv) (R := fun a b => MemExcept a b (m.ModBody c))
      (fun st => MemExcept.refl st _) (fun _ _ _ => MemExcept.trans)
      (fun rem st ⟨hle, hp_k, hf_k, hx_k, ha_k⟩ => by
        obtain ⟨st', rt', hp', hf', hx', hm', ha'⟩ :=
          primal_outer_step hsl_body hsl_lib hc hm (by have := hc.hk_pos; omega) hlib_lt hu_bu huz_fit hphi_fit hp_k hf_k hx_k ha_k
        exact ⟨st', rt', hm', by omega, hp', hf', hx', ha'⟩)
      (c.k - 1) b6 ⟨le_rfl, hb6, hf_b6, hx23_b6, halg_0⟩
  obtain ⟨o2, ro2, hp_o2, hmo2, hro2⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_body (k := 5) (by decide) hpc_o1) hpc_o1
    (by rw [hx23_o1, getReg_x0]) (pcAt_br (base + 48) (by omega) (by decide) (by decide))
  obtain ⟨f1, rf1, hp_f1, hf_f1, hm_f1, halg_f1, hu_f1_0, hx10_f1⟩ :=
    primal_finalize hsl_body hsl_lib hc hm hlib_lt huz_fit hphi_fit hp_o2
      (hf_o1.preserve hc hm (fun reg _ => hro2 reg) (MemExcept.of_mem_eq hmo2 _)) (halg_o1.of_mem_eq hmo2)
  obtain ⟨Wf, haf1⟩ := halg_f1
  obtain ⟨sf, repi, hpf, hmf_epi, hx10_sf, hfull_sf⟩ :=
    euclidEpilogue_spec hsl_epi hm hf_f1 hra halign (by rw [hp_f1, show base + 48 + 104 = base + 152 by omega])
  have hm_body_all : MemExcept s1 f1 (m.ModBody c) := ((hm_s1_b6.trans hm_o1).trans (MemExcept.of_mem_eq hmo2 _)).trans hm_f1
  have hm_tot : MemExcept s0 sf (m.ModP c) :=
    (hm_01.trans (hm_body_all.mono fun _ h => m.modBody_imp_modP h)).trans (MemExcept.of_mem_eq hmf_epi _)
  have hB_sf : readBasisMat sf c m = readBasisMat f1 c m := by ext i col; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_epi]
  have hU_sf : readUBlock sf c m = readUBlock f1 c m := by ext t; exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf_epi]
  have hU_eq : readUBlock f1 c m = fun r : Fin c.k => if r.val = 0 then (vecGcd z0 : ℤ) else 0 := by
    ext r; by_cases hr0 : r.val = 0
    · rw [ite_eq_left hr0]; exact (congrArg (readUBlock f1 c m) (Fin.ext hr0)).trans hu_f1_0
    · rw [ite_eq_right hr0]; exact haf1.hzero r (by omega)
  have hrun := ((((((r1.thenDo (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4))).thenDo rb5).thenDo
    (GuardedRunsLe.of_exact rb6)).thenDo ro1).thenDo (GuardedRunsLe.of_exact ro2)).thenDo rf1).thenDo repi
  have h8 : 8 * (c.k * c.L_z) = 8 * c.k * c.L_z := by ring
  refine ⟨sf, Wf, hrun.mono (by unfold primalEuclidCyc; omega) (by unfold primalEuclidCyc; omega),
    hpf, hfull_sf, hm_tot, haf1.hW, hB_sf.trans haf1.hB,
    by rw [← hU_eq]; exact haf1.hWt, hU_sf.trans hU_eq, by rw [hB_sf]; exact haf1.hbm,
    hx10_sf.trans hx10_f1⟩

/-- **End-to-End Mathematical & RV64IM Guarantees for `primalEuclidCode` (nonzero `z`):**
Combines `primalEuclid_spec` with `primal_euclid_of_witness` (`EuclidMathCore`) to deliver:
- Exact RV64IM execution, `JALR` return to `retPC`, all 14 `IsFullCalleeSaved`, strict `MemExcept`,
- Exact `a0` return (`g` if `< 2^64` else `1`) and exact `u'[0] = g = vecGcd z ≥ 1`,
- Exact `B'[a] = (1 / g) • ∑ z_i B0[a + i]`, `rowLattice B' = rowLattice B0`, `|det B'| = |det B0|`,
- Prefix `< a` and suffix `≥ a + k` unchanged,
- Exact Gram–Schmidt norm identity `‖b_a^*'‖ = ‖π_a(B0 z0)‖ / g ≤ ‖π_a(B0 z0)‖`,
- Linear entry-growth bound `blockMax B' ≤ max (primalPhi B0 a k z0) (blockMax B0 a k)`. -/
theorem primalEuclid_full_guarantees {regions : MemoryRegions} {image : Image}
    {base Bu : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 : State} {retPC : BitVec 64}
    (hcode : SliceAt image base primalEuclidCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hd : EuclidMem.DescMatches s0 c m)
    (hcode_lt : 0x1000 + 4 * (base + 551) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hz_nz : readZBlock s0 c m ≠ 0)
    (hu_bu : uMax (readZBlock s0 c m) < 2 ^ Bu)
    (huz_fit : uMax (readZBlock s0 c m) < 2 ^ (64 * c.L_z - 1))
    (hphi_fit : max (primalPhi (readBasisMat s0 c m) c.a c.k hc.hak (readZBlock s0 c m))
        (blockMax (readBasisMat s0 c m) c.a c.k hc.hak) < 2 ^ (64 * c.L_B - 1)) :
    let B0 := readBasisMat s0 c m
    let z0 := readZBlock s0 c m
    let g := vecGcd z0
    let ha : c.a < c.n := by have := hc.hak; have := hc.hk_pos; omega
    ∃ (sf : State) (W : IntMat c.k),
      let B' := readBasisMat sf c m
      GuardedRunsLe regions image s0 sf (primalEuclidCyc c Bu) (primalEuclidCyc c Bu) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModP c) ∧
      1 ≤ g ∧ |W.det| = 1 ∧ B' = embedBlock c.a c.k hc.hak W * B0 ∧
      sf.getReg .x10 = (if g < 2 ^ 64 then BitVec.ofNat 64 g else 1#64) ∧
      (∀ col : Fin c.n, (g : ℤ) * B' ⟨c.a, ha⟩ col = ∑ r : Fin c.k, z0 r * B0 ⟨c.a + r.val, by have := hc.hak; omega⟩ col) ∧
      rowVec B' ⟨c.a, ha⟩ = (g : ℝ)⁻¹ • rowLinComb B0 c.a c.k hc.hak z0 ∧
      rowLattice B' = rowLattice B0 ∧
      |B'.det| = |B0.det| ∧
      (∀ i : Fin c.n, i.val < c.a → B' i = B0 i) ∧
      (∀ i : Fin c.n, c.a + c.k ≤ i.val → B' i = B0 i) ∧
      ‖gramSchmidt ℝ (rowVec B') ⟨c.a, ha⟩‖ = ‖projOrth B0 c.a (rowLinComb B0 c.a c.k hc.hak z0)‖ / (g : ℝ) ∧
      ‖gramSchmidt ℝ (rowVec B') ⟨c.a, ha⟩‖ ≤ ‖projOrth B0 c.a (rowLinComb B0 c.a c.k hc.hak z0)‖ ∧
      blockMax B' c.a c.k hc.hak ≤ max (primalPhi B0 c.a c.k hc.hak z0) (blockMax B0 c.a c.k hc.hak) := by
  dsimp only
  obtain ⟨sf, W, hrun, hpf, hcs, hmem, hW, hB, hWt, _, hbm, hx10f⟩ :=
    primalEuclid_spec hcode hc hm hd hcode_lt hpc hra halign hx10 hu_bu huz_fit hphi_fit
  have hg_pos : 1 ≤ vecGcd (readZBlock s0 c m) := vecGcd_pos_of_ne_zero hz_nz
  have hg_ne0 : vecGcd (readZBlock s0 c m) ≠ 0 := by omega
  obtain ⟨_, hrow0, hvec_inv, hlat, hdet, hpre, hsuf, hgs_eq, hgs_le⟩ :=
    primal_euclid_of_witness hc.hak hc.hk_pos (readBasisMat s0 c m) (readZBlock s0 c m) W (vecGcd (readZBlock s0 c m)) hW hg_pos hWt
  rw [← hB] at hrow0 hvec_inv hlat hdet hpre hsuf hgs_eq hgs_le
  rw [ite_eq_right hg_ne0] at hx10f
  exact ⟨sf, W, hrun, hpf, hcs, hmem, hg_pos, hW, hB, hx10f, hrow0, hvec_inv, hlat, hdet, hpre, hsuf, hgs_eq, hgs_le, hbm⟩

end Compressor.Adapters
