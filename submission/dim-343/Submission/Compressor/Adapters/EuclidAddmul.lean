import Submission.Compressor.Adapters.EuclidRowOps

/-!
# Verified Relocatable Multi-Limb Row Add-Multiply (`euclidRowAddmul_spec`)

Proves the full relocatable `SliceAt` specification for `euclidRowAddmulCode`
(38 instructions at `libBase + OFF_ROWADDMUL` inside `euclidLibCode`):
- `row_dst[col] += q * row_src[col]` across all `col < n`, handling arbitrary limb widths
  `L_B ≥ 1`, `L_z ≥ 1`, `L_m = max L_B L_z` via `biSignExt` + `biMulS` + `biAdd`.
- Preserves ALL 13 `IsCalleeSaved` registers (`ra, s0..s11`), saves/restores `x1, x24, x25, x26`
  in `scratch[24..27]`, and touches ONLY `m.ModAddmul c r_dst` (strictly inside `m.ModBody c`).
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open scoped Matrix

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

/-- Exact cycle upper bound for `euclidRowAddmulCode`. -/
def euclidRowAddmulCyc (c : EuclidCfg) : Nat :=
  23 + 8 * c.L_z + 6 * (c.L_m - c.L_z) +
  c.n * (51 + 8 * c.L_B + 6 * (c.L_m - c.L_B) + 15 * c.L_B + (28 + 55 * c.L_m + 21 * c.L_m * c.L_m))

/-- Per-column cycle budget inside `euclidRowAddmulCode`. -/
def euclidRowAddmulColCyc (c : EuclidCfg) : Nat :=
  51 + 8 * c.L_B + 6 * (c.L_m - c.L_B) + 15 * c.L_B + (28 + 55 * c.L_m + 21 * c.L_m * c.L_m)

/-- Modified address predicate of `euclidRowAddmulCode` on destination row `r_dst`. -/
def EuclidMem.ModAddmul (m : EuclidMem) (c : EuclidCfg) (r_dst : Nat) (addr : Nat) : Prop :=
  InRange addr (m.bRowPtr c r_dst) (m.bRowPtr c r_dst + c.rowBytes) ∨
  InRange addr (m.scratch_ptr + 192) (m.scratch_ptr + 224) ∨
  InRange addr (m.tmpAPtr c) (m.prodPtr c + 16 * c.L_m)

theorem EuclidMem.modAddmul_imp_modBody {c : EuclidCfg} {m : EuclidMem} (hc : c.Valid)
    {r_dst : Nat} (hr : r_dst < c.k) {addr : Nat} (h : m.ModAddmul c r_dst addr) :
    m.ModBody c addr := by
  have hb := bRowPtr_bounds hc (m := m) hr
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by unfold EuclidMem.bRowPtr at h1; omega, by omega⟩
  · exact Or.inr (Or.inr ⟨by omega, by unfold EuclidCfg.scratchWords; omega⟩)
  · exact Or.inr (Or.inr ⟨by unfold EuclidMem.tmpAPtr at h1; omega,
      by unfold EuclidMem.prodPtr EuclidCfg.scratchWords at *; omega⟩)

/-- Half 1 of per-column step (instrs 12..22): `biSignExt(tmpB, src_col)` + `biMulS(prod, tmpA, tmpB)`. -/
private theorem addmul_col_mul {regions : MemoryRegions} {image : Image}
    {libBase r_src rem : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 st : State} {q : Int}
    (hlib : SliceAt image libBase euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr_src : r_src < c.k) (hlib_lt : 0x1000 + 4 * (libBase + 384) < 2 ^ 64)
    (hle : rem + 1 ≤ c.n) (hf : EuclidFrameOk s0 st c m)
    (hpc : st.pc = pcAt (libBase + OFF_ROWADDMUL + 12))
    (hx25 : st.getReg .x25 = BitVec.ofNat 64 (m.bRowPtr c r_src + 8 * (c.n - (rem + 1)) * c.L_B))
    (hx26 : st.getReg .x26 = BitVec.ofNat 64 (rem + 1))
    (htmpA : getS st (m.tmpAPtr c) c.L_m = q)
    (hprod_ok : (q * getS st (m.bRowPtr c r_src + 8 * (c.n - (rem + 1)) * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1)) :
    let col := c.n - (rem + 1)
    let cyc := 16 + 8 * c.L_B + 6 * (c.L_m - c.L_B) + (28 + 55 * c.L_m + 21 * c.L_m * c.L_m)
    ∃ c0 : State, GuardedRunsLe regions image st c0 cyc cyc ∧
      MemExcept st c0 (fun a => InRange a (m.tmpBPtr c) (m.prodPtr c + 16 * c.L_m)) ∧
      c0.pc = pcAt (libBase + OFF_ROWADDMUL + 23) ∧
      EuclidFrameOk s0 c0 c m ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → c0.getReg r = st.getReg r) ∧
      getS c0 (m.prodPtr c) c.L_B = q * getS st (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B := by
  dsimp only
  set col := c.n - (rem + 1)
  have hcol : col < c.n := by omega
  have hslice := euclidLib_rowAddmul hlib
  have hsr := hm.hscratch.toRead
  have hLm_lt := hc.hLm_lt; have hn_lt := hc.hn_lt
  have hsrc_buf := hm.bEntryBufOk hc hr_src hcol
  have hne0 : st.getReg .x26 ≠ st.getReg .x0 := by
    rw [hx26, getReg_x0]; intro h; have := congrArg BitVec.toNat h
    rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; omega
  obtain ⟨a1, ra1, ha1, hma1, hra1⟩ :=
    step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc) hpc hne0
  obtain ⟨a2, ra2, ha2, hma2, hx10_a2, hra2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) ha1) ha1 hsr (i := 21)
      (by unfold EuclidCfg.scratchWords; omega) (by rw [hra1 .x8, hf.rx8]; exact bv64_slot_addr m.scratch_ptr 21 (by decide)) (by decide)
  obtain ⟨a3, ra3, ha3, hma3, hx11_a3, hra3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) ha2) ha2 (by decide)
  obtain ⟨a4, ra4, ha4, hma4, hx12_a4, hra4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) ha3) ha3 (by decide)
  obtain ⟨a5, ra5, ha5, hma5, hx13_a5, hra5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) ha4) ha4 (by decide)
  obtain ⟨a6, ra6, ha6, hma6, hx1_a6, hra6⟩ := step_jal_ex (regions := regions)
    (fetch_of_slice hslice (k := 17) (by decide) ha5) ha5
    (pcAt_jl libBase (by unfold OFF_ROWADDMUL; omega) (by decide) (by decide)) (by decide)
  have hma6_eq : a6.mem = st.mem := by rw [hma6, hma5, hma4, hma3, hma2, hma1]
  have hdisj_b_s : m.tmpBPtr c + 8 * c.L_m ≤ m.bRowPtr c r_src + 8 * col * c.L_B ∨
      m.bRowPtr c r_src + 8 * col * c.L_B + 8 * c.L_B ≤ m.tmpBPtr c := by
    have hb := bRowPtr_bounds hc (m := m) hr_src
    have h1 : (col + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * col * c.L_B + 8 * c.L_B = 8 * ((col + 1) * c.L_B) := by ring
    have h3 : c.rowBytes = 8 * (c.n * c.L_B) := by unfold EuclidCfg.rowBytes; ring
    have hdisj := hm.hdisj_bs
    unfold EuclidMem.tmpBPtr EuclidCfg.scratchWords at *
    rcases hdisj with h | h <;> omega
  obtain ⟨b0, rb0, hb0, hnt_b0, hm_b0, hse_b0⟩ :=
    biSignExt_spec (ret := libBase + (OFF_ROWADDMUL + 18)) (euclidLib_biSignExt hlib) hm.tmpBBufOk hsrc_buf.toRead (Or.inr hdisj_b_s)
      hc.hLB hc.hLB_le_Lm (by omega) (lib_ret_lt hlib_lt (by decide)) ha6
      (by rw [hx1_a6, show libBase + OFF_ROWADDMUL + 12 + 1 + 1 + 1 + 1 + 1 + 1 = libBase + (OFF_ROWADDMUL + 18) by omega])
      (by rw [hra6 .x10 (by decide), hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hx10_a2,
              show rdW a1 (m.scratch_ptr + 8 * 21) = rdW st (m.scratch_ptr + 168) by unfold rdW MachineState.getMem; rw [hma1], hf.h_tmpB])
      (by rw [hra6 .x11 (by decide), hra5 .x11 (by decide), hra4 .x11 (by decide), hx11_a3, hra2 .x25 (by decide), hra1 .x25, hx25])
      (by rw [hra6 .x12 (by decide), hra5 .x12 (by decide), hx12_a4, hra3 .x20 (by decide), hra2 .x20 (by decide), hra1 .x20, hf.rx20])
      (by rw [hra6 .x13 (by decide), hx13_a5, hra4 .x22 (by decide), hra3 .x22 (by decide), hra2 .x22 (by decide), hra1 .x22, hf.rx22])
  have hcs_b0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → b0.getReg r = st.getReg r := fun r hcs hne1 => by
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hnt_b0 r hnt.1, hra6 r hne1, hra5 r hnt.2.2.2.2, hra4 r hnt.2.2.2.1, hra3 r hnt.2.2.1, hra2 r hnt.2.1, hra1 r]
  have hf_b0 : EuclidFrameOk s0 b0 c m := hf.preserve hc hm
    (fun r hr => hcs_b0 r (isCalleeSaved_of_persist hr) (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    ((MemExcept.of_mem_eq hma6_eq _).trans (MemExcept.of_memOnlyIn hm_b0 fun _ h1 h2 => Or.inr (Or.inr
      ⟨by unfold EuclidMem.tmpBPtr at h1; omega, by unfold EuclidMem.tmpBPtr EuclidCfg.scratchWords at *; omega⟩)))
  obtain ⟨b1, rb1, hb1, hmb1, hx10_b1, hrb1⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 18) (by decide) (by rw [hb0, ← Nat.add_assoc]))
    (by rw [hb0, ← Nat.add_assoc]) hsr (i := 22) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hf_b0.rx8]; exact bv64_slot_addr m.scratch_ptr 22 (by decide)) (by decide)
  obtain ⟨b2, rb2, hb2, hmb2, hx11_b2, hrb2⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 19) (by decide) hb1) hb1 hsr (i := 20) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hrb1 .x8 (by decide), hf_b0.rx8]; exact bv64_slot_addr m.scratch_ptr 20 (by decide)) (by decide)
  obtain ⟨b3, rb3, hb3, hmb3, hx12_b3, hrb3⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 20) (by decide) hb2) hb2 hsr (i := 21) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hrb2 .x8 (by decide), hrb1 .x8 (by decide), hf_b0.rx8]; exact bv64_slot_addr m.scratch_ptr 21 (by decide)) (by decide)
  obtain ⟨b4, rb4, hb4, hmb4, hx13_b4, hrb4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hb3) hb3 (by decide)
  obtain ⟨b5, rb5, hb5, hmb5, hx1_b5, hrb5⟩ := step_jal_ex (regions := regions)
    (fetch_of_slice hslice (k := 22) (by decide) hb4) hb4
    (pcAt_jl libBase (by unfold OFF_ROWADDMUL; omega) (by decide) (by decide)) (by decide)
  have hmb5_eq : b5.mem = b0.mem := by rw [hmb5, hmb4, hmb3, hmb2, hmb1]
  obtain ⟨c0, rc0, hc0, hcs_c0, hm_c0, hmul_c0⟩ :=
    biMulS_spec (ret := libBase + (OFF_ROWADDMUL + 23)) (euclidLib_biMulS hlib) hm.prodBufOk hm.tmpABufOk.toRead hm.tmpBBufOk.toRead
      (Or.inr (by unfold EuclidMem.tmpAPtr EuclidMem.prodPtr; omega))
      (Or.inr (by unfold EuclidMem.tmpBPtr EuclidMem.prodPtr; omega))
      hc.hLm_pos (by omega) (lib_ret_lt hlib_lt (by decide)) hb5
      (by rw [hx1_b5, show libBase + OFF_ROWADDMUL + 18 + 1 + 1 + 1 + 1 + 1 = libBase + (OFF_ROWADDMUL + 23) by omega])
      (by rw [hrb5 .x10 (by decide), hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hx10_b1, hf_b0.h_prod])
      (by rw [hrb5 .x11 (by decide), hrb4 .x11 (by decide), hrb3 .x11 (by decide), hx11_b2,
              show rdW b1 _ = rdW b0 _ by unfold rdW MachineState.getMem; rw [hmb1], hf_b0.h_tmpA])
      (by rw [hrb5 .x12 (by decide), hrb4 .x12 (by decide), hx12_b3,
              show rdW b2 _ = rdW b0 _ by unfold rdW MachineState.getMem; rw [hmb2, hmb1], hf_b0.h_tmpB])
      (by rw [hrb5 .x13 (by decide), hx13_b4, hrb3 .x22 (by decide), hrb2 .x22 (by decide), hrb1 .x22 (by decide), hf_b0.rx22])
  have hcs_c0_st : ∀ r, IsCalleeSaved r → r ≠ .x1 → c0.getReg r = st.getReg r := fun r hcs hne1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs_c0 r (Or.inl hcs), hrb5 r hne1, hrb4 r hne.2.2.2, hrb3 r hne.2.2.1, hrb2 r hne.2.1, hrb1 r hne.1, hcs_b0 r hcs hne1]
  have hf_c0 : EuclidFrameOk s0 c0 c m := hf_b0.preserve hc hm
    (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hcs_c0_st r (isCalleeSaved_of_persist hr) hne1, ← hcs_b0 r (isCalleeSaved_of_persist hr) hne1])
    ((MemExcept.of_mem_eq hmb5_eq _).trans (MemExcept.of_memOnlyIn hm_c0 fun _ h1 h2 => Or.inr (Or.inr
      ⟨by unfold EuclidMem.prodPtr at h1; omega, by unfold EuclidMem.prodPtr EuclidCfg.scratchWords at *; omega⟩)))
  have htmpA_b5 : getS b5 (m.tmpAPtr c) c.L_m = q := by
    rw [show getS b5 _ c.L_m = getS b0 _ c.L_m from getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmb5_eq],
        hm_b0.getS_eq hm.tmpABufOk.lt_pow64 (Or.inl (by unfold EuclidMem.tmpAPtr EuclidMem.tmpBPtr; omega)),
        show getS a6 _ c.L_m = getS st _ c.L_m from getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma6_eq]]
    exact htmpA
  have htmpB_b5 : getS b5 (m.tmpBPtr c) c.L_m = getS st (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B := by
    rw [show getS b5 _ c.L_m = getS b0 _ c.L_m from getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmb5_eq],
        hse_b0]
    exact getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hma6_eq]
  have ⟨hplo, hphi⟩ := int_bounds_of_natAbs_lt_pow hprod_ok
  have hprod_c0 : getS c0 (m.prodPtr c) c.L_B = q * getS st (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B :=
    getS_trunc_of_mulS hc.hLB hc.hLB_le_Lm (by rw [hmul_c0, htmpA_b5, htmpB_b5]) hplo hphi
  have hmem_sc : MemExcept st c0 (fun a => InRange a (m.tmpBPtr c) (m.prodPtr c + 16 * c.L_m)) := by
    have h1 : MemExcept st b0 (fun a => InRange a (m.tmpBPtr c) (m.prodPtr c + 16 * c.L_m)) :=
      (MemExcept.of_mem_eq hma6_eq _).trans
        (MemExcept.of_memOnlyIn hm_b0 fun _ hlo _ => ⟨hlo, by unfold EuclidMem.tmpBPtr EuclidMem.prodPtr at *; omega⟩)
    have h2 : MemExcept b0 c0 (fun a => InRange a (m.tmpBPtr c) (m.prodPtr c + 16 * c.L_m)) :=
      (MemExcept.of_mem_eq hmb5_eq _).trans
        (MemExcept.of_memOnlyIn hm_c0 fun _ hlo hhi => ⟨by unfold EuclidMem.tmpBPtr EuclidMem.prodPtr at *; omega, hhi⟩)
    exact h1.trans h2
  have hmul_le : c.L_m * (13 + 19 * c.L_m) ≤ 13 * c.L_m + 21 * (c.L_m * c.L_m) := by nlinarith
  have hmul2 : c.L_m * (13 + 21 * c.L_m) = 13 * c.L_m + 21 * (c.L_m * c.L_m) := by ring
  have hsq : 21 * c.L_m * c.L_m = 21 * (c.L_m * c.L_m) := by ring
  have hrun := (((GuardedRunsLe.of_exact (((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6)).thenDo rb0).thenDo
    (GuardedRunsLe.of_exact ((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5))).thenDo rc0
  exact ⟨c0, hrun.mono (by omega) (by omega), hmem_sc, by rw [hc0, ← Nat.add_assoc], hf_c0, hcs_c0_st, hprod_c0⟩

/-- Half 2 of per-column step (instrs 23..32): `biAdd(dst_col, dst_col, prod, L_B)` + advance pointers. -/
private theorem addmul_col_add {regions : MemoryRegions} {image : Image}
    {libBase r_dst r_src rem : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 c0 : State} {P : Int}
    (hlib : SliceAt image libBase euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr_dst : r_dst < c.k) (hlib_lt : 0x1000 + 4 * (libBase + 384) < 2 ^ 64)
    (hle : rem + 1 ≤ c.n) (hf : EuclidFrameOk s0 c0 c m)
    (hpc : c0.pc = pcAt (libBase + OFF_ROWADDMUL + 23))
    (hx24 : c0.getReg .x24 = BitVec.ofNat 64 (m.bRowPtr c r_dst + 8 * (c.n - (rem + 1)) * c.L_B))
    (hx25 : c0.getReg .x25 = BitVec.ofNat 64 (m.bRowPtr c r_src + 8 * (c.n - (rem + 1)) * c.L_B))
    (hx26 : c0.getReg .x26 = BitVec.ofNat 64 (rem + 1))
    (hprod : getS c0 (m.prodPtr c) c.L_B = P)
    (hsum_ok : (getS c0 (m.bRowPtr c r_dst + 8 * (c.n - (rem + 1)) * c.L_B) c.L_B + P).natAbs < 2 ^ (64 * c.L_B - 1)) :
    let col := c.n - (rem + 1)
    ∃ d5 : State, GuardedRunsLe regions image c0 d5 (15 + 15 * c.L_B) (15 + 15 * c.L_B) ∧
      MemOnlyIn c0 d5 (m.bRowPtr c r_dst + 8 * col * c.L_B) (m.bRowPtr c r_dst + 8 * col * c.L_B + 8 * c.L_B) ∧
      d5.pc = pcAt (libBase + OFF_ROWADDMUL + 12) ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → d5.getReg r = c0.getReg r) ∧
      d5.getReg .x24 = BitVec.ofNat 64 (m.bRowPtr c r_dst + 8 * (c.n - rem) * c.L_B) ∧
      d5.getReg .x25 = BitVec.ofNat 64 (m.bRowPtr c r_src + 8 * (c.n - rem) * c.L_B) ∧
      d5.getReg .x26 = BitVec.ofNat 64 rem ∧
      getS d5 (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B =
        getS c0 (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B + P := by
  dsimp only
  set col := c.n - (rem + 1)
  have hcol : col < c.n := by omega
  have hslice := euclidLib_rowAddmul hlib
  have hsr := hm.hscratch.toRead
  have hLB_lt := hc.hLB_lt; have hn_lt := hc.hn_lt
  have hdst_buf := hm.bEntryBufOk hc hr_dst hcol
  obtain ⟨c1, rc1, hc1, hmc1, hx10_c1, hrc1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc) hpc (by decide)
  obtain ⟨c2, rc2, hc2, hmc2, hx11_c2, hrc2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hc1) hc1 (by decide)
  obtain ⟨c3, rc3, hc3, hmc3, hx12_c3, hrc3⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 25) (by decide) hc2) hc2 hsr (i := 22) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hrc2 .x8 (by decide), hrc1 .x8 (by decide), hf.rx8]; exact bv64_slot_addr m.scratch_ptr 22 (by decide)) (by decide)
  obtain ⟨c4, rc4, hc4, hmc4, hx13_c4, hrc4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hc3) hc3 (by decide)
  obtain ⟨c5, rc5, hc5, hmc5, hx1_c5, hrc5⟩ := step_jal_ex (regions := regions)
    (fetch_of_slice hslice (k := 27) (by decide) hc4) hc4
    (pcAt_jl libBase (by unfold OFF_ROWADDMUL; omega) (by decide) (by decide)) (by decide)
  have hmc5_eq : c5.mem = c0.mem := by rw [hmc5, hmc4, hmc3, hmc2, hmc1]
  have hprod_LB : BufOk regions image (m.prodPtr c) c.L_B false := by
    have hsub := hm.prodBufOk.toRead.sub (off := 0) (n := c.L_B) (by have := hc.hLB_le_Lm; omega)
    simpa only [Nat.mul_zero, Nat.add_zero] using hsub
  have hdisj_d_p : m.bRowPtr c r_dst + 8 * col * c.L_B + 8 * c.L_B ≤ m.prodPtr c ∨
      m.prodPtr c + 8 * c.L_B ≤ m.bRowPtr c r_dst + 8 * col * c.L_B := by
    have hb := bRowPtr_bounds hc (m := m) hr_dst
    have h1 : (col + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * col * c.L_B + 8 * c.L_B = 8 * ((col + 1) * c.L_B) := by ring
    have h3 : c.rowBytes = 8 * (c.n * c.L_B) := by unfold EuclidCfg.rowBytes; ring
    have h4 := hc.hLB_le_Lm
    have hdisj := hm.hdisj_bs
    unfold EuclidMem.prodPtr EuclidCfg.scratchWords at *
    rcases hdisj with h | h <;> omega
  obtain ⟨d0, rd0, hd0, hcs_d0, hm_d0, _, hadd_d0⟩ :=
    biAdd_spec (ret := libBase + (OFF_ROWADDMUL + 28)) (euclidLib_biAdd hlib) hdst_buf hdst_buf.toRead hprod_LB (Or.inl rfl) (Or.inr hdisj_d_p)
      (by omega) (lib_ret_lt hlib_lt (by decide)) hc5
      (by rw [hx1_c5, show libBase + OFF_ROWADDMUL + 23 + 1 + 1 + 1 + 1 + 1 = libBase + (OFF_ROWADDMUL + 28) by omega])
      (by rw [hrc5 .x10 (by decide), hrc4 .x10 (by decide), hrc3 .x10 (by decide), hrc2 .x10 (by decide), hx10_c1, hx24])
      (by rw [hrc5 .x11 (by decide), hrc4 .x11 (by decide), hrc3 .x11 (by decide), hx11_c2, hrc1 .x24 (by decide), hx24])
      (by rw [hrc5 .x12 (by decide), hrc4 .x12 (by decide), hx12_c3,
              show rdW c2 _ = rdW c0 _ by unfold rdW MachineState.getMem; rw [hmc2, hmc1], hf.h_prod])
      (by rw [hrc5 .x13 (by decide), hx13_c4, hrc3 .x20 (by decide), hrc2 .x20 (by decide), hrc1 .x20 (by decide), hf.rx20])
  have hcs_d0_c0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → d0.getReg r = c0.getReg r := fun r hcs hne1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hcs_d0 r hcs, hrc5 r hne1, hrc4 r hne.2.2.2, hrc3 r hne.2.2.1, hrc2 r hne.2.1, hrc1 r hne.1]
  obtain ⟨d1, rd1, hd1, hmd1, hx5_d1, hrd1⟩ := step_slli_ex (regions := regions)
    (fetch_of_slice hslice (k := 28) (by decide) (by rw [hd0, ← Nat.add_assoc])) (by rw [hd0, ← Nat.add_assoc]) (by decide)
  obtain ⟨d2, rd2, hd2, hmd2, hx24_d2, hrd2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hd1) hd1 (by decide)
  obtain ⟨d3, rd3, hd3, hmd3, hx25_d3, hrd3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hd2) hd2 (by decide)
  obtain ⟨d4, rd4, hd4, hmd4, hx26_d4, hrd4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hd3) hd3 (by decide)
  obtain ⟨d5, rd5, hd5, hmd5, hrd5⟩ := step_j_ex (regions := regions)
    (fetch_of_slice hslice (k := 32) (by decide) hd4) hd4
    (pcAt_jl (libBase + OFF_ROWADDMUL) (by omega) (by decide) (by decide))
  have h5_off : d1.getReg .x5 = BitVec.ofNat 64 (8 * c.L_B) := by
    rw [hx5_d1, hcs_d0_c0 .x20 (by decide) (by decide), hf.rx20, slli3_eq_mul8 (by omega)]
  have hrun := ((GuardedRunsLe.of_exact ((((rc1.thenDo rc2).thenDo rc3).thenDo rc4).thenDo rc5)).thenDo rd0).thenDo
    (GuardedRunsLe.of_exact ((((rd1.thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5))
  have hdst_c5 : getS c5 (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B = getS c0 (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B :=
    getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc5_eq]
  have hprod_c5 : getS c5 (m.prodPtr c) c.L_B = P :=
    (getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmc5_eq]).trans hprod
  refine ⟨d5, hrun.mono (by omega) (by omega),
    ((MemOnlyIn.of_mem_eq hmc5_eq _ _).trans hm_d0).trans (MemOnlyIn.of_mem_eq (by rw [hmd5, hmd4, hmd3, hmd2, hmd1]) _ _),
    hd5, fun r hcs h1 h24 h25 h26 => ?_, ?_, ?_, ?_, ?_⟩
  · have hne5 : r ≠ .x5 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hrd5 r, hrd4 r h26, hrd3 r h25, hrd2 r h24, hrd1 r hne5, hcs_d0_c0 r hcs h1]
  · rw [hrd5 .x24, hrd4 .x24 (by decide), hrd3 .x24 (by decide), hx24_d2, hrd1 .x24 (by decide),
        hcs_d0_c0 .x24 (by decide) (by decide), hx24, h5_off, bv64_add]
    congr 1
    have hsub : c.n - rem = col + 1 := by omega
    rw [hsub]; ring
  · rw [hrd5 .x25, hrd4 .x25 (by decide), hx25_d3, hrd2 .x25 (by decide), hrd1 .x25 (by decide),
        hcs_d0_c0 .x25 (by decide) (by decide), hx25, hrd2 .x5 (by decide), h5_off, bv64_add]
    congr 1
    have hsub : c.n - rem = col + 1 := by omega
    rw [hsub]; ring
  · rw [hrd5 .x26, hx26_d4, hrd3 .x26 (by decide), hrd2 .x26 (by decide), hrd1 .x26 (by decide),
        hcs_d0_c0 .x26 (by decide) (by decide), hx26]
    exact bv64_sub_one (by omega) (by omega)
  · rw [show getS d5 _ c.L_B = getS d0 _ c.L_B from
      getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmd5, hmd4, hmd3, hmd2, hmd1]]
    have ⟨hslo, hshi⟩ := int_bounds_of_natAbs_lt_pow hsum_ok
    have hadd := getS_add_of_biAdd hc.hLB hadd_d0 (by rw [hdst_c5, hprod_c5]; exact hslo) (by rw [hdst_c5, hprod_c5]; exact hshi)
    rw [hdst_c5, hprod_c5] at hadd; exact hadd

/-- Entry setup of `euclidRowAddmulCode` (instrs 0..11): saves `x1, x24, x25, x26` & sign-extends `q` to `tmpA`. -/
private theorem addmul_setup {regions : MemoryRegions} {image : Image}
    {libBase r_dst r_src : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 s : State}
    (hlib : SliceAt image libBase euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hr_dst : r_dst < c.k)
    (hf : EuclidFrameOk s0 s c m) (hlib_lt : 0x1000 + 4 * (libBase + 384) < 2 ^ 64)
    (hpc : s.pc = pcAt (libBase + OFF_ROWADDMUL))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (m.bRowPtr c r_dst))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (m.bRowPtr c r_src))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (m.quotPtr c)) :
    ∃ u0 : State,
      GuardedRunsLe regions image s u0 (17 + 8 * c.L_z + 6 * (c.L_m - c.L_z)) (17 + 8 * c.L_z + 6 * (c.L_m - c.L_z)) ∧
      u0.pc = pcAt (libBase + OFF_ROWADDMUL + 12) ∧
      EuclidFrameOk s0 u0 c m ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → u0.getReg r = s.getReg r) ∧
      u0.getReg .x24 = BitVec.ofNat 64 (m.bRowPtr c r_dst) ∧
      u0.getReg .x25 = BitVec.ofNat 64 (m.bRowPtr c r_src) ∧
      u0.getReg .x26 = BitVec.ofNat 64 c.n ∧
      MemOnlyIn s u0 (m.scratch_ptr + 192) (m.tmpAPtr c + 8 * c.L_m) ∧
      MemExcept s u0 (m.ModAddmul c r_dst) ∧
      getS u0 (m.tmpAPtr c) c.L_m = getS s (m.quotPtr c) c.L_z ∧
      rdW u0 (m.scratch_ptr + 192) = s.getReg .x1 ∧
      rdW u0 (m.scratch_ptr + 200) = s.getReg .x24 ∧
      rdW u0 (m.scratch_ptr + 208) = s.getReg .x25 ∧
      rdW u0 (m.scratch_ptr + 216) = s.getReg .x26 := by
  have hslice := euclidLib_rowAddmul hlib
  have hsr := hm.hscratch.toRead
  have hlt_s : m.scratch_ptr + 224 ≤ 2 ^ 64 := by
    have := hm.hscratch.lt_pow64; unfold EuclidCfg.scratchWords at this; omega
  have hpc0 : s.pc = pcAt (libBase + OFF_ROWADDMUL + 0) := hpc
  obtain ⟨t1, r1, hp1, hw1, hn1, hr1⟩ := step_sd_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hm.hscratch (i := 24)
    (by unfold EuclidCfg.scratchWords; omega) (by rw [hf.rx8]; exact bv64_slot_addr m.scratch_ptr 24 (by decide))
  obtain ⟨t2, r2, hp2, hw2, hn2, hr2⟩ := step_sd_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 hm.hscratch (i := 25)
    (by unfold EuclidCfg.scratchWords; omega) (by rw [hr1 .x8, hf.rx8]; exact bv64_slot_addr m.scratch_ptr 25 (by decide))
  obtain ⟨t3, r3, hp3, hw3, hn3, hr3⟩ := step_sd_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 hm.hscratch (i := 26)
    (by unfold EuclidCfg.scratchWords; omega) (by rw [hr2 .x8, hr1 .x8, hf.rx8]; exact bv64_slot_addr m.scratch_ptr 26 (by decide))
  obtain ⟨t4, r4, hp4, hw4, hn4, hr4⟩ := step_sd_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 3) (by decide) hp3) hp3 hm.hscratch (i := 27)
    (by unfold EuclidCfg.scratchWords; omega) (by rw [hr3 .x8, hr2 .x8, hr1 .x8, hf.rx8]; exact bv64_slot_addr m.scratch_ptr 27 (by decide))
  obtain ⟨t5, r5, hp5, hm5, hx24_5, hr5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx25_6, hr6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp5) hp5 (by decide)
  obtain ⟨t7, r7, hp7, hm7, hx26_7, hr7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp6) hp6 (by decide)
  have hm_save : MemOnlyIn s t4 (m.scratch_ptr + 192) (m.scratch_ptr + 224) := fun a ha hd => by
    rw [hn4 a ha (by omega), hn3 a ha (by omega), hn2 a ha (by omega), hn1 a ha (by omega)]
  have hm_4_7 : t7.mem = t4.mem := by rw [hm7, hm6, hm5]
  obtain ⟨t8, r8, hp8, hm8, hx10_8, hr8⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 7) (by decide) hp7) hp7 hsr (i := 20) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8, hr3 .x8, hr2 .x8, hr1 .x8, hf.rx8]
        exact bv64_slot_addr m.scratch_ptr 20 (by decide)) (by decide)
  obtain ⟨t9, r9, hp9, hm9, hx11_9, hr9⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp8) hp8 (by decide)
  obtain ⟨t10, r10, hp10, hm10, hx12_10, hr10⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp9) hp9 (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx13_11, hr11⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, r12, hp12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions)
    (fetch_of_slice hslice (k := 11) (by decide) hp11) hp11
    (pcAt_jl libBase (by unfold OFF_ROWADDMUL; omega) (by decide) (by decide)) (by decide)
  have hm_t12_t4 : t12.mem = t4.mem := by rw [hm12, hm11, hm10, hm9, hm8, hm_4_7]
  obtain ⟨u0, ru0, hu0, hnt_u0, hm_u0, hse_u0⟩ :=
    biSignExt_spec (ret := libBase + (OFF_ROWADDMUL + 12)) (euclidLib_biSignExt hlib) hm.tmpABufOk hm.quotBufOk.toRead
      (Or.inr (Or.inr (by unfold EuclidMem.quotPtr EuclidMem.tmpAPtr; omega)))
      hc.hLz hc.hLz_le_Lm (by have := hc.hLm_lt; omega) (lib_ret_lt hlib_lt (by decide)) hp12
      (by rw [hx1_12, show libBase + OFF_ROWADDMUL + 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = libBase + (OFF_ROWADDMUL + 12) by omega])
      (by rw [hr12 .x10 (by decide), hr11 .x10 (by decide), hr10 .x10 (by decide), hr9 .x10 (by decide), hx10_8,
              show rdW t7 _ = rdW t4 _ by unfold rdW MachineState.getMem; rw [hm_4_7],
              hm_save.rdW_eq (by omega) (by omega), hf.h_tmpA])
      (by rw [hr12 .x11 (by decide), hr11 .x11 (by decide), hr10 .x11 (by decide), hx11_9, hr8 .x12 (by decide),
              hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12, hr3 .x12, hr2 .x12, hr1 .x12, hx12])
      (by rw [hr12 .x12 (by decide), hr11 .x12 (by decide), hx12_10, hr9 .x21 (by decide), hr8 .x21 (by decide),
              hr7 .x21 (by decide), hr6 .x21 (by decide), hr5 .x21 (by decide), hr4 .x21, hr3 .x21, hr2 .x21, hr1 .x21, hf.rx21])
      (by rw [hr12 .x13 (by decide), hx13_11, hr10 .x22 (by decide), hr9 .x22 (by decide), hr8 .x22 (by decide),
              hr7 .x22 (by decide), hr6 .x22 (by decide), hr5 .x22 (by decide), hr4 .x22, hr3 .x22, hr2 .x22, hr1 .x22, hf.rx22])
  have hm_s_u0 : MemExcept s u0 (m.ModAddmul c r_dst) :=
    ((MemExcept.of_memOnlyIn hm_save fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)).trans
      (MemExcept.of_mem_eq hm_t12_t4 _)).trans
      (MemExcept.of_memOnlyIn hm_u0 fun _ h1 h2 => Or.inr (Or.inr ⟨h1, by unfold EuclidMem.tmpAPtr EuclidMem.prodPtr at *; omega⟩))
  have hm_only : MemOnlyIn s u0 (m.scratch_ptr + 192) (m.tmpAPtr c + 8 * c.L_m) :=
    ((hm_save.mono le_rfl (by unfold EuclidMem.tmpAPtr; omega)).trans
      (MemOnlyIn.of_mem_eq hm_t12_t4 _ _)).trans (hm_u0.mono (by unfold EuclidMem.tmpAPtr; omega) le_rfl)
  have hcs_u0 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → u0.getReg r = s.getReg r := by
    intro r hcs h1 h24 h25 h26
    have hnt : IsNotTemp r ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hnt_u0 r hnt.1, hr12 r h1, hr11 r hnt.2.2.2.2, hr10 r hnt.2.2.2.1, hr9 r hnt.2.2.1, hr8 r hnt.2.1,
        hr7 r h26, hr6 r h25, hr5 r h24, hr4 r, hr3 r, hr2 r, hr1 r]
  have hf_u0 : EuclidFrameOk s0 u0 c m := hf.preserve hc hm
    (fun r hr => hcs_u0 r (isCalleeSaved_of_persist hr)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (hm_s_u0.mono fun _ h => m.modAddmul_imp_modBody hc hr_dst h)
  have hsave_u0 : ∀ j, 24 ≤ j → j < 28 → rdW u0 (m.scratch_ptr + 8 * j) = rdW t4 (m.scratch_ptr + 8 * j) := fun j hj1 hj2 => by
    rw [hm_u0.rdW_eq (by omega) (Or.inl (by unfold EuclidMem.tmpAPtr; omega))]
    unfold rdW MachineState.getMem; rw [hm_t12_t4]
  have rpre_all : GuardedRuns regions image s t12 12 12 :=
    ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12
  refine ⟨u0, ((GuardedRunsLe.of_exact rpre_all).thenDo ru0).mono (by omega) (by omega),
    by rw [hu0, ← Nat.add_assoc], hf_u0, hcs_u0, ?_, ?_, ?_, hm_only, hm_s_u0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnt_u0 .x24 (by decide), hr12 .x24 (by decide), hr11 .x24 (by decide), hr10 .x24 (by decide),
        hr9 .x24 (by decide), hr8 .x24 (by decide), hr7 .x24 (by decide), hr6 .x24 (by decide), hx24_5,
        hr4 .x10, hr3 .x10, hr2 .x10, hr1 .x10, hx10]
  · rw [hnt_u0 .x25 (by decide), hr12 .x25 (by decide), hr11 .x25 (by decide), hr10 .x25 (by decide),
        hr9 .x25 (by decide), hr8 .x25 (by decide), hr7 .x25 (by decide), hx25_6, hr5 .x11 (by decide),
        hr4 .x11, hr3 .x11, hr2 .x11, hr1 .x11, hx11]
  · rw [hnt_u0 .x26 (by decide), hr12 .x26 (by decide), hr11 .x26 (by decide), hr10 .x26 (by decide),
        hr9 .x26 (by decide), hr8 .x26 (by decide), hx26_7, hr6 .x19 (by decide), hr5 .x19 (by decide),
        hr4 .x19, hr3 .x19, hr2 .x19, hr1 .x19, hf.rx19]
  · rw [hse_u0, show getS t12 _ c.L_z = getS t4 _ c.L_z from getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hm_t12_t4],
        hm_save.getS_eq hm.quotBufOk.lt_pow64 (Or.inr (by unfold EuclidMem.quotPtr; omega))]
  · rw [show m.scratch_ptr + 192 = m.scratch_ptr + 8 * 24 by omega, hsave_u0 24 (by decide) (by decide),
        hn4 _ (by omega) (by omega), hn3 _ (by omega) (by omega), hn2 _ (by omega) (by omega), hw1]
  · rw [show m.scratch_ptr + 200 = m.scratch_ptr + 8 * 25 by omega, hsave_u0 25 (by decide) (by decide),
        hn4 _ (by omega) (by omega), hn3 _ (by omega) (by omega), hw2, hr1 .x24]
  · rw [show m.scratch_ptr + 208 = m.scratch_ptr + 8 * 26 by omega, hsave_u0 26 (by decide) (by decide),
        hn4 _ (by omega) (by omega), hw3, hr2 .x25, hr1 .x25]
  · rw [show m.scratch_ptr + 216 = m.scratch_ptr + 8 * 27 by omega, hsave_u0 27 (by decide) (by decide),
        hw4, hr3 .x26, hr2 .x26, hr1 .x26]

/-- Loop invariant structure for `euclidRowAddmulCode`. -/
private structure AddmulInv (s0 s st : State) (c : EuclidCfg) (m : EuclidMem)
    (libBase r_dst r_src rem : Nat) : Prop where
  hle    : rem ≤ c.n
  hpc    : st.pc = pcAt (libBase + OFF_ROWADDMUL + 12)
  hf     : EuclidFrameOk s0 st c m
  hcs    : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → st.getReg r = s.getReg r
  hx24   : st.getReg .x24 = BitVec.ofNat 64 (m.bRowPtr c r_dst + 8 * (c.n - rem) * c.L_B)
  hx25   : st.getReg .x25 = BitVec.ofNat 64 (m.bRowPtr c r_src + 8 * (c.n - rem) * c.L_B)
  hx26   : st.getReg .x26 = BitVec.ofNat 64 rem
  htmpA  : getS st (m.tmpAPtr c) c.L_m = getS s (m.quotPtr c) c.L_z
  hs1    : rdW st (m.scratch_ptr + 192) = s.getReg .x1
  hs24   : rdW st (m.scratch_ptr + 200) = s.getReg .x24
  hs25   : rdW st (m.scratch_ptr + 208) = s.getReg .x25
  hs26   : rdW st (m.scratch_ptr + 216) = s.getReg .x26
  hsrc   : ∀ col, col < c.n → getS st (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B =
             getS s (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B
  hdst_r : ∀ col, c.n - rem ≤ col → col < c.n → getS st (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B =
             getS s (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B
  hdst_d : ∀ col, col < c.n - rem → getS st (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B =
             getS s (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B +
             getS s (m.quotPtr c) c.L_z * getS s (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B

/-- Inductive loop step preserving `AddmulInv`. -/
private theorem addmul_loop_step {regions : MemoryRegions} {image : Image}
    {libBase r_dst r_src rem : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 s st : State}
    (hlib : SliceAt image libBase euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr_dst : r_dst < c.k) (hr_src : r_src < c.k) (hne : r_dst ≠ r_src)
    (hlib_lt : 0x1000 + 4 * (libBase + 384) < 2 ^ 64)
    (hprod_ok : ∀ col, col < c.n →
      (getS s (m.quotPtr c) c.L_z * getS s (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1))
    (hsum_ok : ∀ col, col < c.n →
      (getS s (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B +
       getS s (m.quotPtr c) c.L_z * getS s (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1))
    (hinv : AddmulInv s0 s st c m libBase r_dst r_src (rem + 1)) :
    ∃ st' : State, GuardedRunsLe regions image st st' (euclidRowAddmulColCyc c) (euclidRowAddmulColCyc c) ∧
      MemExcept st st' (m.ModAddmul c r_dst) ∧ AddmulInv s0 s st' c m libBase r_dst r_src rem := by
  set col := c.n - (rem + 1)
  have hcol : col < c.n := by have := hinv.hle; omega
  have hlt_s : m.scratch_ptr + 224 ≤ 2 ^ 64 := by
    have := hm.hscratch.lt_pow64; unfold EuclidCfg.scratchWords at this; omega
  have hdisj_row_sr : m.bRowPtr c r_dst + c.rowBytes ≤ m.bRowPtr c r_src ∨
      m.bRowPtr c r_src + c.rowBytes ≤ m.bRowPtr c r_dst := by
    unfold EuclidMem.bRowPtr
    by_cases hlt : r_dst < r_src
    · left
      have h1 : (r_dst + 1) * c.rowBytes ≤ r_src * c.rowBytes := Nat.mul_le_mul_right _ (by omega)
      have h2 : r_dst * c.rowBytes + c.rowBytes = (r_dst + 1) * c.rowBytes := by ring
      omega
    · right
      have h1 : (r_src + 1) * c.rowBytes ≤ r_dst * c.rowBytes := Nat.mul_le_mul_right _ (by omega)
      have h2 : r_src * c.rowBytes + c.rowBytes = (r_src + 1) * c.rowBytes := by ring
      omega
  obtain ⟨c0, rc0, hm_c0, hpc_c0, hf_c0, hcs_c0, hprod_c0⟩ :=
    addmul_col_mul hlib hc hm hr_src hlib_lt hinv.hle hinv.hf hinv.hpc hinv.hx25 hinv.hx26 hinv.htmpA
      (by rw [hinv.hsrc col hcol]; exact hprod_ok col hcol)
  have hdst_c0 : getS c0 (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B = getS s (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B := by
    have hbuf := hm.bEntryBufOk hc hr_dst hcol
    have hb := bRowPtr_bounds hc (m := m) hr_dst
    have h1 : (col + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * col * c.L_B + 8 * c.L_B = 8 * ((col + 1) * c.L_B) := by ring
    have h3 : c.rowBytes = 8 * (c.n * c.L_B) := by unfold EuclidCfg.rowBytes; ring
    have hdisj := hm.hdisj_bs
    refine (hm_c0.getS_eq hbuf.lt_pow64 fun j hj ⟨a1, a2⟩ => ?_).trans (hinv.hdst_r col le_rfl hcol)
    unfold EuclidMem.tmpBPtr EuclidMem.prodPtr EuclidCfg.scratchWords at *
    rcases hdisj with h | h <;> omega
  obtain ⟨d5, rd5, hm_d5, hpc_d5, hcs_d5, hx24_d5, hx25_d5, hx26_d5, hres_d5⟩ :=
    addmul_col_add hlib hc hm hr_dst hlib_lt hinv.hle hf_c0 hpc_c0
      ((hcs_c0 .x24 (by decide) (by decide)).trans hinv.hx24)
      ((hcs_c0 .x25 (by decide) (by decide)).trans hinv.hx25)
      ((hcs_c0 .x26 (by decide) (by decide)).trans hinv.hx26)
      hprod_c0 (by rw [hdst_c0, hinv.hsrc col hcol]; exact hsum_ok col hcol)
  let StepMod : Nat → Prop := fun a =>
    InRange a (m.bRowPtr c r_dst + 8 * col * c.L_B) (m.bRowPtr c r_dst + 8 * col * c.L_B + 8 * c.L_B) ∨
    InRange a (m.tmpBPtr c) (m.prodPtr c + 16 * c.L_m)
  have hm_step : MemExcept st d5 StepMod :=
    (hm_c0.mono fun _ h => Or.inr h).trans (MemExcept.of_memOnlyIn hm_d5 fun _ h1 h2 => Or.inl ⟨h1, h2⟩)
  have hcol_bound : 8 * col * c.L_B + 8 * c.L_B ≤ c.rowBytes := by
    have h1 : (col + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * col * c.L_B + 8 * c.L_B = 8 * ((col + 1) * c.L_B) := by ring
    have h3 : c.rowBytes = 8 * (c.n * c.L_B) := by unfold EuclidCfg.rowBytes; ring
    omega
  have hm_addmul : MemExcept st d5 (m.ModAddmul c r_dst) := hm_step.mono fun a ha => by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by unfold EuclidMem.tmpAPtr EuclidMem.tmpBPtr at *; omega, h2⟩)
  have hnot_save : ∀ a, m.scratch_ptr + 192 ≤ a → a < m.scratch_ptr + 224 → ¬StepMod a := by
    intro a ha1 ha2; have hb := bRowPtr_bounds hc (m := m) hr_dst
    have hdisj := hm.hdisj_bs
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · unfold EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega
    · unfold EuclidMem.tmpBPtr at h1; omega
  have hnot_tmpA : ∀ j, j < c.L_m → ¬StepMod (m.tmpAPtr c + 8 * j) := by
    intro j hj; have hb := bRowPtr_bounds hc (m := m) hr_dst
    have hdisj := hm.hdisj_bs
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · unfold EuclidMem.tmpAPtr EuclidCfg.scratchWords at *; rcases hdisj with h | h <;> omega
    · unfold EuclidMem.tmpAPtr EuclidMem.tmpBPtr at *; omega
  have hcs_tot : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x24 → r ≠ .x25 → r ≠ .x26 → d5.getReg r = s.getReg r :=
    fun r hcs h1 h24 h25 h26 => ((hcs_d5 r hcs h1 h24 h25 h26).trans (hcs_c0 r hcs h1)).trans (hinv.hcs r hcs h1 h24 h25 h26)
  refine ⟨d5, (rc0.thenDo rd5).mono (by unfold euclidRowAddmulColCyc; omega) (by unfold euclidRowAddmulColCyc; omega), hm_addmul, ?_⟩
  refine ⟨by have := hinv.hle; omega, hpc_d5,
    hinv.hf.preserve hc hm
      (fun r hr => by
        have h1 : r ≠ .x1 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h24 : r ≠ .x24 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h25 : r ≠ .x25 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h26 : r ≠ .x26 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (hcs_d5 r (isCalleeSaved_of_persist hr) h1 h24 h25 h26).trans (hcs_c0 r (isCalleeSaved_of_persist hr) h1))
      (hm_addmul.mono fun _ h => m.modAddmul_imp_modBody hc hr_dst h),
    hcs_tot, hx24_d5, hx25_d5, hx26_d5,
    (hm_step.getS_eq hm.tmpABufOk.lt_pow64 hnot_tmpA).trans hinv.htmpA,
    (hm_step.rdW_eq (by omega) (hnot_save _ le_rfl (by omega))).trans hinv.hs1,
    (hm_step.rdW_eq (by omega) (hnot_save _ (by omega) (by omega))).trans hinv.hs24,
    (hm_step.rdW_eq (by omega) (hnot_save _ (by omega) (by omega))).trans hinv.hs25,
    (hm_step.rdW_eq (by omega) (hnot_save _ (by omega) (by omega))).trans hinv.hs26,
    fun col' hcol' => ?_, fun col' h1' h2' => ?_, fun col' hcol' => ?_⟩
  · have hbuf := hm.bEntryBufOk hc hr_src hcol'
    have hb := bRowPtr_bounds hc (m := m) hr_src
    have h1 : (col' + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * col' * c.L_B + 8 * c.L_B = 8 * ((col' + 1) * c.L_B) := by ring
    have h3 : c.rowBytes = 8 * (c.n * c.L_B) := by unfold EuclidCfg.rowBytes; ring
    have hdisj := hm.hdisj_bs
    refine (hm_step.getS_eq hbuf.lt_pow64 fun j hj => ?_).trans (hinv.hsrc col' hcol')
    rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · rcases hdisj_row_sr with h | h <;> omega
    · unfold EuclidMem.tmpBPtr EuclidMem.prodPtr EuclidCfg.scratchWords at *
      rcases hdisj with h | h <;> omega
  · have hbuf := hm.bEntryBufOk hc hr_dst h2'
    have hb := bRowPtr_bounds hc (m := m) hr_dst
    have h1 : (col' + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * col' * c.L_B + 8 * c.L_B = 8 * ((col' + 1) * c.L_B) := by ring
    have h3 : c.rowBytes = 8 * (c.n * c.L_B) := by unfold EuclidCfg.rowBytes; ring
    have hsep : (col + 1) * c.L_B ≤ col' * c.L_B := Nat.mul_le_mul_right _ (by have := hinv.hle; omega)
    have hsep2 : 8 * col * c.L_B + 8 * c.L_B = 8 * ((col + 1) * c.L_B) := by ring
    have hsep3 : 8 * col' * c.L_B = 8 * (col' * c.L_B) := by ring
    have hdisj := hm.hdisj_bs
    refine (hm_step.getS_eq hbuf.lt_pow64 fun j hj => ?_).trans (hinv.hdst_r col' (by omega) h2')
    rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
    · omega
    · unfold EuclidMem.tmpBPtr EuclidMem.prodPtr EuclidCfg.scratchWords at *
      rcases hdisj with h | h <;> omega
  · by_cases hceq : col' = col
    · subst hceq; rw [hres_d5, hdst_c0, hinv.hsrc col hcol]
    · have hbuf := hm.bEntryBufOk hc hr_dst (col := col') (by omega)
      have hb := bRowPtr_bounds hc (m := m) hr_dst
      have h1 : (col' + 1) * c.L_B ≤ col * c.L_B := Nat.mul_le_mul_right _ (by omega)
      have h2 : 8 * col' * c.L_B + 8 * c.L_B = 8 * ((col' + 1) * c.L_B) := by ring
      have h3 : c.rowBytes = 8 * (c.n * c.L_B) := by unfold EuclidCfg.rowBytes; ring
      have h4 : 8 * col * c.L_B = 8 * (col * c.L_B) := by ring
      have hdisj := hm.hdisj_bs
      refine (hm_step.getS_eq hbuf.lt_pow64 fun j hj => ?_).trans (hinv.hdst_d col' (by omega))
      rintro (⟨a1, a2⟩ | ⟨a1, a2⟩)
      · omega
      · unfold EuclidMem.tmpBPtr EuclidMem.prodPtr EuclidCfg.scratchWords at *
        rcases hdisj with h | h <;> omega

/-- **Full Spec for `euclidRowAddmulCode` (38 instrs at `libBase + OFF_ROWADDMUL`):**
Updates `B[a + r_dst, col] += q * B[a + r_src, col]` for all `col < n`, preserves ALL 13 `IsCalleeSaved`,
and touches ONLY `m.ModAddmul c r_dst` (strictly inside `m.ModBody c`). -/
theorem euclidRowAddmul_spec {regions : MemoryRegions} {image : Image}
    {libBase r_dst r_src ret : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 s : State}
    (hlib : SliceAt image libBase euclidLibCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hr_dst : r_dst < c.k) (hr_src : r_src < c.k) (hne : r_dst ≠ r_src)
    (hf : EuclidFrameOk s0 s c m)
    (hlib_lt : 0x1000 + 4 * (libBase + 384) < 2 ^ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (libBase + OFF_ROWADDMUL)) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (m.bRowPtr c r_dst))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (m.bRowPtr c r_src))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (m.quotPtr c))
    (hprod_ok : ∀ col, col < c.n →
      (getS s (m.quotPtr c) c.L_z * getS s (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1))
    (hsum_ok : ∀ col, col < c.n →
      (getS s (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B +
       getS s (m.quotPtr c) c.L_z * getS s (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B).natAbs < 2 ^ (64 * c.L_B - 1)) :
    ∃ s' : State, GuardedRunsLe regions image s s' (euclidRowAddmulCyc c) (euclidRowAddmulCyc c) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemExcept s s' (m.ModAddmul c r_dst) ∧
      (∀ col, col < c.n →
        getS s' (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B =
          getS s (m.bRowPtr c r_dst + 8 * col * c.L_B) c.L_B +
          getS s (m.quotPtr c) c.L_z * getS s (m.bRowPtr c r_src + 8 * col * c.L_B) c.L_B) := by
  have hslice := euclidLib_rowAddmul hlib
  have hsr := hm.hscratch.toRead
  obtain ⟨u0, ru0, hu0, hf_u0, hcs_u0, hx24_u0, hx25_u0, hx26_u0, hm_only, hm_s_u0, htmpA_u0, hs1, hs24, hs25, hs26⟩ :=
    addmul_setup hlib hc hm hr_dst hf hlib_lt hpc hx10 hx11 hx12
  have hrow_unmod : ∀ r, r < c.k → ∀ col, col < c.n →
      getS u0 (m.bRowPtr c r + 8 * col * c.L_B) c.L_B = getS s (m.bRowPtr c r + 8 * col * c.L_B) c.L_B := by
    intro r hr col hcol
    have hbuf := hm.bEntryBufOk hc hr hcol
    have hb := bRowPtr_bounds hc (m := m) hr
    have h1 : (col + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * col * c.L_B + 8 * c.L_B = 8 * ((col + 1) * c.L_B) := by ring
    have h3 : c.rowBytes = 8 * (c.n * c.L_B) := by unfold EuclidCfg.rowBytes; ring
    have hdisj := hm.hdisj_bs
    exact hm_only.getS_eq hbuf.lt_pow64 (by
      unfold EuclidMem.tmpAPtr EuclidCfg.scratchWords at *
      rcases hdisj with h | h <;> omega)
  have h0 : AddmulInv s0 s u0 c m libBase r_dst r_src c.n :=
    ⟨le_rfl, hu0, hf_u0, hcs_u0,
      by rw [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact hx24_u0,
      by rw [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero]; exact hx25_u0,
      hx26_u0, htmpA_u0, hs1, hs24, hs25, hs26,
      hrow_unmod r_src hr_src, fun col _ hcol => hrow_unmod r_dst hr_dst col hcol, fun _ h => by omega⟩
  obtain ⟨u1, rloop, hm_loop, hinv1⟩ :=
    GuardedRunsLe.loop_down (Inv := fun rem st => AddmulInv s0 s st c m libBase r_dst r_src rem)
      (R := fun a b => MemExcept a b (m.ModAddmul c r_dst))
      (fun st => MemExcept.refl st _) (fun _ _ _ => MemExcept.trans)
      (fun rem _ hi => addmul_loop_step (rem := rem) hlib hc hm hr_dst hr_src hne hlib_lt hprod_ok hsum_ok hi) c.n u0 h0
  obtain ⟨e0, re0, he0, hme0, hre0⟩ := step_beq_taken_ex (regions := regions)
    (fetch_of_slice hslice (k := 12) (by decide) hinv1.hpc) hinv1.hpc (by rw [hinv1.hx26, getReg_x0])
    (pcAt_br (libBase + OFF_ROWADDMUL) (by omega) (by decide) (by decide))
  obtain ⟨e1, re1, he1, hme1, hx1_e1, hre1⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 33) (by decide) he0) he0 hsr (i := 24) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hre0 .x8, hinv1.hf.rx8]; exact bv64_slot_addr m.scratch_ptr 24 (by decide)) (by decide)
  obtain ⟨e2, re2, he2, hme2, hx24_e2, hre2⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 34) (by decide) he1) he1 hsr (i := 25) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hre1 .x8 (by decide), hre0 .x8, hinv1.hf.rx8]; exact bv64_slot_addr m.scratch_ptr 25 (by decide)) (by decide)
  obtain ⟨e3, re3, he3, hme3, hx25_e3, hre3⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 35) (by decide) he2) he2 hsr (i := 26) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hre2 .x8 (by decide), hre1 .x8 (by decide), hre0 .x8, hinv1.hf.rx8]; exact bv64_slot_addr m.scratch_ptr 26 (by decide)) (by decide)
  obtain ⟨e4, re4, he4, hme4, hx26_e4, hre4⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 36) (by decide) he3) he3 hsr (i := 27) (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hre0 .x8, hinv1.hf.rx8]; exact bv64_slot_addr m.scratch_ptr 27 (by decide)) (by decide)
  have hme4_eq : e4.mem = u1.mem := by rw [hme4, hme3, hme2, hme1, hme0]
  obtain ⟨sf, re5, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions)
    (fetch_of_slice hslice (k := 37) (by decide) he4) he4
    (by rw [hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1,
            show rdW e0 _ = rdW u1 (m.scratch_ptr + 192) by unfold rdW MachineState.getMem; rw [hme0], hinv1.hs1, hra]) hret
  have rpost : GuardedRuns regions image u1 sf 6 6 :=
    ((((re0.thenDo re1).thenDo re2).thenDo re3).thenDo re4).thenDo re5
  have hrun := (ru0.thenDo rloop).thenDo (GuardedRunsLe.of_exact rpost)
  refine ⟨sf, hrun.mono (by unfold euclidRowAddmulCyc euclidRowAddmulColCyc; omega)
      (by unfold euclidRowAddmulCyc euclidRowAddmulColCyc; omega),
    hpcf, fun r hcs => ?_,
    (hm_s_u0.trans hm_loop).trans (MemExcept.of_mem_eq (hmf.trans hme4_eq) _),
    fun col hcol => ?_⟩
  · rcases eq_or_ne r .x1 with rfl | h1
    · rw [hrf .x1, hre4 .x1 (by decide), hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1,
          show rdW e0 _ = rdW u1 (m.scratch_ptr + 192) by unfold rdW MachineState.getMem; rw [hme0], hinv1.hs1]
    · rcases eq_or_ne r .x24 with rfl | h24
      · rw [hrf .x24, hre4 .x24 (by decide), hre3 .x24 (by decide), hx24_e2,
            show rdW e1 _ = rdW u1 (m.scratch_ptr + 200) by unfold rdW MachineState.getMem; rw [hme1, hme0], hinv1.hs24]
      · rcases eq_or_ne r .x25 with rfl | h25
        · rw [hrf .x25, hre4 .x25 (by decide), hx25_e3,
              show rdW e2 _ = rdW u1 (m.scratch_ptr + 208) by unfold rdW MachineState.getMem; rw [hme2, hme1, hme0], hinv1.hs25]
        · rcases eq_or_ne r .x26 with rfl | h26
          · rw [hrf .x26, hx26_e4,
                show rdW e3 _ = rdW u1 (m.scratch_ptr + 216) by unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hme0], hinv1.hs26]
          · rw [hrf r, hre4 r h26, hre3 r h25, hre2 r h24, hre1 r h1, hre0 r, hinv1.hcs r hcs h1 h24 h25 h26]
  · rw [show getS sf _ c.L_B = getS u1 _ c.L_B from
      getS_congr fun j _ => by unfold rdW MachineState.getMem; rw [hmf, hme4_eq]]
    exact hinv1.hdst_d col (by omega)

-- =====================================================================
-- Section 2: Matrix & Vector State Bridges (`readBasisMat`, `readUBlock`)
-- =====================================================================

private theorem bEntry_in_full_B {c : EuclidCfg} {m : EuclidMem} {i col j : Nat}
    (hi : i < c.n) (hcol : col < c.n) (hj : j < c.L_B) :
    InRange (m.bEntryPtr c i col + 8 * j) m.b_ptr (m.b_ptr + 8 * (c.n * c.n * c.L_B)) := by
  unfold EuclidMem.bEntryPtr
  have h1 : i * c.n + col + 1 ≤ c.n * c.n := by
    have : (i + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right _ (by omega)
    have : i * c.n + c.n = (i + 1) * c.n := by ring
    omega
  have h2 : (i * c.n + col) * c.L_B + j + 1 ≤ c.n * c.n * c.L_B := by
    have : (i * c.n + col + 1) * c.L_B ≤ c.n * c.n * c.L_B := Nat.mul_le_mul_right _ h1
    have : (i * c.n + col) * c.L_B + c.L_B = (i * c.n + col + 1) * c.L_B := by ring
    omega
  have h3 : 8 * (i * c.n + col) * c.L_B + 8 * j = 8 * ((i * c.n + col) * c.L_B + j) := by ring
  exact ⟨by omega, by omega⟩

private theorem bEntry_lt_pow64 {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c)
    {i col : Nat} (hi : i < c.n) (hcol : col < c.n) :
    m.bEntryPtr c i col + 8 * c.L_B ≤ 2 ^ 64 := by
  have hlt := hm.hb.lt_pow64
  unfold EuclidMem.bEntryPtr
  have h1 : i * c.n + col + 1 ≤ c.n * c.n := by
    have : (i + 1) * c.n ≤ c.n * c.n := Nat.mul_le_mul_right _ (by omega)
    have : i * c.n + c.n = (i + 1) * c.n := by ring
    omega
  have h2 : (i * c.n + col + 1) * c.L_B ≤ c.n * c.n * c.L_B := Nat.mul_le_mul_right _ h1
  have h3 : 8 * (i * c.n + col) * c.L_B + 8 * c.L_B = 8 * ((i * c.n + col + 1) * c.L_B) := by ring
  omega

private theorem bEntry_disj_of_row_ne {c : EuclidCfg} {m : EuclidMem} {i r col j : Nat}
    (hcol : col < c.n) (hj : j < c.L_B) (hne : i ≠ c.a + r) :
    ¬ InRange (m.bEntryPtr c i col + 8 * j) (m.bRowPtr c r) (m.bRowPtr c r + c.rowBytes) := by
  unfold EuclidMem.bEntryPtr EuclidMem.bRowPtr EuclidMem.bBlockPtr EuclidCfg.rowBytes
  rintro ⟨h1, h2⟩
  have hcol_le : (col + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
  have heq : 8 * (i * c.n + col) * c.L_B + 8 * j = i * (8 * c.n * c.L_B) + (8 * col * c.L_B + 8 * j) := by ring
  have hrb_eq : 8 * c.n * c.L_B = 8 * (c.n * c.L_B) := by ring
  have hsub : 8 * col * c.L_B + 8 * j < 8 * c.n * c.L_B := by
    have : 8 * col * c.L_B + 8 * c.L_B = 8 * ((col + 1) * c.L_B) := by ring
    omega
  have hbase : c.a * (8 * c.n * c.L_B) + r * (8 * c.n * c.L_B) = (c.a + r) * (8 * c.n * c.L_B) := by ring
  by_cases hlt : i < c.a + r
  · have hm1 : (i + 1) * (8 * c.n * c.L_B) ≤ (c.a + r) * (8 * c.n * c.L_B) := Nat.mul_le_mul_right _ (by omega)
    have hm2 : i * (8 * c.n * c.L_B) + 8 * c.n * c.L_B = (i + 1) * (8 * c.n * c.L_B) := by ring
    omega
  · have hm1 : (c.a + r + 1) * (8 * c.n * c.L_B) ≤ i * (8 * c.n * c.L_B) := Nat.mul_le_mul_right _ (by omega)
    have hm2 : (c.a + r) * (8 * c.n * c.L_B) + 8 * c.n * c.L_B = (c.a + r + 1) * (8 * c.n * c.L_B) := by ring
    omega

private theorem embedBlock_mul_row_outside {n a k : ℕ} (hak : a + k ≤ n) (W : IntMat k) (B : IntMat n)
    (i c : Fin n) (hout : ¬(a ≤ i.val ∧ i.val < a + k)) :
    (embedBlock a k hak W * B) i c = B i c := by
  by_cases hlt : i.val < a
  · exact congrFun (embedBlock_mul_row_lt a k hak W B i hlt) c
  · exact congrFun (embedBlock_mul_row_ge a k hak W B i (by omega)) c

/-- Basis matrix unchanged when `MemExcept` does not touch `b_ptr`. -/
theorem readBasisMat_eq_of_not_B {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s s' : State} {P : Nat → Prop}
    (hm : m.Ok regions image c) (hmem : MemExcept s s' P)
    (hnot : ∀ a, InRange a m.b_ptr (m.b_ptr + 8 * (c.n * c.n * c.L_B)) → ¬ P a) :
    readBasisMat s' c m = readBasisMat s c m := by
  ext i col
  exact hmem.getS_eq (bEntry_lt_pow64 hm i.isLt col.isLt) fun j hj =>
    hnot _ (bEntry_in_full_B i.isLt col.isLt hj)

/-- Working vector `u` unchanged when `MemExcept` does not touch `u_ptr`. -/
theorem readUBlock_eq_of_not_U {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s s' : State} {P : Nat → Prop}
    (hm : m.Ok regions image c) (hmem : MemExcept s s' P)
    (hnot : ∀ a, InRange a m.u_ptr (m.u_ptr + 8 * (c.k * c.L_z)) → ¬ P a) :
    readUBlock s' c m = readUBlock s c m := by
  ext r
  have hbuf := hm.uElemBufOk r.isLt
  refine hmem.getS_eq hbuf.lt_pow64 fun j hj => hnot _ ?_
  unfold EuclidMem.uElemPtr
  have h1 : (r.val + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
  have h2 : 8 * r.val * c.L_z + 8 * c.L_z = 8 * ((r.val + 1) * c.L_z) := by ring
  exact ⟨by omega, by omega⟩

/-- Swapping rows `r1`, `r2` of `B[a..a+k)` multiplies `readBasisMat` on the left by `embedBlock (elemSwap r1 r2)`. -/
theorem readBasisMat_elemSwap {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s s' : State} (hc : c.Valid) (hm : m.Ok regions image c)
    (r1 r2 : Fin c.k)
    (hmem : MemExcept s s' (fun a =>
      InRange a (m.bRowPtr c r1.val) (m.bRowPtr c r1.val + 8 * c.rowWords) ∨
      InRange a (m.bRowPtr c r2.val) (m.bRowPtr c r2.val + 8 * c.rowWords)))
    (h12 : ∀ j, j < c.rowWords → rdW s' (m.bRowPtr c r1.val + 8 * j) = rdW s (m.bRowPtr c r2.val + 8 * j))
    (h21 : ∀ j, j < c.rowWords → rdW s' (m.bRowPtr c r2.val + 8 * j) = rdW s (m.bRowPtr c r1.val + 8 * j)) :
    readBasisMat s' c m = embedBlock c.a c.k hc.hak (elemSwap r1 r2) * readBasisMat s c m := by
  have hrb : 8 * c.rowWords = c.rowBytes := by unfold EuclidCfg.rowWords EuclidCfg.rowBytes; ring
  have hget_swap : ∀ (ra rb : Fin c.k) (col : Fin c.n),
      (∀ j, j < c.rowWords → rdW s' (m.bRowPtr c ra.val + 8 * j) = rdW s (m.bRowPtr c rb.val + 8 * j)) →
      getS s' (m.bEntryPtr c (c.a + ra.val) col.val) c.L_B = getS s (m.bEntryPtr c (c.a + rb.val) col.val) c.L_B := by
    intro ra rb col hsw
    rw [← bRowPtr_eq_entry, ← bRowPtr_eq_entry]
    refine getS_congr_ptr fun j hj => ?_
    have hidx : col.val * c.L_B + j < c.rowWords := by
      have h1 : (col.val + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
      have h2 : col.val * c.L_B + c.L_B = (col.val + 1) * c.L_B := by ring
      unfold EuclidCfg.rowWords; omega
    have ha1 : m.bRowPtr c ra.val + 8 * col.val * c.L_B + 8 * j = m.bRowPtr c ra.val + 8 * (col.val * c.L_B + j) := by ring
    have ha2 : m.bRowPtr c rb.val + 8 * col.val * c.L_B + 8 * j = m.bRowPtr c rb.val + 8 * (col.val * c.L_B + j) := by ring
    rw [ha1, ha2]; exact hsw _ hidx
  have hak := hc.hak
  ext i col
  by_cases hi : c.a ≤ i.val ∧ i.val < c.a + c.k
  · obtain ⟨r, hir⟩ : ∃ r : Fin c.k, i = ⟨c.a + r.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt c.a) hak⟩ :=
      ⟨⟨i.val - c.a, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    rw [hir, embedBlock_mul_row_in]
    have hmv : ∑ t : Fin c.k, elemSwap r1 r2 r t * readBasisMat s c m ⟨c.a + t.val, by omega⟩ col =
        (elemSwap r1 r2 *ᵥ fun t : Fin c.k => readBasisMat s c m ⟨c.a + t.val, by omega⟩ col) r := rfl
    rw [hmv, elemSwap_mulVec]
    by_cases hr1 : r = r1
    · subst hr1; rw [Equiv.swap_apply_left]; exact hget_swap r r2 col h12
    · by_cases hr2 : r = r2
      · subst hr2; rw [Equiv.swap_apply_right]; exact hget_swap r r1 col h21
      · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
        refine hmem.getS_eq (bEntry_lt_pow64 hm (by omega) col.isLt) fun j hj => ?_
        rw [hrb]; rintro (h | h)
        · exact bEntry_disj_of_row_ne col.isLt hj (fun he => hr1 (Fin.ext (by dsimp only at he; omega))) h
        · exact bEntry_disj_of_row_ne col.isLt hj (fun he => hr2 (Fin.ext (by dsimp only at he; omega))) h
  · rw [embedBlock_mul_row_outside hc.hak _ _ i col hi]
    refine hmem.getS_eq (bEntry_lt_pow64 hm i.isLt col.isLt) fun j hj => ?_
    rw [hrb]; rintro (h | h)
    · exact bEntry_disj_of_row_ne col.isLt hj (by omega) h
    · exact bEntry_disj_of_row_ne col.isLt hj (by omega) h

/-- Negating row `r` of `B[a..a+k)` multiplies `readBasisMat` on the left by `embedBlock (elemNegRow r)`. -/
theorem readBasisMat_elemNegRow {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s s' : State} (hc : c.Valid) (hm : m.Ok regions image c)
    (r : Fin c.k)
    (hmem : MemOnlyIn s s' (m.bRowPtr c r.val) (m.bRowPtr c r.val + 8 * (c.n * c.L_B)))
    (hneg : ∀ col, col < c.n →
      getS s' (m.bRowPtr c r.val + 8 * col * c.L_B) c.L_B = -(getS s (m.bRowPtr c r.val + 8 * col * c.L_B) c.L_B)) :
    readBasisMat s' c m = embedBlock c.a c.k hc.hak (elemNegRow r) * readBasisMat s c m := by
  have hak := hc.hak
  have hrb : 8 * (c.n * c.L_B) = c.rowBytes := by unfold EuclidCfg.rowBytes; ring
  have hm_ex : MemExcept s s' (fun a => InRange a (m.bRowPtr c r.val) (m.bRowPtr c r.val + c.rowBytes)) :=
    MemExcept.of_memOnlyIn hmem fun _ h1 h2 => ⟨h1, by omega⟩
  ext i col
  by_cases hi : c.a ≤ i.val ∧ i.val < c.a + c.k
  · obtain ⟨r', hir⟩ : ∃ r' : Fin c.k, i = ⟨c.a + r'.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r'.isLt c.a) hak⟩ :=
      ⟨⟨i.val - c.a, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    rw [hir, embedBlock_mul_row_in]
    have hmv : ∑ t : Fin c.k, elemNegRow r r' t * readBasisMat s c m ⟨c.a + t.val, by omega⟩ col =
        (elemNegRow r *ᵥ fun t : Fin c.k => readBasisMat s c m ⟨c.a + t.val, by omega⟩ col) r' := rfl
    rw [hmv, elemNegRow_mulVec]
    by_cases heq : r' = r
    · subst heq; rw [ite_eq_left rfl]; unfold readBasisMat; dsimp only
      rw [← bRowPtr_eq_entry]; exact hneg col.val col.isLt
    · rw [ite_eq_right heq]
      exact hm_ex.getS_eq (bEntry_lt_pow64 hm (by omega) col.isLt) fun j hj =>
        bEntry_disj_of_row_ne col.isLt hj (fun h => heq (Fin.ext (by dsimp only at h; omega)))
  · rw [embedBlock_mul_row_outside hc.hak _ _ i col hi]
    exact hm_ex.getS_eq (bEntry_lt_pow64 hm i.isLt col.isLt) fun j hj =>
      bEntry_disj_of_row_ne col.isLt hj (by omega)

/-- Adding `q * row r_src` to `row r_dst` of `B[a..a+k)` multiplies `readBasisMat` by `embedBlock (elemAddMul r_dst r_src q)`. -/
theorem readBasisMat_elemAddMul {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s s' : State} (hc : c.Valid) (hm : m.Ok regions image c)
    (r_dst r_src : Fin c.k) (hne : r_dst ≠ r_src) (q : ℤ)
    (hmem : MemExcept s s' (m.ModAddmul c r_dst.val))
    (hadd : ∀ col, col < c.n →
      getS s' (m.bRowPtr c r_dst.val + 8 * col * c.L_B) c.L_B =
        getS s (m.bRowPtr c r_dst.val + 8 * col * c.L_B) c.L_B +
        q * getS s (m.bRowPtr c r_src.val + 8 * col * c.L_B) c.L_B) :
    readBasisMat s' c m = embedBlock c.a c.k hc.hak (elemAddMul r_dst r_src q) * readBasisMat s c m := by
  have hak := hc.hak
  have hnot_scr : ∀ {i col j : Nat}, i < c.n → col < c.n → j < c.L_B →
      ¬ InRange (m.bEntryPtr c i col + 8 * j) (m.scratch_ptr + 192) (m.scratch_ptr + 224) ∧
      ¬ InRange (m.bEntryPtr c i col + 8 * j) (m.tmpAPtr c) (m.prodPtr c + 16 * c.L_m) := by
    intro i col j hi hcol hj
    obtain ⟨hin1, hin2⟩ := bEntry_in_full_B (m := m) hi hcol hj
    have hdisj := hm.hdisj_bs
    unfold EuclidMem.tmpAPtr EuclidMem.prodPtr EuclidCfg.scratchWords at *
    constructor <;> rintro ⟨h1, h2⟩ <;> rcases hdisj with h | h <;> omega
  ext i col
  by_cases hi : c.a ≤ i.val ∧ i.val < c.a + c.k
  · obtain ⟨r', hir⟩ : ∃ r' : Fin c.k, i = ⟨c.a + r'.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r'.isLt c.a) hak⟩ :=
      ⟨⟨i.val - c.a, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    rw [hir, embedBlock_mul_row_in]
    have hmv : ∑ t : Fin c.k, elemAddMul r_dst r_src q r' t * readBasisMat s c m ⟨c.a + t.val, by omega⟩ col =
        (elemAddMul r_dst r_src q *ᵥ fun t : Fin c.k => readBasisMat s c m ⟨c.a + t.val, by omega⟩ col) r' := rfl
    rw [hmv, elemAddMul_mulVec hne]
    by_cases heq : r' = r_dst
    · subst heq; rw [ite_eq_left rfl]; unfold readBasisMat; dsimp only
      rw [← bRowPtr_eq_entry, ← bRowPtr_eq_entry]; exact hadd col.val col.isLt
    · rw [ite_eq_right heq]
      refine hmem.getS_eq (bEntry_lt_pow64 hm (by omega) col.isLt) fun j hj => ?_
      rintro (h | h | h)
      · exact bEntry_disj_of_row_ne col.isLt hj (fun he => heq (Fin.ext (by dsimp only at he; omega))) h
      · exact (hnot_scr (by omega) col.isLt hj).1 h
      · exact (hnot_scr (by omega) col.isLt hj).2 h
  · rw [embedBlock_mul_row_outside hc.hak _ _ i col hi]
    refine hmem.getS_eq (bEntry_lt_pow64 hm i.isLt col.isLt) fun j hj => ?_
    rintro (h | h | h)
    · exact bEntry_disj_of_row_ne col.isLt hj (by omega) h
    · exact (hnot_scr i.isLt col.isLt hj).1 h
    · exact (hnot_scr i.isLt col.isLt hj).2 h

/-- Swapping `u[r1]` and `u[r2]` multiplies `readUBlock` by `elemSwap r1 r2`. -/
theorem readUBlock_elemSwap {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s s' : State} (hm : m.Ok regions image c)
    (r1 r2 : Fin c.k)
    (hmem : MemExcept s s' (fun a =>
      InRange a (m.uElemPtr c r1.val) (m.uElemPtr c r1.val + 8 * c.L_z) ∨
      InRange a (m.uElemPtr c r2.val) (m.uElemPtr c r2.val + 8 * c.L_z)))
    (h12 : ∀ j, j < c.L_z → rdW s' (m.uElemPtr c r1.val + 8 * j) = rdW s (m.uElemPtr c r2.val + 8 * j))
    (h21 : ∀ j, j < c.L_z → rdW s' (m.uElemPtr c r2.val + 8 * j) = rdW s (m.uElemPtr c r1.val + 8 * j)) :
    readUBlock s' c m = elemSwap r1 r2 *ᵥ readUBlock s c m := by
  have hu_disj : ∀ {a b j : Nat}, j < c.L_z → a ≠ b →
      ¬ InRange (m.uElemPtr c a + 8 * j) (m.uElemPtr c b) (m.uElemPtr c b + 8 * c.L_z) := by
    intro a b j hj hne ⟨h1, h2⟩
    unfold EuclidMem.uElemPtr at h1 h2
    by_cases hlt : a < b
    · have : (a + 1) * c.L_z ≤ b * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have : 8 * a * c.L_z + 8 * c.L_z = 8 * ((a + 1) * c.L_z) := by ring
      have : 8 * b * c.L_z = 8 * (b * c.L_z) := by ring
      omega
    · have : (b + 1) * c.L_z ≤ a * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have : 8 * b * c.L_z + 8 * c.L_z = 8 * ((b + 1) * c.L_z) := by ring
      have : 8 * a * c.L_z = 8 * (a * c.L_z) := by ring
      omega
  ext r
  rw [elemSwap_mulVec]
  by_cases hr1 : r = r1
  · subst hr1; rw [Equiv.swap_apply_left]; exact getS_congr_ptr h12
  · by_cases hr2 : r = r2
    · subst hr2; rw [Equiv.swap_apply_right]; exact getS_congr_ptr h21
    · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
      refine hmem.getS_eq (hm.uElemBufOk r.isLt).lt_pow64 fun j hj => ?_
      rintro (h | h)
      · exact hu_disj hj (fun he => hr1 (Fin.ext he)) h
      · exact hu_disj hj (fun he => hr2 (Fin.ext he)) h

/-- Updating a single entry `u[r]` updates `readUBlock` via `Function.update`. -/
theorem readUBlock_update {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s s' : State} (hm : m.Ok regions image c)
    (r : Fin c.k) (v : ℤ)
    (hmem : MemOnlyIn s s' (m.uElemPtr c r.val) (m.uElemPtr c r.val + 8 * c.L_z))
    (hval : getS s' (m.uElemPtr c r.val) c.L_z = v) :
    readUBlock s' c m = Function.update (readUBlock s c m) r v := by
  ext r'
  by_cases heq : r' = r
  · subst heq; rw [Function.update_self]; exact hval
  · rw [Function.update_of_ne heq]
    refine hmem.getS_eq (hm.uElemBufOk r'.isLt).lt_pow64 ?_
    unfold EuclidMem.uElemPtr
    by_cases hlt : r'.val < r.val
    · left
      have : (r'.val + 1) * c.L_z ≤ r.val * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have : 8 * r'.val * c.L_z + 8 * c.L_z = 8 * ((r'.val + 1) * c.L_z) := by ring
      have : 8 * r.val * c.L_z = 8 * (r.val * c.L_z) := by ring
      omega
    · right
      have : (r.val + 1) * c.L_z ≤ r'.val * c.L_z := Nat.mul_le_mul_right _ (by omega)
      have : 8 * r.val * c.L_z + 8 * c.L_z = 8 * ((r.val + 1) * c.L_z) := by ring
      have : 8 * r'.val * c.L_z = 8 * (r'.val * c.L_z) := by ring
      omega

end Compressor.Adapters
