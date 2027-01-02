import Submission.Compressor.Dual.Layout
import Submission.Compressor.Common.BigIntLeaf

/-!
# Relocatable RV64IM Dual Lifting Routines (`Compressor.Dual.Lift`)

Exact, division-free RV64IM dual lifting routines and formal verification:
1. `dualZeroPadCode` (21 instrs): Mode A zero-padding `(0_{s₀}, y)` matching
   `Compressor.Dual.padSuffixInt` bit-for-bit.
2. `biAddMulSmallCode` (20 instrs) & `biSubMulSmallCode` (20 instrs): multi-limb
   unsigned scalar multiply-accumulate `y ±= au * z (mod 2^(64*L))` for `au < 2^32`.
3. `dualLiftModeBCode` (115 instrs): Mode B exact integer lift `y = P (U z)` reading
   compact packed column-major `int16_t` `U` via 1-cycle `LH`, ZERO divisions,
   matching `Compressor.Dual.revVec (U *ᵥ z)` and `modeB_lift_norm_eq`!
(Mode A ambient recovery `y = Zᵀ u` is in `Compressor.Dual.LiftMatVec`.)
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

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
-- Section 1: Mode A Zero-Pad `(0_{s₀}, y)` (`dualZeroPadCode`, 21 instrs)
-- =====================================================================

/-- Relocatable Mode A zero-padding `(0_{s₀}, y)` (21 instrs).
Args: `x10 = dst` (`(s₀ + k) * L` limbs), `x11 = src` (`k * L` limbs, disjoint),
`x12 = s₀`, `x13 = k`, `x14 = L`. Modifies ONLY `dst[0 .. (s₀+k)*L - 1]`, preserves `IsCalleeSaved`. -/
def dualZeroPadCode : List Instruction :=
  [ .base (.MUL  .x5  .x12 .x14)                     -- 0:  zLimbs = s₀ * L
  , .base (.MUL  .x6  .x13 .x14)                     -- 1:  cLimbs = k * L
  , .base (.ADDI .x7  .x0  (0 : BitVec 12))          -- 2:  idx = 0
  , .base (.BGEU .x7  .x5  (relBranchOff 3 9))       -- 3:  if idx >= zLimbs goto 9
  , .base (.SLLI .x28 .x7  (3 : BitVec 6))           -- 4:  8 * idx
  , .base (.ADD  .x28 .x10 .x28)                     -- 5:  dst + 8 * idx
  , .base (.SD   .x28 .x0  (0 : BitVec 12))          -- 6:  dst[idx] = 0
  , .base (.ADDI .x7  .x7  (1 : BitVec 12))          -- 7:  idx++
  , .base (.JAL  .x0  (relJalOff 8 3))               -- 8:  goto 3
  , .base (.SLLI .x29 .x5  (3 : BitVec 6))           -- 9:  8 * zLimbs
  , .base (.ADD  .x15 .x10 .x29)                     -- 10: dst_suf = dst + 8 * s₀ * L
  , .base (.ADDI .x7  .x0  (0 : BitVec 12))          -- 11: idx = 0
  , .base (.BGEU .x7  .x6  (relBranchOff 12 20))     -- 12: if idx >= cLimbs goto 20
  , .base (.SLLI .x28 .x7  (3 : BitVec 6))           -- 13: 8 * idx
  , .base (.ADD  .x29 .x11 .x28)                     -- 14: src + 8 * idx
  , .base (.LD   .x30 .x29 (0 : BitVec 12))          -- 15: v = src[idx]
  , .base (.ADD  .x29 .x15 .x28)                     -- 16: dst_suf + 8 * idx
  , .base (.SD   .x29 .x30 (0 : BitVec 12))          -- 17: dst_suf[idx] = v
  , .base (.ADDI .x7  .x7  (1 : BitVec 12))          -- 18: idx++
  , .base (.JAL  .x0  (relJalOff 19 12))             -- 19: goto 12
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 20: ret
  ]

theorem dualZeroPadCode_encodable : dualZeroPadCode.all isEncodable = true := by decide

private theorem dualZeroPad_zero_loop {regions : MemoryRegions} {image : Image}
    {base dst zLimbs : Nat} {s : State}
    (hslice : SliceAt image base dualZeroPadCode)
    (hdst : BufOk regions image dst zLimbs true) (hz : zLimbs < 2 ^ 61)
    (hpc : s.pc = pcAt (base + 3))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 zLimbs)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 0)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (1 + 6 * zLimbs) (1 + 6 * zLimbs) ∧
      s'.pc = pcAt (base + 9) ∧
      (∀ r, r ≠ .x7 → r ≠ .x28 → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * zLimbs) ∧
      (∀ m, m < zLimbs → rdW s' (dst + 8 * m) = 0#64) := by
  let Inv : Nat → State → Prop := fun m st =>
    st.pc = pcAt (base + 3) ∧
    st.getReg .x7 = BitVec.ofNat 64 m ∧
    (∀ r, r ≠ .x7 → r ≠ .x28 → st.getReg r = s.getReg r) ∧
    (∀ j, j < m → rdW st (dst + 8 * j) = 0#64)
  have h0 : Inv 0 s := ⟨hpc, hx7, fun _ _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have hstep : ∀ m st, m < zLimbs → Inv m st →
      ∃ st', GuardedRunsLe regions image st st' 6 6 ∧
        MemOnlyIn st st' dst (dst + 8 * zLimbs) ∧ Inv (m + 1) st' := by
    intro m st hm ⟨hpc_m, hx7_m, hreg_m, hdone_m⟩
    have hlt : (st.getReg .x7).toNat < (st.getReg .x5).toNat := by
      rw [hx7_m, hreg_m .x5 (by decide) (by decide), hx5, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
      exact hm
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc_m) hpc_m hlt
    obtain ⟨t2, rt2, hpct2, hmt2, hx28_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct2) hpct2 (by decide)
    have haddr : t3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx28_3, hrt2 .x10 (by decide), hrt1 .x10,
          hreg_m .x10 (by decide) (by decide), hx10, hx28_2, hrt1 .x7, hx7_m, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hwr4, hfr4, hrt4⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct3)
        hpct3 hdst hm haddr
    obtain ⟨t5, rt5, hpct5, hmt5, hx7_5, hrt5⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct4)
        hpct4 (by decide) ((hrt4 .x7).trans ((hrt3 .x7 (by decide)).trans ((hrt2 .x7 (by decide)).trans ((hrt1 .x7).trans hx7_m)))) (by decide)
    obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct5) hpct5
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hmem : MemOnlyIn st t6 dst (dst + 8 * zLimbs) := fun a ha hd => by
      rw [show rdW t6 a = rdW t4 a by unfold rdW MachineState.getMem; rw [hmt6, hmt5],
          hfr4 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]
    refine ⟨t6, GuardedRunsLe.of_exact (((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6),
      hmem, hpct6, (hrt6 .x7).trans hx7_5,
      fun r h7 h28 => (hrt6 r).trans ((hrt5 r h7).trans ((hrt4 r).trans ((hrt3 r h28).trans ((hrt2 r h28).trans ((hrt1 r).trans (hreg_m r h7 h28)))))),
      fun j hj => by
        by_cases hjm : j = m
        · subst hjm
          rw [show rdW t6 (dst + 8 * j) = rdW t4 (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hmt6, hmt5],
              hwr4, getReg_x0]
        · rw [show rdW t6 (dst + 8 * j) = rdW t4 (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hmt6, hmt5],
              hfr4 (dst + 8 * j) (by have := hdst.lt_pow64; omega) (by omega),
              show rdW t3 (dst + 8 * j) = rdW st (dst + 8 * j) by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
          exact hdone_m j (by omega)⟩
  obtain ⟨sf, rloop, hmem_l, hpcf, hx7f, hregf, hdonef⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst (dst + 8 * zLimbs))
      (fun st => MemOnlyIn.refl st dst (dst + 8 * zLimbs)) (fun _ _ _ => MemOnlyIn.trans) zLimbs hstep h0
  have hge : (sf.getReg .x5).toNat ≤ (sf.getReg .x7).toNat := by
    rw [hx7f, hregf .x5 (by decide) (by decide), hx5]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpcf) hpcf hge
      (pcAt_br base (by omega) (by decide) (by decide))
  exact ⟨e1, (rloop.thenDo (GuardedRunsLe.of_exact re1)).mono (by omega) (by omega), hpce1,
    fun r h7 h28 => (hre1 r).trans (hregf r h7 h28),
    hmem_l.trans (MemOnlyIn.of_mem_eq hme1 _ _),
    fun m hm => by rw [show rdW e1 (dst + 8 * m) = rdW sf (dst + 8 * m) by unfold rdW MachineState.getMem; rw [hme1]]; exact hdonef m hm⟩

private theorem dualZeroPad_copy_loop {regions : MemoryRegions} {image : Image}
    {base dst_suf src cLimbs : Nat} {s : State}
    (hslice : SliceAt image base dualZeroPadCode)
    (hdst : BufOk regions image dst_suf cLimbs true) (hsrc : BufOk regions image src cLimbs false)
    (hdisj : dst_suf + 8 * cLimbs ≤ src ∨ src + 8 * cLimbs ≤ dst_suf) (hc : cLimbs < 2 ^ 61)
    (hpc : s.pc = pcAt (base + 12))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 cLimbs)
    (hx7 : s.getReg .x7 = BitVec.ofNat 64 0)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 dst_suf) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (1 + 8 * cLimbs) (1 + 8 * cLimbs) ∧
      s'.pc = pcAt (base + 20) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst_suf (dst_suf + 8 * cLimbs) ∧
      (∀ m, m < cLimbs → rdW s' (dst_suf + 8 * m) = rdW s (src + 8 * m)) := by
  let Inv : Nat → State → Prop := fun m st =>
    st.pc = pcAt (base + 12) ∧
    st.getReg .x7 = BitVec.ofNat 64 m ∧
    (∀ r, r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → st.getReg r = s.getReg r) ∧
    (∀ j, j < m → rdW st (dst_suf + 8 * j) = rdW s (src + 8 * j)) ∧
    (∀ j, j < cLimbs → rdW st (src + 8 * j) = rdW s (src + 8 * j))
  have h0 : Inv 0 s := ⟨hpc, hx7, fun _ _ _ _ _ => rfl,
    fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  have hstep : ∀ m st, m < cLimbs → Inv m st →
      ∃ st', GuardedRunsLe regions image st st' 8 8 ∧
        MemOnlyIn st st' dst_suf (dst_suf + 8 * cLimbs) ∧ Inv (m + 1) st' := by
    intro m st hm ⟨hpc_m, hx7_m, hreg_m, hdone_m, hsrc_m⟩
    have hlt : (st.getReg .x7).toNat < (st.getReg .x6).toNat := by
      rw [hx7_m, hreg_m .x6 (by decide) (by decide) (by decide) (by decide), hx6,
          bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
      exact hm
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc_m) hpc_m hlt
    obtain ⟨t2, rt2, hpct2, hmt2, hx28_2, hrt2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx29_3, hrt3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct2) hpct2 (by decide)
    have haddr_s : t3.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx29_3, hrt2 .x11 (by decide), hrt1 .x11,
          hreg_m .x11 (by decide) (by decide) (by decide) (by decide), hx11,
          hx28_2, hrt1 .x7, hx7_m, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t4, rt4, hpct4, hmt4, hx30_4, hrt4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct3)
        hpct3 hsrc hm haddr_s (by decide)
    obtain ⟨t5, rt5, hpct5, hmt5, hx29_5, hrt5⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct4) hpct4 (by decide)
    have haddr_d : t5.getReg .x29 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (dst_suf + 8 * m) := by
      rw [sext12_zero, BitVec.add_zero, hx29_5, hrt4 .x15 (by decide), hrt3 .x15 (by decide),
          hrt2 .x15 (by decide), hrt1 .x15, hreg_m .x15 (by decide) (by decide) (by decide) (by decide), hx15,
          hrt4 .x28 (by decide), hrt3 .x28 (by decide), hx28_2, hrt1 .x7, hx7_m, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t6, rt6, hpct6, hwr6, hfr6, hrt6⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct5)
        hpct5 hdst hm haddr_d
    obtain ⟨t7, rt7, hpct7, hmt7, hx7_7, hrt7⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct6)
        hpct6 (by decide) ((hrt6 .x7).trans ((hrt5 .x7 (by decide)).trans ((hrt4 .x7 (by decide)).trans
          ((hrt3 .x7 (by decide)).trans ((hrt2 .x7 (by decide)).trans ((hrt1 .x7).trans hx7_m)))))) (by decide)
    obtain ⟨t8, rt8, hpct8, hmt8, hrt8⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpct7) hpct7
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hmem : MemOnlyIn st t8 dst_suf (dst_suf + 8 * cLimbs) := fun a ha hd => by
      rw [show rdW t8 a = rdW t6 a by unfold rdW MachineState.getMem; rw [hmt8, hmt7],
          hfr6 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]
    refine ⟨t8, GuardedRunsLe.of_exact (((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8),
      hmem, hpct8, (hrt8 .x7).trans hx7_7,
      fun r h7 h28 h29 h30 => (hrt8 r).trans ((hrt7 r h7).trans ((hrt6 r).trans ((hrt5 r h29).trans
        ((hrt4 r h30).trans ((hrt3 r h29).trans ((hrt2 r h28).trans ((hrt1 r).trans (hreg_m r h7 h28 h29 h30)))))))),
      fun j hj => by
        by_cases hjm : j = m
        · subst hjm
          rw [show rdW t8 (dst_suf + 8 * j) = rdW t6 (dst_suf + 8 * j) by unfold rdW MachineState.getMem; rw [hmt8, hmt7],
              hwr6, hrt5 .x30 (by decide), hx30_4,
              show rdW t3 (src + 8 * j) = rdW st (src + 8 * j) by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
          exact hsrc_m j hm
        · rw [show rdW t8 (dst_suf + 8 * j) = rdW t6 (dst_suf + 8 * j) by unfold rdW MachineState.getMem; rw [hmt8, hmt7],
              hfr6 (dst_suf + 8 * j) (by have := hdst.lt_pow64; omega) (by omega),
              show rdW t5 (dst_suf + 8 * j) = rdW st (dst_suf + 8 * j) by unfold rdW MachineState.getMem; rw [hmt5, hmt4, hmt3, hmt2, hmt1]]
          exact hdone_m j (by omega),
      fun j hj => by
        rw [hmem (src + 8 * j) (by have := hsrc.lt_pow64; omega) (by omega)]; exact hsrc_m j hj⟩
  obtain ⟨sf, rloop, hmem_l, hpcf, hx7f, hregf, hdonef, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b dst_suf (dst_suf + 8 * cLimbs))
      (fun st => MemOnlyIn.refl st dst_suf (dst_suf + 8 * cLimbs)) (fun _ _ _ => MemOnlyIn.trans) cLimbs hstep h0
  have hge : (sf.getReg .x6).toNat ≤ (sf.getReg .x7).toNat := by
    rw [hx7f, hregf .x6 (by decide) (by decide) (by decide) (by decide), hx6]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpcf) hpcf hge
      (pcAt_br base (by omega) (by decide) (by decide))
  refine ⟨e1, (rloop.thenDo (GuardedRunsLe.of_exact re1)).mono (by omega) (by omega), hpce1,
    fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hre1 r).trans (hregf r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2),
    hmem_l.trans (MemOnlyIn.of_mem_eq hme1 _ _),
    fun m hm => by rw [show rdW e1 (dst_suf + 8 * m) = rdW sf (dst_suf + 8 * m) by unfold rdW MachineState.getMem; rw [hme1]]; exact hdonef m hm⟩

/-- **Master Relocatable Theorem for `dualZeroPadCode` (21 instrs):**
Produces the exact zero-padded dual coordinate vector `padSuffixInt s₀ hs₀ y` in memory! -/
theorem dualZeroPad_spec {regions : MemoryRegions} {image : Image}
    {base dst src s₀ t L ret : Nat} {s : State}
    (hslice : SliceAt image base dualZeroPadCode) (hs₀ : s₀ ≤ t)
    (hdst : BufOk regions image dst (t * L) true)
    (hsrc : BufOk regions image src ((t - s₀) * L) false)
    (hdisj : dst + 8 * (t * L) ≤ src ∨ src + 8 * ((t - s₀) * L) ≤ dst)
    (_hLpos : 0 < L) (htL : t * L < 2 ^ 61)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 s₀)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (t - s₀))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 L) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (9 + 6 * (s₀ * L) + 8 * ((t - s₀) * L))
        (11 + 6 * (s₀ * L) + 8 * ((t - s₀) * L)) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' dst (dst + 8 * (t * L)) ∧
      readVecS s' dst L t = padSuffixInt s₀ hs₀ (readVecS s src L (t - s₀)) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  rw [sext12_zero] at hx7_3
  have hsz_le : s₀ * L ≤ t * L := Nat.mul_le_mul_right L hs₀
  have hsc_sum : s₀ * L + (t - s₀) * L = t * L := by rw [← Nat.add_mul, Nat.add_sub_cancel' hs₀]
  have hx5_v : s3.getReg .x5 = BitVec.ofNat 64 (s₀ * L) := by
    rw [hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, hx12, hx14, BitVec.ofNat_mul]
  have hx6_v : s3.getReg .x6 = BitVec.ofNat 64 ((t - s₀) * L) := by
    rw [hr3 .x6 (by decide), hx6_2, hr1 .x13 (by decide), hr1 .x14 (by decide), hx13, hx14, BitVec.ofNat_mul]
  have hdst_z : BufOk regions image dst (s₀ * L) true := by
    have hsub := hdst.sub (off := 0) (n := s₀ * L) (by omega)
    simpa only [Nat.mul_zero, Nat.add_zero] using hsub
  obtain ⟨s4, r4, hpc4, hreg4, hmem4, hzero4⟩ :=
    dualZeroPad_zero_loop hslice hdst_z (by omega) hpc3 hx5_v hx7_3
      ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))
  obtain ⟨s5, r5, hpc5, hm5, hx29_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx15_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc6) hpc6 (by decide)
  rw [sext12_zero] at hx7_7
  have hx15_v : s7.getReg .x15 = BitVec.ofNat 64 (dst + 8 * (s₀ * L)) := by
    rw [hr7 .x15 (by decide), hx15_6, hr5 .x10 (by decide), hreg4 .x10 (by decide) (by decide),
        hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10,
        hx29_5, hreg4 .x5 (by decide) (by decide), hx5_v, slli3_eq_mul8 (by omega), bv64_add]
  have hdst_c : BufOk regions image (dst + 8 * (s₀ * L)) ((t - s₀) * L) true := hdst.sub (by omega)
  have hdisj_c : dst + 8 * (s₀ * L) + 8 * ((t - s₀) * L) ≤ src ∨ src + 8 * ((t - s₀) * L) ≤ dst + 8 * (s₀ * L) := by omega
  obtain ⟨s8, r8, hpc8, hcs8, hmem8, hcopy8⟩ :=
    dualZeroPad_copy_loop hslice hdst_c hsrc hdisj_c (by omega) hpc7
      ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hreg4 .x6 (by decide) (by decide)).trans hx6_v))))
      hx7_7
      ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans
        ((hreg4 .x11 (by decide) (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)))))))
      hx15_v
  have hcs7 : ∀ r, IsCalleeSaved r → s7.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x15 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.2.2).trans ((hr5 r hne.2.2.2.2.1).trans
      ((hreg4 r hne.2.2.1 hne.2.2.2.1).trans ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))))
  obtain ⟨s9, r9, hpc9, hm9, hr9⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc8) hpc8
      ((hcs8 .x1 (by decide)).trans ((hcs7 .x1 (by decide)).trans hra)) hret
  have hmem_s7 : MemOnlyIn s s7 dst (dst + 8 * (t * L)) :=
    ((MemOnlyIn.of_mem_eq (hm3.trans (hm2.trans hm1)) dst (dst + 8 * (s₀ * L))).trans hmem4).trans
      (MemOnlyIn.of_mem_eq (hm7.trans (hm6.trans hm5)) dst (dst + 8 * (s₀ * L))) |>.mono le_rfl (by omega)
  have hmem_all : MemOnlyIn s s9 dst (dst + 8 * (t * L)) :=
    (hmem_s7.trans (hmem8.mono (by omega) (by omega))).trans (MemOnlyIn.of_mem_eq hm9 _ _)
  have hrun := ((((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo r4).thenDo
    (GuardedRunsLe.of_exact ((r5.thenDo r6).thenDo r7))).thenDo r8).thenDo (GuardedRunsLe.of_exact r9)
  refine ⟨s9, hrun.mono (by omega) (by omega), hpc9,
    fun r hr => (hr9 r).trans ((hcs8 r hr).trans (hcs7 r hr)), hmem_all, ?_⟩
  funext i
  unfold readVecS padSuffixInt
  by_cases hi : s₀ ≤ i.val
  · simp only [hi, ↓reduceDIte]
    have hcongr : ∀ m, m < L → rdW s9 (dst + 8 * L * i.val + 8 * m) = rdW s (src + 8 * L * (i.val - s₀) + 8 * m) := fun m hm => by
      have hidx : (i.val - s₀) * L + m < (t - s₀) * L := by
        have hle : i.val - s₀ + 1 ≤ t - s₀ := by omega
        have := Nat.mul_le_mul_right L hle; nlinarith
      have ha_d : dst + 8 * L * i.val + 8 * m = dst + 8 * (s₀ * L) + 8 * ((i.val - s₀) * L + m) := by
        have : i.val = s₀ + (i.val - s₀) := by omega
        calc dst + 8 * L * i.val + 8 * m = dst + 8 * L * (s₀ + (i.val - s₀)) + 8 * m := by rw [← this]
          _ = dst + 8 * (s₀ * L) + 8 * ((i.val - s₀) * L + m) := by ring
      have ha_s : src + 8 * L * (i.val - s₀) + 8 * m = src + 8 * ((i.val - s₀) * L + m) := by ring
      rw [ha_d, ha_s, show rdW s9 _ = rdW s8 _ by unfold rdW MachineState.getMem; rw [hm9], hcopy8 _ hidx]
      exact hmem_s7 _ (by have := hsrc.lt_pow64; omega) (by omega)
    have hu_eq : getU s9 (dst + 8 * L * i.val) L = getU s (src + 8 * L * (i.val - s₀)) L := by
      unfold getU
      exact Finset.sum_congr rfl fun m hm => by rw [hcongr m (Finset.mem_range.mp hm)]
    unfold getS; rw [hu_eq]
  · simp only [hi, ↓reduceDIte]
    have h0_u : getU s9 (dst + 8 * L * i.val) L = 0 := by
      unfold getU; refine Finset.sum_eq_zero fun m hm => ?_
      have hmL : m < L := Finset.mem_range.mp hm
      have hidx : i.val * L + m < s₀ * L := by
        have hle : i.val + 1 ≤ s₀ := by omega
        have := Nat.mul_le_mul_right L hle; nlinarith
      have ha_d : dst + 8 * L * i.val + 8 * m = dst + 8 * (i.val * L + m) := by ring
      rw [ha_d, show rdW s9 _ = rdW s8 _ by unfold rdW MachineState.getMem; rw [hm9],
          hmem8 _ (by have := hdst.lt_pow64; omega) (by omega),
          show rdW s7 _ = rdW s4 _ by unfold rdW MachineState.getMem; rw [hm7, hm6, hm5],
          hzero4 _ hidx, show (0#64).toNat = 0 from rfl, Nat.zero_mul]
    unfold getS; rw [h0_u]; simp [Nat.pow_pos (by decide : 0 < 2)]

-- =====================================================================
-- Section 2: `biAddMulSmallCode` & `biSubMulSmallCode` (20 instrs each)
-- =====================================================================

/-- Relocatable `L`-limb unsigned multiply-add `y := (y + au * z) mod 2^(64*L)` (20 instrs).
Args: `x10 = py`, `x11 = pz`, `x12 = L`, `x13 = au` (`au < 2^32`). Preserves `IsCalleeSaved`. -/
def biAddMulSmallCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  m = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 1:  carry = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 2 19))      -- 2:  if m >= L goto 19
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))           -- 3:  8 * m
  , .base (.ADD  .x28 .x11 .x7)                      -- 4:  pz + 8 * m
  , .base (.LD   .x29 .x28 (0 : BitVec 12))          -- 5:  zm = pz[m]
  , .base (.MUL  .x30 .x13 .x29)                     -- 6:  p_lo = (au * zm) mod 2^64
  , .base (.MULHU .x31 .x13 .x29)                    -- 7:  p_hi = (au * zm) / 2^64
  , .base (.ADD  .x28 .x10 .x7)                      -- 8:  py + 8 * m
  , .base (.LD   .x29 .x28 (0 : BitVec 12))          -- 9:  ym = py[m]
  , .base (.ADD  .x30 .x30 .x6)                      -- 10: t1 = p_lo + carry
  , .base (.SLTU .x6  .x30 .x6)                      -- 11: c1 = (t1 < carry)
  , .base (.ADD  .x31 .x31 .x6)                      -- 12: hi1 = p_hi + c1
  , .base (.ADD  .x30 .x30 .x29)                     -- 13: sum = t1 + ym
  , .base (.SLTU .x6  .x30 .x29)                     -- 14: c2 = (sum < ym)
  , .base (.ADD  .x6  .x31 .x6)                      -- 15: carry = hi1 + c2
  , .base (.SD   .x28 .x30 (0 : BitVec 12))          -- 16: py[m] = sum
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 17: m++
  , .base (.JAL  .x0  (relJalOff 18 2))              -- 18: goto 2
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 19: ret
  ]

/-- Relocatable `L`-limb unsigned multiply-sub `y := (y - au * z) mod 2^(64*L)` (20 instrs).
Args: `x10 = py`, `x11 = pz`, `x12 = L`, `x13 = au` (`au < 2^32`). Preserves `IsCalleeSaved`. -/
def biSubMulSmallCode : List Instruction :=
  [ .base (.ADDI .x5  .x0  (0 : BitVec 12))          -- 0:  m = 0
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 1:  borrow = 0
  , .base (.BGEU .x5  .x12 (relBranchOff 2 19))      -- 2:  if m >= L goto 19
  , .base (.SLLI .x7  .x5  (3 : BitVec 6))           -- 3:  8 * m
  , .base (.ADD  .x28 .x11 .x7)                      -- 4:  pz + 8 * m
  , .base (.LD   .x29 .x28 (0 : BitVec 12))          -- 5:  zm = pz[m]
  , .base (.MUL  .x30 .x13 .x29)                     -- 6:  p_lo = (au * zm) mod 2^64
  , .base (.MULHU .x31 .x13 .x29)                    -- 7:  p_hi = (au * zm) / 2^64
  , .base (.ADD  .x28 .x10 .x7)                      -- 8:  py + 8 * m
  , .base (.LD   .x29 .x28 (0 : BitVec 12))          -- 9:  ym = py[m]
  , .base (.ADD  .x30 .x30 .x6)                      -- 10: t1 = p_lo + borrow
  , .base (.SLTU .x6  .x30 .x6)                      -- 11: c1 = (t1 < borrow)
  , .base (.ADD  .x31 .x31 .x6)                      -- 12: sub_hi = p_hi + c1
  , .base (.SLTU .x6  .x29 .x30)                     -- 13: b2 = (ym < t1)
  , .base (.SUB  .x30 .x29 .x30)                     -- 14: diff = ym - t1
  , .base (.ADD  .x6  .x31 .x6)                      -- 15: borrow = sub_hi + b2
  , .base (.SD   .x28 .x30 (0 : BitVec 12))          -- 16: py[m] = diff
  , .base (.ADDI .x5  .x5  (1 : BitVec 12))          -- 17: m++
  , .base (.JAL  .x0  (relJalOff 18 2))              -- 18: goto 2
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 19: ret
  ]

theorem biAddMulSmallCode_encodable : biAddMulSmallCode.all isEncodable = true := by decide
theorem biSubMulSmallCode_encodable : biSubMulSmallCode.all isEncodable = true := by decide

private theorem add_carry_eq (a b : BitVec 64) :
    (a + b).toNat + (if (a + b).toNat < b.toNat then 1 else 0) * 2 ^ 64 = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2 ^ 64
  · rw [Nat.mod_eq_of_lt h]; simp only [show ¬(a.toNat + b.toNat < b.toNat) by omega, ↓reduceIte]; omega
  · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; simp only [show a.toNat + b.toNat - 2 ^ 64 < b.toNat by omega, ↓reduceIte]; omega

private theorem sub_borrow_eq (a b : BitVec 64) :
    a.toNat + (if a.toNat < b.toNat then 1 else 0) * 2 ^ 64 = (a - b).toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_sub]
  by_cases h : a.toNat < b.toNat
  · simp only [h, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, ↓reduceIte]
    rw [show 2 ^ 64 - b.toNat + a.toNat = (a.toNat - b.toNat) + 2 ^ 64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

private theorem biAddMulSmall_body {regions : MemoryRegions} {image : Image}
    {base py pz L au m carry : Nat} {s sInit : State}
    (hslice : SliceAt image base biAddMulSmallCode)
    (hpy : BufOk regions image py L true) (hpz : BufOk regions image pz L false)
    (_hdisj : py + 8 * L ≤ pz ∨ pz + 8 * L ≤ py)
    (hL : L < 2 ^ 61) (hau : au < 2 ^ 32) (hm : m < L) (hc : carry ≤ au)
    (hpc : s.pc = pcAt (base + 2))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 m) (hx6 : s.getReg .x6 = BitVec.ofNat 64 carry)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 py) (hx11 : s.getReg .x11 = BitVec.ofNat 64 pz)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) (hx13 : s.getReg .x13 = BitVec.ofNat 64 au)
    (hacc : getU s py m + carry * 2 ^ (64 * m) = getU sInit py m + au * getU sInit pz m)
    (hym : rdW s (py + 8 * m) = rdW sInit (py + 8 * m))
    (hzm : rdW s (pz + 8 * m) = rdW sInit (pz + 8 * m)) :
    ∃ (s' : State) (carry' : Nat),
      GuardedRunsLe regions image s s' 17 19 ∧
      s'.pc = pcAt (base + 2) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' py (py + 8 * L) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (m + 1) ∧
      s'.getReg .x6 = BitVec.ofNat 64 carry' ∧ carry' ≤ au ∧
      getU s' py (m + 1) + carry' * 2 ^ (64 * (m + 1)) =
        getU sInit py (m + 1) + au * getU sInit pz (m + 1) ∧
      (∀ j, m < j → j < L → rdW s' (py + 8 * j) = rdW s (py + 8 * j)) := by
  have hlt : (s.getReg .x5).toNat < (s.getReg .x12).toNat := by
    rw [hx5, hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hm
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc) hpc hlt
  obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
  have haddr_z : t3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pz + 8 * m) := by
    rw [sext12_zero, BitVec.add_zero, hx28_3, hrt2 .x11 (by decide), hrt1 .x11, hx11,
        hx7_2, hrt1 .x5, hx5, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx29_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
      hpct3 hpz hm haddr_z (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx30_5, hrt5⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx31_6, hrt6⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx28_7, hrt7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6) hpct6 (by decide)
  have haddr_y : t7.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (py + 8 * m) := by
    rw [sext12_zero, BitVec.add_zero, hx28_7, hrt6 .x10 (by decide), hrt5 .x10 (by decide),
        hrt4 .x10 (by decide), hrt3 .x10 (by decide), hrt2 .x10 (by decide), hrt1 .x10, hx10,
        hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide), hrt3 .x7 (by decide),
        hx7_2, hrt1 .x5, hx5, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t8, rt8, hpct8, hmt8, hx29_8, hrt8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7)
      hpct7 hpy.toRead hm haddr_y (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx30_9, hrt9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx6_10, hrt10⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9 (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx31_11, hrt11⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx30_12, hrt12⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct11) hpct11 (by decide)
  obtain ⟨t13, rt13, hpct13, hmt13, hx6_13, hrt13⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct12) hpct12 (by decide)
  obtain ⟨t14, rt14, hpct14, hmt14, hx6_14, hrt14⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct13) hpct13 (by decide)
  have haddr_sd : t14.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (py + 8 * m) := by
    rw [hrt14 .x28 (by decide), hrt13 .x28 (by decide), hrt12 .x28 (by decide), hrt11 .x28 (by decide),
        hrt10 .x28 (by decide), hrt9 .x28 (by decide), hrt8 .x28 (by decide)]; exact haddr_y
  obtain ⟨t15, rt15, hpct15, hwr15, hfr15, hrt15⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct14)
      hpct14 hpy hm haddr_sd
  have hx5_t15 : t15.getReg .x5 = BitVec.ofNat 64 m :=
    (hrt15 .x5).trans ((hrt14 .x5 (by decide)).trans ((hrt13 .x5 (by decide)).trans ((hrt12 .x5 (by decide)).trans
      ((hrt11 .x5 (by decide)).trans ((hrt10 .x5 (by decide)).trans ((hrt9 .x5 (by decide)).trans
        ((hrt8 .x5 (by decide)).trans ((hrt7 .x5 (by decide)).trans ((hrt6 .x5 (by decide)).trans
          ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans
            ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5))))))))))))))
  obtain ⟨t16, rt16, hpct16, hmt16, hx5_16, hrt16⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct15)
      hpct15 (by decide) hx5_t15 (by decide)
  obtain ⟨t17, rt17, hpct17, hmt17, hrt17⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct16) hpct16
      (pcAt_jl base (by omega) (by decide) (by decide))
  -- Exact arithmetic tracking
  set zm := rdW sInit (pz + 8 * m)
  set ym := rdW sInit (py + 8 * m)
  set auv := BitVec.ofNat 64 au
  set cv := BitVec.ofNat 64 carry
  have hm14 : t14.mem = s.mem :=
    hmt14.trans (hmt13.trans (hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans
      (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))))))))
  have hzm_eq : t4.getReg .x29 = zm := by
    rw [hx29_4, show rdW t3 (pz + 8 * m) = rdW s (pz + 8 * m) by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
    exact hzm
  have hym_eq : t8.getReg .x29 = ym := by
    rw [hx29_8, show rdW t7 (py + 8 * m) = rdW s (py + 8 * m) by
      unfold rdW MachineState.getMem; rw [hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]]
    exact hym
  have hplo : t5.getReg .x30 = auv * zm := by
    rw [hx30_5, hrt4 .x13 (by decide), hrt3 .x13 (by decide), hrt2 .x13 (by decide), hrt1 .x13, hx13, hzm_eq]
  have hphi : t6.getReg .x31 = rv64_mulhu auv zm := by
    rw [hx31_6, hrt5 .x13 (by decide), hrt4 .x13 (by decide), hrt3 .x13 (by decide),
        hrt2 .x13 (by decide), hrt1 .x13, hx13, hrt5 .x29 (by decide), hzm_eq]
  have hx6_t8 : t8.getReg .x6 = cv :=
    (hrt8 .x6 (by decide)).trans ((hrt7 .x6 (by decide)).trans ((hrt6 .x6 (by decide)).trans
      ((hrt5 .x6 (by decide)).trans ((hrt4 .x6 (by decide)).trans ((hrt3 .x6 (by decide)).trans
        ((hrt2 .x6 (by decide)).trans ((hrt1 .x6).trans hx6)))))))
  have ht1v : t9.getReg .x30 = auv * zm + cv := by
    rw [hx30_9, hrt8 .x30 (by decide), hrt7 .x30 (by decide), hrt6 .x30 (by decide), hplo, hx6_t8]
  set c1 : Nat := if (auv * zm + cv).toNat < carry then 1 else 0
  have hc1v : t10.getReg .x6 = BitVec.ofNat 64 c1 := by
    rw [hx6_10, ht1v, hrt9 .x6 (by decide), hx6_t8]
    simp only [BitVec.ult, decide_eq_true_eq]
    have hcv : cv.toNat = carry := bv64_toNat_eq (by omega)
    rw [hcv]; dsimp only [c1]; split_ifs <;> rfl
  set c2 : Nat := if (auv * zm + cv + ym).toNat < ym.toNat then 1 else 0
  have hsumv : t12.getReg .x30 = auv * zm + cv + ym := by
    rw [hx30_12, hrt11 .x30 (by decide), hrt10 .x30 (by decide), ht1v,
        hrt11 .x29 (by decide), hrt10 .x29 (by decide), hrt9 .x29 (by decide), hym_eq]
  have hc2v : t13.getReg .x6 = BitVec.ofNat 64 c2 := by
    rw [hx6_13, hsumv, hrt12 .x29 (by decide), hrt11 .x29 (by decide), hrt10 .x29 (by decide),
        hrt9 .x29 (by decide), hym_eq]
    simp only [BitVec.ult, decide_eq_true_eq]
    dsimp only [c2]; split_ifs <;> rfl
  set carry' : Nat := (rv64_mulhu auv zm).toNat + c1 + c2
  have hcomb := rv64_mul_mulhu_combine auv zm
  rw [bv64_toNat_eq (by omega)] at hcomb
  have heq1 := add_carry_eq (auv * zm) cv
  have heq2 := add_carry_eq (auv * zm + cv) ym
  rw [bv64_toNat_eq (by omega)] at heq1
  have hstep_eq : (auv * zm + cv + ym).toNat + carry' * 2 ^ 64 = au * zm.toNat + ym.toNat + carry := by
    dsimp only [carry', c1, c2]; linarith
  have hcarry'_le : carry' ≤ au := by
    have hzm_lt := zm.isLt; have hym_lt := ym.isLt
    have : carry' * 2 ^ 64 < (au + 1) * 2 ^ 64 := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
  have hx6_14v : t14.getReg .x6 = BitVec.ofNat 64 carry' := by
    rw [hx6_14, hrt13 .x31 (by decide), hrt12 .x31 (by decide), hx31_11,
        hrt10 .x31 (by decide), hrt9 .x31 (by decide), hrt8 .x31 (by decide), hrt7 .x31 (by decide),
        hphi, hc1v, hc2v,
        show rv64_mulhu auv zm = BitVec.ofNat 64 (rv64_mulhu auv zm).toNat from
          BitVec.eq_of_toNat_eq (bv64_toNat_eq (rv64_mulhu auv zm).isLt).symm,
        bv64_add, bv64_add]
  have hmem : MemOnlyIn s t17 py (py + 8 * L) := fun a ha hd => by
    rw [show rdW t17 a = rdW t15 a by unfold rdW MachineState.getMem; rw [hmt17, hmt16],
        hfr15 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm14]
  have hrun := GuardedRunsLe.of_exact
    ((((((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15).thenDo rt16).thenDo rt17)
  refine ⟨t17, carry', hrun.mono (by omega) (by omega), hpct17,
    fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrt17 r).trans ((hrt16 r h5).trans ((hrt15 r).trans ((hrt14 r h6).trans ((hrt13 r h6).trans
        ((hrt12 r h30).trans ((hrt11 r h31).trans ((hrt10 r h6).trans ((hrt9 r h30).trans
          ((hrt8 r h29).trans ((hrt7 r h28).trans ((hrt6 r h31).trans ((hrt5 r h30).trans
            ((hrt4 r h29).trans ((hrt3 r h28).trans ((hrt2 r h7).trans (hrt1 r)))))))))))))))),
    hmem, (hrt17 .x5).trans hx5_16,
    (hrt17 .x6).trans ((hrt16 .x6 (by decide)).trans ((hrt15 .x6).trans hx6_14v)), hcarry'_le, ?_,
    fun j hj1 hj2 => by
      rw [show rdW t17 (py + 8 * j) = rdW t15 (py + 8 * j) by unfold rdW MachineState.getMem; rw [hmt17, hmt16],
          hfr15 (py + 8 * j) (by have := hpy.lt_pow64; omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hm14]⟩
  have hlow_eq : getU t17 py m = getU s py m :=
    getU_congr fun j hj => by
      rw [show rdW t17 (py + 8 * j) = rdW t15 (py + 8 * j) by unfold rdW MachineState.getMem; rw [hmt17, hmt16],
          hfr15 (py + 8 * j) (by have := hpy.lt_pow64; omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hm14]
  have htop_eq : rdW t17 (py + 8 * m) = auv * zm + cv + ym := by
    rw [show rdW t17 (py + 8 * m) = rdW t15 (py + 8 * m) by unfold rdW MachineState.getMem; rw [hmt17, hmt16],
        hwr15, hrt14 .x30 (by decide), hrt13 .x30 (by decide), hsumv]
  rw [getU_succ, hlow_eq, htop_eq, getU_succ sInit py m, getU_succ sInit pz m,
      show 64 * (m + 1) = 64 * m + 64 by omega, Nat.pow_add]
  have hmul_step := congrArg (· * 2 ^ (64 * m)) hstep_eq
  dsimp only [zm, ym] at hmul_step
  linarith

/-- Master relocatable theorem for `biAddMulSmallCode` (20 instrs). -/
theorem biAddMulSmall_spec {regions : MemoryRegions} {image : Image}
    {base py pz L au ret : Nat} {s : State}
    (hslice : SliceAt image base biAddMulSmallCode)
    (hpy : BufOk regions image py L true) (hpz : BufOk regions image pz L false)
    (hdisj : py + 8 * L ≤ pz ∨ pz + 8 * L ≤ py)
    (hL : L < 2 ^ 61) (hau : au < 2 ^ 32) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 py) (hx11 : s.getReg .x11 = BitVec.ofNat 64 pz)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) (hx13 : s.getReg .x13 = BitVec.ofNat 64 au) :
    ∃ (s' : State) (carry : Nat),
      GuardedRunsLe regions image s s' (4 + 17 * L) (4 + 19 * L) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' py (py + 8 * L) ∧
      carry ≤ au ∧
      getU s' py L + carry * 2 ^ (64 * L) = getU s py L + au * getU s pz L := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx5_1 hx6_2
  have hm2_eq : s2.mem = s.mem := hm2.trans hm1
  let Inv : Nat → State → Prop := fun m st =>
    ∃ carry, carry ≤ au ∧
      st.pc = pcAt (base + 2) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → st.getReg r = s.getReg r) ∧
      st.getReg .x5 = BitVec.ofNat 64 m ∧ st.getReg .x6 = BitVec.ofNat 64 carry ∧
      getU st py m + carry * 2 ^ (64 * m) = getU s py m + au * getU s pz m ∧
      (∀ j, m ≤ j → j < L → rdW st (py + 8 * j) = rdW s (py + 8 * j)) ∧
      (∀ j, j < L → rdW st (pz + 8 * j) = rdW s (pz + 8 * j))
  have h0 : Inv 0 s2 := ⟨0, Nat.zero_le _, hpc2,
    fun r h5 h6 _ _ _ _ _ => (hr2 r h6).trans (hr1 r h5),
    (hr2 .x5 (by decide)).trans hx5_1, hx6_2,
    by rw [getU_zero, getU_zero, getU_zero]; ring,
    fun _ _ _ => by unfold rdW MachineState.getMem; rw [hm2_eq],
    fun _ _ => by unfold rdW MachineState.getMem; rw [hm2_eq]⟩
  have hstep : ∀ m st, m < L → Inv m st →
      ∃ st', GuardedRunsLe regions image st st' 17 19 ∧
        MemOnlyIn st st' py (py + 8 * L) ∧ Inv (m + 1) st' := by
    intro m st hm ⟨carry, hc, hpc_m, hreg_m, hx5_m, hx6_m, hacc_m, hpy_m, hpz_m⟩
    obtain ⟨st', carry', rt', hpct', hreg', hmem', hx5', hx6', hc', hacc', hpy'⟩ :=
      biAddMulSmall_body hslice hpy hpz hdisj hL hau hm hc hpc_m hx5_m hx6_m
        ((hreg_m .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
        ((hreg_m .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
        ((hreg_m .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
        ((hreg_m .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
        hacc_m (hpy_m m le_rfl hm) (hpz_m m hm)
    exact ⟨st', rt', hmem', carry', hc', hpct',
      fun r h5 h6 h7 h28 h29 h30 h31 => (hreg' r h5 h6 h7 h28 h29 h30 h31).trans (hreg_m r h5 h6 h7 h28 h29 h30 h31),
      hx5', hx6', hacc',
      fun j hj1 hj2 => (hpy' j (by omega) hj2).trans (hpy_m j (by omega) hj2),
      fun j hj => (hmem' (pz + 8 * j) (by have := hpz.lt_pow64; omega) (by omega)).trans (hpz_m j hj)⟩
  obtain ⟨sf, rloop, hmem_l, carry, hc, hpcf, hregf, hx5f, _, haccf, _, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b py (py + 8 * L))
      (fun st => MemOnlyIn.refl st py (py + 8 * L)) (fun _ _ _ => MemOnlyIn.trans) L hstep h0
  have hge : (sf.getReg .x12).toNat ≤ (sf.getReg .x5).toNat := by
    rw [hx5f, hregf .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx12]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcf) hpcf hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpce1) hpce1
      ((hre1 .x1).trans ((hregf .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  refine ⟨e2, carry, hrun.mono (by omega) (by omega), hpce2,
    fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hre2 r).trans ((hre1 r).trans (hregf r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2)),
    ((MemOnlyIn.of_mem_eq hm2_eq _ _).trans hmem_l).trans (MemOnlyIn.of_mem_eq (hme2.trans hme1) _ _),
    hc, ?_⟩
  rw [show getU e2 py L = getU sf py L from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]]
  exact haccf

private theorem biSubMulSmall_body {regions : MemoryRegions} {image : Image}
    {base py pz L au m borrow : Nat} {s sInit : State}
    (hslice : SliceAt image base biSubMulSmallCode)
    (hpy : BufOk regions image py L true) (hpz : BufOk regions image pz L false)
    (_hdisj : py + 8 * L ≤ pz ∨ pz + 8 * L ≤ py)
    (hL : L < 2 ^ 61) (hau : au < 2 ^ 32) (hm : m < L) (hb : borrow ≤ au)
    (hpc : s.pc = pcAt (base + 2))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 m) (hx6 : s.getReg .x6 = BitVec.ofNat 64 borrow)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 py) (hx11 : s.getReg .x11 = BitVec.ofNat 64 pz)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) (hx13 : s.getReg .x13 = BitVec.ofNat 64 au)
    (hacc : getU s py m + au * getU sInit pz m = getU sInit py m + borrow * 2 ^ (64 * m))
    (hym : rdW s (py + 8 * m) = rdW sInit (py + 8 * m))
    (hzm : rdW s (pz + 8 * m) = rdW sInit (pz + 8 * m)) :
    ∃ (s' : State) (borrow' : Nat),
      GuardedRunsLe regions image s s' 17 19 ∧
      s'.pc = pcAt (base + 2) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 →
        s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' py (py + 8 * L) ∧
      s'.getReg .x5 = BitVec.ofNat 64 (m + 1) ∧
      s'.getReg .x6 = BitVec.ofNat 64 borrow' ∧ borrow' ≤ au ∧
      getU s' py (m + 1) + au * getU sInit pz (m + 1) =
        getU sInit py (m + 1) + borrow' * 2 ^ (64 * (m + 1)) ∧
      (∀ j, m < j → j < L → rdW s' (py + 8 * j) = rdW s (py + 8 * j)) := by
  have hlt : (s.getReg .x5).toNat < (s.getReg .x12).toNat := by
    rw [hx5, hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hm
  obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc) hpc hlt
  obtain ⟨t2, rt2, hpct2, hmt2, hx7_2, hrt2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx28_3, hrt3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpct2) hpct2 (by decide)
  have haddr_z : t3.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pz + 8 * m) := by
    rw [sext12_zero, BitVec.add_zero, hx28_3, hrt2 .x11 (by decide), hrt1 .x11, hx11,
        hx7_2, hrt1 .x5, hx5, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t4, rt4, hpct4, hmt4, hx29_4, hrt4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpct3)
      hpct3 hpz hm haddr_z (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx30_5, hrt5⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpct4) hpct4 (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx31_6, hrt6⟩ :=
    step_mulhu_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpct5) hpct5 (by decide)
  obtain ⟨t7, rt7, hpct7, hmt7, hx28_7, hrt7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpct6) hpct6 (by decide)
  have haddr_y : t7.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (py + 8 * m) := by
    rw [sext12_zero, BitVec.add_zero, hx28_7, hrt6 .x10 (by decide), hrt5 .x10 (by decide),
        hrt4 .x10 (by decide), hrt3 .x10 (by decide), hrt2 .x10 (by decide), hrt1 .x10, hx10,
        hrt6 .x7 (by decide), hrt5 .x7 (by decide), hrt4 .x7 (by decide), hrt3 .x7 (by decide),
        hx7_2, hrt1 .x5, hx5, slli3_eq_mul8 (by omega), bv64_add]
  obtain ⟨t8, rt8, hpct8, hmt8, hx29_8, hrt8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpct7)
      hpct7 hpy.toRead hm haddr_y (by decide)
  obtain ⟨t9, rt9, hpct9, hmt9, hx30_9, hrt9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpct8) hpct8 (by decide)
  obtain ⟨t10, rt10, hpct10, hmt10, hx6_10, hrt10⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpct9) hpct9 (by decide)
  obtain ⟨t11, rt11, hpct11, hmt11, hx31_11, hrt11⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpct10) hpct10 (by decide)
  obtain ⟨t12, rt12, hpct12, hmt12, hx6_12, hrt12⟩ :=
    step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpct11) hpct11 (by decide)
  obtain ⟨t13, rt13, hpct13, hmt13, hx30_13, hrt13⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpct12) hpct12 (by decide)
  obtain ⟨t14, rt14, hpct14, hmt14, hx6_14, hrt14⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpct13) hpct13 (by decide)
  have haddr_sd : t14.getReg .x28 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (py + 8 * m) := by
    rw [hrt14 .x28 (by decide), hrt13 .x28 (by decide), hrt12 .x28 (by decide), hrt11 .x28 (by decide),
        hrt10 .x28 (by decide), hrt9 .x28 (by decide), hrt8 .x28 (by decide)]; exact haddr_y
  obtain ⟨t15, rt15, hpct15, hwr15, hfr15, hrt15⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpct14)
      hpct14 hpy hm haddr_sd
  have hx5_t15 : t15.getReg .x5 = BitVec.ofNat 64 m :=
    (hrt15 .x5).trans ((hrt14 .x5 (by decide)).trans ((hrt13 .x5 (by decide)).trans ((hrt12 .x5 (by decide)).trans
      ((hrt11 .x5 (by decide)).trans ((hrt10 .x5 (by decide)).trans ((hrt9 .x5 (by decide)).trans
        ((hrt8 .x5 (by decide)).trans ((hrt7 .x5 (by decide)).trans ((hrt6 .x5 (by decide)).trans
          ((hrt5 .x5 (by decide)).trans ((hrt4 .x5 (by decide)).trans ((hrt3 .x5 (by decide)).trans
            ((hrt2 .x5 (by decide)).trans ((hrt1 .x5).trans hx5))))))))))))))
  obtain ⟨t16, rt16, hpct16, hmt16, hx5_16, hrt16⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpct15)
      hpct15 (by decide) hx5_t15 (by decide)
  obtain ⟨t17, rt17, hpct17, hmt17, hrt17⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpct16) hpct16
      (pcAt_jl base (by omega) (by decide) (by decide))
  set zm := rdW sInit (pz + 8 * m)
  set ym := rdW sInit (py + 8 * m)
  set auv := BitVec.ofNat 64 au
  set bv := BitVec.ofNat 64 borrow
  have hm14 : t14.mem = s.mem :=
    hmt14.trans (hmt13.trans (hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans
      (hmt7.trans (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))))))))))
  have hzm_eq : t4.getReg .x29 = zm := by
    rw [hx29_4, show rdW t3 (pz + 8 * m) = rdW s (pz + 8 * m) by unfold rdW MachineState.getMem; rw [hmt3, hmt2, hmt1]]
    exact hzm
  have hym_eq : t8.getReg .x29 = ym := by
    rw [hx29_8, show rdW t7 (py + 8 * m) = rdW s (py + 8 * m) by
      unfold rdW MachineState.getMem; rw [hmt7, hmt6, hmt5, hmt4, hmt3, hmt2, hmt1]]
    exact hym
  have hplo : t5.getReg .x30 = auv * zm := by
    rw [hx30_5, hrt4 .x13 (by decide), hrt3 .x13 (by decide), hrt2 .x13 (by decide), hrt1 .x13, hx13, hzm_eq]
  have hphi : t6.getReg .x31 = rv64_mulhu auv zm := by
    rw [hx31_6, hrt5 .x13 (by decide), hrt4 .x13 (by decide), hrt3 .x13 (by decide),
        hrt2 .x13 (by decide), hrt1 .x13, hx13, hrt5 .x29 (by decide), hzm_eq]
  have hx6_t8 : t8.getReg .x6 = bv :=
    (hrt8 .x6 (by decide)).trans ((hrt7 .x6 (by decide)).trans ((hrt6 .x6 (by decide)).trans
      ((hrt5 .x6 (by decide)).trans ((hrt4 .x6 (by decide)).trans ((hrt3 .x6 (by decide)).trans
        ((hrt2 .x6 (by decide)).trans ((hrt1 .x6).trans hx6)))))))
  have ht1v : t9.getReg .x30 = auv * zm + bv := by
    rw [hx30_9, hrt8 .x30 (by decide), hrt7 .x30 (by decide), hrt6 .x30 (by decide), hplo, hx6_t8]
  set c1 : Nat := if (auv * zm + bv).toNat < borrow then 1 else 0
  have hc1v : t10.getReg .x6 = BitVec.ofNat 64 c1 := by
    rw [hx6_10, ht1v, hrt9 .x6 (by decide), hx6_t8]
    simp only [BitVec.ult, decide_eq_true_eq]
    have hbv : bv.toNat = borrow := bv64_toNat_eq (by omega)
    rw [hbv]; dsimp only [c1]; split_ifs <;> rfl
  set b2 : Nat := if ym.toNat < (auv * zm + bv).toNat then 1 else 0
  have hb2v : t12.getReg .x6 = BitVec.ofNat 64 b2 := by
    rw [hx6_12, hrt11 .x29 (by decide), hrt10 .x29 (by decide), hrt9 .x29 (by decide), hym_eq,
        hrt11 .x30 (by decide), hrt10 .x30 (by decide), ht1v]
    simp only [BitVec.ult, decide_eq_true_eq]
    dsimp only [b2]; split_ifs <;> rfl
  have hdiffv : t13.getReg .x30 = ym - (auv * zm + bv) := by
    rw [hx30_13, hrt12 .x29 (by decide), hrt11 .x29 (by decide), hrt10 .x29 (by decide),
        hrt9 .x29 (by decide), hym_eq, hrt12 .x30 (by decide), hrt11 .x30 (by decide),
        hrt10 .x30 (by decide), ht1v]
  set borrow' : Nat := (rv64_mulhu auv zm).toNat + c1 + b2
  have hcomb := rv64_mul_mulhu_combine auv zm
  rw [bv64_toNat_eq (by omega)] at hcomb
  have heq1 := add_carry_eq (auv * zm) bv
  have heq2 := sub_borrow_eq ym (auv * zm + bv)
  rw [bv64_toNat_eq (by omega)] at heq1
  have hstep_eq : (ym - (auv * zm + bv)).toNat + au * zm.toNat + borrow = ym.toNat + borrow' * 2 ^ 64 := by
    dsimp only [borrow', c1, b2]; linarith
  have hborrow'_le : borrow' ≤ au := by
    have hzm_lt := zm.isLt; have hdiff_lt := (ym - (auv * zm + bv)).isLt
    have : borrow' * 2 ^ 64 < (au + 1) * 2 ^ 64 := by nlinarith
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right this)
  have hx6_14v : t14.getReg .x6 = BitVec.ofNat 64 borrow' := by
    rw [hx6_14, hrt13 .x31 (by decide), hrt12 .x31 (by decide), hx31_11,
        hrt10 .x31 (by decide), hrt9 .x31 (by decide), hrt8 .x31 (by decide), hrt7 .x31 (by decide),
        hphi, hc1v, hrt13 .x6 (by decide), hb2v,
        show rv64_mulhu auv zm = BitVec.ofNat 64 (rv64_mulhu auv zm).toNat from
          BitVec.eq_of_toNat_eq (bv64_toNat_eq (rv64_mulhu auv zm).isLt).symm,
        bv64_add, bv64_add]
  have hmem : MemOnlyIn s t17 py (py + 8 * L) := fun a ha hd => by
    rw [show rdW t17 a = rdW t15 a by unfold rdW MachineState.getMem; rw [hmt17, hmt16],
        hfr15 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm14]
  have hrun := GuardedRunsLe.of_exact
    ((((((((((((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14).thenDo rt15).thenDo rt16).thenDo rt17)
  refine ⟨t17, borrow', hrun.mono (by omega) (by omega), hpct17,
    fun r h5 h6 h7 h28 h29 h30 h31 =>
      (hrt17 r).trans ((hrt16 r h5).trans ((hrt15 r).trans ((hrt14 r h6).trans ((hrt13 r h30).trans
        ((hrt12 r h6).trans ((hrt11 r h31).trans ((hrt10 r h6).trans ((hrt9 r h30).trans
          ((hrt8 r h29).trans ((hrt7 r h28).trans ((hrt6 r h31).trans ((hrt5 r h30).trans
            ((hrt4 r h29).trans ((hrt3 r h28).trans ((hrt2 r h7).trans (hrt1 r)))))))))))))))),
    hmem, (hrt17 .x5).trans hx5_16,
    (hrt17 .x6).trans ((hrt16 .x6 (by decide)).trans ((hrt15 .x6).trans hx6_14v)), hborrow'_le, ?_,
    fun j hj1 hj2 => by
      rw [show rdW t17 (py + 8 * j) = rdW t15 (py + 8 * j) by unfold rdW MachineState.getMem; rw [hmt17, hmt16],
          hfr15 (py + 8 * j) (by have := hpy.lt_pow64; omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hm14]⟩
  have hlow_eq : getU t17 py m = getU s py m :=
    getU_congr fun j hj => by
      rw [show rdW t17 (py + 8 * j) = rdW t15 (py + 8 * j) by unfold rdW MachineState.getMem; rw [hmt17, hmt16],
          hfr15 (py + 8 * j) (by have := hpy.lt_pow64; omega) (by omega)]
      unfold rdW MachineState.getMem; rw [hm14]
  have htop_eq : rdW t17 (py + 8 * m) = ym - (auv * zm + bv) := by
    rw [show rdW t17 (py + 8 * m) = rdW t15 (py + 8 * m) by unfold rdW MachineState.getMem; rw [hmt17, hmt16],
        hwr15, hrt14 .x30 (by decide), hdiffv]
  rw [getU_succ, hlow_eq, htop_eq, getU_succ sInit py m, getU_succ sInit pz m,
      show 64 * (m + 1) = 64 * m + 64 by omega, Nat.pow_add]
  have hmul_step := congrArg (· * 2 ^ (64 * m)) hstep_eq
  dsimp only [zm, ym] at hmul_step
  linarith

/-- Master relocatable theorem for `biSubMulSmallCode` (20 instrs). -/
theorem biSubMulSmall_spec {regions : MemoryRegions} {image : Image}
    {base py pz L au ret : Nat} {s : State}
    (hslice : SliceAt image base biSubMulSmallCode)
    (hpy : BufOk regions image py L true) (hpz : BufOk regions image pz L false)
    (hdisj : py + 8 * L ≤ pz ∨ pz + 8 * L ≤ py)
    (hL : L < 2 ^ 61) (hau : au < 2 ^ 32) (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 py) (hx11 : s.getReg .x11 = BitVec.ofNat 64 pz)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L) (hx13 : s.getReg .x13 = BitVec.ofNat 64 au) :
    ∃ (s' : State) (borrow : Nat),
      GuardedRunsLe regions image s s' (4 + 17 * L) (4 + 19 * L) ∧
      s'.pc = pcAt ret ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      MemOnlyIn s s' py (py + 8 * L) ∧
      borrow ≤ au ∧
      getU s' py L + au * getU s pz L = getU s py L + borrow * 2 ^ (64 * L) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  rw [sext12_zero] at hx5_1 hx6_2
  have hm2_eq : s2.mem = s.mem := hm2.trans hm1
  let Inv : Nat → State → Prop := fun m st =>
    ∃ borrow, borrow ≤ au ∧
      st.pc = pcAt (base + 2) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → st.getReg r = s.getReg r) ∧
      st.getReg .x5 = BitVec.ofNat 64 m ∧ st.getReg .x6 = BitVec.ofNat 64 borrow ∧
      getU st py m + au * getU s pz m = getU s py m + borrow * 2 ^ (64 * m) ∧
      (∀ j, m ≤ j → j < L → rdW st (py + 8 * j) = rdW s (py + 8 * j)) ∧
      (∀ j, j < L → rdW st (pz + 8 * j) = rdW s (pz + 8 * j))
  have h0 : Inv 0 s2 := ⟨0, Nat.zero_le _, hpc2,
    fun r h5 h6 _ _ _ _ _ => (hr2 r h6).trans (hr1 r h5),
    (hr2 .x5 (by decide)).trans hx5_1, hx6_2,
    by rw [getU_zero, getU_zero, getU_zero]; ring,
    fun _ _ _ => by unfold rdW MachineState.getMem; rw [hm2_eq],
    fun _ _ => by unfold rdW MachineState.getMem; rw [hm2_eq]⟩
  have hstep : ∀ m st, m < L → Inv m st →
      ∃ st', GuardedRunsLe regions image st st' 17 19 ∧
        MemOnlyIn st st' py (py + 8 * L) ∧ Inv (m + 1) st' := by
    intro m st hm ⟨borrow, hb, hpc_m, hreg_m, hx5_m, hx6_m, hacc_m, hpy_m, hpz_m⟩
    obtain ⟨st', borrow', rt', hpct', hreg', hmem', hx5', hx6', hb', hacc', hpy'⟩ :=
      biSubMulSmall_body hslice hpy hpz hdisj hL hau hm hb hpc_m hx5_m hx6_m
        ((hreg_m .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx10)
        ((hreg_m .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
        ((hreg_m .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx12)
        ((hreg_m .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx13)
        hacc_m (hpy_m m le_rfl hm) (hpz_m m hm)
    exact ⟨st', rt', hmem', borrow', hb', hpct',
      fun r h5 h6 h7 h28 h29 h30 h31 => (hreg' r h5 h6 h7 h28 h29 h30 h31).trans (hreg_m r h5 h6 h7 h28 h29 h30 h31),
      hx5', hx6', hacc',
      fun j hj1 hj2 => (hpy' j (by omega) hj2).trans (hpy_m j (by omega) hj2),
      fun j hj => (hmem' (pz + 8 * j) (by have := hpz.lt_pow64; omega) (by omega)).trans (hpz_m j hj)⟩
  obtain ⟨sf, rloop, hmem_l, borrow, hb, hpcf, hregf, hx5f, _, haccf, _, _⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b py (py + 8 * L))
      (fun st => MemOnlyIn.refl st py (py + 8 * L)) (fun _ _ _ => MemOnlyIn.trans) L hstep h0
  have hge : (sf.getReg .x12).toNat ≤ (sf.getReg .x5).toNat := by
    rw [hx5f, hregf .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx12]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpcf) hpcf hge
      (pcAt_br base (by omega) (by decide) (by decide))
  obtain ⟨e2, re2, hpce2, hme2, hre2⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpce1) hpce1
      ((hre1 .x1).trans ((hregf .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra)) hret
  have hrun := ((GuardedRunsLe.of_exact (r1.thenDo r2)).thenDo rloop).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  refine ⟨e2, borrow, hrun.mono (by omega) (by omega), hpce2,
    fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hre2 r).trans ((hre1 r).trans (hregf r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2)),
    ((MemOnlyIn.of_mem_eq hm2_eq _ _).trans hmem_l).trans (MemOnlyIn.of_mem_eq (hme2.trans hme1) _ _),
    hb, ?_⟩
  rw [show getU e2 py L = getU sf py L from getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hme2, hme1]]
  exact haccf

/-- Exact modular congruence relating `getU` and `getS` modulo `2^(64*L)`. -/
theorem getS_modEq_getU (s : State) (ptr L : Nat) :
    (getS s ptr L : Int) % (2 ^ (64 * L) : Int) = ((getU s ptr L : Nat) : Int) := by
  unfold getS
  have hlt := getU_lt s ptr L
  by_cases h : getU s ptr L < 2 ^ (64 * L - 1)
  · simp only [h, ↓reduceIte]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  · simp only [h, ↓reduceIte]
    have hpow : ((2 ^ (64 * L) : Nat) : Int) = (2 ^ (64 * L) : Int) := by push_cast; rfl
    rw [hpow, Int.sub_emod_right]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

/-- If `getU s' py L ≡ val (mod 2^(64*L))` and `|val| < 2^(64*L - 1)`, then `getS s' py L = val`. -/
theorem getS_eq_of_modEq {s : State} {py L : Nat} {val : Int} (hL : 0 < L)
    (hmod : ((getU s py L : Nat) : Int) % (2 ^ (64 * L) : Int) = val % (2 ^ (64 * L) : Int))
    (hlo : -(2 ^ (64 * L - 1) : Int) ≤ val) (hhi : val < (2 ^ (64 * L - 1) : Int)) :
    getS s py L = val := by
  have hpow : (2 ^ (64 * L) : Int) = 2 * (2 ^ (64 * L - 1) : Int) := by
    have h64 : 64 * L = (64 * L - 1) + 1 := by omega
    conv_lhs => rw [h64, pow_succ]
    ring
  have hpow_nat : ((2 ^ (64 * L) : Nat) : Int) = (2 ^ (64 * L) : Int) := by push_cast; rfl
  have hlt := getU_lt s py L
  have hu_mod : ((getU s py L : Nat) : Int) % (2 ^ (64 * L) : Int) = (getU s py L : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  rw [hu_mod] at hmod
  unfold getS
  by_cases hv : 0 ≤ val
  · have hvm : val % (2 ^ (64 * L) : Int) = val := Int.emod_eq_of_lt hv (by linarith)
    rw [hvm] at hmod
    have hlt_half : getU s py L < 2 ^ (64 * L - 1) := by
      have : (getU s py L : Int) < (2 ^ (64 * L - 1) : Int) := by linarith
      exact_mod_cast this
    simp only [hlt_half, ↓reduceIte]; exact hmod
  · push Not at hv
    have hvm : val % (2 ^ (64 * L) : Int) = val + (2 ^ (64 * L) : Int) := by
      have h1 : (val + (2 ^ (64 * L) : Int)) % (2 ^ (64 * L) : Int) = val + (2 ^ (64 * L) : Int) :=
        Int.emod_eq_of_lt (by linarith) (by linarith)
      rw [Int.add_emod_right] at h1; exact h1
    rw [hvm] at hmod
    have hge_half : ¬(getU s py L < 2 ^ (64 * L - 1)) := by
      intro hlt_half
      have : (getU s py L : Int) < (2 ^ (64 * L - 1) : Int) := by exact_mod_cast hlt_half
      linarith
    simp only [hge_half, ↓reduceIte]; rw [hpow_nat]; linarith

end Compressor.Dual
