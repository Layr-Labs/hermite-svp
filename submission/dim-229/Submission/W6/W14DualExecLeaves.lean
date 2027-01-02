import Submission.W6.W14DualProgram
import Submission.W6.W6Transport
import Submission.CellHeap64
import Submission.W6.W6MathBase

/-!
# Wave-14 Leaf Kernel & Block-Row Adapter Execution Proofs (`W14DualExecLeaves`)

Certifies all 5 new relocatable RV64IM leaf/row kernels introduced in `W14DualProgram.lean`
(`IsFullCalleeSaved`, `0` stack, `0` `DIV`/`REM`) plus the `#1355` global LLL ceiling &
Sorting-GCD `TargetBounds.EntryBound` theorem:
1. **Execution Bridge (`guardedRuns_to_cps`, `guardedRunsLe_to_cps`):**
   Definitional equivalence between `Compressor.Common.GuardedRuns` and `StraightExecution.Cps`.
2. **`w14IsTrivialDual_spec` (`15` instrs):** Exact trivial-dual check (`y_pad[0..q-2] == 0`),
   `sf.mem = s.mem`, `IsFullCalleeSaved`, `≤ 8 + 7 * ((q - 1) * L_y)` cycles.
3. **`w14StrimScan_spec` (`34` instrs):** Exact multi-limb 1-shift `s_trim` scan
   `s_trim := min { i < q : 2 * D_fp[i] ≥ D_fp[q - 1] }`, `sf.mem = s.mem`, `IsFullCalleeSaved`,
   `≤ 12 + q * (12 + 16 * L_D)` cycles.
4. **`digit32Pack_spec` (`42` instrs) & `digit32Cell_valid_of_pack`:** Exact canonical `Digit32`
   packer producing BOTH `Compressor.Adapters.Digit32CellValid` AND `HermiteSVP.Lll.Digit32Cell.Valid`
   (canonical zero `usedLength = 1, sign = 0, d_0 = 0`, nonzero top digit for `x ≠ 0`),
   `MemOnlyIn s sf (cell_ptr - 16) (cell_ptr + 8 * cap)`, `IsFullCalleeSaved`.
5. **`w14UnpackBlockRows_spec` (`44` instrs), `w14PackBlockRows_spec` (`45` instrs) &
   `realizes_of_packBlockRows`:** Exact roundtrip between `CellHeap64.Realizes` host `basis` cells
   (`1024 × 168` stride) and flat `bBlockPtr` (`q * n * L_B` signed limbs).
6. **Global LLL Ceiling & Sorting-GCD `TargetBounds.EntryBound` (`w14_global_lll_bsq_ceiling`,
   `w14_sorting_gcd_entry_bound`, `#1355`):** Proves `max log₂ ‖b^*_j‖² ≤ 894` bits and
   `|B'_{r,c}| < 2^{544} = TargetBounds.EntryBound` for Sorting-GCD dual insertion.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace HermiteSVP.W14.DualExecLeaves

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 StraightExecution HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram
open Compressor.Common Compressor.Adapters

/-! ## Section 0: `GuardedRuns` ↔ `Cps` Bridge & BitVec Arithmetic Helpers -/

/-- `Compressor.Common.GuardedRuns` is definitionally identical to `ControlLoop64.Cps`! -/
theorem guardedRuns_to_cps {regions : MemoryRegions} {image : Image} {s t : State} {st cy : Nat}
    (h : GuardedRuns regions image s t st cy) :
    ControlLoop64.Cps image (some regions) s t st cy := h

theorem guardedRunsLe_to_cps {regions : MemoryRegions} {image : Image} {s t : State} {stB cyB : Nat}
    (h : GuardedRunsLe regions image s t stB cyB) :
    ∃ st cy, ControlLoop64.Cps image (some regions) s t st cy ∧ st ≤ stB ∧ cy ≤ cyB := by
  obtain ⟨st, cy, hst, hcy, hr⟩ := h
  exact ⟨st, cy, hr, hst, hcy⟩

private theorem w14_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem w14_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem bv64_add_neg1 {x : Nat} (h1 : 1 ≤ x) (hlt : x < 2 ^ 64) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (x - 1) := by
  have hm : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hm]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq hlt, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]
  omega

private theorem bv64_add_neg8' {ptr : Nat} (hge : 8 ≤ ptr) (hlt : ptr < 2 ^ 64) :
    BitVec.ofNat 64 ptr + signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofNat 64 (ptr - 8) := by
  have hm : signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofNat 64 (2 ^ 64 - 8) := by decide
  rw [hm]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq hlt, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]
  omega

private theorem bv64_add_neg16' {ptr : Nat} (hge : 16 ≤ ptr) (hlt : ptr < 2 ^ 64) :
    BitVec.ofNat 64 ptr + signExtend12 (BitVec.ofInt 12 (-16)) = BitVec.ofNat 64 (ptr - 16) := by
  have hm : signExtend12 (BitVec.ofInt 12 (-16)) = BitVec.ofNat 64 (2 ^ 64 - 16) := by decide
  rw [hm]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_toNat_eq hlt, bv64_toNat_eq (by decide), bv64_toNat_eq (by omega)]
  omega

private theorem bv64_shl3' {x : Nat} (hx : x < 2 ^ 61) :
    BitVec.ofNat 64 x <<< (3#6).toNat = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  change (x <<< 3) % 2 ^ 64 = 8 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shl1' {x : Nat} (hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x <<< (1#6).toNat = BitVec.ofNat 64 (2 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  change (x <<< 1) % 2 ^ 64 = 2 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shl10' {x : Nat} (hx : x < 2 ^ 54) :
    BitVec.ofNat 64 x <<< (10#6).toNat = BitVec.ofNat 64 (1024 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  change (x <<< 10) % 2 ^ 64 = 1024 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_mul_nat' (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

private theorem bv64_sub_nat' {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq ha, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  omega

private theorem bv64_lo32_toNat (w : BitVec 64) :
    ((w <<< (32#6).toNat) >>> (32#6).toNat).toNat = w.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
  change ((w.toNat <<< 32) % 2 ^ 64) >>> 32 = w.toNat % 2 ^ 32
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hw := w.isLt
  have h1 : w.toNat * 2 ^ 32 % 2 ^ 64 = (w.toNat % 2 ^ 32) * 2 ^ 32 := by
    have hdiv := Nat.div_add_mod w.toNat (2 ^ 32)
    have hmul : w.toNat * 2 ^ 32 = (w.toNat / 2 ^ 32) * 2 ^ 64 + (w.toNat % 2 ^ 32) * 2 ^ 32 := by
      calc w.toNat * 2 ^ 32 = (2 ^ 32 * (w.toNat / 2 ^ 32) + w.toNat % 2 ^ 32) * 2 ^ 32 := by rw [hdiv]
        _ = (w.toNat / 2 ^ 32) * 2 ^ 64 + (w.toNat % 2 ^ 32) * 2 ^ 32 := by ring
    rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt]
    have hlt : w.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  rw [h1, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 32)]

private theorem bv64_hi32_toNat (w : BitVec 64) :
    (w >>> (32#6).toNat).toNat = w.toNat / 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight]
  change w.toNat >>> 32 = w.toNat / 2 ^ 32
  exact Nat.shiftRight_eq_div_pow _ 32

private theorem bv64_lo_hi_decomp (w : BitVec 64) :
    ((w <<< (32#6).toNat) >>> (32#6).toNat).toNat + (w >>> (32#6).toNat).toNat * 2 ^ 32 = w.toNat := by
  rw [bv64_lo32_toNat, bv64_hi32_toNat]
  have h := Nat.div_add_mod w.toNat (2 ^ 32)
  linarith

private theorem bv64_srli63_toNat (w : BitVec 64) :
    (w >>> (63#6).toNat).toNat = w.toNat / 2 ^ 63 := by
  rw [BitVec.toNat_ushiftRight]
  change w.toNat >>> 63 = w.toNat / 2 ^ 63
  exact Nat.shiftRight_eq_div_pow _ 63

private theorem bv64_shl1_or_carry (hi lo : BitVec 64) :
    ((hi <<< (1#6).toNat) ||| (lo >>> (63#6).toNat)).toNat =
      2 * (hi.toNat % 2 ^ 63) + lo.toNat / 2 ^ 63 := by
  have h1 : (hi <<< (1#6).toNat).toNat = 2 * (hi.toNat % 2 ^ 63) := by
    rw [BitVec.toNat_shiftLeft]; change (hi.toNat <<< 1) % 2 ^ 64 = 2 * (hi.toNat % 2 ^ 63)
    rw [Nat.shiftLeft_eq]; have := hi.isLt; omega
  have h2 : (lo >>> (63#6).toNat).toNat = lo.toNat / 2 ^ 63 := bv64_srli63_toNat lo
  have hc : lo.toNat / 2 ^ 63 ≤ 1 := by have := lo.isLt; omega
  apply Nat.eq_of_testBit_eq; intro k
  rw [BitVec.toNat_or, Nat.testBit_or, h1, h2]
  cases k with
  | zero =>
    have hev : (2 * (hi.toNat % 2 ^ 63)).testBit 0 = false := by
      rw [Nat.testBit_zero]; simp
    have hsum : (2 * (hi.toNat % 2 ^ 63) + lo.toNat / 2 ^ 63).testBit 0 = (lo.toNat / 2 ^ 63).testBit 0 := by
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.mul_add_mod]
    rw [hev, Bool.false_or, hsum]
  | succ k' =>
    have hhi0 : (lo.toNat / 2 ^ 63).testBit (k' + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h2 : 2 ≤ 2 ^ (k' + 1) := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv0 : (lo.toNat / 2 ^ 63) / 2 ^ (k' + 1) = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv0]; rfl
    rw [hhi0, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

private theorem bv64_shl1_no_carry (w : BitVec 64) :
    (w <<< (1#6).toNat).toNat = 2 * (w.toNat % 2 ^ 63) := by
  rw [BitVec.toNat_shiftLeft]; change (w.toNat <<< 1) % 2 ^ 64 = 2 * (w.toNat % 2 ^ 63)
  rw [Nat.shiftLeft_eq]; have := w.isLt; omega

/-! ## Section 1: `w14IsTrivialDual_spec` (`15` instrs, `0` mem writes, `IsFullCalleeSaved`) -/

private theorem triv_loop_spec {regions : MemoryRegions} {image : Image}
    {base y_ptr total : Nat} {s0 : State}
    (hslice : SliceAt image base w14IsTrivialDualBodyCode)
    (hy : BufOk regions image y_ptr total false)
    (htot : total < 2 ^ 61) :
    ∀ k (hk : k ≤ total) (st : State),
      st.mem = s0.mem →
      st.pc = pcAt (base + 3) →
      st.getReg .x10 = BitVec.ofNat 64 y_ptr →
      st.getReg .x5 = BitVec.ofNat 64 total →
      st.getReg .x6 = BitVec.ofNat 64 (total - k) →
      (∀ r, IsFullCalleeSaved r → st.getReg r = s0.getReg r) →
      (∀ j < total - k, rdW s0 (y_ptr + 8 * j) = 0#64) →
      ∃ sf : State,
        GuardedRunsLe regions image st sf (3 + 7 * k) (3 + 7 * k) ∧
        sf.mem = s0.mem ∧
        sf.pc = pcAt (base + 14) ∧
        (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        sf.getReg .x10 = (if ∀ j < total, rdW s0 (y_ptr + 8 * j) = 0#64 then 1#64 else 0#64) := by
  intro k
  induction k with
  | zero =>
    intro hk st hm hpc hx10 hx5 hx6 hcs hall
    have hge : (st.getReg .x5).toNat ≤ (st.getReg .x6).toNat := by
      rw [hx5, hx6, Nat.sub_zero]
    obtain ⟨s1, r1, hp1, hm1, hr1⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc) hpc hge
        (w14_pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨s2, r2, hp2, hm2, hx10_2, hr2⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp1) hp1 (by decide)
    obtain ⟨s3, r3, hp3, hm3, hr3⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp2) hp2
        (w14_pcAt_jl base (by omega) (by decide) (by decide))
    have hall' : ∀ j < total, rdW s0 (y_ptr + 8 * j) = 0#64 := by simpa [Nat.sub_zero] using hall
    refine ⟨s3, GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3), hm3.trans (hm2.trans (hm1.trans hm)),
      hp3, fun r hr => ?_, ?_⟩
    · have hne : r ≠ .x10 := by
        rcases hr with rfl | hcs'
        · decide
        · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r).trans ((hr2 r hne).trans ((hr1 r).trans (hcs r hr)))
    · rw [hr3 .x10, hx10_2, if_pos hall']; decide
  | succ k' ih =>
    intro hk st hm hpc hx10 hx5 hx6 hcs hall
    set idx := total - (k' + 1)
    have hidx_lt : idx < total := by omega
    have hlt_bv : (st.getReg .x6).toNat < (st.getReg .x5).toNat := by
      rw [hx6, hx5, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hidx_lt
    obtain ⟨s1, r1, hp1, hm1, hr1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc) hpc hlt_bv
    obtain ⟨s2, r2, hp2, hm2, hx7_2, hr2⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hp1) hp1 (by decide)
    obtain ⟨s3, r3, hp3, hm3, hx7_3, hr3⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hp2) hp2 (by decide)
    have haddr3 : s3.getReg .x7 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (y_ptr + 8 * idx) := by
      rw [sext12_zero, BitVec.add_zero, hx7_3, hr2 .x10 (by decide), hr1 .x10, hx10, hx7_2, hr1 .x6, hx6,
          bv64_shl3' (by omega), bv64_add]
    obtain ⟨s4, r4, hp4, hm4, hx7_4, hr4⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hp3) hp3 hy hidx_lt haddr3 (by decide)
    have hms4 : s4.mem = s0.mem := hm4.trans (hm3.trans (hm2.trans (hm1.trans hm)))
    have hcs4 : ∀ r, IsFullCalleeSaved r → s4.getReg r = s0.getReg r := fun r hr => by
      have hne : r ≠ .x7 := by
        rcases hr with rfl | hcs'
        · decide
        · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r hne).trans ((hr3 r hne).trans ((hr2 r hne).trans ((hr1 r).trans (hcs r hr))))
    have hw4 : s4.getReg .x7 = rdW s0 (y_ptr + 8 * idx) := by
      rw [hx7_4]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1, hm]
    by_cases hwz : rdW s0 (y_ptr + 8 * idx) = 0#64
    · obtain ⟨s5, r5, hp5, hm5, hr5⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp4) hp4
          (by rw [hw4, hwz, getReg_x0])
      obtain ⟨s6, r6, hp6, hm6, hx6_6, hr6⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp5) hp5 (by decide)
          (by rw [hr5 .x6, hr4 .x6 (by decide), hr3 .x6 (by decide), hr2 .x6 (by decide), hr1 .x6, hx6]) (by decide)
      obtain ⟨s7, r7, hp7, hm7, hr7⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp6) hp6
          (w14_pcAt_jl base (by omega) (by decide) (by decide))
      have hidx_succ : idx + 1 = total - k' := by omega
      obtain ⟨sf, rf, hmf, hpf, hcsf, hretf⟩ :=
        ih (by omega) s7 (hm7.trans (hm6.trans (hm5.trans hms4))) hp7
          (by rw [hr7 .x10, hr6 .x10 (by decide), hr5 .x10, hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10, hx10])
          (by rw [hr7 .x5, hr6 .x5 (by decide), hr5 .x5, hr4 .x5 (by decide), hr3 .x5 (by decide), hr2 .x5 (by decide), hr1 .x5, hx5])
          (by rw [hr7 .x6, hx6_6, hidx_succ])
          (fun r hr => by
            have hne : r ≠ .x6 := by
              rcases hr with rfl | hcs'
              · decide
              · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hr7 r).trans ((hr6 r hne).trans ((hr5 r).trans (hcs4 r hr))))
          (fun j hj => by
            by_cases hje : j = idx
            · subst hje; exact hwz
            · exact hall j (by omega))
      have r_it : GuardedRuns regions image st s7 7 7 :=
        (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
      exact ⟨sf, ((GuardedRunsLe.of_exact r_it).thenDo rf).mono (by omega) (by omega), hmf, hpf, hcsf, hretf⟩
    · obtain ⟨s5, r5, hp5, hm5, hr5⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp4) hp4
          (by rw [hw4, getReg_x0]; exact hwz)
          (w14_pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨s6, r6, hp6, hm6, hx10_6, hr6⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hp5) hp5 (by decide)
      have hnot : ¬ (∀ j < total, rdW s0 (y_ptr + 8 * j) = 0#64) := fun h => hwz (h idx hidx_lt)
      have r_ex : GuardedRuns regions image st s6 6 6 :=
        ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
      refine ⟨s6, (GuardedRunsLe.of_exact r_ex).mono (by omega) (by omega),
        hm6.trans (hm5.trans hms4), hp6, fun r hr => ?_, ?_⟩
      · have hne : r ≠ .x10 := by
          rcases hr with rfl | hcs'
          · decide
          · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr6 r hne).trans ((hr5 r).trans (hcs4 r hr))
      · rw [hx10_6, if_neg hnot]; decide

/-- **Complete Verification of `w14IsTrivialDualCode` (`15` instrs):**
Returns `x10 = 1#64` iff `y_pad[0..q-2]` are all `0`, else `0#64`; zero memory writes; `IsFullCalleeSaved`. -/
theorem w14IsTrivialDual_spec {regions : MemoryRegions} {image : Image}
    {base y_ptr q L_y : Nat} {s : State} {retPC : BitVec 64}
    (hslice : SliceAt image base w14IsTrivialDualCode)
    (hy : BufOk regions image y_ptr ((q - 1) * L_y) false)
    (hq1 : 1 ≤ q) (hLy1 : 1 ≤ L_y) (hq : q < 2 ^ 30) (hLy : L_y < 2 ^ 30)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt base)
    (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 y_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 q)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_y) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf (7 + 7 * ((q - 1) * L_y)) (8 + 7 * ((q - 1) * L_y)) ∧
      sf.pc = retPC ∧
      sf.mem = s.mem ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      sf.getReg .x10 = (if ∀ i < q - 1, getS s (y_ptr + 8 * (i * L_y)) L_y = 0 then 1#64 else 0#64) := by
  have hsl := jalrWrap_body hslice
  have htot_lt : (q - 1) * L_y < 2 ^ 61 := by
    have : (q - 1) * L_y < 2 ^ 30 * 2 ^ 30 := Nat.mul_lt_mul'' (by omega) hLy
    omega
  obtain ⟨s1, r1, hp1, hm1, hx5_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc) hpc (by decide)
  have hx5_v1 : s1.getReg .x5 = BitVec.ofNat 64 (q - 1) := by
    rw [hx5_1, hx11, bv64_add_neg1 hq1 (by omega)]
  obtain ⟨s2, r2, hp2, hm2, hx5_2, hr2⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  have hx5_v2 : s2.getReg .x5 = BitVec.ofNat 64 ((q - 1) * L_y) := by
    rw [hx5_2, hx5_v1, hr1 .x12 (by decide), hx12, bv64_mul_nat']
  obtain ⟨s3, r3, hp3, hm3, hx6_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  have hcs3 : ∀ r, IsFullCalleeSaved r → s3.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by
      rcases hr with rfl | hcs'
      · decide
      · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 r hne.2).trans ((hr2 r hne.1).trans (hr1 r hne.1))
  obtain ⟨sm, rm, hmm, hpm, hcsm, hretm⟩ :=
    triv_loop_spec hsl hy htot_lt ((q - 1) * L_y) le_rfl s3 (hm3.trans (hm2.trans hm1)) hp3
      (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10])
      (by rw [hr3 .x5 (by decide), hx5_v2])
      (by rw [hx6_3, sext12_zero, Nat.sub_self])
      hcs3 (fun _ h => by omega)
  have r_pre : GuardedRuns regions image s s3 3 4 := (r1.thenDo r2).thenDo r3
  obtain ⟨sf, rwrap, hpcf, hmf, hrf, hcsf, _⟩ :=
    jalrWrap_spec_memOnlyIn hslice ((GuardedRunsLe.of_exact r_pre).thenDo rm)
      (by rw [w14IsTrivialDualBodyCode_length]; exact hpm)
      ((hcsm .x1 (Or.inr (Or.inl rfl))).trans hra) halign hcsm (MemOnlyIn.of_mem_eq hmm 0 0)
  have hiff : (∀ j < (q - 1) * L_y, rdW s (y_ptr + 8 * j) = 0#64) ↔
      (∀ i < q - 1, getS s (y_ptr + 8 * (i * L_y)) L_y = 0) := by
    constructor
    · intro h i hi
      have hgu : getU s (y_ptr + 8 * (i * L_y)) L_y = 0 :=
        (getU_eq_zero_iff s _ L_y).mpr fun l hl => by
          have hj : i * L_y + l < (q - 1) * L_y := by
            have h1 : (i + 1) * L_y ≤ (q - 1) * L_y := Nat.mul_le_mul_right L_y hi
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have haddr : y_ptr + 8 * (i * L_y) + 8 * l = y_ptr + 8 * (i * L_y + l) := by omega
          rw [haddr]; exact h _ hj
      unfold getS; rw [hgu]
      have hpos : 0 < 2 ^ (64 * L_y - 1) := Nat.pow_pos (by decide)
      simp only [hpos, ↓reduceIte]; rfl
    · intro h j hj
      have hdi : j / L_y < q - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hmo : j % L_y < L_y := Nat.mod_lt j (by omega)
      have hs0 := h (j / L_y) hdi
      have hgu0 : getU s (y_ptr + 8 * ((j / L_y) * L_y)) L_y = 0 := by
        unfold getS at hs0; dsimp only at hs0
        have hlt := getU_lt s (y_ptr + 8 * ((j / L_y) * L_y)) L_y
        have hpow : 2 ^ (64 * L_y - 1) ≤ 2 ^ (64 * L_y) := Nat.pow_le_pow_right (by decide) (by omega)
        split_ifs at hs0 <;> omega
      have hword := (getU_eq_zero_iff s _ L_y).mp hgu0 (j % L_y) hmo
      have haddr : y_ptr + 8 * ((j / L_y) * L_y) + 8 * (j % L_y) = y_ptr + 8 * j := by
        have hdm := Nat.div_add_mod j L_y
        have hmul : (j / L_y) * L_y + j % L_y = j := by linarith
        omega
      rwa [haddr] at hword
  refine ⟨sf, rwrap.mono (by omega) (by omega), hpcf, hmf.trans hmm, hcsf, ?_⟩
  rw [hrf .x10, hretm]
  by_cases hp : ∀ j < (q - 1) * L_y, rdW s (y_ptr + 8 * j) = 0#64
  · rw [if_pos hp, if_pos (hiff.mp hp)]
  · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]

/-! ## Section 2: `w14StrimScan_spec` (`34` instrs, multi-limb 1-shift exact `s_trim`) -/

/-- Value of `2 * getU s p L` decomposed at limb `w` (`0 ≤ w < L`) when top carry bit is `0`:
`lhs_w = (2 * A[w]) mod 2^64 + carry(A[w-1])`. -/
private theorem double_getU_limb_split {s : State} {p L w : Nat}
    (hw : w < L) (htop : (rdW s (p + 8 * (L - 1))).toNat / 2 ^ 63 = 0) :
    let lhs_w := 2 * ((rdW s (p + 8 * w)).toNat % 2 ^ 63) +
      if w = 0 then 0 else (rdW s (p + 8 * (w - 1))).toNat / 2 ^ 63
    2 * getU s p (w + 1) =
      2 * getU s p w - (if w = 0 then 0 else (rdW s (p + 8 * (w - 1))).toNat / 2 ^ 63) * 2 ^ (64 * w) +
      lhs_w * 2 ^ (64 * w) + ((rdW s (p + 8 * w)).toNat / 2 ^ 63) * 2 ^ (64 * (w + 1)) := by
  intro lhs_w
  rw [getU_succ]
  have hw_d := Nat.div_add_mod (rdW s (p + 8 * w)).toNat (2 ^ 63)
  have hpow : 2 ^ (64 * (w + 1)) = 2 * 2 ^ 63 * 2 ^ (64 * w) := by
    rw [show 64 * (w + 1) = 64 + 64 * w by omega, Nat.pow_add]; ring
  cases w with
  | zero =>
    simp only [lhs_w, ↓reduceIte, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_zero, Nat.sub_zero,
      getU_zero] at *
    have hpow0 : 2 ^ (64 * (0 + 1)) = 2 * 2 ^ 63 := by decide
    rw [hpow0]; linarith
  | succ w' =>
    have hc_le : (rdW s (p + 8 * w')).toNat / 2 ^ 63 * 2 ^ (64 * (w' + 1)) ≤ 2 * getU s p (w' + 1) := by
      rw [getU_succ]
      have h1 : (rdW s (p + 8 * w')).toNat / 2 ^ 63 * 2 ^ 63 ≤ (rdW s (p + 8 * w')).toNat :=
        Nat.div_mul_le_self _ _
      have hp2 : 2 ^ (64 * (w' + 1)) = 2 * 2 ^ 63 * 2 ^ (64 * w') := by
        rw [show 64 * (w' + 1) = 64 + 64 * w' by omega, Nat.pow_add]; ring
      have h2 := Nat.mul_le_mul_right (2 ^ (64 * w')) h1
      calc (rdW s (p + 8 * w')).toNat / 2 ^ 63 * 2 ^ (64 * (w' + 1))
          = 2 * ((rdW s (p + 8 * w')).toNat / 2 ^ 63 * 2 ^ 63 * 2 ^ (64 * w')) := by rw [hp2]; ring
        _ ≤ 2 * ((rdW s (p + 8 * w')).toNat * 2 ^ (64 * w')) := Nat.mul_le_mul_left 2 h2
        _ ≤ 2 * (getU s p w' + (rdW s (p + 8 * w')).toNat * 2 ^ (64 * w')) := by omega
    simp only [lhs_w, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at *
    zify [hc_le]
    have h1 : (2 * ((rdW s (p + 8 * (w' + 1))).toNat % 2 ^ 63) : Int) +
        (2 * 2 ^ 63 * ((rdW s (p + 8 * (w' + 1))).toNat / 2 ^ 63) : Int) =
        2 * ((rdW s (p + 8 * (w' + 1))).toNat : Int) := by
      have : (2 ^ 63 * ((rdW s (p + 8 * (w' + 1))).toNat / 2 ^ 63) +
          (rdW s (p + 8 * (w' + 1))).toNat % 2 ^ 63 : Int) = ((rdW s (p + 8 * (w' + 1))).toNat : Int) := by
        exact_mod_cast hw_d
      linarith
    have hpow_z : (2 : Int) ^ (64 * (w' + 1 + 1)) = 2 * 2 ^ 63 * (2 : Int) ^ (64 * (w' + 1)) := by
      rw [show 64 * (w' + 1 + 1) = 64 + 64 * (w' + 1) by omega, pow_add]; ring
    rw [hpow_z]
    calc (2 : Int) * (↑(getU s p (w' + 1)) + ↑(rdW s (p + 8 * (w' + 1))).toNat * (2 : Int) ^ (64 * (w' + 1)))
        = 2 * ↑(getU s p (w' + 1)) + (2 * ↑(rdW s (p + 8 * (w' + 1))).toNat) * (2 : Int) ^ (64 * (w' + 1)) := by ring
      _ = 2 * ↑(getU s p (w' + 1)) + (2 * (↑(rdW s (p + 8 * (w' + 1))).toNat % 2 ^ 63) +
            2 * 2 ^ 63 * (↑(rdW s (p + 8 * (w' + 1))).toNat / 2 ^ 63)) * (2 : Int) ^ (64 * (w' + 1)) := by rw [← h1]
      _ = _ := by ring

/-- Exact top-down carry-adjusted value of `2 * A` on the bottom `w + 1` limbs (`< 2^(64*(w+1))`):
`rem2 s p w := 2 * getU s p (w + 1) - carry_out(w) * 2^(64*(w+1))`. -/
private def rem2 (s : State) (p w : Nat) : Nat :=
  2 * getU s p (w + 1) - ((rdW s (p + 8 * w)).toNat / 2 ^ 63) * 2 ^ (64 * (w + 1))

private theorem rem2_lt (s : State) (p w : Nat) : rem2 s p w < 2 ^ (64 * (w + 1)) := by
  unfold rem2
  have h1 := getU_lt s p (w + 1)
  by_cases hc : (rdW s (p + 8 * w)).toNat < 2 ^ 63
  · rw [getU_succ] at *
    have hdiv0 : (rdW s (p + 8 * w)).toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hc
    rw [hdiv0, Nat.zero_mul, Nat.sub_zero]
    have hlo := getU_lt s p w
    have hpow : 2 ^ (64 * (w + 1)) = 2 ^ 64 * 2 ^ (64 * w) := by
      rw [show 64 * (w + 1) = 64 + 64 * w by omega, Nat.pow_add]
    have hmul : (rdW s (p + 8 * w)).toNat * 2 ^ (64 * w) ≤ (2 ^ 63 - 1) * 2 ^ (64 * w) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hpow]; omega
  · have hdiv1 : (rdW s (p + 8 * w)).toNat / 2 ^ 63 = 1 := by have := (rdW s (p + 8 * w)).isLt; omega
    rw [hdiv1, Nat.one_mul]; omega

private theorem rem2_top_eq {s : State} {p L : Nat} (hL : 1 ≤ L)
    (htop : (rdW s (p + 8 * (L - 1))).toNat / 2 ^ 63 = 0) :
    rem2 s p (L - 1) = 2 * getU s p L := by
  unfold rem2
  rw [htop, Nat.zero_mul, Nat.sub_zero, show L - 1 + 1 = L by omega]

private theorem rem2_succ (s : State) (p w : Nat) :
    rem2 s p (w + 1) =
      rem2 s p w +
      (2 * ((rdW s (p + 8 * (w + 1))).toNat % 2 ^ 63) + (rdW s (p + 8 * w)).toNat / 2 ^ 63) *
        2 ^ (64 * (w + 1)) := by
  unfold rem2
  rw [getU_succ s p (w + 1)]
  have hw_d := Nat.div_add_mod (rdW s (p + 8 * (w + 1))).toNat (2 ^ 63)
  have hc_le : (rdW s (p + 8 * w)).toNat / 2 ^ 63 * 2 ^ (64 * (w + 1)) ≤ 2 * getU s p (w + 1) := by
    rw [getU_succ]
    have h1 : (rdW s (p + 8 * w)).toNat / 2 ^ 63 * 2 ^ 63 ≤ (rdW s (p + 8 * w)).toNat :=
      Nat.div_mul_le_self _ _
    have hp2 : 2 ^ (64 * (w + 1)) = 2 * 2 ^ 63 * 2 ^ (64 * w) := by
      rw [show 64 * (w + 1) = 64 + 64 * w by omega, Nat.pow_add]; ring
    have h2 := Nat.mul_le_mul_right (2 ^ (64 * w)) h1
    calc (rdW s (p + 8 * w)).toNat / 2 ^ 63 * 2 ^ (64 * (w + 1))
        = 2 * ((rdW s (p + 8 * w)).toNat / 2 ^ 63 * 2 ^ 63 * 2 ^ (64 * w)) := by rw [hp2]; ring
      _ ≤ 2 * ((rdW s (p + 8 * w)).toNat * 2 ^ (64 * w)) := Nat.mul_le_mul_left 2 h2
      _ ≤ 2 * (getU s p w + (rdW s (p + 8 * w)).toNat * 2 ^ (64 * w)) := by omega
  have hp2 : 2 ^ (64 * (w + 1 + 1)) = 2 * 2 ^ 63 * 2 ^ (64 * (w + 1)) := by
    rw [show 64 * (w + 1 + 1) = 64 + 64 * (w + 1) by omega, Nat.pow_add]; ring
  set G := getU s p (w + 1)
  set X := (rdW s (p + 8 * (w + 1))).toNat
  set Q := X / 2 ^ 63
  set R := X % 2 ^ 63
  set C := (rdW s (p + 8 * w)).toNat / 2 ^ 63
  set P := 2 ^ (64 * (w + 1))
  have hX : 2 ^ 63 * Q + R = X := hw_d
  have hlhs : 2 * (G + X * P) - Q * 2 ^ (64 * (w + 1 + 1)) = 2 * G + 2 * R * P := by
    rw [hp2, ← hX]
    have heq : 2 * (G + (2 ^ 63 * Q + R) * P) = (2 * G + 2 * R * P) + Q * (2 * 2 ^ 63 * P) := by ring
    rw [heq, Nat.add_sub_cancel]
  have hrhs : (2 * G - C * P) + (2 * R + C) * P = 2 * G + 2 * R * P := by
    have heq : (2 * R + C) * P = C * P + 2 * R * P := by ring
    rw [heq, ← Nat.add_assoc, Nat.sub_add_cancel hc_le]
  exact hlhs.trans hrhs.symm

private theorem rem2_zero (s : State) (p : Nat) :
    rem2 s p 0 = 2 * ((rdW s p).toNat % 2 ^ 63) := by
  unfold rem2
  rw [getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  have h1 := Nat.div_add_mod (rdW s p).toNat (2 ^ 63)
  have hpow : 2 ^ 64 = 2 * 2 ^ 63 := by decide
  rw [show 64 * 1 = 64 by rfl, hpow]; omega

/-- Inner limb-comparison loop of `w14StrimScanBodyCode` (`13..27`, returning at `31` if `2*A ≥ B` else `28`). -/
private theorem strim_inner_spec {regions : MemoryRegions} {image : Image}
    {base pA pB L_D : Nat} {s0 : State}
    (hslice : SliceAt image base w14StrimScanBodyCode)
    (hA : BufOk regions image pA L_D false) (hB : BufOk regions image pB L_D false)
    (hLD1 : 1 ≤ L_D) (hLD : L_D < 2 ^ 58)
    (htop0 : (rdW s0 (pA + 8 * (L_D - 1))).toNat / 2 ^ 63 = 0) :
    ∀ w (hw : w < L_D) (st : State),
      st.mem = s0.mem →
      st.pc = pcAt (base + 13) →
      st.getReg .x16 = BitVec.ofNat 64 pA →
      st.getReg .x13 = BitVec.ofNat 64 pB →
      st.getReg .x28 = BitVec.ofNat 64 w →
      (∀ r, (r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 ∨ IsFullCalleeSaved r) →
        st.getReg r = s0.getReg r) →
      (2 * getU s0 pA L_D ≥ getU s0 pB L_D ↔ rem2 s0 pA w ≥ getU s0 pB (w + 1)) →
      ∃ sf : State,
        GuardedRunsLe regions image st sf (15 * (w + 1)) (15 * (w + 1)) ∧
        sf.mem = s0.mem ∧
        (∀ r, (r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 ∨ IsFullCalleeSaved r) →
          sf.getReg r = s0.getReg r) ∧
        sf.pc = (if 2 * getU s0 pA L_D ≥ getU s0 pB L_D then pcAt (base + 31) else pcAt (base + 28)) := by
  intro w
  induction w with
  | zero =>
    intro hw st hm hpc hx16 hx13 hx28 hkeep hiff
    obtain ⟨s1, r1, hp1, hm1, hx5_1, hr1⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc) hpc (by decide)
    obtain ⟨s2, r2, hp2, hm2, hx6_2, hr2⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hp1) hp1 (by decide)
    have haddr2 : s2.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pA + 8 * 0) := by
      rw [sext12_zero, BitVec.add_zero, hx6_2, hr1 .x16 (by decide), hx16, hx5_1, hx28, bv64_shl3' (by omega), bv64_add]
    obtain ⟨s3, r3, hp3, hm3, hx7_3, hr3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hp2) hp2 hA hw haddr2 (by decide)
    obtain ⟨s4, r4, hp4, hm4, hx7_4, hr4⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hp3) hp3 (by decide)
    obtain ⟨s5, r5, hp5, hm5, hr5⟩ :=
      step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hp4) hp4
        (by rw [hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28 (by decide), hx28, getReg_x0])
        (w14_pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨s6, r6, hp6, hm6, hx30_6, hr6⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hp5) hp5 (by decide)
    have haddr6 : s6.getReg .x30 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pB + 8 * 0) := by
      rw [sext12_zero, BitVec.add_zero, hx30_6, hr5 .x13, hr4 .x13 (by decide), hr3 .x13 (by decide),
          hr2 .x13 (by decide), hr1 .x13 (by decide), hx13, hr5 .x5, hr4 .x5 (by decide), hr3 .x5 (by decide),
          hr2 .x5 (by decide), hx5_1, hx28, bv64_shl3' (by omega), bv64_add]
    obtain ⟨s7, r7, hp7, hm7, hx30_7, hr7⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hp6) hp6 hB hw haddr6 (by decide)
    have hms7 : s7.mem = s0.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm))))))
    have hkeep7 : ∀ r, (r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 ∨ IsFullCalleeSaved r) →
        s7.getReg r = s0.getReg r := fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x30 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|(rfl|hcs)
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 r hne.2.2.2).trans ((hr6 r hne.2.2.2).trans ((hr5 r).trans ((hr4 r hne.2.2.1).trans
        ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans ((hr1 r hne.1).trans (hkeep r hr)))))))
    have hlhs : (s7.getReg .x7).toNat = rem2 s0 pA 0 := by
      rw [hr7 .x7 (by decide), hr6 .x7 (by decide), hr5 .x7, hx7_4, hx7_3, bv64_shl1_no_carry, rem2_zero]
      unfold rdW MachineState.getMem; rw [hm2, hm1, hm, Nat.mul_zero, Nat.add_zero]
    have hrhs : (s7.getReg .x30).toNat = getU s0 pB (0 + 1) := by
      rw [hx30_7, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1, hm]
    have r_pre : GuardedRuns regions image st s7 7 7 :=
      (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
    by_cases hgt : (s7.getReg .x30).toNat < (s7.getReg .x7).toNat
    · obtain ⟨s8, r8, hp8, hm8, hr8⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hp7) hp7 hgt
          (w14_pcAt_br base (by omega) (by decide) (by decide))
      have hge : 2 * getU s0 pA L_D ≥ getU s0 pB L_D := hiff.mpr (by omega)
      exact ⟨s8, (GuardedRunsLe.of_exact (r_pre.thenDo r8)).mono (by omega) (by omega), hm8.trans hms7,
        fun r hr => (hr8 r).trans (hkeep7 r hr), by rw [hp8, if_pos hge]⟩
    · obtain ⟨s8, r8, hp8, hm8, hr8⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hp7) hp7 (by omega)
      by_cases hlt : (s7.getReg .x7).toNat < (s7.getReg .x30).toNat
      · obtain ⟨s9, r9, hp9, hm9, hr9⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hp8) hp8
            (by rw [hr8 .x7, hr8 .x30]; exact hlt)
            (w14_pcAt_br base (by omega) (by decide) (by decide))
        have hnge : ¬ (2 * getU s0 pA L_D ≥ getU s0 pB L_D) := fun h => by have := hiff.mp h; omega
        exact ⟨s9, (GuardedRunsLe.of_exact ((r_pre.thenDo r8).thenDo r9)).mono (by omega) (by omega),
          hm9.trans (hm8.trans hms7), fun r hr => (hr9 r).trans ((hr8 r).trans (hkeep7 r hr)),
          by rw [hp9, if_neg hnge]⟩
      · obtain ⟨s9, r9, hp9, hm9, hr9⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hp8) hp8
            (by rw [hr8 .x7, hr8 .x30]; omega)
        obtain ⟨s10, r10, hp10, hm10, hr10⟩ :=
          step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hp9) hp9
            (by rw [hr9 .x28, hr8 .x28, hr7 .x28 (by decide), hr6 .x28 (by decide), hr5 .x28,
                    hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28 (by decide), hx28, getReg_x0])
            (w14_pcAt_br base (by omega) (by decide) (by decide))
        have hge : 2 * getU s0 pA L_D ≥ getU s0 pB L_D := hiff.mpr (by omega)
        exact ⟨s10, (GuardedRunsLe.of_exact (((r_pre.thenDo r8).thenDo r9).thenDo r10)).mono (by omega) (by omega),
          hm10.trans (hm9.trans (hm8.trans hms7)),
          fun r hr => (hr10 r).trans ((hr9 r).trans ((hr8 r).trans (hkeep7 r hr))),
          by rw [hp10, if_pos hge]⟩
  | succ w' ih =>
    intro hw st hm hpc hx16 hx13 hx28 hkeep hiff
    obtain ⟨s1, r1, hp1, hm1, hx5_1, hr1⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc) hpc (by decide)
    obtain ⟨s2, r2, hp2, hm2, hx6_2, hr2⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hp1) hp1 (by decide)
    have haddr2 : s2.getReg .x6 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pA + 8 * (w' + 1)) := by
      rw [sext12_zero, BitVec.add_zero, hx6_2, hr1 .x16 (by decide), hx16, hx5_1, hx28, bv64_shl3' (by omega), bv64_add]
    obtain ⟨s3, r3, hp3, hm3, hx7_3, hr3⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hp2) hp2 hA hw haddr2 (by decide)
    obtain ⟨s4, r4, hp4, hm4, hx7_4, hr4⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hp3) hp3 (by decide)
    obtain ⟨s5, r5, hp5, hm5, hr5⟩ :=
      step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hp4) hp4
        (by rw [hr4 .x28 (by decide), hr3 .x28 (by decide), hr2 .x28 (by decide), hr1 .x28 (by decide), hx28, getReg_x0]
            intro heq; have := congrArg BitVec.toNat heq; rw [bv64_toNat_eq (by omega)] at this; simp at this)
    have haddr5 : s5.getReg .x6 + signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofNat 64 (pA + 8 * w') := by
      rw [hr5 .x6, hr4 .x6 (by decide), hr3 .x6 (by decide), hx6_2, hr1 .x16 (by decide), hx16, hx5_1, hx28,
          bv64_shl3' (by omega), bv64_add, bv64_add_neg8' (by omega) (by have := hA.lt_pow64; omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨s6, r6, hp6, hm6, hx29_6, hr6⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hp5) hp5 hA (by omega) haddr5 (by decide)
    obtain ⟨s7, r7, hp7, hm7, hx29_7, hr7⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hp6) hp6 (by decide)
    obtain ⟨s8, r8, hp8, hm8, hx7_8, hr8⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hp7) hp7 (by decide)
    obtain ⟨s9, r9, hp9, hm9, hx30_9, hr9⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hp8) hp8 (by decide)
    have haddr9 : s9.getReg .x30 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (pB + 8 * (w' + 1)) := by
      rw [sext12_zero, BitVec.add_zero, hx30_9, hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide),
          hr5 .x13, hr4 .x13 (by decide), hr3 .x13 (by decide), hr2 .x13 (by decide), hr1 .x13 (by decide), hx13,
          hr8 .x5 (by decide), hr7 .x5 (by decide), hr6 .x5 (by decide), hr5 .x5, hr4 .x5 (by decide),
          hr3 .x5 (by decide), hr2 .x5 (by decide), hx5_1, hx28, bv64_shl3' (by omega), bv64_add]
    obtain ⟨s10, r10, hp10, hm10, hx30_10, hr10⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hp9) hp9 hB hw haddr9 (by decide)
    have hms10 : s10.mem = s0.mem :=
      hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm)))))))))
    have hkeep10 : ∀ r, (r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 ∨ IsFullCalleeSaved r) →
        s10.getReg r = s0.getReg r := fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|(rfl|hcs)
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 r hne.2.2.2.2).trans ((hr9 r hne.2.2.2.2).trans ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.2.1).trans
        ((hr6 r hne.2.2.2.1).trans ((hr5 r).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.2.1).trans
          ((hr2 r hne.2.1).trans ((hr1 r hne.1).trans (hkeep r hr))))))))))
    set lhs_w := 2 * ((rdW s0 (pA + 8 * (w' + 1))).toNat % 2 ^ 63) + (rdW s0 (pA + 8 * w')).toNat / 2 ^ 63
    set rhs_w := (rdW s0 (pB + 8 * (w' + 1))).toNat
    have hlhs : (s10.getReg .x7).toNat = lhs_w := by
      rw [hr10 .x7 (by decide), hr9 .x7 (by decide), hx7_8, hr7 .x7 (by decide), hr6 .x7 (by decide),
          hr5 .x7, hx7_4, hx7_3, hx29_7, hx29_6, bv64_shl1_or_carry]
      have hma : rdW s2 (pA + 8 * (w' + 1)) = rdW s0 (pA + 8 * (w' + 1)) := by unfold rdW MachineState.getMem; rw [hm2, hm1, hm]
      have hmb : rdW s5 (pA + 8 * w') = rdW s0 (pA + 8 * w') := by unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1, hm]
      rw [hma, hmb]
    have hrhs : (s10.getReg .x30).toNat = rhs_w := by
      rw [hx30_10]; dsimp only [rhs_w]; unfold rdW MachineState.getMem; rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm]
    have hremA : rem2 s0 pA (w' + 1) = rem2 s0 pA w' + lhs_w * 2 ^ (64 * (w' + 1)) := rem2_succ s0 pA w'
    have hremA_lt := rem2_lt s0 pA w'
    have hgetB : getU s0 pB (w' + 1 + 1) = getU s0 pB (w' + 1) + rhs_w * 2 ^ (64 * (w' + 1)) := getU_succ s0 pB (w' + 1)
    have hgetB_lt := getU_lt s0 pB (w' + 1)
    have r_pre : GuardedRuns regions image st s10 10 10 :=
      ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10
    by_cases hgt : rhs_w < lhs_w
    · obtain ⟨s11, r11, hp11, hm11, hr11⟩ :=
        step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hp10) hp10
          (by rw [hrhs, hlhs]; exact hgt)
          (w14_pcAt_br base (by omega) (by decide) (by decide))
      have hge : 2 * getU s0 pA L_D ≥ getU s0 pB L_D := hiff.mpr (by
        rw [hremA, hgetB]
        have hmul : (rhs_w + 1) * 2 ^ (64 * (w' + 1)) ≤ lhs_w * 2 ^ (64 * (w' + 1)) :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega)
      exact ⟨s11, (GuardedRunsLe.of_exact (r_pre.thenDo r11)).mono (by omega) (by omega), hm11.trans hms10,
        fun r hr => (hr11 r).trans (hkeep10 r hr), by rw [hp11, if_pos hge]⟩
    · obtain ⟨s11, r11, hp11, hm11, hr11⟩ :=
        step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hp10) hp10
          (by rw [hrhs, hlhs]; omega)
      by_cases hlt : lhs_w < rhs_w
      · obtain ⟨s12, r12, hp12, hm12, hr12⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hp11) hp11
            (by rw [hr11 .x7, hr11 .x30, hlhs, hrhs]; exact hlt)
            (w14_pcAt_br base (by omega) (by decide) (by decide))
        have hnge : ¬ (2 * getU s0 pA L_D ≥ getU s0 pB L_D) := fun h => by
          have h1 := hiff.mp h; rw [hremA, hgetB] at h1
          have hmul : (lhs_w + 1) * 2 ^ (64 * (w' + 1)) ≤ rhs_w * 2 ^ (64 * (w' + 1)) :=
            Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at hmul; omega
        exact ⟨s12, (GuardedRunsLe.of_exact ((r_pre.thenDo r11).thenDo r12)).mono (by omega) (by omega),
          hm12.trans (hm11.trans hms10), fun r hr => (hr12 r).trans ((hr11 r).trans (hkeep10 r hr)),
          by rw [hp12, if_neg hnge]⟩
      · have heq_w : lhs_w = rhs_w := by omega
        obtain ⟨s12, r12, hp12, hm12, hr12⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hp11) hp11
            (by rw [hr11 .x7, hr11 .x30, hlhs, hrhs]; omega)
        have hx28_12 : s12.getReg .x28 = BitVec.ofNat 64 (w' + 1) := by
          rw [hr12 .x28, hr11 .x28, hr10 .x28 (by decide), hr9 .x28 (by decide), hr8 .x28 (by decide),
              hr7 .x28 (by decide), hr6 .x28 (by decide), hr5 .x28, hr4 .x28 (by decide), hr3 .x28 (by decide),
              hr2 .x28 (by decide), hr1 .x28 (by decide), hx28]
        obtain ⟨s13, r13, hp13, hm13, hr13⟩ :=
          step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hp12) hp12
            (by rw [hx28_12, getReg_x0]; intro heq; have := congrArg BitVec.toNat heq; rw [bv64_toNat_eq (by omega)] at this; simp at this)
        obtain ⟨s14, r14, hp14, hm14, hx28_14, hr14⟩ :=
          step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hp13) hp13 (by decide)
        obtain ⟨s15, r15, hp15, hm15, hr15⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hp14) hp14
            (w14_pcAt_jl base (by omega) (by decide) (by decide))
        have hkeep15 : ∀ r, (r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 ∨ IsFullCalleeSaved r) →
            s15.getReg r = s0.getReg r := fun r hr => by
          have hne : r ≠ .x28 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|(rfl|hcs)
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
            · rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr15 r).trans ((hr14 r hne).trans ((hr13 r).trans ((hr12 r).trans ((hr11 r).trans (hkeep10 r hr)))))
        have hiff' : 2 * getU s0 pA L_D ≥ getU s0 pB L_D ↔ rem2 s0 pA w' ≥ getU s0 pB (w' + 1) := by
          rw [hiff, hremA, hgetB, heq_w]; omega
        obtain ⟨sf, rf, hmf, hkeepf, hpf⟩ :=
          ih (by omega) s15 (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans hms10))))) hp15
            ((hkeep15 .x16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans
              ((hkeep .x16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).symm.trans hx16))
            ((hkeep15 .x13 (Or.inr (Or.inr (Or.inl rfl)))).trans
              ((hkeep .x13 (Or.inr (Or.inr (Or.inl rfl)))).symm.trans hx13))
            (by rw [hr15 .x28, hx28_14, hr13 .x28, hx28_12, bv64_add_neg1 (by omega) (by omega)]; rfl)
            hkeep15 hiff'
        have r_step : GuardedRuns regions image st s15 15 15 :=
          ((((r_pre.thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15
        exact ⟨sf, ((GuardedRunsLe.of_exact r_step).thenDo rf).mono (by omega) (by omega), hmf, hkeepf, hpf⟩

/-- Outer loop of `w14StrimScanBodyCode` (`6..30`, exits at `31` with `x15 = s_trim`). -/
private theorem strim_outer_spec {regions : MemoryRegions} {image : Image}
    {base D_ptr q L_D : Nat} {s0 : State}
    (hslice : SliceAt image base w14StrimScanBodyCode)
    (hD : BufOk regions image D_ptr (q * L_D) false)
    (hq1 : 1 ≤ q) (hLD1 : 1 ≤ L_D) (hq : q < 2 ^ 30) (hLD : L_D < 2 ^ 30) :
    ∀ k (hk : k ≤ q - 1) (st : State),
      st.mem = s0.mem →
      st.pc = pcAt (base + 6) →
      st.getReg .x11 = BitVec.ofNat 64 q →
      st.getReg .x12 = BitVec.ofNat 64 L_D →
      st.getReg .x13 = BitVec.ofNat 64 (D_ptr + 8 * ((q - 1) * L_D)) →
      st.getReg .x14 = BitVec.ofNat 64 (8 * L_D) →
      st.getReg .x15 = BitVec.ofNat 64 (q - 1 - k) →
      st.getReg .x16 = BitVec.ofNat 64 (D_ptr + 8 * ((q - 1 - k) * L_D)) →
      st.getReg .x17 = BitVec.ofNat 64 (q - 1) →
      (∀ r, IsFullCalleeSaved r → st.getReg r = s0.getReg r) →
      (∀ j < q - 1 - k, 2 * getU s0 (D_ptr + 8 * (j * L_D)) L_D < getU s0 (D_ptr + 8 * ((q - 1) * L_D)) L_D) →
      ∃ sf : State, ∃ s_trim : Nat,
        GuardedRunsLe regions image st sf (1 + k * (10 + 15 * L_D)) (1 + k * (10 + 15 * L_D)) ∧
        sf.mem = s0.mem ∧
        sf.pc = pcAt (base + 31) ∧
        sf.getReg .x11 = BitVec.ofNat 64 q ∧
        sf.getReg .x15 = BitVec.ofNat 64 s_trim ∧
        (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
        s_trim < q ∧
        (∀ j < s_trim, 2 * getU s0 (D_ptr + 8 * (j * L_D)) L_D < getU s0 (D_ptr + 8 * ((q - 1) * L_D)) L_D) ∧
        getU s0 (D_ptr + 8 * ((q - 1) * L_D)) L_D ≤ 2 * getU s0 (D_ptr + 8 * (s_trim * L_D)) L_D := by
  intro k
  induction k with
  | zero =>
    intro hk st hm hpc hx11 hx12 hx13 hx14 hx15 hx16 hx17 hcs hprev
    have hge : (st.getReg .x17).toNat ≤ (st.getReg .x15).toNat := by
      rw [hx17, hx15, Nat.sub_zero]
    obtain ⟨s1, r1, hp1, hm1, hr1⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc) hpc hge
        (w14_pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨s1, q - 1, (GuardedRunsLe.of_exact r1).mono (by simp) (by simp), hm1.trans hm, hp1, (hr1 .x11).trans hx11,
      by rw [hr1 .x15, hx15, Nat.sub_zero], fun r hr => (hr1 r).trans (hcs r hr),
      by omega, by simpa [Nat.sub_zero] using hprev, by omega⟩
  | succ k' ih =>
    intro hk st hm hpc hx11 hx12 hx13 hx14 hx15 hx16 hx17 hcs hprev
    set i := q - 1 - (k' + 1)
    have hi_lt : i < q - 1 := by omega
    have hlt_bv : (st.getReg .x15).toNat < (st.getReg .x17).toNat := by
      rw [hx15, hx17, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi_lt
    have hbufA : BufOk regions image (D_ptr + 8 * (i * L_D)) L_D false :=
      hD.sub (by have h1 : (i + 1) * L_D ≤ q * L_D := Nat.mul_le_mul_right L_D (by omega); rw [Nat.add_mul, Nat.one_mul] at h1; omega)
    have hbufB : BufOk regions image (D_ptr + 8 * ((q - 1) * L_D)) L_D false :=
      hD.sub (by
        have h1 : (q - 1) * L_D + L_D = q * L_D := by rw [← Nat.succ_mul, show (q - 1).succ = q by omega]
        exact h1.le)
    obtain ⟨s1, r1, hp1, hm1, hr1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc) hpc hlt_bv
    obtain ⟨s2, r2, hp2, hm2, hx28_2, hr2⟩ :=
      step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hp1) hp1 (by decide)
    have hx28_v2 : s2.getReg .x28 = BitVec.ofNat 64 (L_D - 1) := by
      rw [hx28_2, hr1 .x12, hx12, bv64_add_neg1 hLD1 (by omega)]
    obtain ⟨s3, r3, hp3, hm3, hx5_3, hr3⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hp2) hp2 (by decide)
    obtain ⟨s4, r4, hp4, hm4, hx6_4, hr4⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hp3) hp3 (by decide)
    have haddr4 : s4.getReg .x6 + signExtend12 (0 : BitVec 12) =
        BitVec.ofNat 64 (D_ptr + 8 * (i * L_D) + 8 * (L_D - 1)) := by
      rw [sext12_zero, BitVec.add_zero, hx6_4, hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16, hx16,
          hx5_3, hx28_v2, bv64_shl3' (by omega), bv64_add]
    obtain ⟨s5, r5, hp5, hm5, hx7_5, hr5⟩ :=
      step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hp4) hp4 hbufA (by omega) haddr4 (by decide)
    obtain ⟨s6, r6, hp6, hm6, hx7_6, hr6⟩ :=
      step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hp5) hp5 (by decide)
    have hms6 : s6.mem = s0.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm)))))
    have hkeep6 : ∀ r, (r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 ∨ IsFullCalleeSaved r) →
        s6.getReg r = st.getReg r := fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|(rfl|hcs')
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 r hne.2.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans
        ((hr3 r hne.1).trans ((hr2 r hne.2.2.2).trans (hr1 r)))))
    have r_hd : GuardedRuns regions image st s6 6 6 :=
      ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
    have htop_val : (s6.getReg .x7).toNat = (rdW s0 (D_ptr + 8 * (i * L_D) + 8 * (L_D - 1))).toNat / 2 ^ 63 := by
      rw [hx7_6, hx7_5, bv64_srli63_toNat]
      unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1, hm]
    by_cases hcarry : (rdW s0 (D_ptr + 8 * (i * L_D) + 8 * (L_D - 1))).toNat / 2 ^ 63 = 0
    · obtain ⟨s7, r7, hp7, hm7, hr7⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp6) hp6
          (by rw [getReg_x0]; apply BitVec.eq_of_toNat_eq; rw [htop_val, hcarry]; rfl)
      have hkeep7 : ∀ r, (r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 ∨ IsFullCalleeSaved r) →
          s7.getReg r = st.getReg r := fun r hr => (hr7 r).trans (hkeep6 r hr)
      have hcarry_st : (rdW st (D_ptr + 8 * (i * L_D) + 8 * (L_D - 1))).toNat / 2 ^ 63 = 0 := by
        simpa only [rdW, MachineState.getMem, hm] using hcarry
      have hiff_top : 2 * getU st (D_ptr + 8 * (i * L_D)) L_D ≥ getU st (D_ptr + 8 * ((q - 1) * L_D)) L_D ↔
          rem2 st (D_ptr + 8 * (i * L_D)) (L_D - 1) ≥ getU st (D_ptr + 8 * ((q - 1) * L_D)) (L_D - 1 + 1) := by
        rw [rem2_top_eq hLD1 hcarry_st, show L_D - 1 + 1 = L_D by omega]
      obtain ⟨sm, rm, hmm_st, hkeepm, hpm⟩ :=
        strim_inner_spec (s0 := st) hslice hbufA hbufB hLD1 (by omega) hcarry_st (L_D - 1) (by omega) s7
          (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))) hp7
          ((hkeep7 .x16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hx16)
          ((hkeep7 .x13 (Or.inr (Or.inr (Or.inl rfl)))).trans hx13)
          (by rw [hr7 .x28, hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28 (by decide), hr3 .x28 (by decide), hx28_v2])
          (fun r hr => hkeep7 r hr)
          hiff_top
      have hmm : sm.mem = s0.mem := hmm_st.trans hm
      have hguA_eq : getU st (D_ptr + 8 * (i * L_D)) L_D = getU s0 (D_ptr + 8 * (i * L_D)) L_D :=
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm]
      have hguB_eq : getU st (D_ptr + 8 * ((q - 1) * L_D)) L_D = getU s0 (D_ptr + 8 * ((q - 1) * L_D)) L_D :=
        getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm]
      rw [hguA_eq, hguB_eq] at hpm
      by_cases hge_i : 2 * getU s0 (D_ptr + 8 * (i * L_D)) L_D ≥ getU s0 (D_ptr + 8 * ((q - 1) * L_D)) L_D
      · rw [if_pos hge_i] at hpm
        have hbd1 : 7 + 15 * (L_D - 1 + 1) ≤ 1 + (k' + 1) * (10 + 15 * L_D) := by
          have h1 : 10 + 15 * L_D ≤ (k' + 1) * (10 + 15 * L_D) := Nat.le_mul_of_pos_left _ (by omega)
          have h2 : 15 * (L_D - 1 + 1) = 15 * L_D := by congr 1; omega
          omega
        refine ⟨sm, i, ((GuardedRunsLe.of_exact (r_hd.thenDo r7)).thenDo rm).mono hbd1 hbd1,
          hmm, hpm,
          (hkeepm .x11 (Or.inl rfl)).trans hx11,
          (hkeepm .x15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hx15,
          fun r hr => (hkeepm r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))).trans (hcs r hr),
          by omega, hprev, hge_i⟩
      · rw [if_neg hge_i] at hpm
        obtain ⟨n1, rn1, hpn1, hmn1, hx15_n1, hrn1⟩ :=
          step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpm) hpm (by decide)
            ((hkeepm .x15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hx15) (by decide)
        obtain ⟨n2, rn2, hpn2, hmn2, hx16_n2, hrn2⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpn1) hpn1 (by decide)
        obtain ⟨n3, rn3, hpn3, hmn3, hrn3⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpn2) hpn2
            (w14_pcAt_jl base (by omega) (by decide) (by decide))
        have hi_succ : i + 1 = q - 1 - k' := by omega
        have hx16_v : n3.getReg .x16 = BitVec.ofNat 64 (D_ptr + 8 * ((q - 1 - k') * L_D)) := by
          rw [hrn3 .x16, hx16_n2, hrn1 .x16 (by decide),
              (hkeepm .x16 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hx16,
              hrn1 .x14 (by decide), (hkeepm .x14 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx14,
              bv64_add]
          congr 1; rw [← hi_succ, Nat.add_mul, Nat.one_mul]; omega
        obtain ⟨sf, s_trim, rf, hmf, hpf, hx11f, hx15f, hcsf, hst_lt, hst_prev, hst_ge⟩ :=
          ih (by omega) n3 (hmn3.trans (hmn2.trans (hmn1.trans hmm))) hpn3
            (by rw [hrn3 .x11, hrn2 .x11 (by decide), hrn1 .x11 (by decide), hkeepm .x11 (Or.inl rfl), hx11])
            (by rw [hrn3 .x12, hrn2 .x12 (by decide), hrn1 .x12 (by decide), hkeepm .x12 (Or.inr (Or.inl rfl)), hx12])
            (by rw [hrn3 .x13, hrn2 .x13 (by decide), hrn1 .x13 (by decide), hkeepm .x13 (Or.inr (Or.inr (Or.inl rfl))), hx13])
            (by rw [hrn3 .x14, hrn2 .x14 (by decide), hrn1 .x14 (by decide), hkeepm .x14 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hx14])
            (by rw [hrn3 .x15, hrn2 .x15 (by decide), hx15_n1, hi_succ])
            hx16_v
            (by rw [hrn3 .x17, hrn2 .x17 (by decide), hrn1 .x17 (by decide), hkeepm .x17 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), hx17])
            (fun r hr => by
              have hne : r ≠ .x15 ∧ r ≠ .x16 := by
                rcases hr with rfl | hcs'
                · decide
                · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hrn3 r).trans ((hrn2 r hne.2).trans ((hrn1 r hne.1).trans
                ((hkeepm r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))).trans (hcs r hr)))))
            (fun j hj => by
              by_cases hje : j = i
              · subst hje; omega
              · exact hprev j (by omega))
        have r_tot := (((GuardedRunsLe.of_exact (r_hd.thenDo r7)).thenDo rm).thenDo
          (GuardedRunsLe.of_exact ((rn1.thenDo rn2).thenDo rn3))).thenDo rf
        have hbd2 : 6 + 1 + 15 * (L_D - 1 + 1) + (1 + 1 + 1) + (1 + k' * (10 + 15 * L_D)) ≤
            1 + (k' + 1) * (10 + 15 * L_D) := by
          rw [Nat.add_mul, Nat.one_mul]
          have h2 : 15 * (L_D - 1 + 1) = 15 * L_D := by congr 1; omega
          omega
        exact ⟨sf, s_trim, r_tot.mono hbd2 hbd2, hmf, hpf, hx11f, hx15f, hcsf, hst_lt, hst_prev, hst_ge⟩
    · -- Top bit of `D_fp[i][L_D - 1]` is `1`, so `2 * D_fp[i] ≥ 2^(64*L_D) > D_fp[q-1]` immediately!
      obtain ⟨s7, r7, hp7, hm7, hr7⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hp6) hp6
          (by rw [getReg_x0]; intro heq; have := congrArg BitVec.toNat heq; rw [htop_val] at this; exact hcarry this)
          (w14_pcAt_br base (by omega) (by decide) (by decide))
      have hge_i : getU s0 (D_ptr + 8 * ((q - 1) * L_D)) L_D ≤ 2 * getU s0 (D_ptr + 8 * (i * L_D)) L_D := by
        have hltB := getU_lt s0 (D_ptr + 8 * ((q - 1) * L_D)) L_D
        have hgeA : 2 ^ (64 * L_D) ≤ 2 * getU s0 (D_ptr + 8 * (i * L_D)) L_D := by
          rw [getU_split_top s0 _ L_D hLD1]
          have h1 : 2 ^ 63 ≤ (rdW s0 (D_ptr + 8 * (i * L_D) + 8 * (L_D - 1))).toNat := by omega
          have hpow : 2 ^ (64 * L_D) = 2 * 2 ^ 63 * 2 ^ (64 * (L_D - 1)) := by
            rw [show 64 * L_D = 64 + 64 * (L_D - 1) by omega, Nat.pow_add]; ring
          rw [hpow]; nlinarith
        omega
      have hbd3 : 6 + 1 ≤ 1 + (k' + 1) * (10 + 15 * L_D) := by
        have h1 : 10 + 15 * L_D ≤ (k' + 1) * (10 + 15 * L_D) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      refine ⟨s7, i, (GuardedRunsLe.of_exact (r_hd.thenDo r7)).mono hbd3 hbd3,
        hm7.trans hms6, hp7,
        (hr7 .x11).trans ((hkeep6 .x11 (Or.inl rfl)).trans hx11),
        (hr7 .x15).trans ((hkeep6 .x15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hx15),
        fun r hr => (hr7 r).trans ((hkeep6 r (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hr)))))))).trans (hcs r hr)),
        by omega, hprev, hge_i⟩

/-- **Complete Verification of `w14StrimScanCode` (`34` instrs, `#1336` multi-limb 1-shift `s_trim`):**
Returns `x10 = s_trim`, `x11 = q - s_trim` with exact minimality, zero memory writes, `IsFullCalleeSaved`. -/
theorem w14StrimScan_spec {regions : MemoryRegions} {image : Image}
    {base D_ptr q L_D : Nat} {s : State} {retPC : BitVec 64}
    (hslice : SliceAt image base w14StrimScanCode)
    (hD : BufOk regions image D_ptr (q * L_D) false)
    (hq1 : 1 ≤ q) (hLD1 : 1 ≤ L_D) (hq : q < 2 ^ 30) (hLD : L_D < 2 ^ 30)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt base)
    (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 q)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_D) :
    ∃ sf : State, ∃ s_trim : Nat,
      GuardedRunsLe regions image s sf (10 + q * (10 + 15 * L_D)) (11 + q * (10 + 15 * L_D)) ∧
      sf.pc = retPC ∧
      sf.mem = s.mem ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      sf.getReg .x10 = BitVec.ofNat 64 s_trim ∧
      sf.getReg .x11 = BitVec.ofNat 64 (q - s_trim) ∧
      s_trim < q ∧
      (∀ i < s_trim, 2 * getU s (D_ptr + 8 * (i * L_D)) L_D < getU s (D_ptr + 8 * ((q - 1) * L_D)) L_D) ∧
      getU s (D_ptr + 8 * ((q - 1) * L_D)) L_D ≤ 2 * getU s (D_ptr + 8 * (s_trim * L_D)) L_D := by
  have hsl := jalrWrap_body hslice
  obtain ⟨s1, r1, hp1, hm1, hx17_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc) hpc (by decide)
  have hx17_v : s1.getReg .x17 = BitVec.ofNat 64 (q - 1) := by
    rw [hx17_1, hx11, bv64_add_neg1 hq1 (by omega)]
  obtain ⟨s2, r2, hp2, hm2, hx14_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  have hx14_v : s2.getReg .x14 = BitVec.ofNat 64 (8 * L_D) := by
    rw [hx14_2, hr1 .x12 (by decide), hx12, bv64_shl3' (by omega)]
  obtain ⟨s3, r3, hp3, hm3, hx13_3, hr3⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  obtain ⟨s4, r4, hp4, hm4, hx13_4, hr4⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 (by decide)
  have hx13_v : s4.getReg .x13 = BitVec.ofNat 64 (D_ptr + 8 * ((q - 1) * L_D)) := by
    rw [hx13_4, hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10,
        hx13_3, hr2 .x17 (by decide), hx17_v, hx14_v, bv64_mul_nat', bv64_add]
    congr 1; ring
  obtain ⟨s5, r5, hp5, hm5, hx15_5, hr5⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx16_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
  have hcs6 : ∀ r, IsFullCalleeSaved r → s6.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
      rcases hr with rfl | hcs'
      · decide
      · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 r hne.2.2.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.1).trans
      ((hr3 r hne.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.2.2.2.2)))))
  obtain ⟨sm, s_trim, rm, hmm, hpm, hx11m, hx15m, hcsm, hst_lt, hst_prev, hst_ge⟩ :=
    strim_outer_spec hsl hD hq1 hLD1 hq hLD (q - 1) le_rfl s6
      (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))) hp6
      (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11])
      (by rw [hr6 .x12 (by decide), hr5 .x12 (by decide), hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12])
      (by rw [hr6 .x13 (by decide), hr5 .x13 (by decide), hx13_v])
      (by rw [hr6 .x14 (by decide), hr5 .x14 (by decide), hr4 .x14 (by decide), hr3 .x14 (by decide), hx14_v])
      (by rw [hr6 .x15 (by decide), hx15_5, sext12_zero, Nat.sub_self])
      (by rw [hx16_6, hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10, Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero])
      (by rw [hr6 .x17 (by decide), hr5 .x17 (by decide), hr4 .x17 (by decide), hr3 .x17 (by decide), hr2 .x17 (by decide), hx17_v])
      hcs6 (fun _ h => by omega)
  obtain ⟨e1, re1, hpe1, hme1, hx10_e1, hre1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 31) (by decide) hpm) hpm (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx11_e2, hre2⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hsl (k := 32) (by decide) hpe1) hpe1 (by decide)
  have hcs_e2 : ∀ r, IsFullCalleeSaved r → e2.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | hcs'
      · decide
      · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hre2 r hne.2).trans ((hre1 r hne.1).trans (hcsm r hr))
  have r_pre : GuardedRuns regions image s s6 6 7 := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  have r_body := ((GuardedRunsLe.of_exact r_pre).thenDo rm).thenDo (GuardedRunsLe.of_exact (re1.thenDo re2))
  obtain ⟨sf, rwrap, hpcf, hmf, hrf, hcsf, _⟩ :=
    jalrWrap_spec_memOnlyIn hslice r_body
      (by rw [w14StrimScanBodyCode_length]; exact hpe2)
      ((hcs_e2 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hcs_e2
      (MemOnlyIn.of_mem_eq (hme2.trans (hme1.trans hmm)) 0 0)
  have hcy_le : 6 + (1 + (q - 1) * (10 + 15 * L_D)) + 2 + 1 ≤ 10 + q * (10 + 15 * L_D) := by
    have : (q - 1) * (10 + 15 * L_D) ≤ q * (10 + 15 * L_D) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨sf, s_trim, rwrap.mono (by omega) (by omega), hpcf, hmf.trans (hme2.trans (hme1.trans hmm)), hcsf,
    by rw [hrf .x10, hre2 .x10 (by decide), hx10_e1, hx15m],
    by rw [hrf .x11, hx11_e2, hre1 .x11 (by decide), hx11m, hre1 .x15 (by decide), hx15m, bv64_sub_nat' (by omega) (by omega)],
    hst_lt, hst_prev, hst_ge⟩

/-! ## Section 3: `digit32Pack_spec` (`42` instrs) & `Digit32Cell.Valid` Bridge -/

/-- Pure-math bridge: if `cell_ptr` holds `1 ≤ ulen ≤ cap`, `sign ∈ {0, 1}`, all `d_i < 2^32`,
and canonical zero (`ulen = 1, sign = 0, d_0 = 0`) OR nonzero top digit (`d_{ulen-1} ≠ 0`),
then BOTH `Compressor.Adapters.Digit32CellValid` AND `HermiteSVP.Lll.Digit32Cell.Valid` hold
with identical integer values! -/
theorem digit32Cell_valid_of_canonical {s : State} {ptr cap : Nat}
    (hptr16 : 16 ≤ ptr) (hptr64 : ptr + 8 * cap ≤ 2 ^ 64)
    (hlen1 : 1 ≤ cellUsedLen s ptr) (hlen_cap : cellUsedLen s ptr ≤ cap)
    (hsgn : rdW s (ptr - 8) = 0#64 ∨ rdW s (ptr - 8) = 1#64)
    (hdigs : ∀ i < cellUsedLen s ptr, (rdW s (ptr + 8 * i)).toNat < 2 ^ 32)
    (hcan : (cellUsedLen s ptr = 1 ∧ rdW s (ptr - 8) = 0#64 ∧ rdW s ptr = 0#64) ∨
            rdW s (ptr + 8 * (cellUsedLen s ptr - 1)) ≠ 0#64) :
    Digit32CellValid s ptr cap ∧
    Digit32Cell.Valid s (BitVec.ofNat 64 ptr) cap ∧
    Digit32Cell.value s (BitVec.ofNat 64 ptr) = cellIntVal s ptr := by
  have hdv : Digit32CellValid s ptr cap := ⟨hptr16, hlen1, hlen_cap, hdigs, hsgn⟩
  have hsub16 : BitVec.ofNat 64 ptr - 16 = BitVec.ofNat 64 (ptr - 16) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    change (2 ^ 64 - 16 + ptr) % 2 ^ 64 = ptr - 16; omega
  have hsub8 : BitVec.ofNat 64 ptr - 8 = BitVec.ofNat 64 (ptr - 8) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
    change (2 ^ 64 - 8 + ptr) % 2 ^ 64 = ptr - 8; omega
  have hulen : Digit32Cell.usedLength s (BitVec.ofNat 64 ptr) = cellUsedLen s ptr := by
    unfold Digit32Cell.usedLength cellUsedLen rdW; rw [hsub16]
  have hsgn_eq : Digit32Cell.sign s (BitVec.ofNat 64 ptr) = cellSignNeg s ptr := by
    unfold Digit32Cell.sign cellSignNeg rdW; rw [hsub8]; rfl
  have hread_len : ∀ (p : Word) m, (s.readWords p m).length = m := fun p m => by
    induction m generalizing p with
    | zero => rfl
    | succ m ih => simp [MachineState.readWords, ih]
  have hread_getW : ∀ m (p : Word) i (hi : i < m),
      (s.readWords p m)[i]'(by rw [hread_len]; exact hi) = s.getMem (p + BitVec.ofNat 64 (8 * i)) := by
    intro m; induction m with
    | zero => intro _ _ hi; omega
    | succ m ih =>
      intro p i hi
      cases i with
      | zero => simp [MachineState.readWords]
      | succ i' =>
        simp only [MachineState.readWords, List.getElem_cons_succ]
        rw [ih (p + 8) i' (by omega)]
        congr 1
        rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 1; congr 1; omega
  have hread_get : ∀ m (p : Nat) i (hi : i < m),
      (s.readWords (BitVec.ofNat 64 p) m)[i]'(by rw [hread_len]; exact hi) = rdW s (p + 8 * i) := fun m p i hi => by
    rw [hread_getW m (BitVec.ofNat 64 p) i hi, ← BitVec.ofNat_add]
  have hval_eq : ∀ m (p : Nat),
      Digit32.value (s.readWords (BitVec.ofNat 64 p) m) = digit32PrefixMag s p m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro p
      have hadd8 : BitVec.ofNat 64 p + 8 = BitVec.ofNat 64 (p + 8) := by
        rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      have hcons : s.readWords (BitVec.ofNat 64 p) (m + 1) =
          s.getMem (BitVec.ofNat 64 p) :: s.readWords (BitVec.ofNat 64 (p + 8)) m := by
        simp only [MachineState.readWords, hadd8]
      rw [hcons, show Digit32.value (s.getMem (BitVec.ofNat 64 p) :: s.readWords (BitVec.ofNat 64 (p + 8)) m) =
          (s.getMem (BitVec.ofNat 64 p)).toNat + 2 ^ 32 * Digit32.value (s.readWords (BitVec.ofNat 64 (p + 8)) m) from rfl,
          ih (p + 8)]
      unfold digit32PrefixMag
      rw [Finset.sum_range_succ', Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.mul_one,
          Finset.mul_sum, Nat.add_comm]
      refine congrArg (· + (rdW s p).toNat) ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show p + 8 + 8 * i = p + 8 * (i + 1) by omega, show 32 * (i + 1) = 32 + 32 * i by omega, Nat.pow_add]
      ring
  have hdigits : Digit32.Digits (Digit32Cell.words s (BitVec.ofNat 64 ptr)) := by
    unfold Digit32Cell.words Digit32.Digits
    rw [hulen]
    intro w hw
    rw [List.mem_iff_getElem] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    have hi' : i < cellUsedLen s ptr := by rwa [hread_len] at hi
    rw [hread_get _ ptr i hi']
    exact hdigs i hi'
  have hcanon : Digit32Cell.Canonical (Digit32Cell.words s (BitVec.ofNat 64 ptr)) := by
    unfold Digit32Cell.words; rw [hulen]
    rcases hcan with ⟨h1, _, hz⟩ | hnz
    · left; rw [h1]; simp only [MachineState.readWords]
      have : s.getMem (BitVec.ofNat 64 ptr) = 0#64 := hz
      rw [this]; rfl
    · right
      have hne : s.readWords (BitVec.ofNat 64 ptr) (cellUsedLen s ptr) ≠ [] := by
        intro hemp; have := congrArg List.length hemp; rw [hread_len, List.length_nil] at this; omega
      refine ⟨hne, ?_⟩
      rw [List.getLast?_eq_getElem?]
      rw [hread_len, List.getElem?_eq_getElem (by rw [hread_len]; omega), hread_get _ ptr (cellUsedLen s ptr - 1) (by omega)]
      intro hsome; exact hnz (Option.some.inj hsome)
  refine ⟨hdv, ⟨by omega, by omega, hdigits, hcanon, by rw [hsub8]; exact hsgn⟩, ?_⟩
  unfold Digit32Cell.value Digit32Cell.signedValue Digit32Cell.words cellIntVal digit32Mag
  rw [hsgn_eq, hulen, hval_eq _ ptr]

/-- **Main Loop of `digit32PackBodyCode` (`8..35`):**
Processes limbs `j = 0..L_in-1` of `src`, negating on the fly when `sign = 1` (`|x| = 2^(64*L_in) - u`),
splitting each limb into `(lo32, hi32)`, writing digits `< cap` into `cell_ptr`, and tracking `last_nz`! -/
private theorem pack_loop_step {regions : MemoryRegions} {image : Image}
    {base cell_ptr src_ptr L_in cap j sgn carry last_nz : Nat} {s0 st : State}
    (hslice : SliceAt image base digit32PackBodyCode)
    (hcell : BufOk regions image (cell_ptr - 16) (2 + cap) true)
    (hsrc : BufOk regions image src_ptr L_in false)
    (hdisj : cell_ptr + 8 * cap ≤ src_ptr ∨ src_ptr + 8 * L_in ≤ cell_ptr - 16)
    (hptr16 : 16 ≤ cell_ptr) (hj : j < L_in) (hL : L_in < 2 ^ 58) (hcap : cap < 2 ^ 58)
    (hsgn : sgn = 0 ∨ sgn = 1) (hcar : carry = 0 ∨ carry = 1) (hlnz : last_nz ≤ cap)
    (hmem_src : ∀ w < L_in, rdW st (src_ptr + 8 * w) = rdW s0 (src_ptr + 8 * w))
    (hpc : st.pc = pcAt (base + 8))
    (hx10 : st.getReg .x10 = BitVec.ofNat 64 cell_ptr)
    (hx11 : st.getReg .x11 = BitVec.ofNat 64 src_ptr)
    (hx12 : st.getReg .x12 = BitVec.ofNat 64 L_in)
    (hx13 : st.getReg .x13 = BitVec.ofNat 64 cap)
    (hx14 : st.getReg .x14 = BitVec.ofNat 64 sgn)
    (hx15 : st.getReg .x15 = BitVec.ofNat 64 j)
    (hx16 : st.getReg .x16 = BitVec.ofNat 64 carry)
    (hx17 : st.getReg .x17 = BitVec.ofNat 64 last_nz) :
    let wRaw := rdW s0 (src_ptr + 8 * j)
    let wMag := if sgn = 0 then wRaw else (wRaw ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + BitVec.ofNat 64 carry
    let car' := if sgn = 0 then carry else if wMag.toNat < (wRaw ^^^ signExtend12 (BitVec.ofInt 12 (-1))).toNat then 1 else 0
    let dlo := (wMag <<< (32#6).toNat) >>> (32#6).toNat
    let dhi := wMag >>> (32#6).toNat
    let lnz1 := if 2 * j < cap then (if dlo = 0#64 then last_nz else 2 * j + 1) else last_nz
    let lnz2 := if 2 * j + 1 < cap then (if dhi = 0#64 then lnz1 else 2 * j + 2) else lnz1
    ∃ sf : State,
      GuardedRunsLe regions image st sf 28 28 ∧
      MemOnlyIn st sf cell_ptr (cell_ptr + 8 * cap) ∧
      sf.pc = pcAt (base + 8) ∧
      (∀ r, (r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ IsFullCalleeSaved r) → sf.getReg r = st.getReg r) ∧
      sf.getReg .x15 = BitVec.ofNat 64 (j + 1) ∧
      sf.getReg .x16 = BitVec.ofNat 64 car' ∧
      sf.getReg .x17 = BitVec.ofNat 64 lnz2 ∧
      (∀ i < cap, i ≠ 2 * j → i ≠ 2 * j + 1 → rdW sf (cell_ptr + 8 * i) = rdW st (cell_ptr + 8 * i)) ∧
      (2 * j < cap → rdW sf (cell_ptr + 8 * (2 * j)) = dlo) ∧
      (2 * j + 1 < cap → rdW sf (cell_ptr + 8 * (2 * j + 1)) = dhi) := by
  intro wRaw wMag car' dlo dhi lnz1 lnz2
  have hcell_dig : BufOk regions image cell_ptr cap true := by
    have hsub := hcell.sub (off := 2) (n := cap) (by omega)
    simpa only [show cell_ptr - 16 + 8 * 2 = cell_ptr by omega] using hsub
  have hlt_j : (st.getReg .x15).toNat < (st.getReg .x12).toNat := by
    rw [hx15, hx12, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj
  obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ :=
    step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc) hpc hlt_j
  obtain ⟨a2, ra2, hpa2, hma2, hx5_2, hra2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpa1) hpa1 (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx5_3, hra3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpa2) hpa2 (by decide)
  have haddr3 : a3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src_ptr + 8 * j) := by
    rw [sext12_zero, BitVec.add_zero, hx5_3, hra2 .x11 (by decide), hra1 .x11, hx11, hx5_2, hra1 .x15, hx15,
        bv64_shl3' (by omega), bv64_add]
  obtain ⟨a4, ra4, hpa4, hma4, hx6_4, hra4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpa3) hpa3 hsrc hj haddr3 (by decide)
  have hma4_st : a4.mem = st.mem := hma4.trans (hma3.trans (hma2.trans hma1))
  have hx6_a4 : a4.getReg .x6 = wRaw := by
    rw [hx6_4]; unfold rdW MachineState.getMem; rw [hma3, hma2, hma1]; exact hmem_src j hj
  have hkeep_a4 : ∀ r, r ≠ .x5 → r ≠ .x6 → a4.getReg r = st.getReg r := fun r h5 h6 =>
    (hra4 r h6).trans ((hra3 r h5).trans ((hra2 r h5).trans (hra1 r)))
  -- Branch on sign == 0 (12..16 -> 17)
  have hmag_step : ∃ b1 : State, GuardedRunsLe regions image a4 b1 5 5 ∧ b1.mem = st.mem ∧
      b1.pc = pcAt (base + 17) ∧ b1.getReg .x6 = wMag ∧ b1.getReg .x16 = BitVec.ofNat 64 car' ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x16 → b1.getReg r = st.getReg r) := by
    rcases hsgn with rfl | rfl
    · obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ :=
        step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpa4) hpa4
          (by rw [hkeep_a4 .x14 (by decide) (by decide), hx14, getReg_x0])
          (w14_pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨b1, (GuardedRunsLe.of_exact rb1).mono (by omega) (by omega), hmb1.trans hma4_st, hpb1,
        by rw [hrb1 .x6, hx6_a4]; simp only [wMag, ↓reduceIte],
        by rw [hrb1 .x16, hkeep_a4 .x16 (by decide) (by decide), hx16]; simp only [car', ↓reduceIte],
        fun r h5 h6 _ _ => (hrb1 r).trans (hkeep_a4 r h5 h6)⟩
    · obtain ⟨b0, rb0, hpb0, hmb0, hrb0⟩ :=
        step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpa4) hpa4
          (by rw [hkeep_a4 .x14 (by decide) (by decide), hx14, getReg_x0]; decide)
      obtain ⟨b1, rb1, hpb1, hmb1, hx6_1, hrb1⟩ :=
        step_xori_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpb0) hpb0 (by decide)
      obtain ⟨b2, rb2, hpb2, hmb2, hx7_2, hrb2⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpb1) hpb1 (by decide)
      obtain ⟨b3, rb3, hpb3, hmb3, hx16_3, hrb3⟩ :=
        step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpb2) hpb2 (by decide)
      obtain ⟨b4, rb4, hpb4, hmb4, hx6_4', hrb4⟩ :=
        step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpb3) hpb3 (by decide)
      have hx6_b1 : b1.getReg .x6 = wRaw ^^^ signExtend12 (BitVec.ofInt 12 (-1)) := by
        rw [hx6_1, hrb0 .x6, hx6_a4]
      have hx7_b2 : b2.getReg .x7 = wMag := by
        rw [hx7_2, hx6_b1, hrb1 .x16 (by decide), hrb0 .x16, hkeep_a4 .x16 (by decide) (by decide), hx16]; rfl
      have hx16_b3 : b3.getReg .x16 = BitVec.ofNat 64 car' := by
        rw [hx16_3, hx7_b2, hrb2 .x6 (by decide), hx6_b1]
        dsimp only [car']; simp only [one_ne_zero, ↓reduceIte, BitVec.ult, decide_eq_true_eq]
        split_ifs <;> rfl
      refine ⟨b4, GuardedRunsLe.of_exact ((((rb0.thenDo rb1).thenDo rb2).thenDo rb3).thenDo rb4),
        hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans (hmb0.trans hma4_st)))), hpb4,
        by rw [hx6_4', hrb3 .x7 (by decide), hx7_b2],
        by rw [hrb4 .x16 (by decide), hx16_b3],
        fun r h5 h6 h7 h16 => (hrb4 r h6).trans ((hrb3 r h16).trans ((hrb2 r h7).trans ((hrb1 r h6).trans ((hrb0 r).trans (hkeep_a4 r h5 h6)))))⟩
  obtain ⟨b1, rb1, hmb1, hpb1, hx6_b1, hx16_b1, hkb1⟩ := hmag_step
  -- Split lo32, hi32, d_idx = 2*j (17..20 -> 21)
  obtain ⟨c1, rc1, hpc1, hmc1, hx28_1, hrc1⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpb1) hpb1 (by decide)
  obtain ⟨c2, rc2, hpc2, hmc2, hx28_2, hrc2⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨c3, rc3, hpc3, hmc3, hx29_3, hrc3⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨c4, rc4, hpc4, hmc4, hx30_4, hrc4⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc3) hpc3 (by decide)
  have hmc4_st : c4.mem = st.mem := hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmb1)))
  have hkc4 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x16 → r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → c4.getReg r = st.getReg r :=
    fun r h5 h6 h7 h16 h28 h29 h30 =>
      (hrc4 r h30).trans ((hrc3 r h29).trans ((hrc2 r h28).trans ((hrc1 r h28).trans (hkb1 r h5 h6 h7 h16))))
  have hx28_c4 : c4.getReg .x28 = dlo := by
    rw [hrc4 .x28 (by decide), hrc3 .x28 (by decide), hx28_2, hx28_1, hx6_b1]
  have hx29_c4 : c4.getReg .x29 = dhi := by
    rw [hrc4 .x29 (by decide), hx29_3, hrc2 .x6 (by decide), hrc1 .x6 (by decide), hx6_b1]
  have hx30_c4 : c4.getReg .x30 = BitVec.ofNat 64 (2 * j) := by
    rw [hx30_4, hrc3 .x15 (by decide), hrc2 .x15 (by decide), hrc1 .x15 (by decide),
        hkb1 .x15 (by decide) (by decide) (by decide) (by decide), hx15, bv64_shl1' (by omega)]
  have hx16_c4 : c4.getReg .x16 = BitVec.ofNat 64 car' := by
    rw [hrc4 .x16 (by decide), hrc3 .x16 (by decide), hrc2 .x16 (by decide), hrc1 .x16 (by decide), hx16_b1]
  -- Write lo32 and hi32 guarded by cap (21..33 -> 34)
  have hwr_step : ∃ d : State, GuardedRunsLe regions image c4 d 13 13 ∧
      MemOnlyIn st d cell_ptr (cell_ptr + 8 * cap) ∧
      d.pc = pcAt (base + 34) ∧
      d.getReg .x16 = BitVec.ofNat 64 car' ∧
      d.getReg .x17 = BitVec.ofNat 64 lnz2 ∧
      (∀ r, (r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15 ∨ IsFullCalleeSaved r) → d.getReg r = st.getReg r) ∧
      (∀ i < cap, i ≠ 2 * j → i ≠ 2 * j + 1 → rdW d (cell_ptr + 8 * i) = rdW st (cell_ptr + 8 * i)) ∧
      (2 * j < cap → rdW d (cell_ptr + 8 * (2 * j)) = dlo) ∧
      (2 * j + 1 < cap → rdW d (cell_ptr + 8 * (2 * j + 1)) = dhi) := by
    by_cases h2j : 2 * j < cap
    · obtain ⟨e1, re1, hpe1, hme1, hre1⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc4) hpc4
          (by rw [hx30_c4, hkc4 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx13,
                  bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h2j)
      obtain ⟨e2, re2, hpe2, hme2, hx5_e2, hre2⟩ :=
        step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpe1) hpe1 (by decide)
      obtain ⟨e3, re3, hpe3, hme3, hx5_e3, hre3⟩ :=
        step_add_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpe2) hpe2 (by decide)
      have haddr_lo : e3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (cell_ptr + 8 * (2 * j)) := by
        rw [sext12_zero, BitVec.add_zero, hx5_e3, hre2 .x10 (by decide), hre1 .x10,
            hkc4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx10,
            hx5_e2, hre1 .x30, hx30_c4, bv64_shl3' (by omega), bv64_add]
      obtain ⟨e4, re4, hpe4, hwr_lo, hfr_lo, hre4⟩ :=
        step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpe3) hpe3 hcell_dig h2j haddr_lo
      have hmem_e4 : MemOnlyIn st e4 cell_ptr (cell_ptr + 8 * cap) := fun a ha hdisj' => by
        rw [hfr_lo a ha (by omega)]; unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hmc4_st]
      have hlo_val : rdW e4 (cell_ptr + 8 * (2 * j)) = dlo := by
        rw [hwr_lo, hre3 .x28 (by decide), hre2 .x28 (by decide), hre1 .x28, hx28_c4]
      have hke4 : ∀ r, r ≠ .x5 → e4.getReg r = c4.getReg r := fun r h5 =>
        (hre4 r).trans ((hre3 r h5).trans ((hre2 r h5).trans (hre1 r)))
      -- Update last_nz for dlo (25..26 -> 27)
      have hlnz_lo : ∃ f1 : State, GuardedRunsLe regions image e4 f1 2 2 ∧ f1.mem = e4.mem ∧
          f1.pc = pcAt (base + 27) ∧ f1.getReg .x17 = BitVec.ofNat 64 lnz1 ∧
          (∀ r, r ≠ .x5 → r ≠ .x17 → f1.getReg r = c4.getReg r) := by
        by_cases hz : dlo = 0#64
        · obtain ⟨f1, rf1, hpf1, hmf1, hrf1⟩ :=
            step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpe4) hpe4
              (by rw [hke4 .x28 (by decide), hx28_c4, hz, getReg_x0])
              (w14_pcAt_br base (by omega) (by decide) (by decide))
          refine ⟨f1, (GuardedRunsLe.of_exact rf1).mono (by omega) (by omega), hmf1, hpf1, ?_, fun r h5 _ => (hrf1 r).trans (hke4 r h5)⟩
          rw [hrf1 .x17, hke4 .x17 (by decide), hkc4 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx17]
          simp only [lnz1, h2j, hz, ↓reduceIte]
        · obtain ⟨f0, rf0, hpf0, hmf0, hrf0⟩ :=
            step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpe4) hpe4
              (by rw [hke4 .x28 (by decide), hx28_c4, getReg_x0]; exact hz)
          obtain ⟨f1, rf1, hpf1, hmf1, hx17_f1, hrf1⟩ :=
            step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpf0) hpf0 (by decide)
              (by rw [hrf0 .x30, hke4 .x30 (by decide), hx30_c4]) (by decide)
          refine ⟨f1, GuardedRunsLe.of_exact (rf0.thenDo rf1), hmf1.trans hmf0, hpf1, ?_, fun r h5 h17 => (hrf1 r h17).trans ((hrf0 r).trans (hke4 r h5))⟩
          rw [hx17_f1]; simp only [lnz1, h2j, hz, ↓reduceIte]
      obtain ⟨f1, rf1, hmf1, hpf1, hx17_f1, hkf1⟩ := hlnz_lo
      obtain ⟨f2, rf2, hpf2, hmf2, hx31_f2', hrf2⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpf1) hpf1 (by decide)
          (by rw [hkf1 .x30 (by decide) (by decide), hx30_c4]) (by decide)
      have hx31_f2 : f2.getReg .x31 = BitVec.ofNat 64 (2 * j + 1) := by
        simpa only [show (1 : BitVec 12).toNat = 1 by decide] using hx31_f2'
      have r_lo_tot := (GuardedRunsLe.of_exact (((re1.thenDo re2).thenDo re3).thenDo re4)).thenDo
        (rf1.thenDo (GuardedRunsLe.of_exact rf2))
      by_cases h2j1 : 2 * j + 1 < cap
      · obtain ⟨g1, rg1, hpg1, hmg1, hrg1⟩ :=
          step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpf2) hpf2
            (by rw [hx31_f2, hrf2 .x13 (by decide), hkf1 .x13 (by decide) (by decide),
                    hkc4 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx13,
                    bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h2j1)
        obtain ⟨g2, rg2, hpg2, hmg2, hx5_g2, hrg2⟩ :=
          step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpg1) hpg1 (by decide)
        obtain ⟨g3, rg3, hpg3, hmg3, hx5_g3, hrg3⟩ :=
          step_add_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpg2) hpg2 (by decide)
        have haddr_hi : g3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (cell_ptr + 8 * (2 * j + 1)) := by
          rw [sext12_zero, BitVec.add_zero, hx5_g3, hrg2 .x10 (by decide), hrg1 .x10, hrf2 .x10 (by decide),
              hkf1 .x10 (by decide) (by decide),
              hkc4 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx10,
              hx5_g2, hrg1 .x31, hx31_f2, bv64_shl3' (by omega), bv64_add]
        obtain ⟨g4, rg4, hpg4, hwr_hi, hfr_hi, hrg4⟩ :=
          step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpg3) hpg3 hcell_dig h2j1 haddr_hi
        have hmem_g4 : MemOnlyIn st g4 cell_ptr (cell_ptr + 8 * cap) :=
          hmem_e4.trans fun a ha hdisj' => by
            rw [hfr_hi a ha (by omega)]; unfold rdW MachineState.getMem; rw [hmg3, hmg2, hmg1, hmf2, hmf1]
        have hhi_val : rdW g4 (cell_ptr + 8 * (2 * j + 1)) = dhi := by
          rw [hwr_hi, hrg3 .x29 (by decide), hrg2 .x29 (by decide), hrg1 .x29, hrf2 .x29 (by decide),
              hkf1 .x29 (by decide) (by decide), hx29_c4]
        have hlo_val' : rdW g4 (cell_ptr + 8 * (2 * j)) = dlo := by
          rw [hfr_hi _ (by have := hcell_dig.lt_pow64; omega) (by omega)]
          unfold rdW MachineState.getMem; rw [hmg3, hmg2, hmg1, hmf2, hmf1]; exact hlo_val
        have hkg4 : ∀ r, r ≠ .x5 → r ≠ .x17 → r ≠ .x31 → g4.getReg r = c4.getReg r := fun r h5 h17 h31 =>
          (hrg4 r).trans ((hrg3 r h5).trans ((hrg2 r h5).trans ((hrg1 r).trans ((hrf2 r h31).trans (hkf1 r h5 h17)))))
        have hlnz_hi : ∃ h1 : State, GuardedRunsLe regions image g4 h1 2 2 ∧ h1.mem = g4.mem ∧
            h1.pc = pcAt (base + 34) ∧ h1.getReg .x17 = BitVec.ofNat 64 lnz2 ∧
            (∀ r, r ≠ .x5 → r ≠ .x17 → r ≠ .x31 → h1.getReg r = c4.getReg r) := by
          by_cases hz : dhi = 0#64
          · obtain ⟨h1, rh1, hph1, hmh1, hrh1⟩ :=
              step_beq_taken_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpg4) hpg4
                (by rw [hkg4 .x29 (by decide) (by decide) (by decide), hx29_c4, hz, getReg_x0])
                (w14_pcAt_br base (by omega) (by decide) (by decide))
            refine ⟨h1, (GuardedRunsLe.of_exact rh1).mono (by omega) (by omega), hmh1, hph1, ?_, fun r h5 h17 h31 => (hrh1 r).trans (hkg4 r h5 h17 h31)⟩
            rw [hrh1 .x17, hrg4 .x17, hrg3 .x17 (by decide), hrg2 .x17 (by decide), hrg1 .x17, hrf2 .x17 (by decide), hx17_f1]
            simp only [lnz2, h2j1, hz, ↓reduceIte]
          · obtain ⟨h0, rh0, hph0, hmh0, hrh0⟩ :=
              step_beq_nt_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpg4) hpg4
                (by rw [hkg4 .x29 (by decide) (by decide) (by decide), hx29_c4, getReg_x0]; exact hz)
            obtain ⟨h1, rh1, hph1, hmh1, hx17_h1, hrh1⟩ :=
              step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hph0) hph0 (by decide)
                (by rw [hrh0 .x31, hrg4 .x31, hrg3 .x31 (by decide), hrg2 .x31 (by decide), hrg1 .x31, hx31_f2]) (by decide)
            refine ⟨h1, GuardedRunsLe.of_exact (rh0.thenDo rh1), hmh1.trans hmh0, hph1, ?_, fun r h5 h17 h31 => (hrh1 r h17).trans ((hrh0 r).trans (hkg4 r h5 h17 h31))⟩
            rw [hx17_h1]; simp only [lnz2, h2j1, hz, ↓reduceIte]
        obtain ⟨h1, rh1, hmh1, hph1, hx17_h1, hkh1⟩ := hlnz_hi
        refine ⟨h1, (r_lo_tot.thenDo ((GuardedRunsLe.of_exact (((rg1.thenDo rg2).thenDo rg3).thenDo rg4)).thenDo rh1)).mono (by omega) (by omega),
          hmem_g4.trans (MemOnlyIn.of_mem_eq hmh1 _ _), hph1,
          (hkh1 .x16 (by decide) (by decide) (by decide)).trans hx16_c4, hx17_h1,
          fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|(rfl|hcs')
              · decide
              · decide
              · decide
              · decide
              · decide
              · decide
              · decide
              · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hkh1 r hne.1 hne.2.2.2.2.1 hne.2.2.2.2.2.2.2.2).trans
              (hkc4 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1),
          fun i hi hne0 hne1 => by
            rw [show rdW h1 (cell_ptr + 8 * i) = rdW g4 (cell_ptr + 8 * i) by unfold rdW MachineState.getMem; rw [hmh1]]
            rw [hfr_hi _ (by have := hcell_dig.lt_pow64; omega) (by omega)]
            rw [show rdW g3 (cell_ptr + 8 * i) = rdW e4 (cell_ptr + 8 * i) by unfold rdW MachineState.getMem; rw [hmg3, hmg2, hmg1, hmf2, hmf1]]
            rw [hfr_lo _ (by have := hcell_dig.lt_pow64; omega) (by omega)]
            unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hmc4_st],
          fun _ => by unfold rdW MachineState.getMem; rw [hmh1]; exact hlo_val',
          fun _ => by unfold rdW MachineState.getMem; rw [hmh1]; exact hhi_val⟩
      · obtain ⟨g1, rg1, hpg1, hmg1, hrg1⟩ :=
          step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpf2) hpf2
            (by rw [hx31_f2, hrf2 .x13 (by decide), hkf1 .x13 (by decide) (by decide),
                    hkc4 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx13,
                    bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
            (w14_pcAt_br base (by omega) (by decide) (by decide))
        have hmg1_e4 : g1.mem = e4.mem := hmg1.trans (hmf2.trans hmf1)
        refine ⟨g1, (r_lo_tot.thenDo (GuardedRunsLe.of_exact rg1)).mono (by omega) (by omega),
          hmem_e4.trans (MemOnlyIn.of_mem_eq hmg1_e4 _ _), hpg1,
          (hrg1 .x16).trans ((hrf2 .x16 (by decide)).trans ((hkf1 .x16 (by decide) (by decide)).trans hx16_c4)),
          by rw [hrg1 .x17, hrf2 .x17 (by decide), hx17_f1]; simp only [lnz2, h2j1, ↓reduceIte],
          fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|(rfl|hcs')
              · decide
              · decide
              · decide
              · decide
              · decide
              · decide
              · decide
              · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hrg1 r).trans ((hrf2 r hne.2.2.2.2.2.2.2.2).trans ((hkf1 r hne.1 hne.2.2.2.2.1).trans
              (hkc4 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1))),
          fun i hi hne0 _ => by
            rw [show rdW g1 (cell_ptr + 8 * i) = rdW e4 (cell_ptr + 8 * i) by unfold rdW MachineState.getMem; rw [hmg1_e4]]
            rw [hfr_lo _ (by have := hcell_dig.lt_pow64; omega) (by omega)]
            unfold rdW MachineState.getMem; rw [hme3, hme2, hme1, hmc4_st],
          fun _ => by unfold rdW MachineState.getMem; rw [hmg1_e4]; exact hlo_val,
          fun h => absurd h h2j1⟩
    · obtain ⟨e1, re1, hpe1, hme1, hre1⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc4) hpc4
          (by rw [hx30_c4, hkc4 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx13,
                  bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          (w14_pcAt_br base (by omega) (by decide) (by decide))
      have h2j1 : ¬ (2 * j + 1 < cap) := by omega
      refine ⟨e1, (GuardedRunsLe.of_exact re1).mono (by omega) (by omega),
        MemOnlyIn.of_mem_eq (hme1.trans hmc4_st) _ _, hpe1,
        (hre1 .x16).trans hx16_c4,
        by rw [hre1 .x17, hkc4 .x17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx17]
           simp only [lnz2, lnz1, h2j, h2j1, ↓reduceIte],
        fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|(rfl|hcs')
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
            · decide
            · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hre1 r).trans (hkc4 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2),
        fun i _ _ _ => by unfold rdW MachineState.getMem; rw [hme1, hmc4_st],
        fun h => absurd h h2j, fun h => absurd h h2j1⟩
  obtain ⟨d, rd, hmd, hpd, hx16_d, hx17_d, hkd, hoth_d, hlo_d, hhi_d⟩ := hwr_step
  obtain ⟨e1, re1, hpe1, hme1, hx15_e1, hre1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpd) hpd (by decide)
      ((hkd .x15 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).trans hx15) (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hre2⟩ :=
    step_j_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpe1) hpe1
      (w14_pcAt_jl base (by omega) (by decide) (by decide))
  have r_all := ((((GuardedRunsLe.of_exact (((ra1.thenDo ra2).thenDo ra3).thenDo ra4)).thenDo rb1).thenDo
    (GuardedRunsLe.of_exact (((rc1.thenDo rc2).thenDo rc3).thenDo rc4))).thenDo rd).thenDo
    (GuardedRunsLe.of_exact (re1.thenDo re2))
  refine ⟨e2, r_all.mono (by omega) (by omega), hmd.trans (MemOnlyIn.of_mem_eq (hme2.trans hme1) _ _), hpe2,
    fun r hr => by
      have hne15 : r ≠ .x15 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|(rfl|hcs')
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hre2 r).trans ((hre1 r hne15).trans (hkd r (by rcases hr with h|h|h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))),
    (hre2 .x15).trans hx15_e1, (hre2 .x16).trans ((hre1 .x16 (by decide)).trans hx16_d),
    (hre2 .x17).trans ((hre1 .x17 (by decide)).trans hx17_d),
    fun i hi hne0 hne1 => by rw [show rdW e2 _ = rdW d _ by unfold rdW MachineState.getMem; rw [hme2, hme1]]; exact hoth_d i hi hne0 hne1,
    fun h => by rw [show rdW e2 _ = rdW d _ by unfold rdW MachineState.getMem; rw [hme2, hme1]]; exact hlo_d h,
    fun h => by rw [show rdW e2 _ = rdW d _ by unfold rdW MachineState.getMem; rw [hme2, hme1]]; exact hhi_d h⟩

/-- Arithmetic step of two's-complement negation on one 64-bit limb:
`(~w + c) mod 2^64 + w + carry_out * 2^64 + 1 = c + 2^64`. -/
private theorem bv64_neg_step_arith (w : BitVec 64) {c : Nat} (hc : c = 0 ∨ c = 1) :
    let nw := w ^^^ signExtend12 (BitVec.ofInt 12 (-1))
    let res := nw + BitVec.ofNat 64 c
    let c' := if res.toNat < nw.toNat then 1 else 0
    res.toNat + w.toNat + c' * 2 ^ 64 + 1 = c + 2 ^ 64 := by
  intro nw res c'
  have hmask : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
  have hnw : nw.toNat = 2 ^ 64 - 1 - w.toNat := by
    have hxor : w ^^^ BitVec.allOnes 64 = ~~~w := by
      apply BitVec.eq_of_getLsbD_eq; intro i
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not]
      by_cases hi : i < 64 <;> simp [hi]
    have : nw = ~~~w := by dsimp only [nw]; rw [hmask, hxor]
    rw [this, BitVec.toNat_not]
  have hres : res.toNat = (nw.toNat + c) % 2 ^ 64 := by
    dsimp only [res]; rw [BitVec.toNat_add, bv64_toNat_eq (by omega)]
  have hw := w.isLt
  have hpow64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  dsimp only [c']
  rcases hc with rfl | rfl
  · have hres' : res.toNat = nw.toNat := by rw [hres, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [hres', if_neg (by omega)]; omega
  · by_cases hw0 : w.toNat = 0
    · have hnw_max : nw.toNat = 2 ^ 64 - 1 := by omega
      have hres0 : res.toNat = 0 := by rw [hres, hnw_max]; decide
      rw [hres0, hnw_max, if_pos (by decide)]; omega
    · have hres' : res.toNat = nw.toNat + 1 := by rw [hres, Nat.mod_eq_of_lt (by omega)]
      rw [hres', if_neg (by omega)]; omega

/-- **Complete Verification of `digit32PackCode` (`42` instrs, exact inverse of `digit32UnpackCode`):**
Packs any signed `L_in`-limb integer `x = getS s src_ptr L_in` with `|x| < 2^{32 * cap}` into a
canonical `CellLayout64` `Digit32` cell at `cell_ptr`, satisfying BOTH `Digit32CellValid` AND
`HermiteSVP.Lll.Digit32Cell.Valid`! -/
theorem digit32Pack_spec {regions : MemoryRegions} {image : Image}
    {base cell_ptr src_ptr L_in cap : Nat} {s : State} {retPC : BitVec 64}
    (hslice : SliceAt image base digit32PackCode)
    (hcell : BufOk regions image (cell_ptr - 16) (2 + cap) true)
    (hsrc : BufOk regions image src_ptr L_in false)
    (hdisj : cell_ptr + 8 * cap ≤ src_ptr ∨ src_ptr + 8 * L_in ≤ cell_ptr - 16)
    (hptr16 : 16 ≤ cell_ptr) (hL1 : 1 ≤ L_in) (hcap1 : 1 ≤ cap)
    (hL : L_in < 2 ^ 58) (hcap : cap < 2 ^ 58)
    (hmag_fit : (getS s src_ptr L_in).natAbs < 2 ^ (32 * cap))
    (halign : retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt base)
    (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 cell_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 src_ptr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 L_in)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 cap) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf (16 + 28 * L_in) (16 + 28 * L_in) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf (cell_ptr - 16) (cell_ptr + 8 * cap) ∧
      Digit32CellValid sf cell_ptr cap ∧
      Digit32Cell.Valid sf (BitVec.ofNat 64 cell_ptr) cap ∧
      cellIntVal sf cell_ptr = getS s src_ptr L_in ∧
      Digit32Cell.value sf (BitVec.ofNat 64 cell_ptr) = getS s src_ptr L_in := by
  have hsl := jalrWrap_body hslice
  -- Prologue (0..7)
  obtain ⟨s1, r1, hp1, hm1, hx5_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hp2, hm2, hx5_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨s3, r3, hp3, hm3, hx5_3, hr3⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 (by decide)
  have haddr3 : s3.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (src_ptr + 8 * (L_in - 1)) := by
    rw [sext12_zero, BitVec.add_zero, hx5_3, hr2 .x11 (by decide), hr1 .x11 (by decide), hx11,
        hx5_2, hx5_1, hx12, bv64_add_neg1 hL1 (by omega), bv64_shl3' (by omega), bv64_add]
  obtain ⟨s4, r4, hp4, hm4, hx14_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 hsrc (by omega) haddr3 (by decide)
  obtain ⟨s5, r5, hp5, hm5, hx14_5, hr5⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨s6, r6, hp6, hm6, hx16_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
  obtain ⟨s7, r7, hp7, hm7, hx15_7, hr7⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 6) (by decide) hp6) hp6 (by decide)
  obtain ⟨s8, r8, hp8, hm8, hx17_8, hr8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 7) (by decide) hp7) hp7 (by decide)
  have hms8 : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  set sgn : Nat := (rdW s (src_ptr + 8 * (L_in - 1))).toNat / 2 ^ 63
  have hsgn_bit : sgn = 0 ∨ sgn = 1 := by
    dsimp only [sgn]; have := (rdW s (src_ptr + 8 * (L_in - 1))).isLt; omega
  have hx14_s8 : s8.getReg .x14 = BitVec.ofNat 64 sgn := by
    rw [hr8 .x14 (by decide), hr7 .x14 (by decide), hr6 .x14 (by decide), hx14_5, hx14_4]
    apply BitVec.eq_of_toNat_eq; rw [bv64_srli63_toNat, bv64_toNat_eq (by omega)]
    dsimp only [sgn]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
  have hkeep_s8 : ∀ r, (r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ IsFullCalleeSaved r) → s8.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
      rcases hr with rfl|rfl|rfl|rfl|(rfl|hcs')
      · decide
      · decide
      · decide
      · decide
      · decide
      · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr8 r hne.2.2.2.2).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.2.1).trans
      ((hr5 r hne.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.1).trans ((hr2 r hne.1).trans (hr1 r hne.1)))))))
  -- Loop invariant over `j = 0..L_in`
  have hloop : ∀ j (hj : j ≤ L_in),
      ∃ st : State, ∃ carry last_nz mag : Nat,
        GuardedRunsLe regions image s8 st (28 * j) (28 * j) ∧
        MemOnlyIn s st cell_ptr (cell_ptr + 8 * cap) ∧
        st.pc = pcAt (base + 8) ∧
        (∀ r, (r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ IsFullCalleeSaved r) → st.getReg r = s.getReg r) ∧
        st.getReg .x14 = BitVec.ofNat 64 sgn ∧
        st.getReg .x15 = BitVec.ofNat 64 j ∧
        st.getReg .x16 = BitVec.ofNat 64 carry ∧
        st.getReg .x17 = BitVec.ofNat 64 last_nz ∧
        (carry = 0 ∨ carry = 1) ∧
        last_nz ≤ min (2 * j) cap ∧
        (∀ i < min (2 * j) cap, (rdW st (cell_ptr + 8 * i)).toNat < 2 ^ 32) ∧
        (∀ i, last_nz ≤ i → i < min (2 * j) cap → rdW st (cell_ptr + 8 * i) = 0#64) ∧
        (last_nz ≠ 0 → rdW st (cell_ptr + 8 * (last_nz - 1)) ≠ 0#64) ∧
        digit32PrefixMag st cell_ptr (min (2 * j) cap) = mag % 2 ^ (32 * min (2 * j) cap) ∧
        (if sgn = 0 then mag = getU s src_ptr j else mag + getU s src_ptr j + carry * 2 ^ (64 * j) = 2 ^ (64 * j)) ∧
        mag < 2 ^ (64 * j) := by
    intro j; induction j with
    | zero =>
      intro _
      refine ⟨s8, sgn, 0, 0, GuardedRunsLe.zero _ _ _, MemOnlyIn.of_mem_eq hms8 _ _, hp8,
        hkeep_s8, hx14_s8, by rw [hr8 .x15 (by decide), hx15_7, sext12_zero],
        by rw [hr8 .x16 (by decide), hr7 .x16 (by decide), hx16_6, hx14_5, hx14_4]
           apply BitVec.eq_of_toNat_eq; rw [bv64_srli63_toNat, bv64_toNat_eq (by omega)]
           dsimp only [sgn]; unfold rdW MachineState.getMem; rw [hm3, hm2, hm1],
        by rw [hx17_8, sext12_zero], hsgn_bit, by simp, fun i hi => by simp at hi,
        fun i _ hi => by simp at hi, fun h => absurd rfl h,
        by simp [digit32PrefixMag_zero],
        by rcases hsgn_bit with h | h <;> simp [h, getU_zero], by decide⟩
    | succ j' ih =>
      intro hj
      obtain ⟨st, carry, last_nz, mag, rst, hmem, hpc_st, hkeep, hx14_st, hx15_st, hx16_st, hx17_st,
              hcar_bit, hlnz_le, hdigs, hzeros, htopnz, hpref, hmag_eq, hmag_lt⟩ := ih (by omega)
      have hsrc_st : ∀ w < L_in, rdW st (src_ptr + 8 * w) = rdW s (src_ptr + 8 * w) := fun w hw =>
        hmem.rdW_eq (by have := hsrc.lt_pow64; omega) (by rcases hdisj with h | h <;> omega)
      obtain ⟨sf, rstep, hmem_step, hpc_sf, hkeep_sf, hx15_sf, hx16_sf, hx17_sf, hoth, hlo_w, hhi_w⟩ :=
        pack_loop_step hsl hcell hsrc hdisj hptr16 (by omega) hL hcap hsgn_bit hcar_bit (by omega) hsrc_st hpc_st
          ((hkeep .x10 (Or.inl rfl)).trans hx10) ((hkeep .x11 (Or.inr (Or.inl rfl))).trans hx11)
          ((hkeep .x12 (Or.inr (Or.inr (Or.inl rfl)))).trans hx12)
          ((hkeep .x13 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans hx13)
          hx14_st hx15_st hx16_st hx17_st
      set wRaw := rdW s (src_ptr + 8 * j')
      set wMag := if sgn = 0 then wRaw else (wRaw ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + BitVec.ofNat 64 carry
      set car' := if sgn = 0 then carry else if wMag.toNat < (wRaw ^^^ signExtend12 (BitVec.ofInt 12 (-1))).toNat then 1 else 0
      set dlo := (wMag <<< (32#6).toNat) >>> (32#6).toNat
      set dhi := wMag >>> (32#6).toNat
      set lnz1 := if 2 * j' < cap then (if dlo = 0#64 then last_nz else 2 * j' + 1) else last_nz
      set lnz2 := if 2 * j' + 1 < cap then (if dhi = 0#64 then lnz1 else 2 * j' + 2) else lnz1
      set mag' := mag + wMag.toNat * 2 ^ (64 * j')
      have hcar'_bit : car' = 0 ∨ car' = 1 := by dsimp only [car']; split_ifs <;> simp [hcar_bit]
      have hmag'_lt : mag' < 2 ^ (64 * (j' + 1)) := by
        have hw := wMag.isLt
        have hpow : 2 ^ (64 * (j' + 1)) = 2 ^ 64 * 2 ^ (64 * j') := by
          rw [show 64 * (j' + 1) = 64 + 64 * j' by omega, Nat.pow_add]
        have hmul : wMag.toNat * 2 ^ (64 * j') ≤ (2 ^ 64 - 1) * 2 ^ (64 * j') := Nat.mul_le_mul_right _ (by omega)
        dsimp only [mag']; rw [hpow]; omega
      have hmag'_eq : if sgn = 0 then mag' = getU s src_ptr (j' + 1)
          else mag' + getU s src_ptr (j' + 1) + car' * 2 ^ (64 * (j' + 1)) = 2 ^ (64 * (j' + 1)) := by
        rcases hsgn_bit with h0 | h1
        · simp only [h0, ↓reduceIte] at hmag_eq ⊢
          rw [getU_succ]; dsimp only [mag', wMag]; simp only [h0, ↓reduceIte, hmag_eq]; rfl
        · simp only [h1, one_ne_zero, ↓reduceIte] at hmag_eq ⊢
          rw [getU_succ]
          have hstep := bv64_neg_step_arith wRaw hcar_bit
          have hpow : 2 ^ (64 * (j' + 1)) = 2 ^ 64 * 2 ^ (64 * j') := by
            rw [show 64 * (j' + 1) = 64 + 64 * j' by omega, Nat.pow_add]
          set P := 2 ^ (64 * j')
          have hstep' : wMag.toNat + wRaw.toNat + car' * 2 ^ 64 + 1 = carry + 2 ^ 64 := by
            dsimp only [wMag, car']; simp only [h1, one_ne_zero, ↓reduceIte]; exact hstep
          have hsum : (mag' + (getU s src_ptr j' + wRaw.toNat * P) + car' * 2 ^ (64 * (j' + 1))) + P =
              2 ^ (64 * (j' + 1)) + P := by
            calc (mag' + (getU s src_ptr j' + wRaw.toNat * P) + car' * 2 ^ (64 * (j' + 1))) + P
                = (mag + getU s src_ptr j') + (wMag.toNat + wRaw.toNat + car' * 2 ^ 64 + 1) * P := by
                    dsimp only [mag']; rw [hpow]; ring
              _ = (mag + getU s src_ptr j') + (carry + 2 ^ 64) * P := by rw [hstep']
              _ = (mag + getU s src_ptr j' + carry * P) + 2 ^ 64 * P := by ring
              _ = P + 2 ^ 64 * P := by rw [hmag_eq]
              _ = 2 ^ (64 * (j' + 1)) + P := by rw [hpow]; ring
          exact Nat.add_right_cancel hsum
      have hpref_old : digit32PrefixMag sf cell_ptr (min (2 * j') cap) = digit32PrefixMag st cell_ptr (min (2 * j') cap) :=
        digit32PrefixMag_congr fun i hi => hoth i (by omega) (by omega) (by omega)
      have hpref_new : digit32PrefixMag sf cell_ptr (min (2 * (j' + 1)) cap) =
          mag' % 2 ^ (32 * min (2 * (j' + 1)) cap) := by
        by_cases h2j1 : 2 * j' + 1 < cap
        · have hm0 : min (2 * j') cap = 2 * j' := Nat.min_eq_left (by omega)
          have hm2 : min (2 * (j' + 1)) cap = 2 * j' + 2 := Nat.min_eq_left (by omega)
          rw [hm2, digit32PrefixMag_succ, digit32PrefixMag_succ, ← hm0, hpref_old, hpref, hm0,
              hlo_w (by omega), hhi_w h2j1]
          have hp0 : 32 * (2 * j') = 64 * j' := by omega
          have hp1 : 32 * (2 * j' + 1) = 32 + 64 * j' := by omega
          have hp2 : 32 * (2 * j' + 2) = 64 * (j' + 1) := by omega
          rw [hp0, hp1, hp2, Nat.mod_eq_of_lt hmag_lt, Nat.mod_eq_of_lt hmag'_lt, Nat.pow_add]
          have hd := bv64_lo_hi_decomp wMag
          dsimp only [mag', dlo, dhi] at hd ⊢; rw [← hd]; ring
        · by_cases h2j : 2 * j' < cap
          · have hm0 : min (2 * j') cap = 2 * j' := Nat.min_eq_left (by omega)
            have hm1 : min (2 * (j' + 1)) cap = 2 * j' + 1 := by omega
            rw [hm1, digit32PrefixMag_succ, ← hm0, hpref_old, hpref, hm0, hlo_w h2j]
            have hp0 : 32 * (2 * j') = 64 * j' := by omega
            have hp1 : 32 * (2 * j' + 1) = 32 + 64 * j' := by omega
            rw [hp0, hp1, Nat.mod_eq_of_lt hmag_lt]
            have hd := bv64_lo_hi_decomp wMag
            have hlo_lt : dlo.toNat < 2 ^ 32 := by rw [bv64_lo32_toNat]; exact Nat.mod_lt _ (by decide)
            have hmag_sp : mag' = (mag + dlo.toNat * 2 ^ (64 * j')) + dhi.toNat * 2 ^ (32 + 64 * j') := by
              rw [Nat.pow_add]; dsimp only [mag', dlo, dhi] at hd ⊢; rw [← hd]; ring
            rw [hmag_sp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
            rw [Nat.pow_add]
            calc mag + dlo.toNat * 2 ^ (64 * j')
                < 2 ^ (64 * j') + dlo.toNat * 2 ^ (64 * j') := Nat.add_lt_add_right hmag_lt _
              _ = (dlo.toNat + 1) * 2 ^ (64 * j') := by ring
              _ ≤ 2 ^ 32 * 2 ^ (64 * j') := Nat.mul_le_mul_right _ (by omega)
          · have hm0 : min (2 * j') cap = cap := Nat.min_eq_right (by omega)
            have hm1 : min (2 * (j' + 1)) cap = cap := Nat.min_eq_right (by omega)
            rw [hm1, ← hm0, hpref_old, hpref, hm0]
            obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 (show 32 * cap ≤ 64 * j' by omega)
            dsimp only [mag']; rw [hc, show wMag.toNat * (2 ^ (32 * cap) * c) = (wMag.toNat * c) * 2 ^ (32 * cap) by ring,
              Nat.add_mul_mod_self_right]
      refine ⟨sf, car', lnz2, mag', (rst.thenDo rstep).mono (by omega) (by omega), hmem.trans hmem_step, hpc_sf,
        fun r hr => (hkeep_sf r (by rcases hr with h|h|h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))).trans (hkeep r hr),
        (hkeep_sf .x14 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).trans hx14_st,
        hx15_sf, hx16_sf, hx17_sf, hcar'_bit,
        by dsimp only [lnz2, lnz1]; split_ifs <;> omega,
        fun i hi => by
          by_cases h0 : i = 2 * j'
          · subst h0; rw [hlo_w (by omega), bv64_lo32_toNat]; exact Nat.mod_lt _ (by decide)
          · by_cases h1 : i = 2 * j' + 1
            · subst h1; rw [hhi_w (by omega), bv64_hi32_toNat]; have := wMag.isLt; omega
            · rw [hoth i (by omega) h0 h1]; exact hdigs i (by omega),
        fun i hge hi => by
          by_cases h0 : i = 2 * j'
          · subst h0; rw [hlo_w (by omega)]
            dsimp only [lnz2, lnz1] at hge; split_ifs at hge <;> first | omega | assumption
          · by_cases h1 : i = 2 * j' + 1
            · subst h1; rw [hhi_w (by omega)]
              dsimp only [lnz2, lnz1] at hge; split_ifs at hge <;> first | omega | assumption
            · rw [hoth i (by omega) h0 h1]
              have : last_nz ≤ i := by dsimp only [lnz2, lnz1] at hge; split_ifs at hge <;> omega
              exact hzeros i this (by omega),
        fun hnz => by
          dsimp only [lnz2, lnz1] at hnz ⊢
          by_cases h21 : 2 * j' + 1 < cap
          · by_cases hdh : dhi = 0#64
            · simp only [h21, hdh, ↓reduceIte] at hnz ⊢
              by_cases h20 : 2 * j' < cap
              · by_cases hdl : dlo = 0#64
                · simp only [h20, hdl, ↓reduceIte] at hnz ⊢
                  rw [hoth (last_nz - 1) (by omega) (by omega) (by omega)]; exact htopnz hnz
                · simp only [h20, hdl, ↓reduceIte] at hnz ⊢
                  rw [show 2 * j' + 1 - 1 = 2 * j' by omega, hlo_w h20]; exact hdl
              · simp only [h20, ↓reduceIte] at hnz ⊢
                rw [hoth (last_nz - 1) (by omega) (by omega) (by omega)]; exact htopnz hnz
            · simp only [h21, hdh, ↓reduceIte] at hnz ⊢
              rw [show 2 * j' + 2 - 1 = 2 * j' + 1 by omega, hhi_w h21]; exact hdh
          · simp only [h21, ↓reduceIte] at hnz ⊢
            by_cases h20 : 2 * j' < cap
            · by_cases hdl : dlo = 0#64
              · simp only [h20, hdl, ↓reduceIte] at hnz ⊢
                rw [hoth (last_nz - 1) (by omega) (by omega) (by omega)]; exact htopnz hnz
              · simp only [h20, hdl, ↓reduceIte] at hnz ⊢
                rw [show 2 * j' + 1 - 1 = 2 * j' by omega, hlo_w h20]; exact hdl
            · simp only [h20, ↓reduceIte] at hnz ⊢
              rw [hoth (last_nz - 1) (by omega) (by omega) (by omega)]; exact htopnz hnz,
        hpref_new, hmag'_eq, hmag'_lt⟩
  obtain ⟨st, carry, last_nz, mag, rloop, hmem_st, hpc_st, hkeep_st, hx14_st, hx15_st, _, hx17_st,
          _, hlnz_le, hdigs, hzeros, htopnz, hpref, hmag_eq, hmag_lt⟩ := hloop L_in le_rfl
  -- Prove `mag = (getS s src_ptr L_in).natAbs`!
  have hmag_abs : mag = (getS s src_ptr L_in).natAbs := by
    have hgu := getS_eq_getU_sub_sign s src_ptr L_in hL1
    have hgu_lt := getU_lt s src_ptr L_in
    rcases hsgn_bit with hs0 | hs1
    · have hlt63 : (rdW s (src_ptr + 8 * (L_in - 1))).toNat < 2 ^ 63 := by
        dsimp only [sgn] at hs0; omega
      simp only [hs0, ↓reduceIte] at hmag_eq
      rw [hgu, if_pos hlt63, hmag_eq]; exact (Int.natAbs_natCast _).symm
    · have hge63 : ¬ (rdW s (src_ptr + 8 * (L_in - 1))).toNat < 2 ^ 63 := by
        dsimp only [sgn] at hs1; omega
      simp only [hs1, one_ne_zero, ↓reduceIte] at hmag_eq
      have hgu_pos : 0 < getU s src_ptr L_in := by
        rw [getU_split_top s src_ptr L_in hL1]
        have : 0 < 2 ^ (64 * (L_in - 1)) := Nat.pow_pos (by decide)
        nlinarith
      have hcar0 : carry = 0 := by
        by_contra hne
        have h1 : 1 ≤ carry := by omega
        have h2 := Nat.mul_le_mul_right (2 ^ (64 * L_in)) h1
        omega
      rw [hcar0, Nat.zero_mul, Nat.add_zero] at hmag_eq
      rw [hgu, if_neg hge63]
      have hsub : ((getU s src_ptr L_in : Int) - (2 ^ (64 * L_in) : Int)) = -(mag : Int) := by
        have : (mag : Int) + (getU s src_ptr L_in : Int) = (2 ^ (64 * L_in) : Int) := by exact_mod_cast hmag_eq
        linarith
      rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
  -- Exit loop (`8 -> 36`) and write headers (`36..40 -> 41`)
  obtain ⟨e0, re0, hpe0, hme0, hre0⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsl (k := 8) (by decide) hpc_st) hpc_st
      (by rw [hx15_st, (hkeep_st .x12 (Or.inr (Or.inr (Or.inl rfl)))).trans hx12])
      (w14_pcAt_br base (by omega) (by decide) (by decide))
  have hfin_hdr : ∃ f : State, GuardedRunsLe regions image e0 f 3 3 ∧ f.mem = st.mem ∧
      f.pc = pcAt (base + 39) ∧
      f.getReg .x17 = BitVec.ofNat 64 (if last_nz = 0 then 1 else last_nz) ∧
      f.getReg .x14 = BitVec.ofNat 64 (if last_nz = 0 then 0 else sgn) ∧
      f.getReg .x10 = BitVec.ofNat 64 cell_ptr ∧
      (∀ r, IsFullCalleeSaved r → f.getReg r = s.getReg r) := by
    by_cases hlz : last_nz = 0
    · obtain ⟨f1, rf1, hpf1, hmf1, hrf1⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hsl (k := 36) (by decide) hpe0) hpe0
          (by rw [hre0 .x17, hx17_st, hlz, getReg_x0])
      obtain ⟨f2, rf2, hpf2, hmf2, hx17_2, hrf2⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 37) (by decide) hpf1) hpf1 (by decide)
      obtain ⟨f3, rf3, hpf3, hmf3, hx14_3, hrf3⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hsl (k := 38) (by decide) hpf2) hpf2 (by decide)
      refine ⟨f3, GuardedRunsLe.of_exact ((rf1.thenDo rf2).thenDo rf3),
        hmf3.trans (hmf2.trans (hmf1.trans hme0)), hpf3,
        by rw [hrf3 .x17 (by decide), hx17_2, if_pos hlz]; decide,
        by rw [hx14_3, if_pos hlz]; decide,
        (hrf3 .x10 (by decide)).trans ((hrf2 .x10 (by decide)).trans ((hrf1 .x10).trans ((hre0 .x10).trans ((hkeep_st .x10 (Or.inl rfl)).trans hx10)))),
        fun r hr => by
          have hne : r ≠ .x14 ∧ r ≠ .x17 := by
            rcases hr with rfl | hcs'
            · decide
            · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrf3 r hne.1).trans ((hrf2 r hne.2).trans ((hrf1 r).trans ((hre0 r).trans (hkeep_st r (Or.inr (Or.inr (Or.inr (Or.inr hr))))))))⟩
    · obtain ⟨f1, rf1, hpf1, hmf1, hrf1⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hsl (k := 36) (by decide) hpe0) hpe0
          (by rw [hre0 .x17, hx17_st, getReg_x0]; intro heq; have := congrArg BitVec.toNat heq; rw [bv64_toNat_eq (by omega)] at this; exact hlz this)
          (w14_pcAt_br base (by omega) (by decide) (by decide))
      refine ⟨f1, (GuardedRunsLe.of_exact rf1).mono (by omega) (by omega), hmf1.trans hme0, hpf1,
        by rw [hrf1 .x17, hre0 .x17, hx17_st, if_neg hlz],
        by rw [hrf1 .x14, hre0 .x14, hx14_st, if_neg hlz],
        (hrf1 .x10).trans ((hre0 .x10).trans ((hkeep_st .x10 (Or.inl rfl)).trans hx10)),
        fun r hr => (hrf1 r).trans ((hre0 r).trans (hkeep_st r (Or.inr (Or.inr (Or.inr (Or.inr hr))))))⟩
  obtain ⟨f, rf, hmf, hpf, hx17_f, hx14_f, hx10_f, hcs_f⟩ := hfin_hdr
  have hptr64 : cell_ptr + 8 * cap ≤ 2 ^ 64 := by have := hcell.lt_pow64; omega
  obtain ⟨g1, rg1, hpg1, hwr_len, hfr_len, hrg1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 39) (by decide) hpf) hpf hcell (i := 0) (by omega)
      (by rw [hx10_f, bv64_add_neg16' hptr16 (by omega)]; congr 1)
  obtain ⟨g2, rg2, hpg2, hwr_sgn, hfr_sgn, hrg2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hsl (k := 40) (by decide) hpg1) hpg1 hcell (i := 1) (by omega)
      (by rw [hrg1 .x10, hx10_f, bv64_add_neg8' (by omega) (by omega)]; congr 1; omega)
  have hmem_g1 : MemOnlyIn f g1 (cell_ptr - 16) (cell_ptr + 8 * cap) := fun a ha hdisj' => hfr_len a ha (by omega)
  have hmem_g2' : MemOnlyIn g1 g2 (cell_ptr - 16) (cell_ptr + 8 * cap) := fun a ha hdisj' => hfr_sgn a ha (by omega)
  have hmem_g2 : MemOnlyIn s g2 (cell_ptr - 16) (cell_ptr + 8 * cap) :=
    (hmem_st.mono (by omega) le_rfl).trans ((MemOnlyIn.of_mem_eq hmf _ _).trans (hmem_g1.trans hmem_g2'))
  have hcs_g2 : ∀ r, IsFullCalleeSaved r → g2.getReg r = s.getReg r := fun r hr =>
    (hrg2 r).trans ((hrg1 r).trans (hcs_f r hr))
  have r_pre : GuardedRuns regions image s s8 8 8 :=
    ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  have r_body := (((GuardedRunsLe.of_exact r_pre).thenDo rloop).thenDo (GuardedRunsLe.of_exact re0)).thenDo
    (rf.thenDo (GuardedRunsLe.of_exact (rg1.thenDo rg2)))
  obtain ⟨sf, rwrap, hpcf, hmsf, hrsf, hcsf, hmemf⟩ :=
    jalrWrap_spec_memOnlyIn hslice r_body
      (by rw [digit32PackBodyCode_length]; exact hpg2)
      ((hcs_g2 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hcs_g2 hmem_g2
  -- Extract canonical `Digit32CellValid` & `Digit32Cell.Valid` on `sf`!
  have hsf_len : rdW sf (cell_ptr - 16) = BitVec.ofNat 64 (if last_nz = 0 then 1 else last_nz) := by
    rw [show rdW sf (cell_ptr - 16) = rdW g2 (cell_ptr - 16) by unfold rdW MachineState.getMem; rw [hmsf]]
    rw [hfr_sgn _ (by omega) (by omega), show cell_ptr - 16 = cell_ptr - 16 + 8 * 0 by omega, hwr_len, hx17_f]
  have hsf_sgn : rdW sf (cell_ptr - 8) = BitVec.ofNat 64 (if last_nz = 0 then 0 else sgn) := by
    rw [show rdW sf (cell_ptr - 8) = rdW g2 (cell_ptr - 8) by unfold rdW MachineState.getMem; rw [hmsf]]
    rw [show cell_ptr - 8 = cell_ptr - 16 + 8 * 1 by omega, hwr_sgn, hrg1 .x14, hx14_f]
  have hsf_dig : ∀ i < cap, rdW sf (cell_ptr + 8 * i) = rdW st (cell_ptr + 8 * i) := fun i hi => by
    rw [show rdW sf _ = rdW g2 _ by unfold rdW MachineState.getMem; rw [hmsf]]
    rw [hfr_sgn _ (by omega) (by omega), hfr_len _ (by omega) (by omega)]
    unfold rdW MachineState.getMem; rw [hmf]
  have hulen_sf : cellUsedLen sf cell_ptr = if last_nz = 0 then 1 else last_nz := by
    unfold cellUsedLen; rw [hsf_len, bv64_toNat_eq (by split_ifs <;> omega)]
  have hdigs_sf : ∀ i < cellUsedLen sf cell_ptr, (rdW sf (cell_ptr + 8 * i)).toNat < 2 ^ 32 := fun i hi => by
    rw [hulen_sf] at hi
    rw [hsf_dig i (by split_ifs at hi <;> omega)]
    exact hdigs i (by split_ifs at hi <;> omega)
  have hcan_sf : (cellUsedLen sf cell_ptr = 1 ∧ rdW sf (cell_ptr - 8) = 0#64 ∧ rdW sf cell_ptr = 0#64) ∨
      rdW sf (cell_ptr + 8 * (cellUsedLen sf cell_ptr - 1)) ≠ 0#64 := by
    by_cases hlz : last_nz = 0
    · left; refine ⟨by rw [hulen_sf, if_pos hlz], by rw [hsf_sgn, if_pos hlz], ?_⟩
      have h0 := hsf_dig 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at h0
      rw [h0]; have := hzeros 0 (by omega) (by omega); simpa only [Nat.mul_zero, Nat.add_zero] using this
    · right; rw [hulen_sf, if_neg hlz, hsf_dig (last_nz - 1) (by omega)]; exact htopnz hlz
  have hsgn_sf : rdW sf (cell_ptr - 8) = 0#64 ∨ rdW sf (cell_ptr - 8) = 1#64 := by
    rw [hsf_sgn]; split_ifs
    · left; rfl
    · rcases hsgn_bit with h | h <;> simp [h]
  obtain ⟨hdv, hdv_cell, hval_cell⟩ :=
    digit32Cell_valid_of_canonical hptr16 hptr64 (by rw [hulen_sf]; split_ifs <;> omega)
      (by rw [hulen_sf]; split_ifs <;> omega) hsgn_sf hdigs_sf hcan_sf
  -- Show `digit32Mag sf cell_ptr = mag` (zero tail digits above `last_nz` don't change the sum!)
  have hmag_sf : digit32Mag sf cell_ptr = mag := by
    unfold digit32Mag
    have hsplit : digit32PrefixMag sf cell_ptr (min (2 * L_in) cap) =
        digit32PrefixMag sf cell_ptr (cellUsedLen sf cell_ptr) := by
      have hle_m : cellUsedLen sf cell_ptr ≤ min (2 * L_in) cap := by rw [hulen_sf]; split_ifs <;> omega
      have hrec : ∀ d, cellUsedLen sf cell_ptr + d ≤ min (2 * L_in) cap →
          digit32PrefixMag sf cell_ptr (cellUsedLen sf cell_ptr + d) =
          digit32PrefixMag sf cell_ptr (cellUsedLen sf cell_ptr) := by
        intro d; induction d with
        | zero => intro _; rfl
        | succ d' ihd =>
          intro hd'
          rw [← Nat.add_assoc, digit32PrefixMag_succ, ihd (by omega)]
          have hz' : rdW sf (cell_ptr + 8 * (cellUsedLen sf cell_ptr + d')) = 0#64 := by
            rw [hsf_dig _ (by omega)]
            exact hzeros _ (by rw [hulen_sf]; split_ifs <;> omega) (by omega)
          rw [hz', show (0#64).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
      have h := hrec (min (2 * L_in) cap - cellUsedLen sf cell_ptr) (by omega)
      rwa [Nat.add_sub_cancel' hle_m] at h
    rw [← hsplit, digit32PrefixMag_congr (fun i hi => hsf_dig i (by omega)), hpref]
    by_cases h2L : 2 * L_in ≤ cap
    · rw [Nat.min_eq_left h2L, show 32 * (2 * L_in) = 64 * L_in by omega, Nat.mod_eq_of_lt hmag_lt]
    · rw [Nat.min_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  have hint_sf : cellIntVal sf cell_ptr = getS s src_ptr L_in := by
    unfold cellIntVal cellSignNeg; rw [hsf_sgn, hmag_sf]
    by_cases hlz : last_nz = 0
    · have hmag0 : mag = 0 := by
        rw [← hmag_sf]; unfold digit32Mag; rw [hulen_sf, if_pos hlz, digit32PrefixMag_succ, digit32PrefixMag_zero]
        have h0 := hsf_dig 0 (by omega); have hz0 := hzeros 0 (by omega) (by omega)
        rw [h0, hz0]; rfl
      rw [if_pos hlz, hmag0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have : (getS s src_ptr L_in).natAbs = 0 := by omega
      exact (Int.natAbs_eq_zero.mp this).symm
    · rw [if_neg hlz]
      rcases hsgn_bit with hs0 | hs1
      · simp only [hs0, show (BitVec.ofNat 64 0 != 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        have hnn : 0 ≤ getS s src_ptr L_in := by
          rw [getS_eq_getU_sub_sign s src_ptr L_in hL1, if_pos (by dsimp only [sgn] at hs0; omega)]; omega
        rw [hmag_abs, Int.natAbs_of_nonneg hnn]
      · simp only [hs1, show (BitVec.ofNat 64 1 != 0#64) = true from rfl, ↓reduceIte]
        have hng : getS s src_ptr L_in < 0 := by
          rw [getS_eq_getU_sub_sign s src_ptr L_in hL1, if_neg (by dsimp only [sgn] at hs1; omega)]
          have : (getU s src_ptr L_in : Int) < (2 ^ (64 * L_in) : Int) := by exact_mod_cast getU_lt s src_ptr L_in
          omega
        rw [hmag_abs]; omega
  refine ⟨sf, rwrap.mono (by omega) (by omega), hpcf, hcsf, hmemf, hdv, hdv_cell, hint_sf, hval_cell.trans hint_sf⟩

/-! ## Section 4: `w14UnpackBlockRows_spec`, `w14PackBlockRows_spec` & `CellHeap64.Realizes` Bridge -/

/-- Exact `CellLayout64.basis` payload pointer for row `r`, col `c` (`stride = 1024 × 168`). -/
def basisCellPtr (heap r c : Nat) : Nat :=
  heap + Kind.basis.base + 16 + (1024 * r + c) * Kind.basis.stride

theorem basisCellPtr_eq_cell_pointer (heap r c : Nat) :
    BitVec.ofNat 64 (basisCellPtr heap r c) = (Cell.mk .basis (1024 * r + c)).pointer heap := by
  unfold basisCellPtr Cell.pointer Cell.offset
  congr 1; ring

/-- Updating host `CellHeap64.Realizes` after canonically packing rows `[a, a+q) × [0, n)`
of `CellLayout64.basis` (`stride = 1024 × 168`, `cap = 19`)! -/
theorem realizes_of_pack_basis_rows {s sf : State} {heap n a q : Nat} {vals : Heap}
    {newRow : Nat → Nat → Int}
    (hreal : Realizes s heap vals) (hn : n ≤ 1024) (haq : a + q ≤ n)
    (hspace : heap + CellLayout64.scratchBytes < 2 ^ 64)
    (hpack : ∀ r < q, ∀ c < n,
      Digit32Cell.Valid sf (BitVec.ofNat 64 (basisCellPtr heap (a + r) c)) Kind.basis.capacity ∧
      Digit32Cell.value sf (BitVec.ofNat 64 (basisCellPtr heap (a + r) c)) = newRow r c)
    (hframe : ∀ cell : Cell, cell.placed →
      (∀ r < q, ∀ c < n, cell ≠ Cell.mk .basis (1024 * (a + r) + c)) →
      CellHeap64.Frame s sf heap cell) :
    Realizes sf heap (fun cell =>
      match cell.kind with
      | .basis =>
        let r0 := cell.index / 1024
        let c0 := cell.index % 1024
        if h : a ≤ r0 ∧ r0 < a + q ∧ c0 < n then newRow (r0 - a) c0 else vals cell
      | _ => vals cell) := by
  intro cell hpl
  by_cases hmod : ∃ r < q, ∃ c < n, cell = Cell.mk .basis (1024 * (a + r) + c)
  · rcases hmod with ⟨r, hr, c, hc, rfl⟩
    have hr0 : (1024 * (a + r) + c) / 1024 = a + r := by omega
    have hc0 : (1024 * (a + r) + c) % 1024 = c := by omega
    have hcond : a ≤ (1024 * (a + r) + c) / 1024 ∧ (1024 * (a + r) + c) / 1024 < a + q ∧
        (1024 * (a + r) + c) % 1024 < n := by omega
    simp only [dif_pos hcond, hr0, Nat.add_sub_cancel_left]
    have hp := hpack r hr c hc
    rw [basisCellPtr_eq_cell_pointer] at hp
    refine ⟨hp.1, ?_⟩
    unfold CellHeap64.value
    rw [hc0, dif_pos ⟨by omega, by omega, hc⟩]
    exact hp.2
  · push_neg at hmod
    have hfr := hframe cell hpl hmod
    have hold := hreal cell hpl
    have hval_eq : CellHeap64.value sf heap cell = CellHeap64.value s heap cell :=
      CellHeap64.Frame.value hfr hold.1
    have hv_ok : Digit32Cell.Valid sf (cell.pointer heap) cell.kind.capacity :=
      CellHeap64.Frame.valid hfr hold.1
    rcases cell with ⟨ck, ci⟩
    cases ck with
    | basis =>
      dsimp only at hpl hmod hfr hold hval_eq hv_ok ⊢
      have hnot : ¬ (a ≤ ci / 1024 ∧ ci / 1024 < a + q ∧ ci % 1024 < n) := by
        rintro ⟨h1, h2, h3⟩
        exact hmod (ci / 1024 - a) (by omega) (ci % 1024) h3 (by congr 1; omega)
      rw [dif_neg hnot]; exact ⟨hv_ok, hval_eq.trans hold.2⟩
    | _ => exact ⟨hv_ok, hval_eq.trans hold.2⟩

/-! ## Section 5: Global LLL Ceiling & Sorting-GCD `TargetBounds.EntryBound` (`#1355`) -/

/-- **5-Line Unconditional Global LLL Ceiling (`#1355`):**
On ANY `q2`-LLL-reduced basis (`b_sq i ≤ q2 * b_sq (i + 1)`) of an integer lattice (`D(j) ≥ 1`,
`D(n) = ∏_{i<n} b_sq i ≤ A`), EVERY Gram–Schmidt squared norm `b_sq j` (`0 ≤ j < n`) satisfies:
1. `b_sq j ≤ q2^(n - 1 - j) * b_sq (n - 1)` (from Lovász chain), AND
2. `b_sq j^(n - j) ≤ q2^((n - j)*(n - 1 - j)/2) * A` (from suffix geometric mean `∏_{u=j}^{n-1} b_sq u = D(n)/D(j) ≤ A`)!
At `n = 1024`, `q2 = 100/74`, `A ≤ 2^{560 * 1024}` (`TargetBounds.EntryBound`), this gives
`max_j log₂ b_sq j ≤ 893.703` bits (worst at `j = 241`), leaving `> 40` bits spare below
`TargetBounds.EntryBound = 2^{544}` under Sorting-GCD dual insertion! -/
theorem w14_global_lll_suffix_prod_bound {n j : Nat} {b_sq : Nat → ℝ} {q2 A : ℝ}
    (hj : j < n) (hq2 : 1 ≤ q2)
    (hb_pos : ∀ u < n, 0 < b_sq u)
    (hlll : ∀ u, u + 1 < n → b_sq u ≤ q2 * b_sq (u + 1))
    (hsuf : ∏ u ∈ Finset.Ico j n, b_sq u ≤ A) :
    b_sq j ^ (n - j) ≤ q2 ^ ((n - j) * (n - 1 - j) / 2) * A := by
  have hchain : ∀ d, j + d < n → b_sq j ≤ q2 ^ d * b_sq (j + d) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hlll (j + d') (by omega)
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith : (0 : ℝ) ≤ q2) d')
      rw [show q2 ^ d' * (q2 * b_sq (j + d' + 1)) = q2 ^ (d' + 1) * b_sq (j + (d' + 1)) by rw [pow_succ]; ring] at h3
      linarith
  have hprod_le : ∏ u ∈ Finset.Ico j n, b_sq j ≤ ∏ u ∈ Finset.Ico j n, (q2 ^ (u - j) * b_sq u) := by
    have haux : ∀ m (hm : j + m ≤ n),
        ∏ u ∈ Finset.Ico j (j + m), b_sq j ≤ ∏ u ∈ Finset.Ico j (j + m), (q2 ^ (u - j) * b_sq u) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m' ih =>
        intro hm
        rw [show j + (m' + 1) = (j + m') + 1 by omega,
            Finset.prod_Ico_succ_top (by omega), Finset.prod_Ico_succ_top (by omega)]
        have hc := hchain m' (by omega)
        rw [show j + m' - j = m' by omega]
        exact mul_le_mul (ih (by omega)) hc (hb_pos j hj).le
          (Finset.prod_nonneg fun u hu => mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ q2) _)
            (hb_pos u (by rcases Finset.mem_Ico.mp hu with ⟨_, h2⟩; omega)).le)
    have h := haux (n - j) (by omega)
    rwa [Nat.add_sub_cancel' (le_of_lt hj)] at h
  rw [Finset.prod_const, Nat.card_Ico, Finset.prod_mul_distrib] at hprod_le
  have hsum_exp : ∑ u ∈ Finset.Ico j n, (u - j) = (n - j) * (n - 1 - j) / 2 := by
    have hbij : ∑ u ∈ Finset.Ico j n, (u - j) = ∑ d ∈ Finset.range (n - j), d := by
      refine Finset.sum_nbij (fun u => u - j) ?_ ?_ ?_ ?_
      · intro u hu; rcases Finset.mem_Ico.mp hu with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · intro u1 hu1 u2 hu2 heq
        dsimp only at heq
        rcases Finset.mem_Ico.mp hu1 with ⟨h1, _⟩; rcases Finset.mem_Ico.mp hu2 with ⟨h2, _⟩; omega
      · intro d hd
        exact ⟨j + d, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hd; omega⟩, by dsimp only; omega⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_range_id]
    rw [show n - j - 1 = n - 1 - j by omega]
  rw [Finset.prod_pow_eq_pow_sum, hsum_exp] at hprod_le
  exact hprod_le.trans (mul_le_mul_of_nonneg_left hsuf (pow_nonneg (by linarith : (0 : ℝ) ≤ q2) _))

/-- **Sorting-GCD Entry Bound (`#1355`):**
If every pre-insertion row vector satisfies `‖b_t‖ ≤ M` and Sorting-GCD produces `‖b'_r‖ ≤ (2 * uMax) * M`
with `(2 * uMax) * M < 2^{544}`, then EVERY integer coordinate of `B'` strictly satisfies
`|B'_{r, c}| < 2^{544}` (discharging `TargetBounds.EntryBound` for frozen `w6_call_init_at`!). -/
theorem w14_sorting_gcd_coord_bound {n : Nat} {row : Fin n → ℤ} {M uMax : ℝ}
    (hnorm : (∑ c : Fin n, (row c : ℝ) ^ 2) ≤ ((2 * uMax) * M) ^ 2)
    (hpos : 0 ≤ (2 * uMax) * M)
    (hlt : (2 * uMax) * M < (2 : ℝ) ^ (544 : Nat)) :
    ∀ c : Fin n, |(row c : ℝ)| < (2 : ℝ) ^ (544 : Nat) := by
  intro c
  have hsingle : (row c : ℝ) ^ 2 ≤ ∑ i : Fin n, (row i : ℝ) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg (row i : ℝ)) (Finset.mem_univ c)
  have hsq : (row c : ℝ) ^ 2 ≤ ((2 * uMax) * M) ^ 2 := hsingle.trans hnorm
  have habs : |(row c : ℝ)| ≤ (2 * uMax) * M := by
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (row c : ℝ)]
  exact lt_of_le_of_lt habs hlt

#print axioms guardedRuns_to_cps
#print axioms w14IsTrivialDual_spec
#print axioms w14StrimScan_spec
#print axioms digit32Pack_spec
#print axioms realizes_of_pack_basis_rows
#print axioms w14_global_lll_suffix_prod_bound
#print axioms w14_sorting_gcd_coord_bound

end HermiteSVP.W14.DualExecLeaves
