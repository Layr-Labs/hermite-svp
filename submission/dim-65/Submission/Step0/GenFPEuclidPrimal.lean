import Submission.Step0.GenFPEuclidSub

/-!
# Relocatable Primal Euclid (`GenFPEuclidPrimal`)

100% relocatable Primal Euclid (`fpEuclidPrimalCode`, `140` instrs, `fpEuclidPrimal_spec`):
adjacent Euclidean reduction `r = q - 1` down to `1` preserving `primalPhi`, `SameRowBlock`,
`SameRowLat`, `|det|`, and all 13 `IsCalleeSaved` registers, certifying `1 ≤ g = gcd(x)` and
`B'[a] = (∑ t < q, x t * B[a + t]) / g`. Re-exported by `Submission.Step0.GenFPEuclid`.
-/

set_option autoImplicit false

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common
open HermiteSVP.AnthropicLattice.FPDBKZ (SameRowBlock)
open HermiteSVP.AnthropicLattice.FPBridge (SameRowLat)
open EuclidInternal

-- =====================================================================
-- Section 3: Relocatable Primal Euclid (`fpEuclidPrimalCode` & Spec)
-- =====================================================================

private def primalBodyCode : List Instruction :=
  [ .base (.ADDI .x5 .x0 (0 : BitVec 12)), .base (.ADDI .x6 .x18 (128 : BitVec 12))      -- 0..1
  , .base (.ADDI .x7 .x14 (0 : BitVec 12)), .base (.BGEU .x5 .x22 (relBranchOff 3 10))   -- 2..3
  , .base (.LD .x28 .x7 (0 : BitVec 12)), .base (.SD .x6 .x28 (0 : BitVec 12))           -- 4..5
  , .base (.ADDI .x7 .x7 (8 : BitVec 12)), .base (.ADDI .x6 .x6 (8 : BitVec 12))         -- 6..7
  , .base (.ADDI .x5 .x5 (1 : BitVec 12)), .base (.JAL .x0 (relJalOff 9 3))              -- 8..9
  , .base (.ADDI .x24 .x22 (BitVec.ofInt 12 (-1))), .base (.BEQ .x24 .x0 (relBranchOff 11 48)) ] -- 10..11
  ++ uAddrCode .x5 .x6 .x24 ++                                                            -- 12..14
  [ .base (.LD .x6 .x5 (0 : BitVec 12)), .base (.BEQ .x6 .x0 (relBranchOff 16 46))       -- 15..16
  , .base (.LD .x7 .x5 (BitVec.ofInt 12 (-8))), .base (.BEQ .x7 .x0 (relBranchOff 18 37)) ] -- 17..18
  ++ abs64Code .x28 .x6 ++ abs64Code .x29 .x7 ++                                          -- 19..24
  [ .base (.BLTU .x28 .x29 (relBranchOff 25 37))                                          -- 25
  , .base (.DIV .x13 .x6 .x7), .base (.MUL .x28 .x13 .x7)                                -- 26..27
  , .base (.SUB .x28 .x6 .x28), .base (.SD .x5 .x28 (0 : BitVec 12)) ]                   -- 28..29
  ++ rowPtrCode .x11 .x24 ++                                                              -- 30..32
  [ .base (.SUB .x10 .x11 .x23), .base (.ADDI .x12 .x20 (0 : BitVec 12))                 -- 33..34
  , .base (.JAL .x1 (relJalOff 35 82)), .base (.JAL .x0 (relJalOff 36 12))               -- 35..36
  , .base (.SD .x5 .x7 (0 : BitVec 12)), .base (.SD .x5 .x6 (BitVec.ofInt 12 (-8))) ]    -- 37..38
  ++ rowPtrCode .x11 .x24 ++                                                              -- 39..41
  [ .base (.SUB .x10 .x11 .x23), .base (.ADDI .x12 .x20 (0 : BitVec 12))                 -- 42..43
  , .base (.JAL .x1 (relJalOff 44 69)), .base (.JAL .x0 (relJalOff 45 12))               -- 44..45
  , .base (.ADDI .x24 .x24 (BitVec.ofInt 12 (-1))), .base (.JAL .x0 (relJalOff 47 11))   -- 46..47
  , .base (.LD .x6 .x18 (BitVec.ofNat 12 128)), .base (.BGE .x6 .x0 (relBranchOff 49 55)) ] -- 48..49
  ++ rowPtrCode .x10 .x0 ++                                                               -- 50..52
  [ .base (.ADDI .x11 .x20 (0 : BitVec 12)), .base (.JAL .x1 (relJalOff 54 108)) ]       -- 53..54

def fpEuclidPrimalCode (myBase : Nat) (B : Step0LeafBases) : List Instruction :=
  euclidPrologueCode ++ primalBodyCode ++ euclidEpilogueCode ++
  rowSwapCode ++ rowAddMulCode (myBase + 101) B ++ rowNegCode (myBase + 127) B

theorem fpEuclidPrimalCode_len (myBase : Nat) (B : Step0LeafBases) :
    (fpEuclidPrimalCode myBase B).length = 140 := by
  simp only [fpEuclidPrimalCode, euclidPrologueCode, primalBodyCode, euclidEpilogueCode,
    rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList,
    abs64Code, uAddrCode, rowPtrCode, List.length_append, List.length_map, List.length_cons, List.length_nil]

def cyEuclidPrimalStep (k : Nat) : Nat := 36 + max (cyRowAddMul k) (cyRowSwap k)
def cyEuclidPrimal (k q Bu : Nat) : Nat :=
  60 + 7 * q + cyRowNeg k + q * (10 + (4 * Bu + 5) * cyEuclidPrimalStep k)

private theorem primal_addmul_phi_le {k a q r : Nat} {u : Nat → Int} {B : Nat → Nat → Int}
    (hr1 : 1 ≤ r) (hrq : r < q) (hum0 : u (r - 1) ≠ 0) (hle_abs : (u (r - 1)).natAbs ≤ (u r).natAbs) :
    primalPhi k a q (fun t => if t = r then u r - truncQ (u r) (u (r - 1)) * u (r - 1) else u t)
      (addmulRow B (a + r - 1) (a + r) (truncQ (u r) (u (r - 1)))) ≤ primalPhi k a q u B := by
  have hts := truncQ_spec hum0 hle_abs; set qv := truncQ (u r) (u (r - 1)); set rem := u r - qv * u (r - 1)
  let g := fun t => (u t).natAbs * rowMax k B (a + t)
  let g1 := fun t => ((if t = r then rem else u t)).natAbs * rowMax k (addmulRow B (a + r - 1) (a + r) qv) (a + t)
  have hm1 : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmr : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  have hpair : g1 (r - 1) + g1 r ≤ g (r - 1) + g r := by
    have hrm_d := rowMax_addmul_dst_le (k := k) (dst := a + r - 1) (src := a + r) (qv := qv) (B := B)
    have hrm_s := rowMax_addmul_ne (k := k) (dst := a + r - 1) (src := a + r) (r := a + r) (qv := qv) (B := B) (by omega)
    simp only [g, g1, show r - 1 ≠ r by omega, ↓reduceIte, hrm_s, show a + (r - 1) = a + r - 1 by omega]
    have h1 := Nat.mul_le_mul_left (u (r - 1)).natAbs hrm_d
    have h2 : (u (r - 1)).natAbs * (rowMax k B (a + r - 1) + qv.natAbs * rowMax k B (a + r)) + rem.natAbs * rowMax k B (a + r) =
        (u (r - 1)).natAbs * rowMax k B (a + r - 1) + (qv.natAbs * (u (r - 1)).natAbs + rem.natAbs) * rowMax k B (a + r) := by ring
    rw [← hts.2.2.1] at h2; omega
  have hoth : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t = g t := fun t ht => by
    have h1 := (Finset.mem_erase.mp ht).1; have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp only [g, g1, h2, ↓reduceIte, rowMax_addmul_ne (by omega : a + t ≠ a + r - 1)]
  change ∑ t ∈ Finset.range q, g1 t ≤ ∑ t ∈ Finset.range q, g t
  rw [← Finset.add_sum_erase _ _ hmr, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hm1⟩),
      ← Finset.add_sum_erase _ g hmr, ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨by omega, hm1⟩),
      Finset.sum_congr rfl hoth]
  linarith [hpair]

private theorem primal_addmul_sum_eq {a q r c : Nat} {u : Nat → Int} {B : Nat → Nat → Int} {qv : Int} (hr1 : 1 ≤ r) (hrq : r < q) :
    ∑ t ∈ Finset.range q, (if t = r then u r - qv * u (r - 1) else u t) * addmulRow B (a + r - 1) (a + r) qv (a + t) c =
      ∑ t ∈ Finset.range q, u t * B (a + t) c := by
  have hm1 : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmr : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  let f := fun t => u t * B (a + t) c
  let f1 := fun t => (if t = r then u r - qv * u (r - 1) else u t) * addmulRow B (a + r - 1) (a + r) qv (a + t) c
  have hpair : f1 (r - 1) + f1 r = f (r - 1) + f r := by
    simp only [f, f1, addmulRow, show r - 1 ≠ r by omega, show a + (r - 1) = a + r - 1 by omega, show a + r ≠ a + r - 1 by omega, ↓reduceIte]; ring
  have hoth : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t = f t := fun t ht => by
    have h1 := (Finset.mem_erase.mp ht).1; have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    simp only [f, f1, addmulRow, h2, show a + t ≠ a + r - 1 by omega, ↓reduceIte]
  change ∑ t ∈ Finset.range q, f1 t = ∑ t ∈ Finset.range q, f t
  rw [← Finset.add_sum_erase _ _ hmr, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hm1⟩),
      ← Finset.add_sum_erase _ f hmr, ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨by omega, hm1⟩),
      Finset.sum_congr rfl hoth]; linarith

private theorem primal_swap_sum_phi {k a q r : Nat} {u : Nat → Int} {B : Nat → Nat → Int} (hr1 : 1 ≤ r) (hrq : r < q) :
    let u1 : Nat → Int := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
    let B1 := swapRow B (a + r - 1) (a + r)
    primalPhi k a q u1 B1 = primalPhi k a q u B ∧
    (∀ c, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * B (a + t) c) := by
  dsimp only
  have hm1 : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
  have hmr : r ∈ Finset.range q := Finset.mem_range.mpr hrq
  constructor
  · unfold primalPhi
    let g := fun t => (u t).natAbs * rowMax k B (a + t)
    let g1 := fun t => (if t = r - 1 then u r else if t = r then u (r - 1) else u t).natAbs * rowMax k (swapRow B (a + r - 1) (a + r)) (a + t)
    have hpair : g1 (r - 1) + g1 r = g (r - 1) + g r := by
      simp only [g, g1, rowMax_swap_eq, show a + (r - 1) = a + r - 1 by omega, show r ≠ r - 1 by omega, show a + r ≠ a + r - 1 by omega, ↓reduceIte]; ring
    have hoth : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), g1 t = g t := fun t ht => by
      have h1 := (Finset.mem_erase.mp ht).1; have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp only [g, g1, rowMax_swap_eq, h1, h2, show a + t ≠ a + r - 1 by omega, show a + t ≠ a + r by omega, ↓reduceIte]
    change ∑ t ∈ Finset.range q, g1 t = ∑ t ∈ Finset.range q, g t
    rw [← Finset.add_sum_erase _ _ hmr, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hm1⟩),
        ← Finset.add_sum_erase _ g hmr, ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨by omega, hm1⟩), Finset.sum_congr rfl hoth]
    linarith [hpair]
  · intro c
    let f := fun t => u t * B (a + t) c
    let f1 := fun t => (if t = r - 1 then u r else if t = r then u (r - 1) else u t) * swapRow B (a + r - 1) (a + r) (a + t) c
    have hpair : f1 (r - 1) + f1 r = f (r - 1) + f r := by
      simp only [f, f1, swapRow, show a + (r - 1) = a + r - 1 by omega, show r ≠ r - 1 by omega, show a + r ≠ a + r - 1 by omega, ↓reduceIte]; ring
    have hoth : ∀ t ∈ ((Finset.range q).erase r).erase (r - 1), f1 t = f t := fun t ht => by
      have h1 := (Finset.mem_erase.mp ht).1; have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp only [f, f1, swapRow, h1, h2, show a + t ≠ a + r - 1 by omega, show a + t ≠ a + r by omega, ↓reduceIte]
    change ∑ t ∈ Finset.range q, f1 t = ∑ t ∈ Finset.range q, f t
    rw [← Finset.add_sum_erase _ _ hmr, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hm1⟩),
        ← Finset.add_sum_erase _ f hmr, ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨by omega, hm1⟩), Finset.sum_congr rfl hoth]; linarith

private theorem primal_copy_spec {regions : MemoryRegions} {image : Image}
    {b0 bBase k a q xPtr work : Nat} {x : Nat → Int} {s0 : State}
    (hslice : SliceAt image b0 primalBodyCode) (hxptr : BufOk regions image xPtr q false)
    (hwork : BufOk regions image work 2048 true) (hdisj_wx : work + 16384 ≤ xPtr ∨ xPtr + 8 * q ≤ work)
    (hq28 : q ≤ 28) (hpc : s0.pc = pcAt b0) (hR : EuclidRegs bBase k a q work s0)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 xPtr) (hx_mem : ∀ t < q, rdW s0 (xPtr + 8 * t) = BitVec.ofInt 64 (x t)) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf (4 + 7 * q) (4 + 7 * q) ∧
      sf.pc = pcAt (b0 + 10) ∧ EuclidRegs bBase k a q work sf ∧ MemOnlyIn s0 sf (work + 128) (work + 128 + 8 * q) ∧
      (∀ t < q, rdW sf (work + 128 + 8 * t) = BitVec.ofInt 64 (x t)) := by
  have hwlt := hwork.lt_pow64; have hxlt := hxptr.lt_pow64
  obtain ⟨s1, r1, p1, m1, x5_1, g1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, p2, m2, x6_2, g2⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) p1) p1 (by decide) ((g1 .x18 (by decide)).trans hR.h18) (by decide)
  obtain ⟨s3, r3, p3, m3, x7_3, g3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) p2) p2 (by decide)
  let Inv : Nat → State → Prop := fun j st =>
    st.pc = pcAt (b0 + 3) ∧ EuclidRegs bBase k a q work st ∧ st.getReg .x5 = BitVec.ofNat 64 j ∧
    st.getReg .x6 = BitVec.ofNat 64 (work + 128 + 8 * j) ∧ st.getReg .x7 = BitVec.ofNat 64 (xPtr + 8 * j) ∧
    (∀ t < q, rdW st (xPtr + 8 * t) = BitVec.ofInt 64 (x t)) ∧
    (∀ t < j, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (x t))
  have hm3 : s3.mem = s0.mem := m3.trans (m2.trans m1)
  have h0 : Inv 0 s3 := ⟨p3, hR.of_keep fun r hr => (g3 r (ek_ne hr).2.2.2.1).trans ((g2 r (ek_ne hr).2.2.1).trans (g1 r (ek_ne hr).2.1)),
    (g3 .x5 (by decide)).trans ((g2 .x5 (by decide)).trans (x5_1.trans sext12_zero)),
    (g3 .x6 (by decide)).trans (by rw [x6_2, Nat.mul_zero, Nat.add_zero]),
    x7_3.trans ((g2 .x14 (by decide)).trans ((g1 .x14 (by decide)).trans (by rw [Nat.mul_zero, Nat.add_zero]; exact hx14))),
    fun t ht => (rdW_eq hm3 _).trans (hx_mem t ht), fun _ ht => absurd ht (Nat.not_lt_zero _)⟩
  have hstep : ∀ j st, j < q → Inv j st → ∃ st', GuardedRunsLe regions image st st' 7 7 ∧ MemOnlyIn st st' (work + 128) (work + 128 + 8 * q) ∧ Inv (j + 1) st' := by
    intro j st hj ⟨pcj, hRj, x5j, x6j, x7j, hxj, huj⟩
    obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) pcj) pcj (by rw [x5j, hRj.h22, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hj)
    obtain ⟨t2, rt2, pt2, mt2, x28_2, gt2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) pt1) pt1 hxptr hj (by rw [gt1 .x7, x7j, sext12_zero, BitVec.add_zero]) (by decide)
    obtain ⟨t3, rt3, pt3, w3, f3, gt3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) pt2) pt2 hwork (i := 16 + j) (by omega) (by rw [gt2 .x6 (by decide), gt1 .x6, x6j, sext12_zero, BitVec.add_zero]; congr 1; omega)
    obtain ⟨t4, rt4, pt4, mt4, x7_4, gt4⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) pt3) pt3 (by decide) ((gt3 .x7).trans ((gt2 .x7 (by decide)).trans ((gt1 .x7).trans x7j))) (by decide)
    obtain ⟨t5, rt5, pt5, mt5, x6_5, gt5⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) pt4) pt4 (by decide) ((gt4 .x6 (by decide)).trans ((gt3 .x6).trans ((gt2 .x6 (by decide)).trans ((gt1 .x6).trans x6j)))) (by decide)
    obtain ⟨t6, rt6, pt6, mt6, x5_6, gt6⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) pt5) pt5 (by decide) ((gt5 .x5 (by decide)).trans ((gt4 .x5 (by decide)).trans ((gt3 .x5).trans ((gt2 .x5 (by decide)).trans ((gt1 .x5).trans x5j))))) (by decide)
    obtain ⟨t7, rt7, pt7, mt7, gt7⟩ := step_j_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) pt6) pt6 (pcAt_jl b0 (by omega) (by decide) (by decide))
    have hm73 : t7.mem = t3.mem := mt7.trans (mt6.trans (mt5.trans mt4))
    have hmem_s : MemOnlyIn st t7 (work + 128) (work + 128 + 8 * q) := fun a ha hd => by
      rw [rdW_eq hm73, f3 a ha (by omega), rdW_eq (mt2.trans mt1)]
    refine ⟨t7, GuardedRunsLe.of_exact ((((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5).thenDo rt6).thenDo rt7), hmem_s,
      pt7, hRj.of_keep fun r hr => (gt7 r).trans ((gt6 r (ek_ne hr).2.1).trans ((gt5 r (ek_ne hr).2.2.1).trans ((gt4 r (ek_ne hr).2.2.2.1).trans ((gt3 r).trans ((gt2 r (ek_ne hr).2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (gt1 r)))))),
      (gt7 .x5).trans x5_6, (gt7 .x6).trans ((gt6 .x6 (by decide)).trans x6_5),
      (gt7 .x7).trans ((gt6 .x7 (by decide)).trans ((gt5 .x7 (by decide)).trans x7_4)),
      fun t ht => (hmem_s _ (by omega) (by rcases hdisj_wx with h | h <;> omega)).trans (hxj t ht), fun t ht => ?_⟩
    by_cases htj : t = j
    · subst htj; rw [rdW_eq hm73, show work + 128 + 8 * t = work + 8 * (16 + t) by omega, w3, x28_2, rdW_eq mt1]; exact hxj t hj
    · rw [rdW_eq hm73, f3 _ (by omega) (by omega), rdW_eq (mt2.trans mt1)]; exact huj t (by omega)
  obtain ⟨sl, rl, hml, pcl, hRl, x5l, _, _, _, hul⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b (work + 128) (work + 128 + 8 * q)) (fun s => MemOnlyIn.refl s _ _) (fun _ _ _ => MemOnlyIn.trans) q hstep h0
  obtain ⟨sf, rf, pcf, mf, gf⟩ := step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) pcl) pcl (by rw [x5l, hRl.h22, bv64_toNat_eq (by omega)]) (pcAt_br b0 (by omega) (by decide) (by decide))
  refine ⟨sf, ((GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).thenDo rl).thenDo (GuardedRunsLe.of_exact rf) |>.mono (by omega) (by omega),
    pcf, hRl.of_keep fun r _ => gf r, (MemOnlyIn.of_mem_eq hm3 _ _).trans (hml.trans (MemOnlyIn.of_mem_eq mf _ _)),
    fun t ht => (rdW_eq mf _).trans (hul t ht)⟩

private theorem primal_div_tail {regions : MemoryRegions} {image : Image}
    {myBase bBase k a q work r Phi0 Bu : Nat} {B : Step0LeafBases} {u : Nat → Int} {Bmat : Nat → Nat → Int} {st : State}
    (hslice : SliceAt image myBase (fpEuclidPrimalCode myBase B)) (hB : B.SlicesOk image) (hmy : myBase + 140 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq28 : q ≤ 28) (hr1 : 1 ≤ r) (hrq : r < q)
    (hBu : 2 ^ Bu < 2 ^ 62) (hPhi_fit : (Phi0 : Int) < 2 ^ 255)
    (hum0 : u (r - 1) ≠ 0) (hle : (u (r - 1)).natAbs ≤ (u r).natAbs)
    (hu_b : ∀ t < q, (u t).natAbs < 2 ^ Bu) (hphi : primalPhi k a q u Bmat ≤ Phi0) (hrmax : ∀ t < q, rowMax k Bmat (a + t) ≤ Phi0)
    (hpc : st.pc = pcAt (myBase + 19 + 26)) (hR : EuclidRegs bBase k a q work st)
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 r) (hx5 : st.getReg .x5 = BitVec.ofNat 64 (work + 128 + 8 * r))
    (hx6 : st.getReg .x6 = BitVec.ofInt 64 (u r)) (hx7 : st.getReg .x7 = BitVec.ofInt 64 (u (r - 1)))
    (hu_w : ∀ t < q, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (u t))
    (hB_mem : ∀ row < k, ∀ c < k, getS st (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    let qv := truncQ (u r) (u (r - 1))
    let u1 := fun t => if t = r then u r - qv * u (r - 1) else u t
    let B1 := addmulRow Bmat (a + r - 1) (a + r) qv
    ∃ sf : State, GuardedRunsLe regions image st sf (20 + cyRowAddMul k) (20 + cyRowAddMul k) ∧
      sf.pc = pcAt (myBase + 19 + 12) ∧ EuclidRegs bBase k a q work sf ∧ sf.getReg .x24 = BitVec.ofNat 64 r ∧
      MemExcept st sf (BodyMod bBase k a q work) ∧ SameRowBlock a q (toFinRow k Bmat) (toFinRow k B1) ∧
      (∀ c < k, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * Bmat (a + t) c) ∧
      (∀ d : Int, (∀ t < q, d ∣ u1 t) ↔ (∀ t < q, d ∣ u t)) ∧
      (∀ t < q, (u1 t).natAbs < 2 ^ Bu) ∧ primalPhi k a q u1 B1 ≤ Phi0 ∧ (∀ t < q, rowMax k B1 (a + t) ≤ Phi0) ∧
      (∀ t < q, rdW sf (work + 128 + 8 * t) = BitVec.ofInt 64 (u1 t)) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B1 row c) := by
  dsimp only
  set qv := truncQ (u r) (u (r - 1)); set rem := u r - qv * u (r - 1)
  have hwlt := hwork.lt_pow64; have hts := truncQ_spec hum0 hle
  have hur_b := hu_b r hrq; have hum_b := hu_b (r - 1) (by omega)
  have hqv_abs : qv.natAbs ≤ (u r).natAbs := by rw [hts.1]; exact Nat.div_le_self _ _
  have hsl_b : SliceAt image (myBase + 19) primalBodyCode := hslice.of_subslice_eq (off := 19) (by rw [fpEuclidPrimalCode_len]; decide) rfl
  have hsl_rp : SliceAt image (myBase + 19 + 30) (rowPtrCode .x11 .x24) := hsl_b.of_subslice_eq (off := 30) (by decide) rfl
  have hsl_am : SliceAt image (myBase + 101) (rowAddMulCode (myBase + 101) B) :=
    hslice.of_subslice_eq (off := 101) (by rw [fpEuclidPrimalCode_len, rowAddMulCode_len]; decide)
      (by simp only [fpEuclidPrimalCode, euclidPrologueCode, primalBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  obtain ⟨s1, r1, p1, m1, x13_1, g1⟩ := step_div_ex (regions := regions) (fetch_of_slice hsl_b (k := 26) (by decide) hpc) hpc (by decide)
  have h13_eq : s1.getReg .x13 = BitVec.ofInt 64 qv := by
    rw [x13_1, hx6, hx7, rv64_div_ofInt (by omega) (by omega) (by omega) (by omega) hum0, ← truncQ_eq_tdiv]
  obtain ⟨s2, r2, p2, m2, x28_2, g2⟩ := step_mul_ex (regions := regions) (fetch_of_slice hsl_b (k := 27) (by decide) p1) p1 (by decide)
  obtain ⟨s3, r3, p3, m3, x28_3, g3⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl_b (k := 28) (by decide) p2) p2 (by decide)
  have h28_eq : s3.getReg .x28 = BitVec.ofInt 64 rem := by
    rw [x28_3, g2 .x6 (by decide), g1 .x6 (by decide), hx6, x28_2, h13_eq, g1 .x7 (by decide), hx7, bv64_ofInt_mul, bv64_ofInt_sub]
  obtain ⟨s4, r4, p4, w4, f4, g4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 29) (by decide) p3) p3 hwork (i := 16 + r) (by omega)
    (by rw [g3 .x5 (by decide), g2 .x5 (by decide), g1 .x5 (by decide), hx5, sext12_zero, BitVec.add_zero]; congr 1; omega)
  have hkeep4 : ∀ rg, EuclidKeep rg → s4.getReg rg = st.getReg rg := fun rg hrg =>
    (g4 rg).trans ((g3 rg (ek_ne hrg).2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((g2 rg (ek_ne hrg).2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (g1 rg (ek_ne hrg).2.2.2.2.2.2.2.1)))
  obtain ⟨s5, r5, p5, m5, x11_5, g5⟩ := rowPtr_spec (regions := regions) hsl_rp (by decide) (by decide) (by decide) p4 (hR.of_keep hkeep4) ((hkeep4 .x24 (by decide)).trans hx24)
  obtain ⟨s6, r6, p6, m6, x10_6, g6⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl_b (k := 33) (by decide) p5) p5 (by decide)
  obtain ⟨s7, r7, p7, m7, x12_7, g7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_b (k := 34) (by decide) p6) p6 (by decide)
  obtain ⟨s8, r8, p8, m8, x1_8, g8⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_b (k := 35) (by decide) p7) p7
    (by have := pcAt_jl (myBase + 19) (a := myBase + 19 + 35) (fromIdx := 35) (toIdx := 82) rfl (by decide) (by decide); simpa only [show myBase + 19 + 82 = myBase + 101 by omega] using this) (by decide)
  have hR8 : EuclidRegs bBase k a q work s8 := (hR.of_keep hkeep4).of_keep fun rg hrg =>
    (g8 rg (ek_ne hrg).1).trans ((g7 rg (ek_ne hrg).2.2.2.2.2.2.1).trans ((g6 rg (ek_ne hrg).2.2.2.2.1).trans (g5 rg (ek_ne hrg).2.2.2.2.2.1)))
  have hrow_sub : bBase + 32 * ((a + r) * k) - 32 * k = bBase + 32 * ((a + r - 1) * k) := by
    have hmul : (a + r) * k = (a + r - 1) * k + k := by
      calc (a + r) * k = ((a + r - 1) + 1) * k := by congr 1; omega
        _ = (a + r - 1) * k + k := Nat.succ_mul _ _
    omega
  have h10_8 : s8.getReg .x10 = BitVec.ofNat 64 (bBase + 32 * ((a + r - 1) * k)) := by
    have hlt := (rowBuf_ok hmat (row := a + r) (by omega)).lt_pow64
    have hge : k ≤ (a + r) * k := Nat.le_mul_of_pos_left k (by omega)
    rw [g8 .x10 (by decide), g7 .x10 (by decide), x10_6, x11_5, g5 .x23 (by decide), hkeep4 .x23 (by decide), hR.h23,
        bv64_sub_nat (by omega) (by omega), hrow_sub]
  have hfit_pair : (u (r - 1)).natAbs * rowMax k Bmat (a + r - 1) + (u r).natAbs * rowMax k Bmat (a + r) ≤ Phi0 := by
    have hm1 : r - 1 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    have hmr : r ∈ Finset.range q := Finset.mem_range.mpr hrq
    have hle' : (u (r - 1)).natAbs * rowMax k Bmat (a + (r - 1)) + (u r).natAbs * rowMax k Bmat (a + r) ≤ primalPhi k a q u Bmat := by
      unfold primalPhi
      rw [← Finset.add_sum_erase _ _ hmr, ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hm1⟩)]; omega
    rw [show a + (r - 1) = a + r - 1 by omega] at hle'; omega
  have hum_pos : 1 ≤ (u (r - 1)).natAbs := Int.natAbs_pos.mpr hum0
  have hfit_m : ∀ c < k, |qv * Bmat (a + r) c| < 2 ^ 255 := fun c hc => by
    have h1 : (qv * Bmat (a + r) c).natAbs ≤ (u r).natAbs * rowMax k Bmat (a + r) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hqv_abs (natAbs_le_rowMax hc)
    have h2 : (qv * Bmat (a + r) c).natAbs ≤ Phi0 := h1.trans (by omega)
    rw [← Int.natCast_natAbs]; omega
  have hfit_a : ∀ c < k, |Bmat (a + r - 1) c + qv * Bmat (a + r) c| < 2 ^ 255 := fun c hc => by
    have h1 : (Bmat (a + r - 1) c + qv * Bmat (a + r) c).natAbs ≤ rowMax k Bmat (a + r - 1) + qv.natAbs * rowMax k Bmat (a + r) := by
      have := Int.natAbs_add_le (Bmat (a + r - 1) c) (qv * Bmat (a + r) c); rw [Int.natAbs_mul] at this
      have := natAbs_le_rowMax (B := Bmat) (r := a + r - 1) hc; have := Nat.mul_le_mul_left qv.natAbs (natAbs_le_rowMax (B := Bmat) (r := a + r) hc); omega
    have h2 : rowMax k Bmat (a + r - 1) + qv.natAbs * rowMax k Bmat (a + r) ≤ Phi0 := by
      have h3 : rowMax k Bmat (a + r - 1) ≤ (u (r - 1)).natAbs * rowMax k Bmat (a + r - 1) := Nat.le_mul_of_pos_left _ hum_pos
      have h4 : qv.natAbs * rowMax k Bmat (a + r) ≤ (u r).natAbs * rowMax k Bmat (a + r) := Nat.mul_le_mul_right _ hqv_abs
      omega
    rw [← Int.natCast_natAbs]; omega
  have hm84 : s8.mem = s4.mem := m8.trans (m7.trans (m6.trans m5))
  have hB8 : ∀ row < k, ∀ c < k, getS s8 (bBase + 32 * (row * k + c)) 4 = Bmat row c := fun row hrow c hc => by
    have hlt := (rowBuf_ok hmat hrow).lt_pow64
    have hbd := rowEntry_le hrow hc
    exact (getS_congr (L := 4) fun j hj => by
      rw [rdW_eq hm84, f4 (bBase + 32 * (row * k + c) + 8 * j) (by omega) (by rcases hdisj_bw with h | h <;> omega), rdW_eq (m3.trans (m2.trans m1))]).trans (hB_mem row hrow c hc)
  obtain ⟨s9, r9, p9, gk9, hmem9, hB9⟩ :=
    rowAddMul_spec (dst := a + r - 1) (src := a + r) (qv := qv) hsl_am hB (by omega) hmat hwork hdisj_bw hk65 (by omega) (by omega) (by omega) (by omega) (by omega)
      hfit_m hfit_a (ret_lt_pow64_of_small (by omega)) p8 x1_8 h10_8
      ((g8 .x11 (by decide)).trans ((g7 .x11 (by decide)).trans ((g6 .x11 (by decide)).trans x11_5)))
      ((g8 .x12 (by decide)).trans (x12_7.trans ((g6 .x20 (by decide)).trans ((g5 .x20 (by decide)).trans ((hkeep4 .x20 (by decide)).trans hR.h20)))))
      ((g8 .x13 (by decide)).trans ((g7 .x13 (by decide)).trans ((g6 .x13 (by decide)).trans ((g5 .x13 (by decide)).trans ((g4 .x13).trans ((g3 .x13 (by decide)).trans ((g2 .x13 (by decide)).trans h13_eq)))))))
      hR8.h18 hB8
  obtain ⟨sf, rf, pf, mf, gf⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl_b (k := 36) (by decide) p9) p9 (pcAt_jl (myBase + 19) (by omega) (by decide) (by decide))
  have hmem_s8 : MemExcept st s8 (BodyMod bBase k a q work) := fun addr ha hnot => by
    rw [rdW_eq hm84, f4 addr ha (fun hc => hnot (Or.inr ⟨by omega, by omega⟩)), rdW_eq (m3.trans (m2.trans m1))]
  have hmem_all : MemExcept st sf (BodyMod bBase k a q work) :=
    hmem_s8.trans ((hmem9.mono fun addr h => by
      unfold InRange at h; unfold BodyMod InRange; rcases h with h | h
      · exact Or.inl ⟨by have : a * k ≤ (a + r - 1) * k := Nat.mul_le_mul_right k (by omega); omega,
                      by have : (a + r - 1 + 1) * k ≤ (a + q) * k := Nat.mul_le_mul_right k (by omega); omega⟩
      · exact Or.inr ⟨by omega, by omega⟩).trans (MemExcept.of_mem_eq mf _))
  have rpre := ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  refine ⟨sf, (((GuardedRunsLe.of_exact rpre).thenDo r9).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
    pf, (hR8.of_keep gk9).of_keep (fun r _ => gf r),
    (gf .x24).trans ((gk9 .x24 (by decide)).trans ((g8 .x24 (by decide)).trans ((g7 .x24 (by decide)).trans ((g6 .x24 (by decide)).trans ((g5 .x24 (by decide)).trans ((hkeep4 .x24 (by decide)).trans hx24)))))),
    hmem_all, sameRowBlock_addmul (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun c _ => primal_addmul_sum_eq hr1 hrq, fun d => ?_, fun t ht => ?_, (primal_addmul_phi_le hr1 hrq hum0 hle).trans hphi, fun t ht => ?_,
    fun t ht => ?_, fun row hrow c hc => (getS_eq mf _ _).trans (hB9 row hrow c hc)⟩
  · constructor <;> intro hd t ht
    · by_cases htr : t = r
      · subst t; have h1 := hd r hrq; simp only [↓reduceIte] at h1
        have h2 := hd (r - 1) (by omega); simp only [show r - 1 ≠ r by omega, ↓reduceIte] at h2
        rw [show u r = (u r - qv * u (r - 1)) + qv * u (r - 1) by ring]; exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)
      · have h := hd t ht; simp only [htr, ↓reduceIte] at h; exact h
    · by_cases htr : t = r
      · subst t; simp only [↓reduceIte]; exact dvd_sub (hd r hrq) (dvd_mul_of_dvd_right (hd (r - 1) (by omega)) _)
      · simp only [htr, ↓reduceIte]; exact hd t ht
  · by_cases htr : t = r
    · subst t; simp only [↓reduceIte]
      have hrem : (u r - qv * u (r - 1)).natAbs = (u r).natAbs % (u (r - 1)).natAbs := hts.2.1
      have hlt := Nat.mod_lt (u r).natAbs (Int.natAbs_pos.mpr hum0)
      omega
    · simp only [htr, ↓reduceIte]; exact hu_b t ht
  · by_cases htm : t = r - 1
    · subst htm; rw [show a + (r - 1) = a + r - 1 by omega]
      have h1 := rowMax_addmul_dst_le (k := k) (dst := a + r - 1) (src := a + r) (qv := qv) (B := Bmat)
      have h2 : rowMax k Bmat (a + r - 1) ≤ (u (r - 1)).natAbs * rowMax k Bmat (a + r - 1) := Nat.le_mul_of_pos_left _ hum_pos
      have h3 : qv.natAbs * rowMax k Bmat (a + r) ≤ (u r).natAbs * rowMax k Bmat (a + r) := Nat.mul_le_mul_right _ hqv_abs
      omega
    · rw [rowMax_addmul_ne (by omega)]; exact hrmax t ht
  · have hnd : ¬ (InRange (work + 128 + 8 * t) (bBase + 32 * ((a + r - 1) * k)) (bBase + 32 * ((a + r - 1 + 1) * k)) ∨
        InRange (work + 128 + 8 * t) (work + 352) (work + 456)) := by
      unfold InRange; rintro (h | h)
      · have : (a + r - 1 + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega); rcases hdisj_bw with h' | h' <;> omega
      · omega
    rw [rdW_eq mf, hmem9 _ (by omega) hnd, rdW_eq hm84]
    by_cases htr : t = r
    · subst htr; simp only [↓reduceIte, show work + 128 + 8 * t = work + 8 * (16 + t) by omega, w4, h28_eq]
    · simp only [htr, ↓reduceIte]; rw [f4 _ (by omega) (by omega), rdW_eq (m3.trans (m2.trans m1))]; exact hu_w t ht

private theorem primal_swap_tail {regions : MemoryRegions} {image : Image}
    {myBase bBase k a q work r Phi0 Bu : Nat} {B : Step0LeafBases} {u : Nat → Int} {Bmat : Nat → Nat → Int} {st : State}
    (hslice : SliceAt image myBase (fpEuclidPrimalCode myBase B)) (hmy : myBase + 140 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq28 : q ≤ 28) (hr1 : 1 ≤ r) (hrq : r < q)
    (hu_b : ∀ t < q, (u t).natAbs < 2 ^ Bu) (hphi : primalPhi k a q u Bmat ≤ Phi0) (hrmax : ∀ t < q, rowMax k Bmat (a + t) ≤ Phi0)
    (hpc : st.pc = pcAt (myBase + 19 + 37)) (hR : EuclidRegs bBase k a q work st)
    (hx24 : st.getReg .x24 = BitVec.ofNat 64 r) (hx5 : st.getReg .x5 = BitVec.ofNat 64 (work + 128 + 8 * r))
    (hx6 : st.getReg .x6 = BitVec.ofInt 64 (u r)) (hx7 : st.getReg .x7 = BitVec.ofInt 64 (u (r - 1)))
    (hu_w : ∀ t < q, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (u t))
    (hB_mem : ∀ row < k, ∀ c < k, getS st (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    let u1 := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
    let B1 := swapRow Bmat (a + r - 1) (a + r)
    ∃ sf : State, GuardedRunsLe regions image st sf (14 + cyRowSwap k) (14 + cyRowSwap k) ∧
      sf.pc = pcAt (myBase + 19 + 12) ∧ EuclidRegs bBase k a q work sf ∧ sf.getReg .x24 = BitVec.ofNat 64 r ∧
      MemExcept st sf (BodyMod bBase k a q work) ∧ SameRowBlock a q (toFinRow k Bmat) (toFinRow k B1) ∧
      (∀ c < k, ∑ t ∈ Finset.range q, u1 t * B1 (a + t) c = ∑ t ∈ Finset.range q, u t * Bmat (a + t) c) ∧
      (∀ d : Int, (∀ t < q, d ∣ u1 t) ↔ (∀ t < q, d ∣ u t)) ∧
      (∀ t < q, (u1 t).natAbs < 2 ^ Bu) ∧ primalPhi k a q u1 B1 ≤ Phi0 ∧ (∀ t < q, rowMax k B1 (a + t) ≤ Phi0) ∧
      (∀ t < q, rdW sf (work + 128 + 8 * t) = BitVec.ofInt 64 (u1 t)) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B1 row c) := by
  dsimp only; have hwlt := hwork.lt_pow64
  have hsl_b : SliceAt image (myBase + 19) primalBodyCode := hslice.of_subslice_eq (off := 19) (by rw [fpEuclidPrimalCode_len]; decide) rfl
  have hsl_rp : SliceAt image (myBase + 19 + 39) (rowPtrCode .x11 .x24) := hsl_b.of_subslice_eq (off := 39) (by decide) rfl
  have hsl_sw : SliceAt image (myBase + 88) rowSwapCode :=
    hslice.of_subslice_eq (off := 88) (by rw [fpEuclidPrimalCode_len]; decide) (by simp only [fpEuclidPrimalCode, euclidPrologueCode, primalBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  obtain ⟨s1, r1, p1, w1, f1, g1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 37) (by decide) hpc) hpc hwork (i := 16 + r) (by omega) (by rw [hx5, sext12_zero, BitVec.add_zero]; congr 1; omega)
  obtain ⟨s2, r2, p2, w2, f2, g2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 38) (by decide) p1) p1 hwork (i := 16 + (r - 1)) (by omega) (by rw [g1 .x5, hx5, bv64_sub_eight (by omega) (by omega)]; congr 1; omega)
  have hkeep2 : ∀ rg, EuclidKeep rg → s2.getReg rg = st.getReg rg := fun rg _ => (g2 rg).trans (g1 rg)
  obtain ⟨s3, r3, p3, m3, x11_3, g3⟩ := rowPtr_spec (regions := regions) hsl_rp (by decide) (by decide) (by decide) p2 (hR.of_keep hkeep2) ((hkeep2 .x24 (by decide)).trans hx24)
  obtain ⟨s4, r4, p4, m4, x10_4, g4⟩ := step_sub_ex (regions := regions) (fetch_of_slice hsl_b (k := 42) (by decide) p3) p3 (by decide)
  obtain ⟨s5, r5, p5, m5, x12_5, g5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_b (k := 43) (by decide) p4) p4 (by decide)
  obtain ⟨s6, r6, p6, m6, x1_6, g6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_b (k := 44) (by decide) p5) p5
    (by have := pcAt_jl (myBase + 19) (a := myBase + 19 + 44) (fromIdx := 44) (toIdx := 69) rfl (by decide) (by decide); simpa only [show myBase + 19 + 69 = myBase + 88 by omega] using this) (by decide)
  have hR6 : EuclidRegs bBase k a q work s6 := (hR.of_keep hkeep2).of_keep fun rg hrg =>
    (g6 rg (ek_ne hrg).1).trans ((g5 rg (ek_ne hrg).2.2.2.2.2.2.1).trans ((g4 rg (ek_ne hrg).2.2.2.2.1).trans (g3 rg (ek_ne hrg).2.2.2.2.2.1)))
  have hm62 : s6.mem = s2.mem := m6.trans (m5.trans (m4.trans m3))
  have h10_6 : s6.getReg .x10 = BitVec.ofNat 64 (bBase + 32 * ((a + r - 1) * k)) := by
    have hlt := (rowBuf_ok hmat (row := a + r) (by omega)).lt_pow64
    have hsub : bBase + 32 * ((a + r) * k) - 32 * k = bBase + 32 * ((a + r - 1) * k) := by
      have hmul : (a + r) * k = (a + r - 1) * k + k := by
        calc (a + r) * k = ((a + r - 1) + 1) * k := by congr 1; omega
          _ = (a + r - 1) * k + k := Nat.succ_mul _ _
      omega
    have hge : k ≤ (a + r) * k := Nat.le_mul_of_pos_left k (by omega)
    rw [g6 .x10 (by decide), g5 .x10 (by decide), x10_4, x11_3, g3 .x23 (by decide), hkeep2 .x23 (by decide), hR.h23,
        bv64_sub_nat (by omega) (by omega), hsub]
  have hB6 : ∀ row < k, ∀ c < k, getS s6 (bBase + 32 * (row * k + c)) 4 = Bmat row c := fun row hrow c hc => by
    have hlt := (rowBuf_ok hmat hrow).lt_pow64
    have hbd := rowEntry_le hrow hc
    exact (getS_congr (L := 4) fun j hj => by
      rw [rdW_eq hm62, f2 (bBase + 32 * (row * k + c) + 8 * j) (by omega) (by rcases hdisj_bw with h | h <;> omega),
          f1 (bBase + 32 * (row * k + c) + 8 * j) (by omega) (by rcases hdisj_bw with h | h <;> omega)]).trans (hB_mem row hrow c hc)
  obtain ⟨s7, r7, p7, gk7, hmem7, hB7⟩ :=
    rowSwap_spec (r1 := a + r - 1) (r2 := a + r) hsl_sw hmat hk65 (by omega) (by omega) (by omega) (ret_lt_pow64_of_small (by omega)) p6 x1_6 h10_6
      ((g6 .x11 (by decide)).trans ((g5 .x11 (by decide)).trans ((g4 .x11 (by decide)).trans x11_3)))
      ((g6 .x12 (by decide)).trans (x12_5.trans ((g4 .x20 (by decide)).trans ((g3 .x20 (by decide)).trans ((hkeep2 .x20 (by decide)).trans hR.h20))))) hB6
  obtain ⟨sf, rf, pf, mf, gf⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl_b (k := 45) (by decide) p7) p7 (pcAt_jl (myBase + 19) (by omega) (by decide) (by decide))
  have hmem_s6 : MemExcept st s6 (BodyMod bBase k a q work) := fun addr ha hn => by
    rw [rdW_eq hm62, f2 addr ha (fun hc => hn (Or.inr ⟨by omega, by omega⟩)), f1 addr ha (fun hc => hn (Or.inr ⟨by omega, by omega⟩))]
  have hmem_all : MemExcept st sf (BodyMod bBase k a q work) :=
    hmem_s6.trans
      ((hmem7.mono fun addr h => by
        unfold InRange at h; unfold BodyMod InRange; rcases h with h | h
        · exact Or.inl ⟨by have := Nat.mul_le_mul_right k (by omega : a ≤ a + r - 1); omega, by have := Nat.mul_le_mul_right k (by omega : a + r - 1 + 1 ≤ a + q); omega⟩
        · exact Or.inl ⟨by have := Nat.mul_le_mul_right k (by omega : a ≤ a + r); omega, by have := Nat.mul_le_mul_right k (by omega : a + r + 1 ≤ a + q); omega⟩).trans (MemExcept.of_mem_eq mf _))
  have hsp := primal_swap_sum_phi (k := k) (a := a) (q := q) (B := Bmat) (u := u) hr1 hrq
  have rpre := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  refine ⟨sf, (((GuardedRunsLe.of_exact rpre).thenDo r7).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
    pf, (hR6.of_keep fun rg hrg => gk7 rg (cs_isNT (ek_isCS hrg))).of_keep (fun r _ => gf r),
    (gf .x24).trans ((gk7 .x24 (by decide)).trans ((g6 .x24 (by decide)).trans ((g5 .x24 (by decide)).trans ((g4 .x24 (by decide)).trans ((g3 .x24 (by decide)).trans ((hkeep2 .x24 (by decide)).trans hx24)))))),
    hmem_all, sameRowBlock_swap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun c _ => hsp.2 c, fun d => ?_, fun t ht => by split_ifs <;> exact hu_b _ (by omega),
    by rw [hsp.1]; exact hphi, fun t ht => by
      rw [rowMax_swap_eq]
      split_ifs
      · exact hrmax r hrq
      · rw [show a + r - 1 = a + (r - 1) by omega]; exact hrmax (r - 1) (by omega)
      · exact hrmax t ht,
    fun t ht => ?_, fun row hrow c hc => (getS_eq mf _ _).trans (hB7 row hrow c hc)⟩
  · constructor <;> intro hd t ht
    · by_cases h1 : t = r - 1
      · subst t; have h := hd r hrq; simp only [show r ≠ r - 1 by omega, ↓reduceIte] at h; exact h
      · by_cases h2 : t = r
        · subst t; have h := hd (r - 1) (by omega); simp only [↓reduceIte] at h; exact h
        · have h := hd t ht; simp only [h1, h2, ↓reduceIte] at h; exact h
    · split_ifs <;> exact hd _ (by omega)
  · have hnd : ¬ (InRange (work + 128 + 8 * t) (bBase + 32 * ((a + r - 1) * k)) (bBase + 32 * ((a + r - 1 + 1) * k)) ∨
        InRange (work + 128 + 8 * t) (bBase + 32 * ((a + r) * k)) (bBase + 32 * ((a + r + 1) * k))) := by
      unfold InRange; rintro (h | h)
      · have := Nat.mul_le_mul_right k (by omega : a + r - 1 + 1 ≤ k); rcases hdisj_bw with h' | h' <;> omega
      · have := Nat.mul_le_mul_right k (by omega : a + r + 1 ≤ k); rcases hdisj_bw with h' | h' <;> omega
    rw [rdW_eq mf, hmem7 _ (by omega) hnd, rdW_eq hm62]
    by_cases h1 : t = r - 1
    · subst t; simp only [↓reduceIte]; rw [show work + 128 + 8 * (r - 1) = work + 8 * (16 + (r - 1)) by omega, w2, g1 .x6, hx6]
    · by_cases h2 : t = r
      · subst t; simp only [h1, ↓reduceIte]; rw [f2 _ (by omega) (by omega), show work + 128 + 8 * r = work + 8 * (16 + r) by omega, w1, hx7]
      · simp only [h1, h2, ↓reduceIte]; rw [f2 _ (by omega) (by omega), f1 _ (by omega) (by omega)]; exact hu_w t ht

private theorem primal_while_loop {regions : MemoryRegions} {image : Image}
    {myBase bBase k a q work r Phi0 Bu : Nat} {B : Step0LeafBases} {u0 : Nat → Int} {B0 : Nat → Nat → Int} {s0 : State}
    (hslice : SliceAt image myBase (fpEuclidPrimalCode myBase B)) (hB : B.SlicesOk image) (hmy : myBase + 140 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq28 : q ≤ 28) (hr1 : 1 ≤ r) (hrq : r < q)
    (hBu : 2 ^ Bu < 2 ^ 62) (hPhi_fit : (Phi0 : Int) < 2 ^ 255)
    (hu_b : ∀ t < q, (u0 t).natAbs < 2 ^ Bu) (hphi : primalPhi k a q u0 B0 ≤ Phi0) (hrmax : ∀ t < q, rowMax k B0 (a + t) ≤ Phi0)
    (hpc : s0.pc = pcAt (myBase + 19 + 12)) (hR : EuclidRegs bBase k a q work s0)
    (hx24 : s0.getReg .x24 = BitVec.ofNat 64 r)
    (hu_w : ∀ t < q, rdW s0 (work + 128 + 8 * t) = BitVec.ofInt 64 (u0 t))
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bBase + 32 * (row * k + c)) 4 = B0 row c) :
    ∃ (sf : State) (u' : Nat → Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions image s0 sf (5 + (4 * Bu + 5) * cyEuclidPrimalStep k) (5 + (4 * Bu + 5) * cyEuclidPrimalStep k) ∧
      sf.pc = pcAt (myBase + 19 + 46) ∧ EuclidRegs bBase k a q work sf ∧ sf.getReg .x24 = BitVec.ofNat 64 r ∧
      MemExcept s0 sf (BodyMod bBase k a q work) ∧ SameRowBlock a q (toFinRow k B0) (toFinRow k B') ∧
      (∀ c < k, ∑ t ∈ Finset.range q, u' t * B' (a + t) c = ∑ t ∈ Finset.range q, u0 t * B0 (a + t) c) ∧
      (∀ d : Int, (∀ t < q, d ∣ u' t) ↔ (∀ t < q, d ∣ u0 t)) ∧
      u' r = 0 ∧ (∀ t < q, t ≠ r - 1 → t ≠ r → u' t = u0 t) ∧ (u' (r - 1) = 0 → u0 (r - 1) = 0 ∧ u0 r = 0) ∧
      (∀ t < q, (u' t).natAbs < 2 ^ Bu) ∧ primalPhi k a q u' B' ≤ Phi0 ∧ (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
      (∀ t < q, rdW sf (work + 128 + 8 * t) = BitVec.ofInt 64 (u' t)) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B' row c) := by
  have hsl_b : SliceAt image (myBase + 19) primalBodyCode := hslice.of_subslice_eq (off := 19) (by rw [fpEuclidPrimalCode_len]; decide) rfl
  have hsl_ua : SliceAt image (myBase + 19 + 12) (uAddrCode .x5 .x6 .x24) := hsl_b.of_subslice_eq (off := 12) (by decide) rfl
  have hsl_a1 : SliceAt image (myBase + 19 + 19) (abs64Code .x28 .x6) := hsl_b.of_subslice_eq (off := 19) (by decide) rfl
  have hsl_a2 : SliceAt image (myBase + 19 + 22) (abs64Code .x29 .x7) := hsl_b.of_subslice_eq (off := 22) (by decide) rfl
  have hwlt := hwork.lt_pow64
  let StateOk : (Nat → Int) → (Nat → Nat → Int) → State → Prop := fun u Bmat st =>
    EuclidRegs bBase k a q work st ∧ st.getReg .x24 = BitVec.ofNat 64 r ∧
    SameRowBlock a q (toFinRow k B0) (toFinRow k Bmat) ∧
    (∀ c < k, ∑ t ∈ Finset.range q, u t * Bmat (a + t) c = ∑ t ∈ Finset.range q, u0 t * B0 (a + t) c) ∧
    (∀ d : Int, (∀ t < q, d ∣ u t) ↔ (∀ t < q, d ∣ u0 t)) ∧
    (∀ t < q, t ≠ r - 1 → t ≠ r → u t = u0 t) ∧ (u (r - 1) = 0 → u r = 0 → u0 (r - 1) = 0 ∧ u0 r = 0) ∧
    (∀ t < q, (u t).natAbs < 2 ^ Bu) ∧ primalPhi k a q u Bmat ≤ Phi0 ∧ (∀ t < q, rowMax k Bmat (a + t) ≤ Phi0) ∧
    (∀ t < q, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (u t)) ∧
    (∀ row < k, ∀ c < k, getS st (bBase + 32 * (row * k + c)) 4 = Bmat row c)
  let Inv : Nat → State → Prop := fun fuel st =>
    st.pc = pcAt (myBase + 19 + 12) ∧ ∃ u Bmat, euclidMeasure (u (r - 1)) (u r) ≤ fuel ∧ StateOk u Bmat st
  let Post : State → Prop := fun sf =>
    sf.pc = pcAt (myBase + 19 + 46) ∧ ∃ u' B', u' r = 0 ∧ StateOk u' B' sf
  have hhead : ∀ (u : Nat → Int) (Bmat : Nat → Nat → Int) (st : State),
      st.pc = pcAt (myBase + 19 + 12) → StateOk u Bmat st →
      ∃ s4, GuardedRuns regions image st s4 4 4 ∧ s4.pc = pcAt (myBase + 19 + 16) ∧ s4.mem = st.mem ∧
        s4.getReg .x5 = BitVec.ofNat 64 (work + 128 + 8 * r) ∧ s4.getReg .x6 = BitVec.ofInt 64 (u r) ∧
        (∀ rg, EuclidKeep rg → s4.getReg rg = st.getReg rg) := by
    intro u Bmat st hp ⟨hRs, hx24s, _, _, _, _, _, _, _, _, huws, _⟩
    obtain ⟨s3, r3, p3, m3, x5_3, g3⟩ := uAddr_spec (regions := regions) hsl_ua (by decide) (by decide) (by decide) (by decide) (by omega) hp hRs.h18 hx24s
    obtain ⟨s4, r4, p4, m4, x6_4, g4⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 15) (by decide) p3) p3 hwork.toRead (i := 16 + r) (by omega) (by rw [x5_3, sext12_zero, BitVec.add_zero]; congr 1; omega) (by decide)
    exact ⟨s4, r3.thenDo r4, p4, m4.trans m3, (g4 .x5 (by decide)).trans x5_3,
      by rw [x6_4, rdW_eq m3, show work + 8 * (16 + r) = work + 128 + 8 * r by omega]; exact huws r hrq,
      fun rg hrg => (g4 rg (ek_ne hrg).2.2.1).trans (g3 rg (ek_ne hrg).2.1 (ek_ne hrg).2.2.1)⟩
  have hzero : ∀ st, Inv 0 st → ∃ sf, GuardedRunsLe regions image st sf 5 5 ∧ MemExcept st sf (BodyMod bBase k a q work) ∧ Post sf := by
    intro st ⟨hp, u, Bmat, hmeas, hok⟩
    have hur0 : u r = 0 := by by_contra h; unfold euclidMeasure at hmeas; simp only [h, ↓reduceIte] at hmeas; split_ifs at hmeas <;> omega
    obtain ⟨s4, r4, p4, m4, _, x6_4, gk4⟩ := hhead u Bmat st hp hok
    obtain ⟨s5, r5, p5, m5, g5⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 16) (by decide) p4) p4 (by rw [x6_4, hur0, getReg_x0]; rfl) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
    refine ⟨s5, GuardedRunsLe.of_exact (r4.thenDo r5), MemExcept.of_mem_eq (m5.trans m4) _, p5, u, Bmat, hur0,
      hok.1.of_keep (fun rg hrg => (g5 rg).trans (gk4 rg hrg)), (g5 .x24).trans ((gk4 .x24 (by decide)).trans hok.2.1),
      hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.1,
      hok.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.1,
      fun t ht => (rdW_eq (m5.trans m4) _).trans (hok.2.2.2.2.2.2.2.2.2.2.1 t ht),
      fun row hrow c hc => (getS_eq (m5.trans m4) _ _).trans (hok.2.2.2.2.2.2.2.2.2.2.2 row hrow c hc)⟩
  have hstep : ∀ fuel st, Inv (fuel + 1) st →
      (∃ sf, GuardedRunsLe regions image st sf 5 5 ∧ MemExcept st sf (BodyMod bBase k a q work) ∧ Post sf) ∨
      (∃ st', GuardedRunsLe regions image st st' (cyEuclidPrimalStep k) (cyEuclidPrimalStep k) ∧ MemExcept st st' (BodyMod bBase k a q work) ∧ Inv fuel st') := by
    intro fuel st ⟨hp, u, Bmat, hmeas, hok⟩
    obtain ⟨s4, r4, p4, m4, x5_4, x6_4, gk4⟩ := hhead u Bmat st hp hok
    have hur_b := hok.2.2.2.2.2.2.2.1 r hrq; have hum_b := hok.2.2.2.2.2.2.2.1 (r - 1) (by omega)
    by_cases hur0 : u r = 0
    · left
      obtain ⟨s5, r5, p5, m5, g5⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 16) (by decide) p4) p4 (by rw [x6_4, hur0, getReg_x0]; rfl) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
      exact ⟨s5, GuardedRunsLe.of_exact (r4.thenDo r5), MemExcept.of_mem_eq (m5.trans m4) _, p5, u, Bmat, hur0,
        hok.1.of_keep (fun rg hrg => (g5 rg).trans (gk4 rg hrg)), (g5 .x24).trans ((gk4 .x24 (by decide)).trans hok.2.1),
        hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.1,
        hok.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.1,
        fun t ht => (rdW_eq (m5.trans m4) _).trans (hok.2.2.2.2.2.2.2.2.2.2.1 t ht),
        fun row hrow c hc => (getS_eq (m5.trans m4) _ _).trans (hok.2.2.2.2.2.2.2.2.2.2.2 row hrow c hc)⟩
    · right
      obtain ⟨s5, r5, p5, m5, g5⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 16) (by decide) p4) p4 (by rw [x6_4, getReg_x0]; exact bv64_ofInt_ne_zero (by omega) (by omega) hur0)
      obtain ⟨s6, r6, p6, m6, x7_6, g6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 17) (by decide) p5) p5 hwork.toRead (i := 16 + (r - 1)) (by omega) (by rw [g5 .x5, x5_4, bv64_sub_eight (by omega) (by omega)]; congr 1; omega) (by decide)
      have hm6 : s6.mem = st.mem := m6.trans (m5.trans m4)
      have x7_eq : s6.getReg .x7 = BitVec.ofInt 64 (u (r - 1)) := by rw [x7_6, rdW_eq (m5.trans m4), show work + 8 * (16 + (r - 1)) = work + 128 + 8 * (r - 1) by omega]; exact hok.2.2.2.2.2.2.2.2.2.2.1 (r - 1) (by omega)
      have gk6 : ∀ rg, EuclidKeep rg → s6.getReg rg = st.getReg rg := fun rg hrg => (g6 rg (ek_ne hrg).2.2.2.1).trans ((g5 rg).trans (gk4 rg hrg))
      have x5_6 : s6.getReg .x5 = BitVec.ofNat 64 (work + 128 + 8 * r) := (g6 .x5 (by decide)).trans ((g5 .x5).trans x5_4)
      have x6_6 : s6.getReg .x6 = BitVec.ofInt 64 (u r) := (g6 .x6 (by decide)).trans ((g5 .x6).trans x6_4)
      have hdo_sw : ∀ (ssw : State), (u (r - 1) = 0 ∨ (u r).natAbs < (u (r - 1)).natAbs) →
          GuardedRunsLe regions image st ssw 15 15 → ssw.pc = pcAt (myBase + 19 + 37) → ssw.mem = st.mem →
          (∀ rg, EuclidKeep rg → ssw.getReg rg = st.getReg rg) →
          ssw.getReg .x5 = BitVec.ofNat 64 (work + 128 + 8 * r) → ssw.getReg .x6 = BitVec.ofInt 64 (u r) →
          ssw.getReg .x7 = BitVec.ofInt 64 (u (r - 1)) →
          ∃ st', GuardedRunsLe regions image st st' (cyEuclidPrimalStep k) (cyEuclidPrimalStep k) ∧ MemExcept st st' (BodyMod bBase k a q work) ∧ Inv fuel st' := by
        intro ssw hcond rpre psw msw gksw h5sw h6sw h7sw
        obtain ⟨sf, rsw, pf, hRf, hx24f, hmf, hblkf, hsumf, hgcdf, hubf, hphif, hrmf, huwf, hBf⟩ :=
          primal_swap_tail hslice hmy hmat hwork hdisj_bw hk65 haq hq28 hr1 hrq hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.1
            psw (hok.1.of_keep gksw) ((gksw .x24 (by decide)).trans hok.2.1) h5sw h6sw h7sw
            (fun t ht => (rdW_eq msw _).trans (hok.2.2.2.2.2.2.2.2.2.2.1 t ht))
            (fun row hrow c hc => (getS_eq msw _ _).trans (hok.2.2.2.2.2.2.2.2.2.2.2 row hrow c hc))
        let u1 := fun t => if t = r - 1 then u r else if t = r then u (r - 1) else u t
        have hmeas' : euclidMeasure (u1 (r - 1)) (u1 r) ≤ fuel := by
          simp only [u1, ↓reduceIte, show r ≠ r - 1 by omega]
          rcases hcond with hm0 | hlt
          · simp only [euclidMeasure, hm0, ↓reduceIte]; omega
          · have hm_nz : u (r - 1) ≠ 0 := by intro hc; rw [hc] at hlt; simp only [Int.natAbs_zero] at hlt; omega
            simp only [euclidMeasure, hur0, hm_nz, hlt, show ¬(u (r - 1)).natAbs < (u r).natAbs by omega, ↓reduceIte] at hmeas ⊢; omega
        refine ⟨sf, (rpre.thenDo rsw).mono (by unfold cyEuclidPrimalStep; omega) (by unfold cyEuclidPrimalStep; omega),
          (MemExcept.of_mem_eq msw _).trans hmf, pf, u1, swapRow Bmat (a + r - 1) (a + r), hmeas', hRf, hx24f,
          sameRowBlock_trans hok.2.2.1 hblkf, fun c hc => (hsumf c hc).trans (hok.2.2.2.1 c hc),
          fun d => (hgcdf d).trans (hok.2.2.2.2.1 d),
          fun t ht h1 h2 => by simp only [u1, h1, h2, ↓reduceIte]; exact hok.2.2.2.2.2.1 t ht h1 h2,
          fun h1 h2 => by simp only [u1, ↓reduceIte, show r ≠ r - 1 by omega] at h1 h2; exact hok.2.2.2.2.2.2.1 h2 h1,
          hubf, hphif, hrmf, huwf, hBf⟩
      by_cases hum0 : u (r - 1) = 0
      · obtain ⟨s7, r7, p7, m7, g7⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 18) (by decide) p6) p6
          (by rw [x7_eq, hum0, getReg_x0]; rfl) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
        exact hdo_sw s7 (Or.inl hum0) (GuardedRunsLe.of_exact (((r4.thenDo r5).thenDo r6).thenDo r7) |>.mono (by omega) (by omega))
          p7 (m7.trans hm6) (fun rg hrg => (g7 rg).trans (gk6 rg hrg)) ((g7 .x5).trans x5_6) ((g7 .x6).trans x6_6) ((g7 .x7).trans x7_eq)
      · obtain ⟨s7, r7, p7, m7, g7⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 18) (by decide) p6) p6
          (by rw [x7_eq, getReg_x0]; exact bv64_ofInt_ne_zero (by omega) (by omega) hum0)
        obtain ⟨s8, r8, p8, m8, x28_8, g8⟩ := abs64_spec (regions := regions) hsl_a1 (by decide) (by decide) (by omega) (by omega) p7 ((g7 .x6).trans x6_6)
        obtain ⟨s9, r9, p9, m9, x29_9, g9⟩ := abs64_spec (regions := regions) hsl_a2 (by decide) (by decide) (by omega) (by omega) p8 ((g8 .x7 (by decide)).trans ((g7 .x7).trans x7_eq))
        have hm9 : s9.mem = st.mem := m9.trans (m8.trans (m7.trans hm6))
        have gk9 : ∀ rg, EuclidKeep rg → s9.getReg rg = st.getReg rg := fun rg hrg =>
          (g9 rg (ek_ne hrg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((g8 rg (ek_ne hrg).2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ((g7 rg).trans (gk6 rg hrg)))
        have x5_9 : s9.getReg .x5 = BitVec.ofNat 64 (work + 128 + 8 * r) := (g9 .x5 (by decide)).trans ((g8 .x5 (by decide)).trans ((g7 .x5).trans x5_6))
        have x6_9 : s9.getReg .x6 = BitVec.ofInt 64 (u r) := (g9 .x6 (by decide)).trans ((g8 .x6 (by decide)).trans ((g7 .x6).trans x6_6))
        have x7_9 : s9.getReg .x7 = BitVec.ofInt 64 (u (r - 1)) := (g9 .x7 (by decide)).trans ((g8 .x7 (by decide)).trans ((g7 .x7).trans x7_eq))
        have r_to9 : GuardedRunsLe regions image st s9 13 13 :=
          (((GuardedRunsLe.of_exact (((r4.thenDo r5).thenDo r6).thenDo r7)).thenDo r8).thenDo r9).mono (by omega) (by omega)
        by_cases hlt_abs : (u r).natAbs < (u (r - 1)).natAbs
        · obtain ⟨s10, r10, p10, m10, g10⟩ := step_bltu_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 25) (by decide) p9) p9
            (by rw [g9 .x28 (by decide), x28_8, x29_9, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hlt_abs)
            (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
          exact hdo_sw s10 (Or.inr hlt_abs) ((r_to9.thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega))
            p10 (m10.trans hm9) (fun rg hrg => (g10 rg).trans (gk9 rg hrg)) ((g10 .x5).trans x5_9) ((g10 .x6).trans x6_9) ((g10 .x7).trans x7_9)
        · obtain ⟨s10, r10, p10, m10, g10⟩ := step_bltu_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 25) (by decide) p9) p9
            (by rw [g9 .x28 (by decide), x28_8, x29_9, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨sf, rdv, pf, hRf, hx24f, hmf, hblkf, hsumf, hgcdf, hubf, hphif, hrmf, huwf, hBf⟩ :=
            primal_div_tail hslice hB hmy hmat hwork hdisj_bw hk65 haq hq28 hr1 hrq hBu hPhi_fit hum0 (by omega)
              hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.1 p10
              (hok.1.of_keep fun rg hrg => (g10 rg).trans (gk9 rg hrg)) ((g10 .x24).trans ((gk9 .x24 (by decide)).trans hok.2.1))
              ((g10 .x5).trans x5_9) ((g10 .x6).trans x6_9) ((g10 .x7).trans x7_9)
              (fun t ht => (rdW_eq (m10.trans hm9) _).trans (hok.2.2.2.2.2.2.2.2.2.2.1 t ht))
              (fun row hrow c hc => (getS_eq (m10.trans hm9) _ _).trans (hok.2.2.2.2.2.2.2.2.2.2.2 row hrow c hc))
          let qv := truncQ (u r) (u (r - 1)); let u1 := fun t => if t = r then u r - qv * u (r - 1) else u t
          have hmeas' : euclidMeasure (u1 (r - 1)) (u1 r) ≤ fuel := by
            simp only [u1, show r - 1 ≠ r by omega, ↓reduceIte, qv]
            have := euclidMeasure_div_lt hum0 hur0 (by omega); omega
          refine ⟨sf, ((r_to9.thenDo (GuardedRunsLe.of_exact r10)).thenDo rdv).mono (by unfold cyEuclidPrimalStep; omega) (by unfold cyEuclidPrimalStep; omega),
            (MemExcept.of_mem_eq (m10.trans hm9) _).trans hmf, pf, u1, addmulRow Bmat (a + r - 1) (a + r) qv, hmeas',
            hRf, hx24f, sameRowBlock_trans hok.2.2.1 hblkf, fun c hc => (hsumf c hc).trans (hok.2.2.2.1 c hc),
            fun d => (hgcdf d).trans (hok.2.2.2.2.1 d),
            fun t ht h1 h2 => by simp only [u1, h2, ↓reduceIte]; exact hok.2.2.2.2.2.1 t ht h1 h2,
            fun h1 _ => by simp only [u1, show r - 1 ≠ r by omega, ↓reduceIte] at h1; exact absurd h1 hum0,
            hubf, hphif, hrmf, huwf, hBf⟩
  obtain ⟨sf, rf, hmf, pf, u', B', hur0, hokf⟩ :=
    GuardedRunsLe.loop_while (R := fun s1 s2 => MemExcept s1 s2 (BodyMod bBase k a q work))
      (fun _ _ _ => MemExcept.trans) hzero hstep (4 * Bu + 5) s0
      ⟨hpc, u0, B0, euclidMeasure_le (hu_b (r - 1) (by omega)) (hu_b r hrq), hR, hx24, sameRowBlock_refl _,
        fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ _ _ => rfl, fun h1 h2 => ⟨h1, h2⟩, hu_b, hphi, hrmax, hu_w, hB_mem⟩
  exact ⟨sf, u', B', rf, pf, hokf.1, hokf.2.1, hmf, hokf.2.2.1, hokf.2.2.2.1, hokf.2.2.2.2.1, hur0,
    hokf.2.2.2.2.2.1, fun h => hokf.2.2.2.2.2.2.1 h hur0, hokf.2.2.2.2.2.2.2.1, hokf.2.2.2.2.2.2.2.2.1,
    hokf.2.2.2.2.2.2.2.2.2.1, hokf.2.2.2.2.2.2.2.2.2.2.1, hokf.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Complete relocatable specification of `fpEuclidPrimalCode` (`140` instrs):
reduces `x[0..q-1]` to `1 ≤ g = gcd(x)` via adjacent unimodular updates on `B[a..a+q)`,
preserving `IsCalleeSaved`, `SameRowBlock`, `SameRowLat`, `|det|`, `rowMax ≤ Phi0`, and read-only `xPtr`. -/
theorem fpEuclidPrimal_spec {regions : MemoryRegions} {image : Image}
    {myBase bBase k a q xPtr work Phi0 Bu ret : Nat} {B : Step0LeafBases}
    {Bmat : Nat → Nat → Int} {x : Nat → Int} {s0 : State}
    (hslice : SliceAt image myBase (fpEuclidPrimalCode myBase B))
    (hB : B.SlicesOk image) (hmy : myBase + 140 < 2 ^ 17)
    (hmat : BufOk regions image bBase (4 * k * k) true)
    (hxptr : BufOk regions image xPtr q false) (hwork : BufOk regions image work 2048 true)
    (hdisj_bw : bBase + 32 * (k * k) ≤ work ∨ work + 16384 ≤ bBase)
    (hdisj_wx : work + 16384 ≤ xPtr ∨ xPtr + 8 * q ≤ work)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (haq : a + q ≤ k) (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (hBu : 2 ^ Bu < 2 ^ 62) (hPhi_fit : (Phi0 : Int) < 2 ^ 255)
    (hnz : ∃ t < q, x t ≠ 0) (hx_b : ∀ t < q, (x t).natAbs < 2 ^ Bu)
    (hphi : primalPhi k a q x Bmat ≤ Phi0) (hrmax : ∀ t < q, rowMax k Bmat (a + t) ≤ Phi0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 bBase) (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s0.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 xPtr) (hx15 : s0.getReg .x15 = BitVec.ofNat 64 work)
    (hx_mem : ∀ t < q, rdW s0 (xPtr + 8 * t) = BitVec.ofInt 64 (x t))
    (hB_mem : ∀ row < k, ∀ c < k, getS s0 (bBase + 32 * (row * k + c)) 4 = Bmat row c) :
    ∃ (sf : State) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions image s0 sf (cyEuclidPrimal k q Bu) (cyEuclidPrimal k q Bu) ∧
      sf.pc = pcAt ret ∧ (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (EuclidMod bBase k a q work) ∧
      SameRowBlock a q (toFinRow k Bmat) (toFinRow k B') ∧
      SameRowLat (toFinRow k Bmat) (toFinRow k B') ∧
      |(Matrix.of (toFinRow k B')).det| = |(Matrix.of (toFinRow k Bmat)).det| ∧
      1 ≤ g ∧ (∀ d : Int, d ∣ g ↔ ∀ t < q, d ∣ x t) ∧
      (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, x t * Bmat (a + t) c) ∧
      (∀ c < k, B' a c = (∑ t ∈ Finset.range q, x t * Bmat (a + t) c) / g) ∧
      (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧
      (∀ row < k, ∀ c < k, getS sf (bBase + 32 * (row * k + c)) 4 = B' row c) := by
  have _ := hk1
  have hwlt := hwork.lt_pow64
  have hsl_pro : SliceAt image myBase euclidPrologueCode := hslice.of_subslice_eq (off := 0) (by rw [fpEuclidPrimalCode_len]; decide) (by simp only [fpEuclidPrimalCode, euclidPrologueCode, primalBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  have hsl_b : SliceAt image (myBase + 19) primalBodyCode := hslice.of_subslice_eq (off := 19) (by rw [fpEuclidPrimalCode_len]; decide) rfl
  have hsl_epi : SliceAt image (myBase + 74) euclidEpilogueCode := hslice.of_subslice_eq (off := 74) (by rw [fpEuclidPrimalCode_len]; decide) (by simp only [fpEuclidPrimalCode, euclidPrologueCode, primalBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  have hsl_neg : SliceAt image (myBase + 127) (rowNegCode (myBase + 127) B) := hslice.of_subslice_eq (off := 127) (by rw [fpEuclidPrimalCode_len, rowNegCode_len]) (by simp only [fpEuclidPrimalCode, euclidPrologueCode, primalBodyCode, euclidEpilogueCode, rowSwapCode, rowAddMulCode, rowNegCode, sdChain, ldChain, csSaveList, csLoadList, abs64Code, uAddrCode, rowPtrCode]; rfl)
  have hsl_rp0 : SliceAt image (myBase + 19 + 50) (rowPtrCode .x10 .x0) := hsl_b.of_subslice_eq (off := 50) (by decide) rfl
  obtain ⟨s1, r1, p1, hm1, hsav1, hR1, hx14_1⟩ := euclidPrologue_spec hsl_pro hwork hk65 hpc hx10 hx11 hx12 hx13 hx14 hx15
  obtain ⟨s2, r2, p2, hR2, hm2, hu2⟩ := primal_copy_spec hsl_b hxptr hwork hdisj_wx hq28 p1 hR1 hx14_1
    (fun t ht => (hm1 _ (by have := hxptr.lt_pow64; omega) (by rcases hdisj_wx with h | h <;> omega)).trans (hx_mem t ht))
  obtain ⟨s3, r3, p3, m3, x24_3, g3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl_b (k := 10) (by decide) p2) p2 (by decide)
  have hmem13 : MemExcept s0 s3 (EuclidMod bBase k a q work) :=
    (MemExcept.of_memOnlyIn hm1 fun _ h1 h2 => Or.inr ⟨h1, by omega⟩).trans
      ((MemExcept.of_memOnlyIn hm2 fun _ h1 h2 => Or.inr ⟨by omega, by omega⟩).trans (MemExcept.of_mem_eq m3 _))
  have hsav3 : SavedCS s0 s3 work := hsav1.preserve ((MemExcept.of_memOnlyIn hm2 fun _ h1 h2 => (by omega : work + 128 ≤ _)).trans (MemExcept.of_mem_eq m3 _)) (by omega) (fun off hoff => by omega)
  have hB3 : ∀ row < k, ∀ c < k, getS s3 (bBase + 32 * (row * k + c)) 4 = Bmat row c := fun row hrow c hc => by
    have hlt := (rowBuf_ok hmat hrow).lt_pow64; have hbd := rowEntry_le hrow hc
    exact (getS_congr (L := 4) fun j hj => by rw [rdW_eq m3, hm2 _ (by omega) (by rcases hdisj_bw with h | h <;> omega), hm1 _ (by omega) (by rcases hdisj_bw with h | h <;> omega)]).trans (hB_mem row hrow c hc)
  -- Outer loop r = q - 1 down to 0 via loop_down
  let RInv : Nat → State → Prop := fun r st =>
    r < q ∧ st.pc = pcAt (myBase + 19 + 11) ∧ EuclidRegs bBase k a q work st ∧ st.getReg .x24 = BitVec.ofNat 64 r ∧
    ∃ u B1, SameRowBlock a q (toFinRow k Bmat) (toFinRow k B1) ∧
      (∀ c < k, ∑ t ∈ Finset.range q, u t * B1 (a + t) c = ∑ t ∈ Finset.range q, x t * Bmat (a + t) c) ∧
      (∀ d : Int, (∀ t < q, d ∣ u t) ↔ (∀ t < q, d ∣ x t)) ∧
      (∀ t, r < t → t < q → u t = 0) ∧ (∃ t ≤ r, u t ≠ 0) ∧
      (∀ t < q, (u t).natAbs < 2 ^ Bu) ∧ primalPhi k a q u B1 ≤ Phi0 ∧ (∀ t < q, rowMax k B1 (a + t) ≤ Phi0) ∧
      (∀ t < q, rdW st (work + 128 + 8 * t) = BitVec.ofInt 64 (u t)) ∧
      (∀ row < k, ∀ c < k, getS st (bBase + 32 * (row * k + c)) 4 = B1 row c)
  have hrstep : ∀ r st, RInv (r + 1) st →
      ∃ st', GuardedRunsLe regions image st st' (10 + (4 * Bu + 5) * cyEuclidPrimalStep k) (10 + (4 * Bu + 5) * cyEuclidPrimalStep k) ∧
        MemExcept st st' (BodyMod bBase k a q work) ∧ RInv r st' := by
    intro r st ⟨hrq, hp, hRs, hx24s, u, B1, hblk, hsum, hgcd, hz, hnz', hub, hph, hrm, huw, hB1⟩
    obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_beq_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 11) (by decide) hp) hp (by rw [hx24s, getReg_x0]; exact bv64_ofNat_ne_of_ne (by omega) (by decide) (by omega))
    obtain ⟨t2, u1, B2, rt2, pt2, hRt2, hx24t2, hmt2, hblk2, hsum2, hgcd2, hu1r, hoth2, hnz2, hub2, hph2, hrm2, huw2, hB2⟩ :=
      primal_while_loop hslice hB hmy hmat hwork hdisj_bw hk65 haq hq28 (by omega) hrq hBu hPhi_fit hub hph hrm
        pt1 (hRs.of_keep fun rg _ => gt1 rg) ((gt1 .x24).trans hx24s) (fun t ht => (rdW_eq mt1 _).trans (huw t ht)) (fun row hrow c hc => (getS_eq mt1 _ _).trans (hB1 row hrow c hc))
    obtain ⟨t3, rt3, pt3, mt3, x24_3', gt3⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl_b (k := 46) (by decide) pt2) pt2 (by decide)
    obtain ⟨t4, rt4, pt4, mt4, gt4⟩ := step_j_ex (regions := regions) (fetch_of_slice hsl_b (k := 47) (by decide) pt3) pt3 (pcAt_jl (myBase + 19) (by omega) (by decide) (by decide))
    refine ⟨t4, (((GuardedRunsLe.of_exact rt1).thenDo rt2).thenDo (GuardedRunsLe.of_exact (rt3.thenDo rt4))).mono (by omega) (by omega),
      (MemExcept.of_mem_eq mt1 _).trans (hmt2.trans (MemExcept.of_mem_eq (mt4.trans mt3) _)),
      by omega, pt4,
      ⟨(gt4 .x18).trans ((gt3 .x18 (by decide)).trans hRt2.h18),
       (gt4 .x19).trans ((gt3 .x19 (by decide)).trans hRt2.h19),
       (gt4 .x20).trans ((gt3 .x20 (by decide)).trans hRt2.h20),
       (gt4 .x21).trans ((gt3 .x21 (by decide)).trans hRt2.h21),
       (gt4 .x22).trans ((gt3 .x22 (by decide)).trans hRt2.h22),
       (gt4 .x23).trans ((gt3 .x23 (by decide)).trans hRt2.h23)⟩,
      by rw [gt4 .x24, x24_3', hx24t2, bv64_sub_one (by omega) (by omega), Nat.add_sub_cancel],
      u1, B2, sameRowBlock_trans hblk hblk2, fun c hc => (hsum2 c hc).trans (hsum c hc), fun d => (hgcd2 d).trans (hgcd d),
      fun t h1 h2 => by
        by_cases htr : t = r + 1
        · subst htr; exact hu1r
        · rw [hoth2 t h2 (by omega) htr]; exact hz t (by omega) h2,
      ?_, hub2, hph2, hrm2, fun t ht => (rdW_eq (mt4.trans mt3) _).trans (huw2 t ht), fun row hrow c hc => (getS_eq (mt4.trans mt3) _ _).trans (hB2 row hrow c hc)⟩
    obtain ⟨t, ht, htnz⟩ := hnz'
    by_cases hlt : t < r
    · exact ⟨t, by omega, by rw [hoth2 t (by omega) (by omega) (by omega)]; exact htnz⟩
    · refine ⟨r, le_rfl, fun h0 => ?_⟩
      obtain ⟨hm0, hr0⟩ := hnz2 (by simpa only [Nat.add_sub_cancel] using h0)
      by_cases htr : t = r
      · subst htr; exact htnz (by simpa only [Nat.add_sub_cancel] using hm0)
      · have ht1 : t = r + 1 := by omega
        subst ht1; exact htnz hr0
  have hR0 : RInv (q - 1) s3 := ⟨by omega, p3,
    ⟨(g3 .x18 (by decide)).trans hR2.h18, (g3 .x19 (by decide)).trans hR2.h19, (g3 .x20 (by decide)).trans hR2.h20,
     (g3 .x21 (by decide)).trans hR2.h21, (g3 .x22 (by decide)).trans hR2.h22, (g3 .x23 (by decide)).trans hR2.h23⟩,
    by rw [x24_3, hR2.h22, bv64_sub_one (by omega) (by omega)],
    x, Bmat, sameRowBlock_refl _, fun _ _ => rfl, fun _ => Iff.rfl, fun t h1 h2 => by omega,
    by obtain ⟨t, ht, htnz⟩ := hnz; exact ⟨t, by omega, htnz⟩, hx_b, hphi, hrmax, fun t ht => (rdW_eq m3 _).trans (hu2 t ht), hB3⟩
  obtain ⟨s4, r4, hmem4, _, p4, hR4, hx24_4, u', B1, hblk1, hsum1, hgcd1, hz1, hnz1, hub1, _, hrm1, huw1, hB1⟩ :=
    GuardedRunsLe.loop_down (R := fun s1 s2 => MemExcept s1 s2 (BodyMod bBase k a q work)) (fun s => MemExcept.refl s _) (fun _ _ _ => MemExcept.trans) hrstep (q - 1) s3 hR0
  -- Exit outer loop (11 -> 48) + Sign fix (48..54) + Epilogue (74..87)
  obtain ⟨s5, r5, p5, m5, g5⟩ := step_beq_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 11) (by decide) p4) p4 (by rw [hx24_4, getReg_x0]) (pcAt_br (myBase + 19) (by omega) (by decide) (by decide))
  obtain ⟨s6, r6, p6, m6, x6_6, g6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hsl_b (k := 48) (by decide) p5) p5 hwork.toRead (i := 16) (by omega) (by rw [g5 .x18, hR4.h18, bv64_add_sext12_nat (by decide)]) (by decide)
  have hu0_nz : u' 0 ≠ 0 := by
    obtain ⟨t, ht, htnz⟩ := hnz1
    have ht0 : t = 0 := by omega
    subst ht0
    exact htnz
  have hu0_b := hub1 0 (by omega)
  have hx6_eq : s6.getReg .x6 = BitVec.ofInt 64 (u' 0) := by rw [x6_6, rdW_eq m5, show work + 8 * 16 = work + 128 + 8 * 0 by omega]; exact huw1 0 (by omega)
  have hsum_u0 : ∀ c < k, u' 0 * B1 a c = ∑ t ∈ Finset.range q, x t * Bmat (a + t) c := fun c hc => by
    rw [← hsum1 c hc, Finset.sum_eq_single 0]
    · rw [Nat.add_zero]
    · intro t ht hne; rw [hz1 t (by omega) (Finset.mem_range.mp ht), zero_mul]
    · intro hc'; exact absurd (Finset.mem_range.mpr (by omega)) hc'
  have hgcd_u0 : ∀ d : Int, d ∣ u' 0 ↔ ∀ t < q, d ∣ x t := fun d => by
    rw [← hgcd1 d]
    refine ⟨fun h t ht => ?_, fun h => h 0 (by omega)⟩
    by_cases ht0 : t = 0
    · subst ht0; exact h
    · rw [hz1 t (by omega) ht]; exact dvd_zero d
  have hsign_fix : ∃ (s7 : State) (g : Int) (B' : Nat → Nat → Int),
      GuardedRunsLe regions image s6 s7 (7 + cyRowNeg k) (7 + cyRowNeg k) ∧ s7.pc = pcAt (myBase + 74) ∧
      s7.getReg .x18 = BitVec.ofNat 64 work ∧ MemExcept s6 s7 (BodyMod bBase k a q work) ∧
      SameRowBlock a q (toFinRow k Bmat) (toFinRow k B') ∧ 1 ≤ g ∧ (∀ d : Int, d ∣ g ↔ ∀ t < q, d ∣ x t) ∧
      (∀ c < k, g * B' a c = ∑ t ∈ Finset.range q, x t * Bmat (a + t) c) ∧
      (∀ t < q, rowMax k B' (a + t) ≤ Phi0) ∧ (∀ row < k, ∀ c < k, getS s7 (bBase + 32 * (row * k + c)) 4 = B' row c) := by
    have hR6 : EuclidRegs bBase k a q work s6 := hR4.of_keep fun rg hrg => (g6 rg (ek_ne hrg).2.2.1).trans (g5 rg)
    by_cases hneg : u' 0 < 0
    · obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_bge_nt_ex (regions := regions) (fetch_of_slice hsl_b (k := 49) (by decide) p6) p6
        (by rw [hx6_eq, getReg_x0, bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero]; exact hneg)
      obtain ⟨t2, rt2, pt2, mt2, x10_2, gt2⟩ := rowPtr_spec (regions := regions) (idx := 0) hsl_rp0 (by decide) (by decide) (by decide) pt1 (hR6.of_keep fun rg _ => gt1 rg) (show t1.getReg .x0 = BitVec.ofNat 64 0 from getReg_x0 t1)
      obtain ⟨t3, rt3, pt3, mt3, x11_3, gt3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_b (k := 53) (by decide) pt2) pt2 (by decide)
      obtain ⟨t4, rt4, pt4, mt4, x1_4, gt4⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_b (k := 54) (by decide) pt3) pt3
        (by have := pcAt_jl (myBase + 19) (a := myBase + 19 + 54) (fromIdx := 54) (toIdx := 108) rfl (by decide) (by decide); simpa only [show myBase + 19 + 108 = myBase + 127 by omega] using this) (by decide)
      have hm4s : t4.mem = s4.mem := mt4.trans (mt3.trans (mt2.trans (mt1.trans (m6.trans m5))))
      obtain ⟨t5, rt5, pt5, gkt5, hmt5, hBt5⟩ := rowNeg_spec (target := a) (ret := myBase + 74) hsl_neg hB (by omega) hmat hk65 (by omega)
        (fun c hc => by have := (natAbs_le_rowMax (B := B1) (r := a) hc).trans (by simpa only [Nat.add_zero] using hrm1 0 (by omega)); omega)
        (ret_lt_pow64_of_small (by omega)) pt4 (x1_4.trans (congrArg pcAt (by omega)))
        ((gt4 .x10 (by decide)).trans ((gt3 .x10 (by decide)).trans (by simpa only [Nat.add_zero] using x10_2)))
        ((gt4 .x11 (by decide)).trans (x11_3.trans ((gt2 .x20 (by decide)).trans ((gt1 .x20).trans hR6.h20))))
        (fun row hrow c hc => (getS_eq hm4s _ _).trans (hB1 row hrow c hc))
      refine ⟨t5, -u' 0, negRow B1 a, ((GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4)).thenDo rt5).mono (by omega) (by omega),
        pt5, (gkt5 .x18 (by decide)).trans ((gt4 .x18 (by decide)).trans ((gt3 .x18 (by decide)).trans ((gt2 .x18 (by decide)).trans ((gt1 .x18).trans hR6.h18)))),
        (MemExcept.of_mem_eq (mt4.trans (mt3.trans (mt2.trans mt1))) _).trans (MemExcept.of_memOnlyIn hmt5 fun _ h1 h2 => Or.inl ⟨h1, by have := Nat.mul_le_mul_right k (by omega : a + 1 ≤ a + q); omega⟩),
        sameRowBlock_trans hblk1 (sameRowBlock_neg le_rfl (by omega) (by omega)), by omega,
        fun d => (dvd_neg.trans (hgcd_u0 d)), fun c hc => by simp only [negRow, ↓reduceIte]; rw [show -u' 0 * -B1 a c = u' 0 * B1 a c by ring]; exact hsum_u0 c hc,
        fun t ht => by rw [rowMax_neg_eq]; exact hrm1 t ht, hBt5⟩
    · obtain ⟨t1, rt1, pt1, mt1, gt1⟩ := step_bge_taken_ex (regions := regions) (fetch_of_slice hsl_b (k := 49) (by decide) p6) p6
        (by rw [hx6_eq, getReg_x0, bv64_toInt_ofInt (by omega) (by omega), BitVec.toInt_zero]; omega)
        (by have := pcAt_br (myBase + 19) (a := myBase + 19 + 49) (fromIdx := 49) (toIdx := 55) rfl (by decide) (by decide); simpa only [show myBase + 19 + 55 = myBase + 74 by omega] using this)
      exact ⟨t1, u' 0, B1, (GuardedRunsLe.of_exact rt1).mono (by omega) (by omega), pt1, (gt1 .x18).trans hR6.h18,
        MemExcept.of_mem_eq mt1 _, hblk1, by omega, hgcd_u0, hsum_u0, hrm1, fun row hrow c hc => (getS_eq (mt1.trans (m6.trans m5)) _ _).trans (hB1 row hrow c hc)⟩
  obtain ⟨s7, g, B', r7, p7, h18_7, hm7, hblkf, hg1, hgcdf, hsumf, hrmf, hBf⟩ := hsign_fix
  have hm37 : MemExcept s3 s7 (BodyMod bBase k a q work) := hmem4.trans ((MemExcept.of_mem_eq (m6.trans m5) _).trans hm7)
  have hsav7 : SavedCS s0 s7 work := hsav3.preserve hm37 (by omega) (fun off hoff => by
    unfold BodyMod InRange; rintro (h | h)
    · have := Nat.mul_le_mul_right k haq; rcases hdisj_bw with h' | h' <;> omega
    · omega)
  obtain ⟨sf, rf, pf, mf, gf⟩ := euclidEpilogue_spec hsl_epi hwork hret hra p7 h18_7 hsav7
  have rtot := (((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo
    ((GuardedRunsLe.of_exact (r5.thenDo r6)).thenDo r7)).thenDo (GuardedRunsLe.of_exact rf)
  have hcy : 19 + (4 + 7 * q) + 1 + (q - 1) * (10 + (4 * Bu + 5) * cyEuclidPrimalStep k) + (2 + (7 + cyRowNeg k)) + 14 ≤ cyEuclidPrimal k q Bu := by
    unfold cyEuclidPrimal
    have := Nat.mul_le_mul_right (10 + (4 * Bu + 5) * cyEuclidPrimalStep k) (by omega : q - 1 ≤ q)
    omega
  refine ⟨sf, g, B', rtot.mono hcy hcy, pf, gf, hmem13.trans ((hm37.mono fun _ => bodyMod_to_euclidMod).trans (MemExcept.of_mem_eq mf _)),
    hblkf, hblkf.sameLat, abs_det_eq_of_sameRowLat hblkf.sameLat, hg1, hgcdf, hsumf,
    fun c hc => by rw [← hsumf c hc, Int.mul_ediv_cancel_left _ (by omega)], hrmf, fun row hrow c hc => (getS_eq mf _ _).trans (hBf row hrow c hc)⟩

end Submission.Step0
