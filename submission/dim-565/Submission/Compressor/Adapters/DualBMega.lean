import Submission.Compressor.Adapters.DualBMegaCompress

/-!
# Dual Mode B Lift `JALR` Mega-Wrappers & Unified Bundle (`Compressor.Adapters.DualBMega`)

Relocatable, zero-stack, `IsFullCalleeSaved`-preserving Dual Mode B lift `JALR x0, ra, 0`
entry points (`#3`) completing the 2-call Dual Mode B interface:
1. **`dualBLiftFromZJalrCode` (`23` instrs, inside `dualBLiftZBundleCode` = `158` instrs):**
   - Single-call `JALR` running `dualLiftModeBCode` (`y_suf = P(U z)` reading compact `int16_t` `U`)
     followed by `dualZeroPadCode` (`y_pad = (0_{s0_pad}, y_suf)`).
2. **`dualBLiftFromVJalrCode` (`46` instrs, inside `dualBLiftBundleCode` = `580` instrs):**
   - Single-call `JALR` running `triBacksubCode` (`Z' z = v_in`) → `dualLiftModeBCode`
     (`y_suf = P(U z)`) → `dualZeroPadCode` (`y_pad = (0_{s0_pad}, y_suf)`), reusing
     `work_ptr + 24` between `TriBacksubMem` and `dualLiftModeBCode`'s 9-word `regSave`!
   - Embeds `dualBLiftZBundleCode` contiguously at offset `422`.
3. **`dualBMegaBundleCode` (`2,084` instrs = `1,504` compress + `580` lift):**
   - Unified relocatable Mode B mega-bundle with `DualBMegaSlices.ofBundle`.
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Primal Compressor.Dual
open Matrix

private theorem db_sext12_24 : signExtend12 (24 : BitVec 12) = BitVec.ofNat 64 24 := by decide
private theorem db_sext12_104 : signExtend12 (104 : BitVec 12) = BitVec.ofNat 64 104 := by decide

-- =====================================================================
-- Section 1: `dualBLiftFromZJalrCode` (`dualLiftModeB` → `dualZeroPad`)
-- =====================================================================

/-- Configuration for `dualBLiftFromZJalrCode` (`y_suf = P(U z)` then `y_pad = (0_{s0_pad}, y_suf)`). -/
structure DualBLiftFromZCfg where
  s0_pad : Nat
  k_out  : Nat
  L_z    : Nat
  deriving DecidableEq, Repr

namespace DualBLiftFromZCfg

abbrev t_tot (c : DualBLiftFromZCfg) : Nat := c.s0_pad + c.k_out
abbrev workWords : Nat := 12

structure Valid (c : DualBLiftFromZCfg) : Prop where
  hk_pos : 1 ≤ c.k_out
  hLz_pos : 1 ≤ c.L_z
  htLz : c.t_tot * c.L_z < 2 ^ 61

end DualBLiftFromZCfg

/-- `8`-dword descriptor memory map for `dualBLiftFromZJalrCode`.
`work_ptr` (`12` dwords): `[0..2]` saved `ra, s0, s1`; `[3..11]` 9-dword `regSave`. -/
structure DualBLiftFromZMem where
  desc_ptr  : Nat
  U_ptr     : Nat
  z_ptr     : Nat
  y_suf_buf : Nat
  y_pad_ptr : Nat
  work_ptr  : Nat
  deriving DecidableEq, Repr

namespace DualBLiftFromZMem

abbrev regSavePtr (m : DualBLiftFromZMem) : Nat := m.work_ptr + 24

def ModRange (c : DualBLiftFromZCfg) (m : DualBLiftFromZMem) (a : Nat) : Prop :=
  InRange a m.y_suf_buf (m.y_suf_buf + 8 * (c.k_out * c.L_z)) ∨
  InRange a m.y_pad_ptr (m.y_pad_ptr + 8 * (c.t_tot * c.L_z)) ∨
  InRange a m.work_ptr (m.work_ptr + 8 * DualBLiftFromZCfg.workWords)

structure DescMatches (c : DualBLiftFromZCfg) (m : DualBLiftFromZMem) (s : State) : Prop where
  hs0   : rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.s0_pad
  hk    : rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.k_out
  hLz   : rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_z
  hU    : rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 m.U_ptr
  hz    : rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 m.z_ptr
  hysuf : rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 m.y_suf_buf
  hypad : rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.y_pad_ptr
  hwork : rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.work_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : DualBLiftFromZCfg) (m : DualBLiftFromZMem) : Prop where
  hdesc       : BufOk regions image m.desc_ptr 8 false
  hU          : HalfBufOk regions image m.U_ptr (colUpperCount c.k_out) false
  hz          : BufOk regions image m.z_ptr (c.k_out * c.L_z) false
  hysuf       : BufOk regions image m.y_suf_buf (c.k_out * c.L_z) true
  hypad       : BufOk regions image m.y_pad_ptr (c.t_tot * c.L_z) true
  hwork       : BufOk regions image m.work_ptr DualBLiftFromZCfg.workWords true
  hro_desc    : ∀ a, InRange a m.desc_ptr (m.desc_ptr + 64) → ¬m.ModRange c a
  hro_U       : ∀ a, InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k_out)) → ¬m.ModRange c a
  hro_z       : ∀ a, InRange a m.z_ptr (m.z_ptr + 8 * (c.k_out * c.L_z)) → ¬m.ModRange c a
  hdisj_U_ys  : CompRoundMem.Disj m.U_ptr (8 * halfWordsFor (colUpperCount c.k_out)) m.y_suf_buf (8 * (c.k_out * c.L_z))
  hdisj_U_w   : CompRoundMem.Disj m.U_ptr (8 * halfWordsFor (colUpperCount c.k_out)) m.work_ptr (8 * DualBLiftFromZCfg.workWords)
  hdisj_ys_w  : CompRoundMem.Disj m.y_suf_buf (8 * (c.k_out * c.L_z)) m.work_ptr (8 * DualBLiftFromZCfg.workWords)
  hdisj_yp_ys : CompRoundMem.Disj m.y_pad_ptr (8 * (c.t_tot * c.L_z)) m.y_suf_buf (8 * (c.k_out * c.L_z))
  hdisj_yp_w  : CompRoundMem.Disj m.y_pad_ptr (8 * (c.t_tot * c.L_z)) m.work_ptr (8 * DualBLiftFromZCfg.workWords)

end DualBLiftFromZMem

def dbLiftZOffLiftB : Nat := 23
def dbLiftZOffPad   : Nat := 137

/-- Fall-through core (`22` instrs) of `dualBLiftFromZJalrCode`:
runs `dualLiftModeBCode` (`y_suf = revVec (U *ᵥ z)`) then `dualZeroPadCode` (`y_pad = (0_{s0}, y_suf)`). -/
def dualBLiftFromZCore : List Instruction :=
  [ .base (.LD   .x5  .x10 (56  : BitVec 12))          -- 0:  work_ptr
  , .base (.SD   .x5  .x1  (0   : BitVec 12))          -- 1:  save ra
  , .base (.SD   .x5  .x8  (8   : BitVec 12))          -- 2:  save s0
  , .base (.SD   .x5  .x9  (16  : BitVec 12))          -- 3:  save s1
  , .base (.ADDI .x8  .x10 (0   : BitVec 12))          -- 4:  s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0   : BitVec 12))          -- 5:  s1 = work_ptr
  , .base (.LD   .x10 .x8  (40  : BitVec 12))          -- 6:  y_suf_buf
  , .base (.LD   .x11 .x8  (24  : BitVec 12))          -- 7:  U_ptr
  , .base (.LD   .x12 .x8  (32  : BitVec 12))          -- 8:  z_ptr
  , .base (.LD   .x13 .x8  (8   : BitVec 12))          -- 9:  k_out
  , .base (.LD   .x14 .x8  (16  : BitVec 12))          -- 10: L_z
  , .base (.ADDI .x15 .x9  (24  : BitVec 12))          -- 11: regSave = work_ptr + 24
  , .base (.JAL  .x1  (relJalOff 12 dbLiftZOffLiftB))  -- 12: call dualLiftModeB
  , .base (.LD   .x10 .x8  (48  : BitVec 12))          -- 13: y_pad_ptr
  , .base (.LD   .x11 .x8  (40  : BitVec 12))          -- 14: y_suf_buf
  , .base (.LD   .x12 .x8  (0   : BitVec 12))          -- 15: s0_pad
  , .base (.LD   .x13 .x8  (8   : BitVec 12))          -- 16: k_out
  , .base (.LD   .x14 .x8  (16  : BitVec 12))          -- 17: L_z
  , .base (.JAL  .x1  (relJalOff 18 dbLiftZOffPad))    -- 18: call dualZeroPad
  , .base (.LD   .x1  .x9  (0   : BitVec 12))          -- 19: restore ra
  , .base (.LD   .x8  .x9  (8   : BitVec 12))          -- 20: restore s0
  , .base (.LD   .x9  .x9  (16  : BitVec 12))          -- 21: restore s1 LAST
  ]

def dualBLiftFromZJalrCode : List Instruction := jalrWrapCode dualBLiftFromZCore

/-- Standalone relocatable Mode B direct-`z` lift bundle (`158` instrs = `23` driver + `114` `dualLiftModeB` + `21` `dualZeroPad`). -/
def dualBLiftZBundleCode : List Instruction :=
  dualBLiftFromZJalrCode ++ dualLiftModeBCode ++ dualZeroPadCode

theorem dualBLiftFromZCore_length : dualBLiftFromZCore.length = 22 := rfl
theorem dualBLiftFromZJalrCode_length : dualBLiftFromZJalrCode.length = 23 := rfl
theorem dualBLiftFromZCore_encodable : dualBLiftFromZCore.all isEncodable = true := by decide
theorem dualBLiftFromZJalrCode_preservesSp : codePreservesSp dualBLiftFromZJalrCode = true :=
  jalrWrapCode_preservesSp (by decide)

theorem dualBLiftZBundleCode_length : dualBLiftZBundleCode.length = 158 := by
  unfold dualBLiftZBundleCode
  simp only [List.length_append, dualBLiftFromZJalrCode_length, dualLiftModeBCode_length, dualZeroPadCode_length]

theorem dualBLiftZBundleCode_encodable : dualBLiftZBundleCode.all isEncodable = true := by
  unfold dualBLiftZBundleCode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨jalrWrapCode_encodable dualBLiftFromZCore_encodable, dualLiftModeBCode_encodable⟩, dualZeroPadCode_encodable⟩

/-- Exact proven RV64IM cycle bound for `dualBLiftFromZJalrCode`. -/
def dualBLiftFromZJalrCyc (c : DualBLiftFromZCfg) : Nat :=
  23 +
  (30 + c.k_out * (23 + 8 * c.L_z) + colUpperCount c.k_out * (25 + 19 * c.L_z)) +
  (11 + 6 * (c.s0_pad * c.L_z) + 8 * (c.k_out * c.L_z))

private theorem dblz_sub_slices {image base} (h : SliceAt image base dualBLiftZBundleCode) :
    SliceAt image base dualBLiftFromZJalrCode ∧
    SliceAt image (base + dbLiftZOffLiftB) dualLiftModeBCode ∧
    SliceAt image (base + dbLiftZOffPad) dualZeroPadCode := by
  have h1 : SliceAt image base (dualBLiftFromZJalrCode ++ (dualLiftModeBCode ++ dualZeroPadCode)) := by
    unfold dualBLiftZBundleCode at h; simp only [List.append_assoc] at h; exact h
  have r1 := h1.right; rw [dualBLiftFromZJalrCode_length] at r1
  have r2 := r1.right; rw [dualLiftModeBCode_length, Nat.add_assoc] at r2
  exact ⟨h1.left, r1.left, r2⟩

/-- **Master Relocatable `JALR` Spec for `dualBLiftFromZJalrCode` (`23` instrs, bundle `158` instrs):**
Computes exact Mode B lift `y_suf = revVec (U *ᵥ z)` reading compact `int16_t` `U`, followed by
zero-padding `y_pad = (0_{s0_pad}, y_suf)` in a single `JALR x0, ra, 0` call, preserving
`sp + all 13 IsCalleeSaved` and framing memory via `MemExcept s0 sf (m.ModRange c)`. -/
theorem dualBLiftFromZJalr_spec {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : DualBLiftFromZCfg} {m : DualBLiftFromZMem} {s0 : State} {retPC : BitVec 64}
    (hslice : SliceAt image base dualBLiftZBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBLiftZBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hno_ovf : ∀ r : Fin c.k_out,
      -(2 ^ (64 * c.L_z - 1) : Int) ≤ ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ (readVecS s0 m.z_ptr c.L_z c.k_out)) r ∧
      ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ (readVecS s0 m.z_ptr c.L_z c.k_out)) r < (2 ^ (64 * c.L_z - 1) : Int)) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (dualBLiftFromZJalrCyc c) (dualBLiftFromZJalrCyc c) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      readVecS sf m.y_suf_buf c.L_z c.k_out =
        revVec ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ (readVecS s0 m.z_ptr c.L_z c.k_out)) ∧
      readVecS sf m.y_pad_ptr c.L_z c.t_tot =
        padSuffixInt c.s0_pad (show c.s0_pad ≤ c.t_tot by unfold DualBLiftFromZCfg.t_tot; omega)
          (show Fin (c.t_tot - c.s0_pad) → Int from fun i =>
            revVec ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ (readVecS s0 m.z_ptr c.L_z c.k_out)) ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromZCfg.t_tot at hi; omega⟩) := by
  have ⟨hsl_drv, hsl_lb, hsl_pad⟩ := dblz_sub_slices hslice
  have hsl_core := jalrWrap_body hsl_drv
  have hb158 : 0x1000 + 4 * (base + 158) < 2 ^ 64 := by rw [dualBLiftZBundleCode_length] at hbase; exact hbase
  have hpc0 : s0.pc = pcAt (base + 0) := by rwa [Nat.add_zero]
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 7) (fetch_of_slice hsl_core (k := 0) (by decide) hpc0) hpc0 hm.hdesc (by decide) (by decide) hx10 (by decide)
  rw [hdesc.hwork] at hx5_1
  obtain ⟨t2, r2, hp2, hw0, hf0, hr2⟩ := step_sd_word (i := 0) (fetch_of_slice hsl_core (k := 1) (by decide) hp1) hp1 hm.hwork (by decide) (by decide) hx5_1
  obtain ⟨t3, r3, hp3, hw1, hf1, hr3⟩ := step_sd_word (i := 1) (fetch_of_slice hsl_core (k := 2) (by decide) hp2) hp2 hm.hwork (by decide) (by decide) ((hr2 .x5).trans hx5_1)
  obtain ⟨t4, r4, hp4, hw2, hf2, hr4⟩ := step_sd_word (i := 2) (fetch_of_slice hsl_core (k := 3) (by decide) hp3) hp3 hm.hwork (by decide) (by decide) ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))
  obtain ⟨t5, r5, hp5, hm5, hx8_5, hr5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_core (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx9_6, hr6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl_core (k := 5) (by decide) hp5) hp5 (by decide)
  have hx8_6 : t6.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr6 .x8 (by decide)).trans (hx8_5.trans ((hr4 .x10).trans ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10 (by decide)).trans hx10)))))
  have hx9_6' : t6.getReg .x9 = BitVec.ofNat 64 m.work_ptr := hx9_6.trans ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))
  have hmem6 : MemExcept s0 t6 (m.ModRange c) := fun a ha hnot => by
    have hnw : ∀ j < 3, a ≠ m.work_ptr + 8 * j := fun j hj heq => hnot (Or.inr (Or.inr ⟨by omega, by unfold DualBLiftFromZCfg.workWords; omega⟩))
    rw [show rdW t6 a = rdW t4 a by unfold rdW MachineState.getMem; rw [hm6, hm5],
        hf2 a ha (hnw 2 (by decide)), hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hm1]
  have hdesc6 : ∀ idx < 8, rdW t6 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hmem6.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  obtain ⟨t7, r7, hp7, hm7, hx10_7, hr7⟩ := step_ld_word (i := 5) (fetch_of_slice hsl_core (k := 6) (by decide) hp6) hp6 hm.hdesc (by decide) (by decide) hx8_6 (by decide)
  obtain ⟨t8, r8, hp8, hm8, hx11_8, hr8⟩ := step_ld_word (i := 3) (fetch_of_slice hsl_core (k := 7) (by decide) hp7) hp7 hm.hdesc (by decide) (by decide) ((hr7 .x8 (by decide)).trans hx8_6) (by decide)
  obtain ⟨t9, r9, hp9, hm9, hx12_9, hr9⟩ := step_ld_word (i := 4) (fetch_of_slice hsl_core (k := 8) (by decide) hp8) hp8 hm.hdesc (by decide) (by decide) ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6)) (by decide)
  obtain ⟨t10, r10, hp10, hm10, hx13_10, hr10⟩ := step_ld_word (i := 1) (fetch_of_slice hsl_core (k := 9) (by decide) hp9) hp9 hm.hdesc (by decide) (by decide) ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6))) (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx14_11, hr11⟩ := step_ld_word (i := 2) (fetch_of_slice hsl_core (k := 10) (by decide) hp10) hp10 hm.hdesc (by decide) (by decide) ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6)))) (by decide)
  obtain ⟨t12, r12, hp12, hm12, hx15_12, hr12⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl_core (k := 11) (by decide) hp11) hp11 (by decide)
  obtain ⟨t13, r13, hp13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_core (k := 12) (by decide) hp12) hp12 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm13_6 : t13.mem = t6.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7)))))
  have hmem13 : MemExcept s0 t13 (m.ModRange c) := hmem6.trans (MemExcept.of_mem_eq hm13_6 _)
  have hU13 : readUnitUpperH16Mat t13 m.U_ptr c.k_out = readUnitUpperH16Mat s0 m.U_ptr c.k_out :=
    readUnitUpperH16Mat_eq_of_memExcept hm.hU le_rfl hmem13 (fun dw hdw => hm.hro_U _ ⟨by omega, by omega⟩)
  have hz13 : readVecS t13 m.z_ptr c.L_z c.k_out = readVecS s0 m.z_ptr c.L_z c.k_out := by
    funext i; unfold readVecS; rw [show 8 * c.L_z * i.val = 8 * (i.val * c.L_z) by ring]
    refine getS_congr_ptr fun w hw => hmem13.rdW_eq (by have := hm.hz.lt_pow64; have h1 : (i.val + 1) * c.L_z ≤ c.k_out * c.L_z := Nat.mul_le_mul_right c.L_z i.isLt; rw [Nat.succ_mul] at h1; omega) (hm.hro_z _ ⟨by omega, by have h1 : (i.val + 1) * c.L_z ≤ c.k_out * c.L_z := Nat.mul_le_mul_right c.L_z i.isLt; rw [Nat.succ_mul] at h1; omega⟩)
  have hkLz : c.k_out * c.L_z < 2 ^ 61 := by have : c.k_out * c.L_z ≤ c.t_tot * c.L_z := Nat.mul_le_mul_right c.L_z (by unfold DualBLiftFromZCfg.t_tot; omega); have := hc.htLz; omega
  have hpos_ys : 0 < c.k_out * c.L_z := Nat.mul_pos hc.hk_pos hc.hLz_pos
  have hdisj_yz : m.y_suf_buf + 8 * (c.k_out * c.L_z) ≤ m.z_ptr ∨ m.z_ptr + 8 * (c.k_out * c.L_z) ≤ m.y_suf_buf := by
    by_contra h; push Not at h; exact hm.hro_z (max m.y_suf_buf m.z_ptr) ⟨by omega, by omega⟩ (Or.inl ⟨by omega, by omega⟩)
  have hdisj_yU : m.y_suf_buf + 8 * (c.k_out * c.L_z) ≤ m.U_ptr ∨ m.U_ptr + 8 * halfWordsFor (colUpperCount c.k_out) ≤ m.y_suf_buf := by
    rcases hm.hdisj_U_ys with h | h <;> [right; left] <;> omega
  have hdisj_yS : m.y_suf_buf + 8 * (c.k_out * c.L_z) ≤ m.regSavePtr ∨ m.regSavePtr + 72 ≤ m.y_suf_buf := by
    have hdw := hm.hdisj_ys_w; unfold CompRoundMem.Disj DualBLiftFromZCfg.workWords at hdw
    rcases hdw with h | h <;> [left; right] <;> unfold DualBLiftFromZMem.regSavePtr at * <;> omega
  have hdisj_zS : m.z_ptr + 8 * (c.k_out * c.L_z) ≤ m.regSavePtr ∨ m.regSavePtr + 72 ≤ m.z_ptr := by
    by_contra h; push Not at h; exact hm.hro_z (max m.regSavePtr m.z_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr ⟨by unfold DualBLiftFromZMem.regSavePtr at h ⊢; omega, by unfold DualBLiftFromZMem.regSavePtr at h ⊢; unfold DualBLiftFromZCfg.workWords; omega⟩))
  have hdisj_US : m.U_ptr + 8 * halfWordsFor (colUpperCount c.k_out) ≤ m.regSavePtr ∨ m.regSavePtr + 72 ≤ m.U_ptr := by
    have hdw := hm.hdisj_U_w; unfold CompRoundMem.Disj DualBLiftFromZCfg.workWords at hdw
    rcases hdw with h | h <;> [left; right] <;> unfold DualBLiftFromZMem.regSavePtr at * <;> omega
  have hsave_ok : BufOk regions (maskImage image (base + dbLiftZOffLiftB) dualLiftModeBCode.length) m.regSavePtr 9 true := hm.hwork.sub (off := 3) (by unfold DualBLiftFromZCfg.workWords; decide)
  obtain ⟨u1, ru1_m, hpu1, hcs_u1, hmem_u1, hyv_u1⟩ :=
    dualLiftModeB_spec (ret := base + 13) (sliceAt_maskImage hsl_lb) hm.hysuf hm.hU hm.hz hsave_ok
      hdisj_yz hdisj_yU hdisj_yS hdisj_zS hdisj_US hc.hk_pos hc.hLz_pos hkLz
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) hb158)
      (by unfold dbLiftZOffLiftB; rw [Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) hb158)
      (by rw [hU13, hz13]; exact hno_ovf) hp13 (by rw [hx1_13])
      ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans (hx10_7.trans ((hdesc6 5 (by decide)).trans hdesc.hysuf))))))))
      ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans (hx11_8.trans ((by unfold rdW MachineState.getMem; rw [hm7] : rdW t7 _ = rdW t6 _).trans ((hdesc6 3 (by decide)).trans hdesc.hU))))))))
      ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans (hx12_9.trans ((by unfold rdW MachineState.getMem; rw [hm8, hm7] : rdW t8 _ = rdW t6 _).trans ((hdesc6 4 (by decide)).trans hdesc.hz)))))))
      ((hr13 .x13 (by decide)).trans ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans (hx13_10.trans ((by unfold rdW MachineState.getMem; rw [hm9, hm8, hm7] : rdW t9 _ = rdW t6 _).trans ((hdesc6 1 (by decide)).trans hdesc.hk))))))
      ((hr13 .x14 (by decide)).trans ((hr12 .x14 (by decide)).trans (hx14_11.trans ((by unfold rdW MachineState.getMem; rw [hm10, hm9, hm8, hm7] : rdW t10 _ = rdW t6 _).trans ((hdesc6 2 (by decide)).trans hdesc.hLz)))))
      (by rw [hr13 .x15 (by decide), hx15_12, hr11 .x9 (by decide), hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide), hx9_6', db_sext12_24, bv64_add])
  obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_lb dualLiftModeBCode_preservesSp ru1_m hcs_u1
  have hmem_u1_s0 : MemExcept s0 u1 (m.ModRange c) := hmem13.trans fun a ha hnot =>
    hmem_u1 a ha
      (by by_contra h; push Not at h; exact hnot (Or.inl ⟨by omega, by omega⟩))
      (by by_contra h; push Not at h; exact hnot (Or.inr (Or.inr ⟨by unfold DualBLiftFromZMem.regSavePtr at h; omega, by unfold DualBLiftFromZMem.regSavePtr at h; unfold DualBLiftFromZCfg.workWords; omega⟩)))
  have hdesc_u1 : ∀ idx < 8, rdW u1 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hmem_u1_s0.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  have hx8_u1 : u1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hfull_u1 .x8 (Or.inr (by decide))).trans ((hr13 .x8 (by decide)).trans ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8 (by decide)).trans hx8_6)))))))
  have hx9_u1 : u1.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hfull_u1 .x9 (Or.inr (by decide))).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans hx9_6')))))))
  -- Call `dualZeroPadCode` (13..18)
  obtain ⟨q1, rq1, hpq1, hmq1, hx10_q1, hrq1⟩ := step_ld_word (i := 6) (fetch_of_slice hsl_core (k := 13) (by decide) hpu1) hpu1 hm.hdesc (by decide) (by decide) hx8_u1 (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx11_q2, hrq2⟩ := step_ld_word (i := 5) (fetch_of_slice hsl_core (k := 14) (by decide) hpq1) hpq1 hm.hdesc (by decide) (by decide) ((hrq1 .x8 (by decide)).trans hx8_u1) (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx12_q3, hrq3⟩ := step_ld_word (i := 0) (fetch_of_slice hsl_core (k := 15) (by decide) hpq2) hpq2 hm.hdesc (by decide) (by decide) ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1)) (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx13_q4, hrq4⟩ := step_ld_word (i := 1) (fetch_of_slice hsl_core (k := 16) (by decide) hpq3) hpq3 hm.hdesc (by decide) (by decide) ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1))) (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx14_q5, hrq5⟩ := step_ld_word (i := 2) (fetch_of_slice hsl_core (k := 17) (by decide) hpq4) hpq4 hm.hdesc (by decide) (by decide) ((hrq4 .x8 (by decide)).trans ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1)))) (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx1_q6, hrq6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl_core (k := 18) (by decide) hpq5) hpq5 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmq6_u1 : q6.mem = u1.mem := hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))
  have hsub_eq : c.t_tot - c.s0_pad = c.k_out := by unfold DualBLiftFromZCfg.t_tot; omega
  obtain ⟨u2, ru2_m, hpu2, hcs_u2, hmem_u2, hpad_u2⟩ :=
    dualZeroPad_spec (ret := base + 19) (sliceAt_maskImage hsl_pad) (show c.s0_pad ≤ c.t_tot by unfold DualBLiftFromZCfg.t_tot; omega) hm.hypad
      (by rw [hsub_eq]; exact hm.hysuf.toRead) (by rw [hsub_eq]; exact hm.hdisj_yp_ys) hc.hLz_pos hc.htLz (by omega)
      hpq6 (by rw [hx1_q6])
      ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans ((hrq2 .x10 (by decide)).trans (hx10_q1.trans ((hdesc_u1 6 (by decide)).trans hdesc.hypad)))))))
      ((hrq6 .x11 (by decide)).trans ((hrq5 .x11 (by decide)).trans ((hrq4 .x11 (by decide)).trans ((hrq3 .x11 (by decide)).trans (hx11_q2.trans ((by unfold rdW MachineState.getMem; rw [hmq1] : rdW q1 _ = rdW u1 _).trans ((hdesc_u1 5 (by decide)).trans hdesc.hysuf)))))))
      ((hrq6 .x12 (by decide)).trans ((hrq5 .x12 (by decide)).trans ((hrq4 .x12 (by decide)).trans (hx12_q3.trans ((by unfold rdW MachineState.getMem; rw [hmq2, hmq1] : rdW q2 _ = rdW u1 _).trans ((hdesc_u1 0 (by decide)).trans hdesc.hs0))))))
      (by rw [hsub_eq]; exact (hrq6 .x13 (by decide)).trans ((hrq5 .x13 (by decide)).trans (hx13_q4.trans ((by unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1] : rdW q3 _ = rdW u1 _).trans ((hdesc_u1 1 (by decide)).trans hdesc.hk)))))
      ((hrq6 .x14 (by decide)).trans (hx14_q5.trans ((by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1] : rdW q4 _ = rdW u1 _).trans ((hdesc_u1 2 (by decide)).trans hdesc.hLz))))
  obtain ⟨ru2, hfull_u2⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_pad dualZeroPadCode_preservesSp ru2_m hcs_u2
  -- Epilogue (19..21) + `JALR x0, ra, 0` (22)
  have hx9_u2 : u2.getReg .x9 = BitVec.ofNat 64 m.work_ptr :=
    (hfull_u2 .x9 (Or.inr (by decide))).trans ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans hx9_u1))))))
  obtain ⟨e1, re1, hpe1, hme1, hx1_e1, hre1⟩ := step_ld_word (i := 0) (fetch_of_slice hsl_core (k := 19) (by decide) hpu2) hpu2 hm.hwork.toRead (by decide) (by decide) hx9_u2 (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_e2, hre2⟩ := step_ld_word (i := 1) (fetch_of_slice hsl_core (k := 20) (by decide) hpe1) hpe1 hm.hwork.toRead (by decide) (by decide) ((hre1 .x9 (by decide)).trans hx9_u2) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx9_e3, hre3⟩ := step_ld_word (i := 2) (fetch_of_slice hsl_core (k := 21) (by decide) hpe2) hpe2 hm.hwork.toRead (by decide) (by decide) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans hx9_u2)) (by decide)
  have hme3_u2 : e3.mem = u2.mem := hme3.trans (hme2.trans hme1)
  have hmem_e3 : MemExcept s0 e3 (m.ModRange c) :=
    ((hmem_u1_s0.trans (MemExcept.of_mem_eq hmq6_u1 _)).trans
      ((MemExcept.of_memOnlyIn (P := fun a => InRange a m.y_pad_ptr (m.y_pad_ptr + 8 * (c.t_tot * c.L_z))) hmem_u2 (fun _ h1' h2' => ⟨h1', h2'⟩)).mono (fun _ h => Or.inr (Or.inl h)))).trans
      (MemExcept.of_mem_eq hme3_u2 _)
  have hsv_u2 : ∀ j < 3, rdW u2 (m.work_ptr + 8 * j) = rdW t4 (m.work_ptr + 8 * j) := fun j hj => by
    have hlt64 : m.work_ptr + 8 * j < 2 ^ 64 := by have := hm.hwork.lt_pow64; unfold DualBLiftFromZCfg.workWords at this; omega
    have hdw_yp := hm.hdisj_yp_w; unfold CompRoundMem.Disj DualBLiftFromZCfg.workWords at hdw_yp
    have hdw_ys := hm.hdisj_ys_w; unfold CompRoundMem.Disj DualBLiftFromZCfg.workWords at hdw_ys
    rw [hmem_u2.rdW_eq hlt64 (by rcases hdw_yp with hd | hd <;> [right; left] <;> omega),
        show rdW q6 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmq6_u1],
        hmem_u1 _ hlt64 (by rcases hdw_ys with hd | hd <;> [right; left] <;> omega) (Or.inl (by unfold DualBLiftFromZMem.regSavePtr; omega))]
    unfold rdW MachineState.getMem; rw [hm13_6, hm6, hm5]
  have hlt64_w := hm.hwork.lt_pow64
  have hfull_e3 : ∀ r, IsFullCalleeSaved r → e3.getReg r = s0.getReg r := fun r hr => by
    by_cases h1' : r = .x1
    · subst h1'; rw [hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1, hsv_u2 0 (by decide), hf2 _ (by unfold DualBLiftFromZCfg.workWords at hlt64_w; omega) (by omega), hf1 _ (by unfold DualBLiftFromZCfg.workWords at hlt64_w; omega) (by omega), hw0, hr1 .x1 (by decide)]
    · by_cases h8 : r = .x8
      · subst h8; rw [hre3 .x8 (by decide), hx8_e2, show rdW e1 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hme1], hsv_u2 1 (by decide), hf2 _ (by unfold DualBLiftFromZCfg.workWords at hlt64_w; omega) (by omega), hw1, hr2 .x8, hr1 .x8 (by decide)]
      · by_cases h9 : r = .x9
        · subst h9; rw [hx9_e3, show rdW e2 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hme2, hme1], hsv_u2 2 (by decide), hw2, hr3 .x9, hr2 .x9, hr1 .x9 (by decide)]
        · have hne := fullCalleeSaved_ne_temp hr
          have hr_q6 : q6.getReg r = u1.getReg r := (hrq6 r h1').trans ((hrq5 r hne.2.2.2.2.2.2.2).trans ((hrq4 r hne.2.2.2.2.2.2.1).trans ((hrq3 r hne.2.2.2.2.2.1).trans ((hrq2 r hne.2.2.2.2.1).trans (hrq1 r hne.2.2.2.1)))))
          have hr_ne15 : r ≠ .x15 := by rcases hr with rfl | hcs <;> [decide; rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide]
          have hr_t13 : t13.getReg r = s0.getReg r := (hr13 r h1').trans ((hr12 r hr_ne15).trans ((hr11 r hne.2.2.2.2.2.2.2).trans ((hr10 r hne.2.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.2.2.1).trans ((hr8 r hne.2.2.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r h9).trans ((hr5 r h8).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r hne.1))))))))))))
          exact (hre3 r h9).trans ((hre2 r h8).trans ((hre1 r h1').trans ((hfull_u2 r hr).trans (hr_q6.trans ((hfull_u1 r hr).trans hr_t13)))))
  have r_pre := (((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13
  have r_mid := ((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6
  have r_core := ((((GuardedRunsLe.of_exact r_pre).thenDo ru1).thenDo (GuardedRunsLe.of_exact r_mid)).thenDo ru2).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
  obtain ⟨sf, r_tot, hpf, hmf, _, hfull_f, hmod_f⟩ :=
    jalrWrap_spec hsl_drv r_core (by rw [dualBLiftFromZCore_length]; simpa only [Nat.add_assoc] using hpe3)
      ((hfull_e3 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hfull_e3 hmem_e3
  have hysuf_sf : readVecS sf m.y_suf_buf c.L_z c.k_out = readVecS u1 m.y_suf_buf c.L_z c.k_out := by
    funext i; unfold readVecS; rw [show 8 * c.L_z * i.val = 8 * (i.val * c.L_z) by ring]
    refine getS_congr_ptr fun w hw => ?_
    have h1' : (i.val + 1) * c.L_z ≤ c.k_out * c.L_z := Nat.mul_le_mul_right c.L_z i.isLt; rw [Nat.succ_mul] at h1'
    rw [show rdW sf _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmf, hme3_u2],
        hmem_u2.rdW_eq (by have := hm.hysuf.lt_pow64; omega) (by rcases hm.hdisj_yp_ys with hd | hd <;> [right; left] <;> omega)]
    unfold rdW MachineState.getMem; rw [hmq6_u1]
  refine ⟨sf, r_tot.mono (by
      unfold dualBLiftFromZJalrCyc; rw [hsub_eq]
      have h1 := Nat.mul_le_mul_left c.k_out (show 21 + 8 * c.L_z ≤ 23 + 8 * c.L_z by omega)
      have h2 := Nat.mul_le_mul_left (colUpperCount c.k_out) (show 22 + 17 * c.L_z ≤ 25 + 19 * c.L_z by omega)
      omega) (by unfold dualBLiftFromZJalrCyc; rw [hsub_eq]; omega),
    hpf, hfull_f, hmod_f, by rw [hysuf_sf, hyv_u1, hU13, hz13], ?_⟩
  rw [show readVecS sf m.y_pad_ptr c.L_z c.t_tot = readVecS u2 m.y_pad_ptr c.L_z c.t_tot by
      funext i; unfold readVecS getS getU rdW MachineState.getMem; rw [hmf, hme3_u2], hpad_u2]
  congr 1; funext i
  have hq6_u1 : readVecS q6 m.y_suf_buf c.L_z (c.t_tot - c.s0_pad) i = readVecS u1 m.y_suf_buf c.L_z c.k_out ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromZCfg.t_tot at hi; omega⟩ := by
    unfold readVecS getS getU rdW MachineState.getMem; rw [hmq6_u1]
  rw [hq6_u1, hyv_u1, hU13, hz13]

-- =====================================================================
-- Section 2: `dualBLiftFromVJalrCode` (`triBacksub` → `dualLiftModeB` → `dualZeroPad`)
-- =====================================================================

/-- Configuration for `dualBLiftFromVJalrCode`: solves `Z' z = v_in`, lifts `y_suf = P(U z)`,
and zero-pads `y_pad = (0_{s0_pad}, y_suf)`. -/
structure DualBLiftFromVCfg where
  s0_pad : Nat
  k_out  : Nat
  L_Z    : Nat
  L_v_in : Nat
  L_z    : Nat
  L_acc  : Nat
  deriving DecidableEq, Repr

namespace DualBLiftFromVCfg

abbrev t_tot (c : DualBLiftFromVCfg) : Nat := c.s0_pad + c.k_out

def tbCfg (c : DualBLiftFromVCfg) : TriBacksubCfg :=
  { k := c.k_out, L_Z := c.L_Z, L_v := c.L_v_in, L_z := c.L_z, L_acc := c.L_acc }

abbrev workWords (c : DualBLiftFromVCfg) : Nat := 13 + c.tbCfg.scratchWords

structure Valid (c : DualBLiftFromVCfg) : Prop where
  htb   : c.tbCfg.Valid
  htLz  : c.t_tot * c.L_z < 2 ^ 61

end DualBLiftFromVCfg

/-- `13`-dword descriptor memory map for `dualBLiftFromVJalrCode`.
`work_ptr` (`13 + tbCfg.scratchWords` dwords): `[0..2]` saved `ra, s0, s1`;
`[3..12]` 10-dword `TriBacksubMem` at `work_ptr + 24` (REUSED as 9-dword `regSave` for `dualLiftModeBCode`!);
`[13..]` `tbScrPtr` at `work_ptr + 104`. -/
structure DualBLiftFromVMem where
  desc_ptr  : Nat
  z_mat_ptr : Nat
  v_in_ptr  : Nat
  U_ptr     : Nat
  z_buf     : Nat
  y_suf_buf : Nat
  y_pad_ptr : Nat
  work_ptr  : Nat
  deriving DecidableEq, Repr

namespace DualBLiftFromVMem

abbrev subDescPtr (m : DualBLiftFromVMem) : Nat := m.work_ptr + 24
abbrev regSavePtr (m : DualBLiftFromVMem) : Nat := m.work_ptr + 24
abbrev subScrPtr  (m : DualBLiftFromVMem) : Nat := m.work_ptr + 104

def ModRange (c : DualBLiftFromVCfg) (m : DualBLiftFromVMem) (a : Nat) : Prop :=
  InRange a m.z_buf (m.z_buf + 8 * (c.k_out * c.L_z)) ∨
  InRange a m.y_suf_buf (m.y_suf_buf + 8 * (c.k_out * c.L_z)) ∨
  InRange a m.y_pad_ptr (m.y_pad_ptr + 8 * (c.t_tot * c.L_z)) ∨
  InRange a m.work_ptr (m.work_ptr + 8 * c.workWords)

structure DescMatches (c : DualBLiftFromVCfg) (m : DualBLiftFromVMem) (s : State) : Prop where
  hs0    : rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.s0_pad
  hk     : rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.k_out
  hLZ    : rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.L_Z
  hLv    : rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_v_in
  hLz    : rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 c.L_z
  hLacc  : rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 c.L_acc
  hzmat  : rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.z_mat_ptr
  hvin   : rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.v_in_ptr
  hU     : rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.U_ptr
  hzbuf  : rdW s (m.desc_ptr + 72) = BitVec.ofNat 64 m.z_buf
  hysuf  : rdW s (m.desc_ptr + 80) = BitVec.ofNat 64 m.y_suf_buf
  hypad  : rdW s (m.desc_ptr + 88) = BitVec.ofNat 64 m.y_pad_ptr
  hwork  : rdW s (m.desc_ptr + 96) = BitVec.ofNat 64 m.work_ptr

structure Ok (regions : MemoryRegions) (image : Image) (c : DualBLiftFromVCfg) (m : DualBLiftFromVMem) : Prop where
  hdesc       : BufOk regions image m.desc_ptr 13 false
  hZ          : BufOk regions image m.z_mat_ptr (c.k_out * c.k_out * c.L_Z) false
  hv          : BufOk regions image m.v_in_ptr (c.k_out * c.L_v_in) false
  hU          : HalfBufOk regions image m.U_ptr (colUpperCount c.k_out) false
  hz          : BufOk regions image m.z_buf (c.k_out * c.L_z) true
  hysuf       : BufOk regions image m.y_suf_buf (c.k_out * c.L_z) true
  hypad       : BufOk regions image m.y_pad_ptr (c.t_tot * c.L_z) true
  hwork       : BufOk regions image m.work_ptr c.workWords true
  hro_desc    : ∀ a, InRange a m.desc_ptr (m.desc_ptr + 104) → ¬m.ModRange c a
  hro_Z       : ∀ a, InRange a m.z_mat_ptr (m.z_mat_ptr + 8 * (c.k_out * c.k_out * c.L_Z)) → ¬m.ModRange c a
  hro_v       : ∀ a, InRange a m.v_in_ptr (m.v_in_ptr + 8 * (c.k_out * c.L_v_in)) → ¬m.ModRange c a
  hro_U       : ∀ a, InRange a m.U_ptr (m.U_ptr + 8 * halfWordsFor (colUpperCount c.k_out)) → ¬m.ModRange c a
  hdisj_U_ys  : CompRoundMem.Disj m.U_ptr (8 * halfWordsFor (colUpperCount c.k_out)) m.y_suf_buf (8 * (c.k_out * c.L_z))
  hdisj_U_w   : CompRoundMem.Disj m.U_ptr (8 * halfWordsFor (colUpperCount c.k_out)) m.work_ptr (8 * c.workWords)
  hdisj_z_ys  : CompRoundMem.Disj m.z_buf (8 * (c.k_out * c.L_z)) m.y_suf_buf (8 * (c.k_out * c.L_z))
  hdisj_z_w   : CompRoundMem.Disj m.z_buf (8 * (c.k_out * c.L_z)) m.work_ptr (8 * c.workWords)
  hdisj_ys_w  : CompRoundMem.Disj m.y_suf_buf (8 * (c.k_out * c.L_z)) m.work_ptr (8 * c.workWords)
  hdisj_yp_ys : CompRoundMem.Disj m.y_pad_ptr (8 * (c.t_tot * c.L_z)) m.y_suf_buf (8 * (c.k_out * c.L_z))
  hdisj_yp_w  : CompRoundMem.Disj m.y_pad_ptr (8 * (c.t_tot * c.L_z)) m.work_ptr (8 * c.workWords)

end DualBLiftFromVMem

def dbLiftVOffBacksub : Nat := 46
def dbLiftVOffLiftB   : Nat := 445
def dbLiftVOffPad     : Nat := 559

/-- Fall-through core (`45` instrs) of `dualBLiftFromVJalrCode`:
runs `triBacksubCode` (`Z' z = v_in`) → `dualLiftModeBCode` (`y_suf = P(U z)`) → `dualZeroPadCode` (`y_pad = (0_{s0}, y_suf)`). -/
def dualBLiftFromVCore : List Instruction :=
  [ .base (.LD   .x5  .x10 (96  : BitVec 12))          -- 0:  work_ptr
  , .base (.SD   .x5  .x1  (0   : BitVec 12))          -- 1:  save ra
  , .base (.SD   .x5  .x8  (8   : BitVec 12))          -- 2:  save s0
  , .base (.SD   .x5  .x9  (16  : BitVec 12))          -- 3:  save s1
  , .base (.ADDI .x8  .x10 (0   : BitVec 12))          -- 4:  s0 = desc_ptr
  , .base (.ADDI .x9  .x5  (0   : BitVec 12))          -- 5:  s1 = work_ptr
  -- Stage 1: `triBacksubCode` (`6..28`)
  , .base (.LD   .x5  .x8  (8   : BitVec 12))          -- 6:  k_out
  , .base (.SD   .x9  .x5  (24  : BitVec 12))          -- 7:  sub[0] = k_out
  , .base (.LD   .x5  .x8  (16  : BitVec 12))          -- 8:  L_Z
  , .base (.SD   .x9  .x5  (32  : BitVec 12))          -- 9:  sub[1] = L_Z
  , .base (.LD   .x6  .x8  (24  : BitVec 12))          -- 10: L_v_in
  , .base (.SD   .x9  .x6  (40  : BitVec 12))          -- 11: sub[2] = L_v_in
  , .base (.LD   .x6  .x8  (32  : BitVec 12))          -- 12: L_z
  , .base (.SD   .x9  .x6  (48  : BitVec 12))          -- 13: sub[3] = L_z
  , .base (.LD   .x7  .x8  (40  : BitVec 12))          -- 14: L_acc
  , .base (.SD   .x9  .x7  (56  : BitVec 12))          -- 15: sub[4] = L_acc
  , .base (.BGEU .x5  .x6  (relBranchOff 16 18))       -- 16: if L_Z >= L_z goto 18
  , .base (.ADDI .x5  .x6  (0   : BitVec 12))          -- 17: x5 = L_z
  , .base (.SD   .x9  .x5  (64  : BitVec 12))          -- 18: sub[5] = max(L_Z, L_z)
  , .base (.LD   .x5  .x8  (48  : BitVec 12))          -- 19: z_mat_ptr
  , .base (.SD   .x9  .x5  (72  : BitVec 12))          -- 20: sub[6] = z_mat_ptr
  , .base (.LD   .x5  .x8  (56  : BitVec 12))          -- 21: v_in_ptr
  , .base (.SD   .x9  .x5  (80  : BitVec 12))          -- 22: sub[7] = v_in_ptr
  , .base (.LD   .x5  .x8  (72  : BitVec 12))          -- 23: z_buf
  , .base (.SD   .x9  .x5  (88  : BitVec 12))          -- 24: sub[8] = z_buf
  , .base (.ADDI .x5  .x9  (104 : BitVec 12))          -- 25: subScrPtr = work_ptr + 104
  , .base (.SD   .x9  .x5  (96  : BitVec 12))          -- 26: sub[9] = subScrPtr
  , .base (.ADDI .x10 .x9  (24  : BitVec 12))          -- 27: a0 = subDescPtr
  , .base (.JAL  .x1  (relJalOff 28 dbLiftVOffBacksub))-- 28: call triBacksub
  -- Stage 2: `dualLiftModeBCode` (`29..35`)
  , .base (.LD   .x10 .x8  (80  : BitVec 12))          -- 29: y_suf_buf
  , .base (.LD   .x11 .x8  (64  : BitVec 12))          -- 30: U_ptr
  , .base (.LD   .x12 .x8  (72  : BitVec 12))          -- 31: z_buf
  , .base (.LD   .x13 .x8  (8   : BitVec 12))          -- 32: k_out
  , .base (.LD   .x14 .x8  (32  : BitVec 12))          -- 33: L_z
  , .base (.ADDI .x15 .x9  (24  : BitVec 12))          -- 34: regSave = work_ptr + 24
  , .base (.JAL  .x1  (relJalOff 35 dbLiftVOffLiftB))  -- 35: call dualLiftModeB
  -- Stage 3: `dualZeroPadCode` (`36..41`)
  , .base (.LD   .x10 .x8  (88  : BitVec 12))          -- 36: y_pad_ptr
  , .base (.LD   .x11 .x8  (80  : BitVec 12))          -- 37: y_suf_buf
  , .base (.LD   .x12 .x8  (0   : BitVec 12))          -- 38: s0_pad
  , .base (.LD   .x13 .x8  (8   : BitVec 12))          -- 39: k_out
  , .base (.LD   .x14 .x8  (32  : BitVec 12))          -- 40: L_z
  , .base (.JAL  .x1  (relJalOff 41 dbLiftVOffPad))    -- 41: call dualZeroPad
  -- Epilogue (`42..44`)
  , .base (.LD   .x1  .x9  (0   : BitVec 12))          -- 42: restore ra
  , .base (.LD   .x8  .x9  (8   : BitVec 12))          -- 43: restore s0
  , .base (.LD   .x9  .x9  (16  : BitVec 12))          -- 44: restore s1 LAST
  ]

def dualBLiftFromVJalrCode : List Instruction := jalrWrapCode dualBLiftFromVCore

/-- Self-contained relocatable Mode B lift bundle (`580` instrs = `46` `FromV` + `376` `triBacksub` + `158` `dualBLiftZBundleCode`). -/
def dualBLiftBundleCode : List Instruction :=
  dualBLiftFromVJalrCode ++ triBacksubCode ++ dualBLiftZBundleCode

/-- Unified relocatable Dual Mode B mega-bundle (`2,084` instrs = `1,504` compress + `580` lift). -/
def dualBMegaBundleCode : List Instruction :=
  dualBCompressBundleCode ++ dualBLiftBundleCode

theorem dualBLiftFromVCore_length : dualBLiftFromVCore.length = 45 := rfl
theorem dualBLiftFromVJalrCode_length : dualBLiftFromVJalrCode.length = 46 := rfl
theorem dualBLiftFromVCore_encodable : dualBLiftFromVCore.all isEncodable = true := by decide
theorem dualBLiftFromVJalrCode_preservesSp : codePreservesSp dualBLiftFromVJalrCode = true :=
  jalrWrapCode_preservesSp (by decide)

theorem dualBLiftBundleCode_length : dualBLiftBundleCode.length = 580 := by
  unfold dualBLiftBundleCode
  simp only [List.length_append, dualBLiftFromVJalrCode_length, triBacksubCode_length, dualBLiftZBundleCode_length]

theorem dualBLiftBundleCode_encodable : dualBLiftBundleCode.all isEncodable = true := by
  unfold dualBLiftBundleCode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨jalrWrapCode_encodable dualBLiftFromVCore_encodable, triBacksubCode_encodable⟩, dualBLiftZBundleCode_encodable⟩

theorem dualBMegaBundleCode_length : dualBMegaBundleCode.length = 2084 := by
  unfold dualBMegaBundleCode
  rw [List.length_append, dualBCompressBundleCode_length, dualBLiftBundleCode_length]

theorem dualBMegaBundleCode_encodable : dualBMegaBundleCode.all isEncodable = true := by
  unfold dualBMegaBundleCode; simp only [List.all_append, Bool.and_eq_true]
  exact ⟨dualBCompressBundleCode_encodable, dualBLiftBundleCode_encodable⟩

/-- Exact proven RV64IM cycle bound for `dualBLiftFromVJalrCode`. -/
def dualBLiftFromVJalrCyc (c : DualBLiftFromVCfg) : Nat :=
  46 +
  triBacksubTotalCyc c.tbCfg +
  (30 + c.k_out * (23 + 8 * c.L_z) + colUpperCount c.k_out * (25 + 19 * c.L_z)) +
  (11 + 6 * (c.s0_pad * c.L_z) + 8 * (c.k_out * c.L_z))

private theorem dblv_sub_slices {image base} (h : SliceAt image base dualBLiftBundleCode) :
    SliceAt image base dualBLiftFromVJalrCode ∧
    SliceAt image (base + dbLiftVOffBacksub) triBacksubCode ∧
    SliceAt image (base + 422) dualBLiftZBundleCode ∧
    SliceAt image (base + dbLiftVOffLiftB) dualLiftModeBCode ∧
    SliceAt image (base + dbLiftVOffPad) dualZeroPadCode := by
  have h1 : SliceAt image base (dualBLiftFromVJalrCode ++ (triBacksubCode ++ dualBLiftZBundleCode)) := by
    unfold dualBLiftBundleCode at h; simp only [List.append_assoc] at h; exact h
  have r1 := h1.right; rw [dualBLiftFromVJalrCode_length] at r1
  have r2 := r1.right; rw [triBacksubCode_length, Nat.add_assoc] at r2
  have ⟨_, slLB, slPad⟩ := dblz_sub_slices r2
  rw [Nat.add_assoc] at slLB slPad
  exact ⟨h1.left, r1.left, r2, slLB, slPad⟩

private theorem dblv_copy_field_reg {regions : MemoryRegions} {image : Image} {base off srcIdx dstIdx : Nat}
    {c : DualBLiftFromVCfg} {m : DualBLiftFromVMem} {s0 st : State} {reg : Reg}
    (hm : m.Ok regions image c) (hmem0 : MemExcept s0 st (m.ModRange c))
    (hs0 : st.getReg .x8 = BitVec.ofNat 64 m.desc_ptr) (hs1 : st.getReg .x9 = BitVec.ofNat 64 m.work_ptr)
    (hreg_ne : reg ≠ .x0 ∧ reg ≠ .x8 ∧ reg ≠ .x9)
    (hld : fetch image st = some (.base (.LD reg .x8 (BitVec.ofNat 12 (8 * srcIdx)))))
    (hsd : ∀ u, u.pc = pcAt (base + off + 1) → fetch image u = some (.base (.SD .x9 reg (BitVec.ofNat 12 (8 * dstIdx)))))
    (hpc : st.pc = pcAt (base + off)) (hsrc : srcIdx < 13) (hdst : 3 ≤ dstIdx) (hdst_lt : dstIdx < 13) :
    ∃ u : State, GuardedRuns regions image st u 2 2 ∧ u.pc = pcAt (base + (off + 2)) ∧
      rdW u (m.work_ptr + 8 * dstIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      u.getReg reg = rdW s0 (m.desc_ptr + 8 * srcIdx) ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.work_ptr + 8 * dstIdx → rdW u a = rdW st a) ∧
      (∀ r, r ≠ reg → u.getReg r = st.getReg r) ∧
      MemExcept s0 u (m.ModRange c) := by
  have hw_lt : dstIdx < c.workWords := by unfold DualBLiftFromVCfg.workWords; omega
  have hdesc_eq : rdW st (m.desc_ptr + 8 * srcIdx) = rdW s0 (m.desc_ptr + 8 * srcIdx) :=
    hmem0.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  obtain ⟨t1, rt1, hp1, hm1, hreg_1, hr1⟩ := step_ld_word hld hpc hm.hdesc hsrc (by omega) hs0 hreg_ne.1
  obtain ⟨u, ru, hpu, hwr, hfr, hru⟩ := step_sd_word (hsd t1 hp1) hp1 hm.hwork hw_lt (by omega) ((hr1 .x9 hreg_ne.2.2.symm).trans hs1)
  have hmem_u : MemExcept s0 u (m.ModRange c) :=
    hmem0.trans (fun a ha hnot => (hfr a ha (fun heq => hnot (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))).trans
      (by unfold rdW MachineState.getMem; rw [hm1]))
  exact ⟨u, rt1.thenDo ru, by simpa only [Nat.add_assoc] using hpu,
    hwr.trans (hreg_1.trans hdesc_eq), (hru reg).trans (hreg_1.trans hdesc_eq),
    fun a ha hne => (hfr a ha hne).trans (by unfold rdW MachineState.getMem; rw [hm1]),
    fun r hne => (hru r).trans (hr1 r hne), hmem_u⟩

private theorem dblv_max_x5_x6 {regions : MemoryRegions} {image : Image} {base a b : Nat} {s : State}
    (h1 : fetch image s = some (.base (.BGEU .x5 .x6 (relBranchOff 16 18))))
    (h2 : ∀ u, u.pc = pcAt (base + 16 + 1) → fetch image u = some (.base (.ADDI .x5 .x6 (0 : BitVec 12))))
    (hpc : s.pc = pcAt (base + 16)) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 a) (hx6 : s.getReg .x6 = BitVec.ofNat 64 b) :
    ∃ s' : State, GuardedRunsLe regions image s s' 2 2 ∧
      s'.pc = pcAt (base + 18) ∧ s'.mem = s.mem ∧
      s'.getReg .x5 = BitVec.ofNat 64 (max a b) ∧ (∀ r, r ≠ .x5 → s'.getReg r = s.getReg r) := by
  by_cases hge : b ≤ a
  · have hge' : (s.getReg .x6).toNat ≤ (s.getReg .x5).toNat := by rw [hx5, hx6, bv64_toNat_eq ha, bv64_toNat_eq hb]; exact hge
    obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bgeu_taken_ex (regions := regions) h1 hpc hge' (pm_pcAt_br base rfl (by decide) (by decide))
    exact ⟨t1, (GuardedRunsLe.of_exact rt1).mono (by decide) (by decide), hp1, hm1, by rw [hr1 .x5, hx5, Nat.max_eq_left hge], fun r _ => hr1 r⟩
  · have hlt' : (s.getReg .x5).toNat < (s.getReg .x6).toNat := by rw [hx5, hx6, bv64_toNat_eq ha, bv64_toNat_eq hb]; omega
    obtain ⟨t1, rt1, hp1, hm1, hr1⟩ := step_bgeu_nt_ex (regions := regions) h1 hpc hlt'
    obtain ⟨t2, rt2, hp2, hm2, hx5_2, hr2⟩ := step_mv_ex (regions := regions) (h2 t1 hp1) hp1 (by decide)
    exact ⟨t2, GuardedRunsLe.of_exact (rt1.thenDo rt2), by simpa only [Nat.add_assoc] using hp2,
      hm2.trans hm1, by rw [hx5_2, hr1 .x6, hx6, Nat.max_eq_right (by omega)], fun r h5 => (hr2 r h5).trans (hr1 r)⟩

private theorem dblv_stage1_backsub {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : DualBLiftFromVCfg} {m : DualBLiftFromVMem} {s0 s1 : State} {z_ex : Nat → Int}
    (hslice : SliceAt image base dualBLiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + 580) < 2 ^ 64)
    (hpc : s1.pc = pcAt (base + 6)) (hmem : MemExcept s0 s1 (m.ModRange c))
    (hs0 : s1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr) (hs1 : s1.getReg .x9 = BitVec.ofNat 64 m.work_ptr)
    (hZii_pos : ∀ i < c.k_out, 0 < getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + i) * c.L_Z)) c.L_Z)
    (hsol : ∀ i < c.k_out, getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in =
      ∑ j ∈ Finset.Ico i c.k_out, getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + j) * c.L_Z)) c.L_Z * z_ex j)
    (hfit_rhs : ∀ i < c.k_out, ∀ m' ≤ c.k_out - (i + 1),
      let rem := getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in -
        ∑ t ∈ Finset.range m', getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + (i + 1 + t)) * c.L_Z)) c.L_Z * z_ex (i + 1 + t);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hz_fit : ∀ i < c.k_out, -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int)) :
    ∃ s2 : State, GuardedRunsLe regions image s1 s2 (23 + triBacksubTotalCyc c.tbCfg) (23 + triBacksubTotalCyc c.tbCfg) ∧
      s2.pc = pcAt (base + 29) ∧ MemExcept s0 s2 (m.ModRange c) ∧
      (∀ j < 3, rdW s2 (m.work_ptr + 8 * j) = rdW s1 (m.work_ptr + 8 * j)) ∧
      (∀ r, IsFullCalleeSaved r → r ≠ .x1 → s2.getReg r = s1.getReg r) ∧
      (∀ i < c.k_out, getS s2 (m.z_buf + 8 * (i * c.L_z)) c.L_z = z_ex i) := by
  have ⟨hsl_drv, hsl_tb, _, _, _⟩ := dblv_sub_slices hslice
  have hsl := jalrWrap_body hsl_drv
  have hw_lt : 13 ≤ c.workWords := by unfold DualBLiftFromVCfg.workWords; omega
  obtain ⟨t1, rt1, hp1, hw1, _, hf1, hr1, hm1⟩ := dblv_copy_field_reg (reg := .x5) hm hmem hs0 hs1 (by decide) (off := 6) (srcIdx := 1) (dstIdx := 3) (fetch_of_slice hsl (k := 6) (by decide) hpc) (fun u hu => fetch_of_slice hsl (k := 7) (by decide) hu) hpc (by decide) (by decide) (by decide)
  obtain ⟨t2, rt2, hp2, hw2, hx5_2, hf2, hr2, hm2⟩ := dblv_copy_field_reg (reg := .x5) hm hm1 ((hr1 .x8 (by decide)).trans hs0) ((hr1 .x9 (by decide)).trans hs1) (by decide) (off := 8) (srcIdx := 2) (dstIdx := 4) (fetch_of_slice hsl (k := 8) (by decide) hp1) (fun u hu => fetch_of_slice hsl (k := 9) (by decide) hu) hp1 (by decide) (by decide) (by decide)
  obtain ⟨t3, rt3, hp3, hw3, _, hf3, hr3, hm3⟩ := dblv_copy_field_reg (reg := .x6) hm hm2 ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)) ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)) (by decide) (off := 10) (srcIdx := 3) (dstIdx := 5) (fetch_of_slice hsl (k := 10) (by decide) hp2) (fun u hu => fetch_of_slice hsl (k := 11) (by decide) hu) hp2 (by decide) (by decide) (by decide)
  obtain ⟨t4, rt4, hp4, hw4, hx6_4, hf4, hr4, hm4⟩ := dblv_copy_field_reg (reg := .x6) hm hm3 ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0))) ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1))) (by decide) (off := 12) (srcIdx := 4) (dstIdx := 6) (fetch_of_slice hsl (k := 12) (by decide) hp3) (fun u hu => fetch_of_slice hsl (k := 13) (by decide) hu) hp3 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hp5, hw5, _, hf5, hr5, hm5⟩ := dblv_copy_field_reg (reg := .x7) hm hm4 ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))) ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))) (by decide) (off := 14) (srcIdx := 5) (dstIdx := 7) (fetch_of_slice hsl (k := 14) (by decide) hp4) (fun u hu => fetch_of_slice hsl (k := 15) (by decide) hu) hp4 (by decide) (by decide) (by decide)
  have hLZ_lt : c.L_Z < 2 ^ 64 := by have := hc.htb.hLm_fit; have := hc.htb.hLacc_bound; dsimp only [DualBLiftFromVCfg.tbCfg, TriBacksubCfg.L_m] at *; omega
  have hLz_lt : c.L_z < 2 ^ 64 := by have := hc.htb.hLm_fit; have := hc.htb.hLacc_bound; dsimp only [DualBLiftFromVCfg.tbCfg, TriBacksubCfg.L_m] at *; omega
  obtain ⟨t6, rt6, hp6, hm6_eq, hx5_6, hr6⟩ := dblv_max_x5_x6 (fetch_of_slice hsl (k := 16) (by decide) hp5) (fun u hu => fetch_of_slice hsl (k := 17) (by decide) hu) hp5 hLZ_lt hLz_lt ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans (hx5_2.trans hdesc.hLZ)))) ((hr5 .x6 (by decide)).trans (hx6_4.trans hdesc.hLz))
  have hs0_6 : t6.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hs0)))))
  have hs1_6 : t6.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hs1)))))
  obtain ⟨t7, rt7, hp7, hw7, hf7, hr7⟩ := step_sd_word (i := 8) (fetch_of_slice hsl (k := 18) (by decide) hp6) hp6 hm.hwork (by omega) (by decide) hs1_6
  have hm7 : MemExcept s0 t7 (m.ModRange c) :=
    (hm5.trans (MemExcept.of_mem_eq hm6_eq _)).trans (fun a ha hnot => hf7 a ha (fun heq => hnot (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
  obtain ⟨t8, rt8, hp8, hw8, _, hf8, hr8, hm8⟩ := dblv_copy_field_reg (reg := .x5) hm hm7 ((hr7 .x8).trans hs0_6) ((hr7 .x9).trans hs1_6) (by decide) (off := 19) (srcIdx := 6) (dstIdx := 9) (fetch_of_slice hsl (k := 19) (by decide) hp7) (fun u hu => fetch_of_slice hsl (k := 20) (by decide) hu) hp7 (by decide) (by decide) (by decide)
  obtain ⟨t9, rt9, hp9, hw9, _, hf9, hr9, hm9⟩ := dblv_copy_field_reg (reg := .x5) hm hm8 ((hr8 .x8 (by decide)).trans ((hr7 .x8).trans hs0_6)) ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6)) (by decide) (off := 21) (srcIdx := 7) (dstIdx := 10) (fetch_of_slice hsl (k := 21) (by decide) hp8) (fun u hu => fetch_of_slice hsl (k := 22) (by decide) hu) hp8 (by decide) (by decide) (by decide)
  obtain ⟨t10, rt10, hp10, hw10, _, hf10, hr10, hm10⟩ := dblv_copy_field_reg (reg := .x5) hm hm9 ((hr9 .x8 (by decide)).trans ((hr8 .x8 (by decide)).trans ((hr7 .x8).trans hs0_6))) ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6))) (by decide) (off := 23) (srcIdx := 9) (dstIdx := 11) (fetch_of_slice hsl (k := 23) (by decide) hp9) (fun u hu => fetch_of_slice hsl (k := 24) (by decide) hu) hp9 (by decide) (by decide) (by decide)
  have hs1_10 : t10.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9).trans hs1_6)))
  obtain ⟨t11, rt11, hp11, hm11, hx5_11, hr11⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 25) (by decide) hp10) hp10 (by decide)
  obtain ⟨t12, rt12, hp12, hw12, hf12, hr12⟩ := step_sd_word (i := 12) (fetch_of_slice hsl (k := 26) (by decide) hp11) hp11 hm.hwork (by omega) (by decide) ((hr11 .x9 (by decide)).trans hs1_10)
  obtain ⟨t13, rt13, hp13, hm13, hx10_13, hr13⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 27) (by decide) hp12) hp12 (by decide)
  obtain ⟨t14, rt14, hp14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 28) (by decide) hp13) hp13 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm14_s0 : MemExcept s0 t14 (m.ModRange c) :=
    hm10.trans (fun a ha hnot => by
      rw [show rdW t14 a = rdW t12 a by unfold rdW MachineState.getMem; rw [hm14, hm13],
          hf12 a ha (fun heq => hnot (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))]
      unfold rdW MachineState.getMem; rw [hm11])
  let tm : TriBacksubMem := { desc_ptr := m.subDescPtr, z_mat_ptr := m.z_mat_ptr, v_ptr := m.v_in_ptr, z_vec_ptr := m.z_buf, scratch_ptr := m.subScrPtr }
  have hpos_Z : 0 < c.k_out * c.k_out * c.L_Z := Nat.mul_pos (Nat.mul_pos hc.htb.hk_pos hc.htb.hk_pos) hc.htb.hLZ_pos
  have hpos_v : 0 < c.k_out * c.L_v_in := Nat.mul_pos hc.htb.hk_pos hc.htb.hLv_pos
  have hpos_z : 0 < c.k_out * c.L_z := Nat.mul_pos hc.htb.hk_pos hc.htb.hLz_pos
  have hpos_scr : 0 < c.tbCfg.scratchWords := by unfold TriBacksubCfg.scratchWords; omega
  have htm_ok : tm.Ok regions (maskImage image (base + dbLiftVOffBacksub) triBacksubCode.length) c.tbCfg := by
    refine ⟨hm.hwork.toRead.sub (off := 3) (n := 10) (by omega), hm.hZ, hm.hv, hm.hz,
      hm.hwork.sub (off := 13) (n := c.tbCfg.scratchWords) (by unfold DualBLiftFromVCfg.workWords; omega),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [tm, DualBLiftFromVCfg.tbCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      exact hm.hro_Z (max m.z_buf m.z_mat_ptr) ⟨by omega, by omega⟩ (Or.inl ⟨by omega, by omega⟩)
    · dsimp only [tm, DualBLiftFromVCfg.tbCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      exact hm.hro_v (max m.z_buf m.v_in_ptr) ⟨by omega, by omega⟩ (Or.inl ⟨by omega, by omega⟩)
    · have hdw := hm.hdisj_z_w; unfold CompRoundMem.Disj DualBLiftFromVCfg.workWords at hdw
      dsimp only [tm, DualBLiftFromVCfg.tbCfg] at hdw ⊢; rcases hdw with h | h <;> [left; right] <;> unfold DualBLiftFromVMem.subDescPtr at * <;> omega
    · have hdw := hm.hdisj_z_w; unfold CompRoundMem.Disj DualBLiftFromVCfg.workWords at hdw
      dsimp only [tm, DualBLiftFromVCfg.tbCfg] at hdw ⊢; rcases hdw with h | h <;> [left; right] <;> unfold DualBLiftFromVMem.subScrPtr at * <;> omega
    · dsimp only [tm, DualBLiftFromVCfg.tbCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      exact hm.hro_Z (max m.subScrPtr m.z_mat_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr (Or.inr ⟨by unfold DualBLiftFromVMem.subScrPtr at h ⊢; omega, by unfold DualBLiftFromVMem.subScrPtr at h ⊢; unfold DualBLiftFromVCfg.workWords; dsimp only [DualBLiftFromVCfg.tbCfg] at hpos_scr ⊢; omega⟩)))
    · dsimp only [tm, DualBLiftFromVCfg.tbCfg]; unfold CompRoundMem.Disj; by_contra h; push Not at h
      exact hm.hro_v (max m.subScrPtr m.v_in_ptr) ⟨by omega, by omega⟩ (Or.inr (Or.inr (Or.inr ⟨by unfold DualBLiftFromVMem.subScrPtr at h ⊢; omega, by unfold DualBLiftFromVMem.subScrPtr at h ⊢; unfold DualBLiftFromVCfg.workWords; dsimp only [DualBLiftFromVCfg.tbCfg] at hpos_scr ⊢; omega⟩)))
    · right; dsimp only [tm]; unfold DualBLiftFromVMem.subDescPtr DualBLiftFromVMem.subScrPtr; omega
  have hlt64_w := hm.hwork.lt_pow64
  have hme14 : ∀ a, rdW t14 a = rdW t12 a := fun a => by unfold rdW MachineState.getMem; rw [hm14, hm13]
  have hme11 : ∀ a, rdW t11 a = rdW t10 a := fun a => by unfold rdW MachineState.getMem; rw [hm11]
  have hme6 : ∀ a, rdW t6 a = rdW t5 a := fun a => by unfold rdW MachineState.getMem; rw [hm6_eq]
  have htm_desc : tm.DescMatches c.tbCfg t14 := by
    unfold TriBacksubMem.DescMatches; dsimp only [tm, DualBLiftFromVCfg.tbCfg, TriBacksubCfg.L_m]; unfold DualBLiftFromVMem.subDescPtr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hme6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega), show m.work_ptr + 24 + 0 = m.work_ptr + 8 * 3 by omega, hw1]; exact hdesc.hk
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hme6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), show m.work_ptr + 24 + 8 = m.work_ptr + 8 * 4 by omega, hw2]; exact hdesc.hLZ
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hme6, hf5 _ (by omega) (by omega), hf4 _ (by omega) (by omega), show m.work_ptr + 24 + 16 = m.work_ptr + 8 * 5 by omega, hw3]; exact hdesc.hLv
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hme6, hf5 _ (by omega) (by omega), show m.work_ptr + 24 + 24 = m.work_ptr + 8 * 6 by omega, hw4]; exact hdesc.hLz
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), hf7 _ (by omega) (by omega), hme6, show m.work_ptr + 24 + 32 = m.work_ptr + 8 * 7 by omega, hw5]; exact hdesc.hLacc
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), hf8 _ (by omega) (by omega), show m.work_ptr + 24 + 40 = m.work_ptr + 8 * 8 by omega, hw7, hx5_6]
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, hf10 _ (by omega) (by omega), hf9 _ (by omega) (by omega), show m.work_ptr + 24 + 48 = m.work_ptr + 8 * 9 by omega, hw8]; exact hdesc.hzmat
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, hf10 _ (by omega) (by omega), show m.work_ptr + 24 + 56 = m.work_ptr + 8 * 10 by omega, hw9]; exact hdesc.hvin
    · rw [hme14, hf12 _ (by omega) (by omega), hme11, show m.work_ptr + 24 + 64 = m.work_ptr + 8 * 11 by omega, hw10]; exact hdesc.hzbuf
    · rw [hme14, show m.work_ptr + 24 + 72 = m.work_ptr + 8 * 12 by omega, hw12, hx5_11, hs1_10, db_sext12_104, bv64_add]
  have hZ14 : ∀ i < c.k_out, ∀ j < c.k_out, getS t14 (tm.zMatEntry c.tbCfg i j) c.tbCfg.L_Z = getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + j) * c.L_Z)) c.L_Z := fun i hi j hj =>
    getS_congr_ptr fun w hw => hm14_s0.rdW_eq (by have := hm.hZ.lt_pow64; have h1 : (i + 1) * c.k_out ≤ c.k_out * c.k_out := Nat.mul_le_mul_right c.k_out hi; rw [Nat.succ_mul] at h1; have h2 : (i * c.k_out + j + 1) * c.L_Z ≤ c.k_out * c.k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega); rw [Nat.succ_mul] at h2; dsimp only [TriBacksubMem.zMatEntry, tm, DualBLiftFromVCfg.tbCfg] at hw ⊢; omega) (hm.hro_Z _ (by
      have h1 : (i + 1) * c.k_out ≤ c.k_out * c.k_out := Nat.mul_le_mul_right c.k_out hi; rw [Nat.succ_mul] at h1
      have h2 : (i * c.k_out + j + 1) * c.L_Z ≤ c.k_out * c.k_out * c.L_Z := Nat.mul_le_mul_right c.L_Z (by omega); rw [Nat.succ_mul] at h2
      dsimp only [TriBacksubMem.zMatEntry, tm, DualBLiftFromVCfg.tbCfg] at hw ⊢; exact ⟨by omega, by omega⟩))
  have hv14 : ∀ i < c.k_out, getS t14 (tm.vEntry c.tbCfg i) c.tbCfg.L_v = getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in := fun i hi =>
    getS_congr_ptr fun w hw => hm14_s0.rdW_eq (by have := hm.hv.lt_pow64; have h1 : (i + 1) * c.L_v_in ≤ c.k_out * c.L_v_in := Nat.mul_le_mul_right c.L_v_in hi; rw [Nat.succ_mul] at h1; dsimp only [TriBacksubMem.vEntry, tm, DualBLiftFromVCfg.tbCfg] at hw ⊢; omega) (hm.hro_v _ (by
      have h1 : (i + 1) * c.L_v_in ≤ c.k_out * c.L_v_in := Nat.mul_le_mul_right c.L_v_in hi; rw [Nat.succ_mul] at h1
      dsimp only [TriBacksubMem.vEntry, tm, DualBLiftFromVCfg.tbCfg] at hw ⊢; exact ⟨by omega, by omega⟩))
  obtain ⟨s2, rs2_m, hps2, hcs2, hmod2, hz_out⟩ :=
    triBacksub_spec (ret := base + 29) (sliceAt_maskImage hsl_tb) hc.htb htm_ok htm_desc
      (by rw [triBacksubCode_length, dbLiftVOffBacksub, Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) hbase)
      (by exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) hbase)
      hp14 (by rw [hx1_14])
      (by rw [hr14 .x10 (by decide), hx10_13, hr12 .x9, hr11 .x9 (by decide), hs1_10, db_sext12_24, bv64_add])
      (fun i hi => by dsimp only [DualBLiftFromVCfg.tbCfg] at hi; rw [hZ14 i hi i hi]; exact hZii_pos i hi)
      (fun i hi => by dsimp only [DualBLiftFromVCfg.tbCfg] at hi; rw [hv14 i hi, hsol i hi]; exact Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.mp hj; rw [hZ14 i hi j this.2])
      (fun i hi m' hm' => by
        dsimp only [DualBLiftFromVCfg.tbCfg] at hi hm'
        rw [hv14 i hi]
        have heq : (∑ t ∈ Finset.range m', getS t14 (tm.zMatEntry c.tbCfg i (i + 1 + t)) c.tbCfg.L_Z * z_ex (i + 1 + t)) =
            ∑ t ∈ Finset.range m', getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + (i + 1 + t)) * c.L_Z)) c.L_Z * z_ex (i + 1 + t) :=
          Finset.sum_congr rfl fun t ht => by rw [hZ14 i hi (i + 1 + t) (by have := Finset.mem_range.mp ht; omega)]
        rw [heq]; exact hfit_rhs i hi m' hm')
      hz_fit
  obtain ⟨rs2, hfull2⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_tb triBacksubCode_preservesSp rs2_m hcs2
  have hmem_s2 : MemExcept s0 s2 (m.ModRange c) := hm14_s0.trans (hmod2.mono fun a ha => by
    unfold TriBacksubMem.ModRange at ha; dsimp only [tm, DualBLiftFromVCfg.tbCfg] at ha
    rcases ha with h | ⟨h1', h2'⟩
    · exact Or.inl h
    · right; right; right; unfold DualBLiftFromVMem.subScrPtr at h1' h2'; unfold DualBLiftFromVCfg.workWords; dsimp only [DualBLiftFromVCfg.tbCfg]; exact ⟨by omega, by omega⟩)
  have r_pre1 := ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5)
  have r_pre2 := ((((((rt7.thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11).thenDo rt12).thenDo rt13).thenDo rt14
  have r_tot := (((GuardedRunsLe.of_exact r_pre1).thenDo rt6).thenDo (GuardedRunsLe.of_exact r_pre2)).thenDo rs2
  refine ⟨s2, r_tot.mono (by omega) (by omega), hps2, hmem_s2, fun j hj => ?_, fun r hr h1' => ?_, hz_out⟩
  · have hne : ∀ idx, 3 ≤ idx → m.work_ptr + 8 * j ≠ m.work_ptr + 8 * idx := fun idx hi heq => by omega
    rw [hmod2.rdW_eq (by omega) (by
          unfold TriBacksubMem.ModRange; dsimp only [tm, DualBLiftFromVCfg.tbCfg]
          rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · have hdw := hm.hdisj_z_w; unfold CompRoundMem.Disj DualBLiftFromVCfg.workWords at hdw; rcases hdw with hd | hd <;> omega
          · unfold DualBLiftFromVMem.subScrPtr at h1'; omega),
        hme14, hf12 _ (by omega) (hne 12 (by decide)), hme11, hf10 _ (by omega) (hne 11 (by decide)),
        hf9 _ (by omega) (hne 10 (by decide)), hf8 _ (by omega) (hne 9 (by decide)), hf7 _ (by omega) (hne 8 (by decide)),
        hme6, hf5 _ (by omega) (hne 7 (by decide)), hf4 _ (by omega) (hne 6 (by decide)), hf3 _ (by omega) (hne 5 (by decide)),
        hf2 _ (by omega) (hne 4 (by decide)), hf1 _ (by omega) (hne 3 (by decide))]
  · have hne := fullCalleeSaved_ne_temp hr
    exact (hfull2 r hr).trans ((hr14 r h1').trans ((hr13 r hne.2.2.2.1).trans ((hr12 r).trans ((hr11 r hne.1).trans ((hr10 r hne.1).trans ((hr9 r hne.1).trans ((hr8 r hne.1).trans ((hr7 r).trans ((hr6 r hne.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r hne.1))))))))))))))

/-- **Master Relocatable `JALR` Spec for `dualBLiftFromVJalrCode` (`46` instrs, bundle `580` instrs):**
Solves `Z' z = v_in` (`triBacksubCode`), lifts `y_suf = revVec (U *ᵥ z)` reading compact `int16_t` `U`
(`dualLiftModeBCode`), and zero-pads `y_pad = (0_{s0_pad}, y_suf)` (`dualZeroPadCode`) in a SINGLE
`JALR x0, ra, 0` call, preserving `sp + all 13 IsCalleeSaved` and framing memory via `MemExcept`! -/
theorem dualBLiftFromVJalr_spec {regions : MemoryRegions} {image : Image} {base : Nat}
    {c : DualBLiftFromVCfg} {m : DualBLiftFromVMem} {s0 : State} {retPC : BitVec 64} {z_ex : Nat → Int}
    (hslice : SliceAt image base dualBLiftBundleCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hdesc : m.DescMatches c s0)
    (hbase : 0x1000 + 4 * (base + dualBLiftBundleCode.length) < 2 ^ 64)
    (hpc : s0.pc = pcAt base) (hra : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr)
    (hZii_pos : ∀ i < c.k_out, 0 < getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + i) * c.L_Z)) c.L_Z)
    (hsol : ∀ i < c.k_out, getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in =
      ∑ j ∈ Finset.Ico i c.k_out, getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + j) * c.L_Z)) c.L_Z * z_ex j)
    (hfit_rhs : ∀ i < c.k_out, ∀ m' ≤ c.k_out - (i + 1),
      let rem := getS s0 (m.v_in_ptr + 8 * (i * c.L_v_in)) c.L_v_in -
        ∑ t ∈ Finset.range m', getS s0 (m.z_mat_ptr + 8 * ((i * c.k_out + (i + 1 + t)) * c.L_Z)) c.L_Z * z_ex (i + 1 + t);
      -(2 ^ (64 * c.L_acc - 1) : Int) < rem ∧ rem < (2 ^ (64 * c.L_acc - 1) : Int))
    (hz_fit : ∀ i < c.k_out, -(2 ^ (64 * c.L_z - 1) : Int) ≤ z_ex i ∧ z_ex i < (2 ^ (64 * c.L_z - 1) : Int))
    (hno_ovf : ∀ r : Fin c.k_out,
      let z_vec : Fin c.k_out → Int := fun i => z_ex i.val;
      -(2 ^ (64 * c.L_z - 1) : Int) ≤ ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ z_vec) r ∧
      ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ z_vec) r < (2 ^ (64 * c.L_z - 1) : Int)) :
    let z_vec : Fin c.k_out → Int := fun i => z_ex i.val
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf (dualBLiftFromVJalrCyc c) (dualBLiftFromVJalrCyc c) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      MemExcept s0 sf (m.ModRange c) ∧
      readVecS sf m.y_suf_buf c.L_z c.k_out = revVec ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ z_vec) ∧
      readVecS sf m.y_pad_ptr c.L_z c.t_tot =
        padSuffixInt c.s0_pad (show c.s0_pad ≤ c.t_tot by unfold DualBLiftFromVCfg.t_tot; omega)
          (show Fin (c.t_tot - c.s0_pad) → Int from fun i =>
            revVec ((readUnitUpperH16Mat s0 m.U_ptr c.k_out) *ᵥ z_vec) ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromVCfg.t_tot at hi; omega⟩) := by
  dsimp only
  have ⟨hsl_drv, _, _, hsl_lb, hsl_pad⟩ := dblv_sub_slices hslice
  have hsl := jalrWrap_body hsl_drv
  have hb580 : 0x1000 + 4 * (base + 580) < 2 ^ 64 := by rw [dualBLiftBundleCode_length] at hbase; exact hbase
  have hpc0 : s0.pc = pcAt (base + 0) := by rwa [Nat.add_zero]
  have hw_ge : 13 ≤ c.workWords := by unfold DualBLiftFromVCfg.workWords; omega
  -- Prologue (0..5)
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_ld_word (i := 12) (fetch_of_slice hsl (k := 0) (by decide) hpc0) hpc0 hm.hdesc (by decide) (by decide) hx10 (by decide)
  rw [hdesc.hwork] at hx5_1
  obtain ⟨t2, r2, hp2, hw0, hf0, hr2⟩ := step_sd_word (i := 0) (fetch_of_slice hsl (k := 1) (by decide) hp1) hp1 hm.hwork (by omega) (by decide) hx5_1
  obtain ⟨t3, r3, hp3, hw1, hf1, hr3⟩ := step_sd_word (i := 1) (fetch_of_slice hsl (k := 2) (by decide) hp2) hp2 hm.hwork (by omega) (by decide) ((hr2 .x5).trans hx5_1)
  obtain ⟨t4, r4, hp4, hw2, hf2, hr4⟩ := step_sd_word (i := 2) (fetch_of_slice hsl (k := 3) (by decide) hp3) hp3 hm.hwork (by omega) (by decide) ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))
  obtain ⟨t5, r5, hp5, hm5, hx8_5, hr5⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 4) (by decide) hp4) hp4 (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx9_6, hr6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hsl (k := 5) (by decide) hp5) hp5 (by decide)
  have hx8_6 : t6.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hr6 .x8 (by decide)).trans (hx8_5.trans ((hr4 .x10).trans ((hr3 .x10).trans ((hr2 .x10).trans ((hr1 .x10 (by decide)).trans hx10)))))
  have hx9_6' : t6.getReg .x9 = BitVec.ofNat 64 m.work_ptr := hx9_6.trans ((hr5 .x5 (by decide)).trans ((hr4 .x5).trans ((hr3 .x5).trans ((hr2 .x5).trans hx5_1))))
  have hmem6 : MemExcept s0 t6 (m.ModRange c) := fun a ha hnot => by
    have hnw : ∀ j < 3, a ≠ m.work_ptr + 8 * j := fun j hj heq => hnot (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
    rw [show rdW t6 a = rdW t4 a by unfold rdW MachineState.getMem; rw [hm6, hm5],
        hf2 a ha (hnw 2 (by decide)), hf1 a ha (hnw 1 (by decide)), hf0 a ha (hnw 0 (by decide))]
    unfold rdW MachineState.getMem; rw [hm1]
  -- Stage 1: `triBacksubCode` (`6..28 -> 29`)
  obtain ⟨s2, rs2, hps2, hmem_s2, hsv_s2, hcs_s2, hz_s2⟩ :=
    dblv_stage1_backsub hslice hc hm hdesc hb580 hp6 hmem6 hx8_6 hx9_6' hZii_pos hsol hfit_rhs hz_fit
  have hx8_s2 : s2.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hcs_s2 .x8 (Or.inr (by decide)) (by decide)).trans hx8_6
  have hx9_s2 : s2.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hcs_s2 .x9 (Or.inr (by decide)) (by decide)).trans hx9_6'
  have hdesc_s2 : ∀ idx < 13, rdW s2 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hmem_s2.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  -- Stage 2: `dualLiftModeBCode` (`29..35 -> 36`)
  obtain ⟨a1, ra1, hpa1, hma1, hx10_a1, hra1⟩ := step_ld_word (i := 10) (fetch_of_slice hsl (k := 29) (by decide) hps2) hps2 hm.hdesc (by decide) (by decide) hx8_s2 (by decide)
  obtain ⟨a2, ra2, hpa2, hma2, hx11_a2, hra2⟩ := step_ld_word (i := 8) (fetch_of_slice hsl (k := 30) (by decide) hpa1) hpa1 hm.hdesc (by decide) (by decide) ((hra1 .x8 (by decide)).trans hx8_s2) (by decide)
  obtain ⟨a3, ra3, hpa3, hma3, hx12_a3, hra3⟩ := step_ld_word (i := 9) (fetch_of_slice hsl (k := 31) (by decide) hpa2) hpa2 hm.hdesc (by decide) (by decide) ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hx8_s2)) (by decide)
  obtain ⟨a4, ra4, hpa4, hma4, hx13_a4, hra4⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 32) (by decide) hpa3) hpa3 hm.hdesc (by decide) (by decide) ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hx8_s2))) (by decide)
  obtain ⟨a5, ra5, hpa5, hma5, hx14_a5, hra5⟩ := step_ld_word (i := 4) (fetch_of_slice hsl (k := 33) (by decide) hpa4) hpa4 hm.hdesc (by decide) (by decide) ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hx8_s2)))) (by decide)
  obtain ⟨a6, ra6, hpa6, hma6, hx15_a6, hra6⟩ := step_addi_ex (regions := regions) (fetch_of_slice hsl (k := 34) (by decide) hpa5) hpa5 (by decide)
  obtain ⟨a7, ra7, hpa7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 35) (by decide) hpa6) hpa6 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hma7_s2 : a7.mem = s2.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
  have hmem_a7 : MemExcept s0 a7 (m.ModRange c) := hmem_s2.trans (MemExcept.of_mem_eq hma7_s2 _)
  have hU_a7 : readUnitUpperH16Mat a7 m.U_ptr c.k_out = readUnitUpperH16Mat s0 m.U_ptr c.k_out :=
    readUnitUpperH16Mat_eq_of_memExcept hm.hU le_rfl hmem_a7 (fun dw hdw => hm.hro_U _ ⟨by omega, by omega⟩)
  have hz_a7 : readVecS a7 m.z_buf c.L_z c.k_out = fun i => z_ex i.val := by
    funext i; unfold readVecS; rw [show 8 * c.L_z * i.val = 8 * (i.val * c.L_z) by ring]
    exact (getS_congr_ptr fun _ _ => by unfold rdW MachineState.getMem; rw [hma7_s2]).trans (hz_s2 i.val i.isLt)
  have hkLz : c.k_out * c.L_z < 2 ^ 61 := by have : c.k_out * c.L_z ≤ c.t_tot * c.L_z := Nat.mul_le_mul_right c.L_z (by unfold DualBLiftFromVCfg.t_tot; omega); have := hc.htLz; omega
  have hpos_ys : 0 < c.k_out * c.L_z := Nat.mul_pos hc.htb.hk_pos hc.htb.hLz_pos
  have hdisj_yU : m.y_suf_buf + 8 * (c.k_out * c.L_z) ≤ m.U_ptr ∨ m.U_ptr + 8 * halfWordsFor (colUpperCount c.k_out) ≤ m.y_suf_buf := by
    rcases hm.hdisj_U_ys with h | h <;> [right; left] <;> omega
  have hdisj_yS : m.y_suf_buf + 8 * (c.k_out * c.L_z) ≤ m.regSavePtr ∨ m.regSavePtr + 72 ≤ m.y_suf_buf := by
    have hdw := hm.hdisj_ys_w; unfold CompRoundMem.Disj DualBLiftFromVCfg.workWords at hdw
    rcases hdw with h | h <;> [left; right] <;> unfold DualBLiftFromVMem.regSavePtr at * <;> omega
  have hdisj_zS : m.z_buf + 8 * (c.k_out * c.L_z) ≤ m.regSavePtr ∨ m.regSavePtr + 72 ≤ m.z_buf := by
    have hdw := hm.hdisj_z_w; unfold CompRoundMem.Disj DualBLiftFromVCfg.workWords at hdw
    rcases hdw with h | h <;> [left; right] <;> unfold DualBLiftFromVMem.regSavePtr at * <;> omega
  have hdisj_US : m.U_ptr + 8 * halfWordsFor (colUpperCount c.k_out) ≤ m.regSavePtr ∨ m.regSavePtr + 72 ≤ m.U_ptr := by
    have hdw := hm.hdisj_U_w; unfold CompRoundMem.Disj DualBLiftFromVCfg.workWords at hdw
    rcases hdw with h | h <;> [left; right] <;> unfold DualBLiftFromVMem.regSavePtr at * <;> omega
  have hsave_ok : BufOk regions (maskImage image (base + dbLiftVOffLiftB) dualLiftModeBCode.length) m.regSavePtr 9 true := hm.hwork.sub (off := 3) (by omega)
  obtain ⟨u1, ru1_m, hpu1, hcs_u1, hmem_u1, hyv_u1⟩ :=
    dualLiftModeB_spec (ret := base + 36) (sliceAt_maskImage hsl_lb) hm.hysuf hm.hU hm.hz.toRead hsave_ok
      (by rcases hm.hdisj_z_ys with h | h <;> [right; left] <;> omega) hdisj_yU hdisj_yS hdisj_zS hdisj_US
      hc.htb.hk_pos hc.htb.hLz_pos hkLz
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) hb580)
      (by unfold dbLiftVOffLiftB; rw [Nat.add_assoc]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_left (by decide) base)) _) hb580)
      (by rw [hU_a7, hz_a7]; exact hno_ovf) hpa7 (by rw [hx1_a7])
      ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans (hx10_a1.trans ((hdesc_s2 10 (by decide)).trans hdesc.hysuf))))))))
      ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans ((hra5 .x11 (by decide)).trans ((hra4 .x11 (by decide)).trans ((hra3 .x11 (by decide)).trans (hx11_a2.trans ((by unfold rdW MachineState.getMem; rw [hma1] : rdW a1 _ = rdW s2 _).trans ((hdesc_s2 8 (by decide)).trans hdesc.hU))))))))
      ((hra7 .x12 (by decide)).trans ((hra6 .x12 (by decide)).trans ((hra5 .x12 (by decide)).trans ((hra4 .x12 (by decide)).trans (hx12_a3.trans ((by unfold rdW MachineState.getMem; rw [hma2, hma1] : rdW a2 _ = rdW s2 _).trans ((hdesc_s2 9 (by decide)).trans hdesc.hzbuf)))))))
      ((hra7 .x13 (by decide)).trans ((hra6 .x13 (by decide)).trans ((hra5 .x13 (by decide)).trans (hx13_a4.trans ((by unfold rdW MachineState.getMem; rw [hma3, hma2, hma1] : rdW a3 _ = rdW s2 _).trans ((hdesc_s2 1 (by decide)).trans hdesc.hk))))))
      ((hra7 .x14 (by decide)).trans ((hra6 .x14 (by decide)).trans (hx14_a5.trans ((by unfold rdW MachineState.getMem; rw [hma4, hma3, hma2, hma1] : rdW a4 _ = rdW s2 _).trans ((hdesc_s2 4 (by decide)).trans hdesc.hLz)))))
      (by rw [hra7 .x15 (by decide), hx15_a6, hra5 .x9 (by decide), hra4 .x9 (by decide), hra3 .x9 (by decide), hra2 .x9 (by decide), hra1 .x9 (by decide), hx9_s2, db_sext12_24, bv64_add])
  obtain ⟨ru1, hfull_u1⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_lb dualLiftModeBCode_preservesSp ru1_m hcs_u1
  have hmem_u1_s0 : MemExcept s0 u1 (m.ModRange c) := hmem_a7.trans fun a ha hnot =>
    hmem_u1 a ha
      (by by_contra h; push Not at h; exact hnot (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      (by by_contra h; push Not at h; exact hnot (Or.inr (Or.inr (Or.inr ⟨by unfold DualBLiftFromVMem.regSavePtr at h; omega, by unfold DualBLiftFromVMem.regSavePtr at h; unfold DualBLiftFromVCfg.workWords; omega⟩))))
  have hdesc_u1 : ∀ idx < 13, rdW u1 (m.desc_ptr + 8 * idx) = rdW s0 (m.desc_ptr + 8 * idx) := fun idx hi =>
    hmem_u1_s0.rdW_eq (by have := hm.hdesc.lt_pow64; omega) (hm.hro_desc _ ⟨by omega, by omega⟩)
  have hx8_u1 : u1.getReg .x8 = BitVec.ofNat 64 m.desc_ptr := (hfull_u1 .x8 (Or.inr (by decide))).trans ((hra7 .x8 (by decide)).trans ((hra6 .x8 (by decide)).trans ((hra5 .x8 (by decide)).trans ((hra4 .x8 (by decide)).trans ((hra3 .x8 (by decide)).trans ((hra2 .x8 (by decide)).trans ((hra1 .x8 (by decide)).trans hx8_s2)))))))
  have hx9_u1 : u1.getReg .x9 = BitVec.ofNat 64 m.work_ptr := (hfull_u1 .x9 (Or.inr (by decide))).trans ((hra7 .x9 (by decide)).trans ((hra6 .x9 (by decide)).trans ((hra5 .x9 (by decide)).trans ((hra4 .x9 (by decide)).trans ((hra3 .x9 (by decide)).trans ((hra2 .x9 (by decide)).trans ((hra1 .x9 (by decide)).trans hx9_s2)))))))
  -- Stage 3: `dualZeroPadCode` (`36..41 -> 42`)
  obtain ⟨q1, rq1, hpq1, hmq1, hx10_q1, hrq1⟩ := step_ld_word (i := 11) (fetch_of_slice hsl (k := 36) (by decide) hpu1) hpu1 hm.hdesc (by decide) (by decide) hx8_u1 (by decide)
  obtain ⟨q2, rq2, hpq2, hmq2, hx11_q2, hrq2⟩ := step_ld_word (i := 10) (fetch_of_slice hsl (k := 37) (by decide) hpq1) hpq1 hm.hdesc (by decide) (by decide) ((hrq1 .x8 (by decide)).trans hx8_u1) (by decide)
  obtain ⟨q3, rq3, hpq3, hmq3, hx12_q3, hrq3⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 38) (by decide) hpq2) hpq2 hm.hdesc (by decide) (by decide) ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1)) (by decide)
  obtain ⟨q4, rq4, hpq4, hmq4, hx13_q4, hrq4⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 39) (by decide) hpq3) hpq3 hm.hdesc (by decide) (by decide) ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1))) (by decide)
  obtain ⟨q5, rq5, hpq5, hmq5, hx14_q5, hrq5⟩ := step_ld_word (i := 4) (fetch_of_slice hsl (k := 40) (by decide) hpq4) hpq4 hm.hdesc (by decide) (by decide) ((hrq4 .x8 (by decide)).trans ((hrq3 .x8 (by decide)).trans ((hrq2 .x8 (by decide)).trans ((hrq1 .x8 (by decide)).trans hx8_u1)))) (by decide)
  obtain ⟨q6, rq6, hpq6, hmq6, hx1_q6, hrq6⟩ := step_jal_ex (regions := regions) (fetch_of_slice hsl (k := 41) (by decide) hpq5) hpq5 (pm_pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hmq6_u1 : q6.mem = u1.mem := hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))
  have hsub_eq : c.t_tot - c.s0_pad = c.k_out := by unfold DualBLiftFromVCfg.t_tot; omega
  obtain ⟨u2, ru2_m, hpu2, hcs_u2, hmem_u2, hpad_u2⟩ :=
    dualZeroPad_spec (ret := base + 42) (sliceAt_maskImage hsl_pad) (show c.s0_pad ≤ c.t_tot by unfold DualBLiftFromVCfg.t_tot; omega) hm.hypad
      (by rw [hsub_eq]; exact hm.hysuf.toRead) (by rw [hsub_eq]; exact hm.hdisj_yp_ys) hc.htb.hLz_pos hc.htLz (by omega)
      hpq6 (by rw [hx1_q6])
      ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans ((hrq3 .x10 (by decide)).trans ((hrq2 .x10 (by decide)).trans (hx10_q1.trans ((hdesc_u1 11 (by decide)).trans hdesc.hypad)))))))
      ((hrq6 .x11 (by decide)).trans ((hrq5 .x11 (by decide)).trans ((hrq4 .x11 (by decide)).trans ((hrq3 .x11 (by decide)).trans (hx11_q2.trans ((by unfold rdW MachineState.getMem; rw [hmq1] : rdW q1 _ = rdW u1 _).trans ((hdesc_u1 10 (by decide)).trans hdesc.hysuf)))))))
      ((hrq6 .x12 (by decide)).trans ((hrq5 .x12 (by decide)).trans ((hrq4 .x12 (by decide)).trans (hx12_q3.trans ((by unfold rdW MachineState.getMem; rw [hmq2, hmq1] : rdW q2 _ = rdW u1 _).trans ((hdesc_u1 0 (by decide)).trans hdesc.hs0))))))
      (by rw [hsub_eq]; exact (hrq6 .x13 (by decide)).trans ((hrq5 .x13 (by decide)).trans (hx13_q4.trans ((by unfold rdW MachineState.getMem; rw [hmq3, hmq2, hmq1] : rdW q3 _ = rdW u1 _).trans ((hdesc_u1 1 (by decide)).trans hdesc.hk)))))
      ((hrq6 .x14 (by decide)).trans (hx14_q5.trans ((by unfold rdW MachineState.getMem; rw [hmq4, hmq3, hmq2, hmq1] : rdW q4 _ = rdW u1 _).trans ((hdesc_u1 4 (by decide)).trans hdesc.hLz))))
  obtain ⟨ru2, hfull_u2⟩ := guardedRunsLe_maskImage_fullCalleeSaved hsl_pad dualZeroPadCode_preservesSp ru2_m hcs_u2
  -- Epilogue (`42..44`) + `JALR x0, ra, 0` (`45`)
  have hx9_u2 : u2.getReg .x9 = BitVec.ofNat 64 m.work_ptr :=
    (hfull_u2 .x9 (Or.inr (by decide))).trans ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans hx9_u1))))))
  obtain ⟨e1, re1, hpe1, hme1, hx1_e1, hre1⟩ := step_ld_word (i := 0) (fetch_of_slice hsl (k := 42) (by decide) hpu2) hpu2 hm.hwork.toRead (by omega) (by decide) hx9_u2 (by decide)
  obtain ⟨e2, re2, hpe2, hme2, hx8_e2, hre2⟩ := step_ld_word (i := 1) (fetch_of_slice hsl (k := 43) (by decide) hpe1) hpe1 hm.hwork.toRead (by omega) (by decide) ((hre1 .x9 (by decide)).trans hx9_u2) (by decide)
  obtain ⟨e3, re3, hpe3, hme3, hx9_e3, hre3⟩ := step_ld_word (i := 2) (fetch_of_slice hsl (k := 44) (by decide) hpe2) hpe2 hm.hwork.toRead (by omega) (by decide) ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans hx9_u2)) (by decide)
  have hme3_u2 : e3.mem = u2.mem := hme3.trans (hme2.trans hme1)
  have hmem_e3 : MemExcept s0 e3 (m.ModRange c) :=
    ((hmem_u1_s0.trans (MemExcept.of_mem_eq hmq6_u1 _)).trans
      ((MemExcept.of_memOnlyIn (P := fun a => InRange a m.y_pad_ptr (m.y_pad_ptr + 8 * (c.t_tot * c.L_z))) hmem_u2 (fun _ h1' h2' => ⟨h1', h2'⟩)).mono (fun _ h => Or.inr (Or.inr (Or.inl h))))).trans
      (MemExcept.of_mem_eq hme3_u2 _)
  have hsv_u2 : ∀ j < 3, rdW u2 (m.work_ptr + 8 * j) = rdW t4 (m.work_ptr + 8 * j) := fun j hj => by
    have hlt64 : m.work_ptr + 8 * j < 2 ^ 64 := by have := hm.hwork.lt_pow64; omega
    have hdw_yp := hm.hdisj_yp_w; unfold CompRoundMem.Disj DualBLiftFromVCfg.workWords at hdw_yp
    have hdw_ys := hm.hdisj_ys_w; unfold CompRoundMem.Disj DualBLiftFromVCfg.workWords at hdw_ys
    rw [hmem_u2.rdW_eq hlt64 (by rcases hdw_yp with hd | hd <;> [right; left] <;> omega),
        show rdW q6 _ = rdW u1 _ by unfold rdW MachineState.getMem; rw [hmq6_u1],
        hmem_u1 _ hlt64 (by rcases hdw_ys with hd | hd <;> [right; left] <;> omega) (Or.inl (by unfold DualBLiftFromVMem.regSavePtr; omega)),
        show rdW a7 _ = rdW s2 _ by unfold rdW MachineState.getMem; rw [hma7_s2],
        hsv_s2 j hj]
    unfold rdW MachineState.getMem; rw [hm6, hm5]
  have hlt64_w := hm.hwork.lt_pow64
  have hfull_e3 : ∀ r, IsFullCalleeSaved r → e3.getReg r = s0.getReg r := fun r hr => by
    by_cases h1' : r = .x1
    · subst h1'; rw [hre3 .x1 (by decide), hre2 .x1 (by decide), hx1_e1, hsv_u2 0 (by decide), hf2 _ (by omega) (by omega), hf1 _ (by omega) (by omega), hw0, hr1 .x1 (by decide)]
    · by_cases h8 : r = .x8
      · subst h8; rw [hre3 .x8 (by decide), hx8_e2, show rdW e1 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hme1], hsv_u2 1 (by decide), hf2 _ (by omega) (by omega), hw1, hr2 .x8, hr1 .x8 (by decide)]
      · by_cases h9 : r = .x9
        · subst h9; rw [hx9_e3, show rdW e2 _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hme2, hme1], hsv_u2 2 (by decide), hw2, hr3 .x9, hr2 .x9, hr1 .x9 (by decide)]
        · have hne := fullCalleeSaved_ne_temp hr
          have hr_q6 : q6.getReg r = u1.getReg r := (hrq6 r h1').trans ((hrq5 r hne.2.2.2.2.2.2.2).trans ((hrq4 r hne.2.2.2.2.2.2.1).trans ((hrq3 r hne.2.2.2.2.2.1).trans ((hrq2 r hne.2.2.2.2.1).trans (hrq1 r hne.2.2.2.1)))))
          have hr_ne15 : r ≠ .x15 := by rcases hr with rfl | hcs <;> [decide; rcases hcs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide]
          have hr_a7 : a7.getReg r = s2.getReg r := (hra7 r h1').trans ((hra6 r hr_ne15).trans ((hra5 r hne.2.2.2.2.2.2.2).trans ((hra4 r hne.2.2.2.2.2.2.1).trans ((hra3 r hne.2.2.2.2.2.1).trans ((hra2 r hne.2.2.2.2.1).trans (hra1 r hne.2.2.2.1))))))
          have hr_t6 : t6.getReg r = s0.getReg r := (hr6 r h9).trans ((hr5 r h8).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r hne.1)))))
          exact (hre3 r h9).trans ((hre2 r h8).trans ((hre1 r h1').trans ((hfull_u2 r hr).trans (hr_q6.trans ((hfull_u1 r hr).trans (hr_a7.trans ((hcs_s2 r hr h1').trans hr_t6)))))))
  have r_pre := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  have r_a := (((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7
  have r_q := ((((rq1.thenDo rq2).thenDo rq3).thenDo rq4).thenDo rq5).thenDo rq6
  have r_core := ((((((GuardedRunsLe.of_exact r_pre).thenDo rs2).thenDo (GuardedRunsLe.of_exact r_a)).thenDo ru1).thenDo (GuardedRunsLe.of_exact r_q)).thenDo ru2).thenDo (GuardedRunsLe.of_exact ((re1.thenDo re2).thenDo re3))
  obtain ⟨sf, r_tot, hpf, hmf, _, hfull_f, hmod_f⟩ :=
    jalrWrap_spec hsl_drv r_core (by rw [dualBLiftFromVCore_length]; simpa only [Nat.add_assoc] using hpe3)
      ((hfull_e3 .x1 (Or.inr (Or.inl rfl))).trans hra) halign hfull_e3 hmem_e3
  have hysuf_sf : readVecS sf m.y_suf_buf c.L_z c.k_out = readVecS u1 m.y_suf_buf c.L_z c.k_out := by
    funext i; unfold readVecS; rw [show 8 * c.L_z * i.val = 8 * (i.val * c.L_z) by ring]
    refine getS_congr_ptr fun w hw => ?_
    have h1' : (i.val + 1) * c.L_z ≤ c.k_out * c.L_z := Nat.mul_le_mul_right c.L_z i.isLt; rw [Nat.succ_mul] at h1'
    rw [show rdW sf _ = rdW u2 _ by unfold rdW MachineState.getMem; rw [hmf, hme3_u2],
        hmem_u2.rdW_eq (by have := hm.hysuf.lt_pow64; omega) (by rcases hm.hdisj_yp_ys with hd | hd <;> [right; left] <;> omega)]
    unfold rdW MachineState.getMem; rw [hmq6_u1]
  refine ⟨sf, r_tot.mono (by
      unfold dualBLiftFromVJalrCyc; rw [hsub_eq]
      have h1 := Nat.mul_le_mul_left c.k_out (show 21 + 8 * c.L_z ≤ 23 + 8 * c.L_z by omega)
      have h2 := Nat.mul_le_mul_left (colUpperCount c.k_out) (show 22 + 17 * c.L_z ≤ 25 + 19 * c.L_z by omega)
      omega) (by unfold dualBLiftFromVJalrCyc; rw [hsub_eq]; omega),
    hpf, hfull_f, hmod_f, by rw [hysuf_sf, hyv_u1, hU_a7, hz_a7], ?_⟩
  rw [show readVecS sf m.y_pad_ptr c.L_z c.t_tot = readVecS u2 m.y_pad_ptr c.L_z c.t_tot by
      funext i; unfold readVecS getS getU rdW MachineState.getMem; rw [hmf, hme3_u2], hpad_u2]
  congr 1; funext i
  have hq6_u1 : readVecS q6 m.y_suf_buf c.L_z (c.t_tot - c.s0_pad) i = readVecS u1 m.y_suf_buf c.L_z c.k_out ⟨i.val, by have hi := i.isLt; unfold DualBLiftFromVCfg.t_tot at hi; omega⟩ := by
    unfold readVecS getS getU rdW MachineState.getMem; rw [hmq6_u1]
  rw [hq6_u1, hyv_u1, hU_a7, hz_a7]

-- =====================================================================
-- Section 3: Unified Dual Mode B Mega-Bundle Slices
-- =====================================================================

/-- Relocatable Dual Mode B mega-bundle slice container (`dualBMegaBundleCode`, `2,084` instrs). -/
structure DualBMegaSlices (image : Image) (base : Nat) : Prop where
  slCompress : SliceAt image base dualBCompressBundleCode
  slLiftV    : SliceAt image (base + 1504) dualBLiftBundleCode
  slLiftZ    : SliceAt image (base + 1926) dualBLiftZBundleCode

theorem DualBMegaSlices.ofBundle {image : Image} {base : Nat}
    (h : SliceAt image base dualBMegaBundleCode) : DualBMegaSlices image base := by
  have h1 : SliceAt image base dualBCompressBundleCode := h.left
  have h2 : SliceAt image (base + 1504) dualBLiftBundleCode := by
    have hr := h.right; rw [dualBCompressBundleCode_length] at hr; exact hr
  have h3 : SliceAt image (base + 1926) dualBLiftZBundleCode := by
    have hl := (dblv_sub_slices h2).2.2.1; rw [Nat.add_assoc] at hl; exact hl
  exact ⟨h1, h2, h3⟩

end Compressor.Adapters
