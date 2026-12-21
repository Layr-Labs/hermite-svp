import Submission.LimbMath

namespace HermiteSVP.Dim4

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.Starter

/-!
# Verified 256-Bit Integer Subroutines (`i256_*`)

Opaque-state specifications for all 8 multi-precision arithmetic subroutines at
indices `427..713` of `Submission.Program`:
- `spec_i256_add` (`≤ 27` cycles)
- `spec_i256_sub` (`≤ 27` cycles)
- `spec_i256_neg` (`≤ 23` cycles)
- `spec_i256_lt_u` (`≤ 19` cycles)
- `spec_i256_mul` (`≤ 88` cycles)
- `spec_i256_udiv` (`≤ 11800` cycles)
- `spec_i256_sdiv` (`≤ 11870` cycles)
- `spec_i256_round_div` (`≤ 12000` cycles)
-/

/-- Callee-saved registers (`ra` and `s0..s11`) preserved across every `i256_*` call. -/
def SRegs : List Reg :=
  [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

def PreservesSRegs (s s' : State) : Prop :=
  ∀ r ∈ SRegs, s'.getReg r = s.getReg r

theorem PreservesSRegs.refl (s : State) : PreservesSRegs s s := fun _ _ => rfl

theorem PreservesSRegs.trans {s1 s2 s3 : State}
    (h1 : PreservesSRegs s1 s2) (h2 : PreservesSRegs s2 s3) : PreservesSRegs s1 s3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

theorem PreservesSRegs.step {s0 s1 s2 : State} {rd : Reg}
    (h1 : PreservesSRegs s0 s1) (h2 : RegsEqExcept s1 s2 [rd])
    (hrd : rd ∉ SRegs) : PreservesSRegs s0 s2 := by
  intro r hr
  have hne : r ≠ rd := fun heq => hrd (heq ▸ hr)
  rw [h2 r (by simpa using hne), h1 r hr]

theorem PreservesSRegs.of_all {s0 s1 s2 : State}
    (h1 : PreservesSRegs s0 s1) (h2 : ∀ r, s2.getReg r = s1.getReg r) : PreservesSRegs s0 s2 :=
  fun r hr => (h2 r).trans (h1 r hr)

def CalleeSavedRegs : List Reg :=
  [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

def PreservesCalleeSaved (s s' : State) : Prop :=
  ∀ r ∈ CalleeSavedRegs, s'.getReg r = s.getReg r

theorem PreservesCalleeSaved.sregs {s s' : State} (h : PreservesCalleeSaved s s') :
    PreservesSRegs s s' := by
  intro r hr
  apply h r
  simp only [CalleeSavedRegs, SRegs] at hr ⊢
  exact List.mem_cons_of_mem .x1 hr

theorem PreservesCalleeSaved.of_ra_sregs {s s' : State}
    (hra : s'.getReg .x1 = s.getReg .x1) (hs : PreservesSRegs s s') :
    PreservesCalleeSaved s s' := by
  intro r hr
  simp only [CalleeSavedRegs] at hr
  rcases List.mem_cons.mp hr with rfl | hr'
  · exact hra
  · exact hs r hr'

theorem PreservesCalleeSaved.refl (s : State) : PreservesCalleeSaved s s :=
  fun _ _ => rfl

theorem PreservesCalleeSaved.trans {s1 s2 s3 : State}
    (h1 : PreservesCalleeSaved s1 s2) (h2 : PreservesCalleeSaved s2 s3) :
    PreservesCalleeSaved s1 s3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

theorem PreservesCalleeSaved.step {s0 s1 s2 : State} {rd : Reg}
    (h1 : PreservesCalleeSaved s0 s1) (h2 : RegsEqExcept s1 s2 [rd])
    (hrd : rd ∉ CalleeSavedRegs) : PreservesCalleeSaved s0 s2 := by
  intro r hr
  have hne : r ≠ rd := fun heq => hrd (heq ▸ hr)
  rw [h2 r (by simpa using hne), h1 r hr]

theorem PreservesCalleeSaved.of_all {s0 s1 s2 : State}
    (h1 : PreservesCalleeSaved s0 s1) (h2 : ∀ r, s2.getReg r = s1.getReg r) :
    PreservesCalleeSaved s0 s2 :=
  fun r hr => (h2 r).trans (h1 r hr)

theorem getReg_x0 (s : State) : s.getReg .x0 = 0#64 := rfl

theorem bv64_add_zero (base : Nat) :
    BitVec.ofNat 64 base + signExtend12 0#12 = BitVec.ofNat 64 base := by
  have : signExtend12 0#12 = 0#64 := rfl
  rw [this, BitVec.add_zero]

theorem bv64_add_off (base off : Nat) (imm : BitVec 12)
    (himm : signExtend12 imm = BitVec.ofNat 64 off) :
    BitVec.ofNat 64 base + signExtend12 imm = BitVec.ofNat 64 (base + off) := by
  rw [himm, ← BitVec.ofNat_add]

theorem bv64_add_neg1 (m : Nat) :
    BitVec.ofNat 64 (m + 1) + signExtend12 4095#12 = BitVec.ofNat 64 m := by
  have h : signExtend12 4095#12 = -1#64 := rfl
  rw [h, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + (-1#64) = 0#64 from rfl, BitVec.add_zero]

theorem read256Nat_of_mem_eq {s1 s2 : State} {addr : Nat} (h : s1.mem = s2.mem) :
    read256Nat s1 addr = read256Nat s2 addr := by
  simp [read256Nat, MachineState.getMem, h]

/-- A 32-byte (4-limb) 256-bit slot inside the valid scratch region. -/
def ScratchSlot (regions : MemoryRegions) (addr : Nat) : Prop :=
  ∃ s0 off : Nat, ValidScratch regions s0 ∧ addr = s0 + off ∧ off % 8 = 0 ∧ off + 32 ≤ Prog.SCRATCH_BYTES

theorem ScratchSlot.hlt {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    addr + 32 < 2 ^ 64 := by
  rcases h with ⟨s0, off, ⟨_, _, _, hlt⟩, rfl, _, hb⟩; omega

theorem ScratchSlot.acc0 {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    accessValid (BitVec.ofNat 64 addr) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 addr).toNat 8 store = true := by
  rcases h with ⟨s0, off, hlay, rfl, hal, hb⟩
  exact scratch_access_ok hlay hal (by omega)

theorem ScratchSlot.acc8 {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    accessValid (BitVec.ofNat 64 (addr + 8)) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 (addr + 8)).toNat 8 store = true := by
  rcases h with ⟨s0, off, hlay, rfl, hal, hb⟩
  rw [Nat.add_assoc]
  exact scratch_access_ok hlay (by omega) (by omega)

theorem ScratchSlot.acc16 {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    accessValid (BitVec.ofNat 64 (addr + 16)) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 (addr + 16)).toNat 8 store = true := by
  rcases h with ⟨s0, off, hlay, rfl, hal, hb⟩
  rw [Nat.add_assoc]
  exact scratch_access_ok hlay (by omega) (by omega)

theorem ScratchSlot.acc24 {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    accessValid (BitVec.ofNat 64 (addr + 24)) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 (addr + 24)).toNat 8 store = true := by
  rcases h with ⟨s0, off, hlay, rfl, hal, hb⟩
  rw [Nat.add_assoc]
  exact scratch_access_ok hlay (by omega) (by omega)

/-- Shared epilogue: 4 consecutive `SD` (`0, 8, 16, 24` relative to `a0`) followed by `ret`. -/
theorem step_store4_ret {regions : MemoryRegions} {s : State} {idx retIdx dst : Nat}
    {r0 r1 r2 r3 : Reg}
    (hf0 : ∀ st, st.pc = pcOf idx → fetch Prog.image st = some (.base (.SD .x10 r0 0#12)))
    (hf1 : ∀ st, st.pc = pcOf (idx + 1) → fetch Prog.image st = some (.base (.SD .x10 r1 8#12)))
    (hf2 : ∀ st, st.pc = pcOf (idx + 2) → fetch Prog.image st = some (.base (.SD .x10 r2 16#12)))
    (hf3 : ∀ st, st.pc = pcOf (idx + 3) → fetch Prog.image st = some (.base (.SD .x10 r3 24#12)))
    (hf4 : ∀ st, st.pc = pcOf (idx + 4) → fetch Prog.image st = some (.base (.JALR .x0 .x1 0#12)))
    (hpc : s.pc = pcOf idx)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) :
    ∃ s', RunsWithin regions Prog.image s s' 5 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = pack4Bv (s.getReg r0) (s.getReg r1) (s.getReg r2) (s.getReg r3) ∧
      MemEqOutside s s' dst (dst + 32) ∧
      (∀ r, s'.getReg r = s.getReg r) := by
  have hlt := hdst.hlt
  rcases step_sd (hf0 s hpc) hpc
    (by rw [ha0, bv64_add_zero]; exact (hdst.acc0).1)
    (by rw [ha0, bv64_add_zero]; exact (hdst.acc0).2 true)
    with ⟨s1, hr1, hpc1, hm1_eq, hm1_ne, hreg1⟩
  rw [ha0, bv64_add_zero] at hm1_eq hm1_ne
  have ha0_1 : s1.getReg .x10 = BitVec.ofNat 64 dst := by rw [hreg1, ha0]
  rcases step_sd (hf1 s1 hpc1) hpc1
    (by rw [ha0_1, bv64_add_off dst 8 _ rfl]; exact (hdst.acc8).1)
    (by rw [ha0_1, bv64_add_off dst 8 _ rfl]; exact (hdst.acc8).2 true)
    with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
  rw [ha0_1, bv64_add_off dst 8 _ rfl] at hm2_eq hm2_ne
  have ha0_2 : s2.getReg .x10 = BitVec.ofNat 64 dst := by rw [hreg2, ha0_1]
  rcases step_sd (hf2 s2 hpc2) hpc2
    (by rw [ha0_2, bv64_add_off dst 16 _ rfl]; exact (hdst.acc16).1)
    (by rw [ha0_2, bv64_add_off dst 16 _ rfl]; exact (hdst.acc16).2 true)
    with ⟨s3, hr3, hpc3, hm3_eq, hm3_ne, hreg3⟩
  rw [ha0_2, bv64_add_off dst 16 _ rfl] at hm3_eq hm3_ne
  have ha0_3 : s3.getReg .x10 = BitVec.ofNat 64 dst := by rw [hreg3, ha0_2]
  rcases step_sd (hf3 s3 hpc3) hpc3
    (by rw [ha0_3, bv64_add_off dst 24 _ rfl]; exact (hdst.acc24).1)
    (by rw [ha0_3, bv64_add_off dst 24 _ rfl]; exact (hdst.acc24).2 true)
    with ⟨s4, hr4, hpc4, hm4_eq, hm4_ne, hreg4⟩
  rw [ha0_3, bv64_add_off dst 24 _ rfl] at hm4_eq hm4_ne
  have hra_4 : s4.getReg .x1 = pcOf retIdx := by rw [hreg4, hreg3, hreg2, hreg1, hra]
  rcases step_jalr_ret (regions := regions) (hf4 s4 hpc4) hpc4 hra_4 hret with ⟨s5, hr5, hpc5, hm5, hreg5⟩
  have hne01 : BitVec.ofNat 64 dst ≠ BitVec.ofNat 64 (dst + 8) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hne02 : BitVec.ofNat 64 dst ≠ BitVec.ofNat 64 (dst + 16) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hne03 : BitVec.ofNat 64 dst ≠ BitVec.ofNat 64 (dst + 24) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hne12 : BitVec.ofNat 64 (dst + 8) ≠ BitVec.ofNat 64 (dst + 16) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hne13 : BitVec.ofNat 64 (dst + 8) ≠ BitVec.ofNat 64 (dst + 24) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hne23 : BitVec.ofNat 64 (dst + 16) ≠ BitVec.ofNat 64 (dst + 24) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  refine ⟨s5, (((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5, hpc5, ?_, ?_, ?_⟩
  · unfold read256Bv; rw [read256Nat_eq_pack4]
    have hg0 : s5.getMem (BitVec.ofNat 64 dst) = s.getReg r0 := by
      simp only [MachineState.getMem, hm5]; change s4.getMem _ = _
      rw [hm4_ne _ hne03, hm3_ne _ hne02, hm2_ne _ hne01, hm1_eq]
    have hg1 : s5.getMem (BitVec.ofNat 64 (dst + 8)) = s.getReg r1 := by
      simp only [MachineState.getMem, hm5]; change s4.getMem _ = _
      rw [hm4_ne _ hne13, hm3_ne _ hne12, hm2_eq, hreg1]
    have hg2 : s5.getMem (BitVec.ofNat 64 (dst + 16)) = s.getReg r2 := by
      simp only [MachineState.getMem, hm5]; change s4.getMem _ = _
      rw [hm4_ne _ hne23, hm3_eq, hreg2, hreg1]
    have hg3 : s5.getMem (BitVec.ofNat 64 (dst + 24)) = s.getReg r3 := by
      simp only [MachineState.getMem, hm5]; change s4.getMem _ = _
      rw [hm4_eq, hreg3, hreg2, hreg1]
    rw [hg0, hg1, hg2, hg3]; rfl
  · intro a ha
    have hna0 : a ≠ BitVec.ofNat 64 dst := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hna1 : a ≠ BitVec.ofNat 64 (dst + 8) := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hna2 : a ≠ BitVec.ofNat 64 (dst + 16) := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hna3 : a ≠ BitVec.ofNat 64 (dst + 24) := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    simp only [MachineState.getMem, hm5]; change s4.getMem a = s.getMem a
    rw [hm4_ne a hna3, hm3_ne a hna2, hm2_ne a hna1, hm1_ne a hna0]
  · intro r; rw [hreg5, hreg4, hreg3, hreg2, hreg1]


/-! ## 1. `i256_add` (indices 427..453, 27 cycles) -/

theorem spec_i256_add {regions : MemoryRegions} {s : State} {retIdx dst src1 src2 : Nat}
    (hpc : s.pc = pcOf Prog.L_i256_add)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 src2)
    (hdst : ScratchSlot regions dst)
    (hsrc1 : ScratchSlot regions src1)
    (hsrc2 : ScratchSlot regions src2) :
    ∃ s', RunsWithin regions Prog.image s s' 27 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s src1 + read256Bv s src2 ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  change s.pc = pcOf 427 at hpc

  rcases step_ld (Prog.f_427 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).1)
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).2 false)
    with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (s.getMem (BitVec.ofNat 64 src1)) := by
    rw [ha1, bv64_add_zero] at hrd_1; exact hrd_1 (by decide)
  have hcs_1 : PreservesCalleeSaved s s_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a2_1 : s_1.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_428 s_1 hpc_1) hpc_1
    (by rw [h_a2_1, bv64_add_zero]; exact (hsrc2.acc0).1)
    (by rw [h_a2_1, bv64_add_zero]; exact (hsrc2.acc0).2 false)
    with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x6 = (s.getMem (BitVec.ofNat 64 src2)) := by
    rw [h_a2_1, bv64_add_zero] at hrd_2; rw [hrd_2 (by decide)]; simp only [MachineState.getMem, hm_1]
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hrun_2 := hr_1.thenDo hr_2
  have hcs_2 : PreservesCalleeSaved s s_2 := hcs_1.step hfr_2 (by decide)
  have h_t0_2 : s_2.getReg .x5 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_2 .x5 (by decide), hval_1]
  rcases step_add (regions := regions) (Prog.f_429 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := ((s.getMem (BitVec.ofNat 64 src1)) + (s.getMem (BitVec.ofNat 64 src2)))
  have hval_3 : s_3.getReg .x13 = w_3 := by rw [hrd_3 (by decide), h_t0_2, hval_2]
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hrun_3 := hrun_2.thenDo hr_3
  have hcs_3 : PreservesCalleeSaved s s_3 := hcs_2.step hfr_3 (by decide)
  have h_t0_3 : s_3.getReg .x5 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_3 .x5 (by decide), h_t0_2]
  rcases step_sltu (regions := regions) (Prog.f_430 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (if BitVec.ult w_3 (s.getMem (BitVec.ofNat 64 src1)) then 1#64 else 0#64)
  have hval_4 : s_4.getReg .x7 = w_4 := by rw [hrd_4 (by decide), hval_3, h_t0_3]
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hrun_4 := hrun_3.thenDo hr_4
  have hcs_4 : PreservesCalleeSaved s s_4 := hcs_3.step hfr_4 (by decide)
  have h_a1_4 : s_4.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_431 s_4 hpc_4) hpc_4
    (by rw [h_a1_4, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).1)
    (by rw [h_a1_4, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).2 false)
    with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by
    rw [h_a1_4, bv64_add_off src1 8 _ rfl] at hrd_5; rw [hrd_5 (by decide)]; simp only [MachineState.getMem, hmem_4]
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hrun_5 := hrun_4.thenDo hr_5
  have hcs_5 : PreservesCalleeSaved s s_5 := hcs_4.step hfr_5 (by decide)
  have h_a2_5 : s_5.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_5 .x12 (by decide), hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), h_a2_1]
  rcases step_ld (Prog.f_432 s_5 hpc_5) hpc_5
    (by rw [h_a2_5, bv64_add_off src2 8 _ rfl]; exact (hsrc2.acc8).1)
    (by rw [h_a2_5, bv64_add_off src2 8 _ rfl]; exact (hsrc2.acc8).2 false)
    with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by
    rw [h_a2_5, bv64_add_off src2 8 _ rfl] at hrd_6; rw [hrd_6 (by decide)]; simp only [MachineState.getMem, hmem_5]
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hrun_6 := hrun_5.thenDo hr_6
  have hcs_6 : PreservesCalleeSaved s s_6 := hcs_5.step hfr_6 (by decide)
  have h_t0_6 : s_6.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_6 .x5 (by decide), hval_5]
  rcases step_add (regions := regions) (Prog.f_433 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 8))) + (s.getMem (BitVec.ofNat 64 (src2 + 8))))
  have hval_7 : s_7.getReg .x28 = w_7 := by rw [hrd_7 (by decide), h_t0_6, hval_6]
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hrun_7 := hrun_6.thenDo hr_7
  have hcs_7 : PreservesCalleeSaved s s_7 := hcs_6.step hfr_7 (by decide)
  have h_t0_7 : s_7.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_7 .x5 (by decide), h_t0_6]
  rcases step_sltu (regions := regions) (Prog.f_434 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult w_7 (s.getMem (BitVec.ofNat 64 (src1 + 8))) then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x29 = w_8 := by rw [hrd_8 (by decide), hval_7, h_t0_7]
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hrun_8 := hrun_7.thenDo hr_8
  have hcs_8 : PreservesCalleeSaved s s_8 := hcs_7.step hfr_8 (by decide)
  have h_t3_8 : s_8.getReg .x28 = w_7 := by rw [hfr_8 .x28 (by decide), hval_7]
  have h_t2_8 : s_8.getReg .x7 = w_4 := by rw [hfr_8 .x7 (by decide), hfr_7 .x7 (by decide), hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_435 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_7 + w_4)
  have hval_9 : s_9.getReg .x14 = w_9 := by rw [hrd_9 (by decide), h_t3_8, h_t2_8]
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hrun_9 := hrun_8.thenDo hr_9
  have hcs_9 : PreservesCalleeSaved s s_9 := hcs_8.step hfr_9 (by decide)
  have h_t3_9 : s_9.getReg .x28 = w_7 := by rw [hfr_9 .x28 (by decide), h_t3_8]
  rcases step_sltu (regions := regions) (Prog.f_436 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (if BitVec.ult w_9 w_7 then 1#64 else 0#64)
  have hval_10 : s_10.getReg .x30 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t3_9]
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hrun_10 := hrun_9.thenDo hr_10
  have hcs_10 : PreservesCalleeSaved s s_10 := hcs_9.step hfr_10 (by decide)
  have h_t4_10 : s_10.getReg .x29 = w_8 := by rw [hfr_10 .x29 (by decide), hfr_9 .x29 (by decide), hval_8]
  rcases step_add (regions := regions) (Prog.f_437 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (w_8 + w_10)
  have hval_11 : s_11.getReg .x7 = w_11 := by rw [hrd_11 (by decide), h_t4_10, hval_10]
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hrun_11 := hrun_10.thenDo hr_11
  have hcs_11 : PreservesCalleeSaved s s_11 := hcs_10.step hfr_11 (by decide)
  have h_a1_11 : s_11.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), h_a1_4]
  rcases step_ld (Prog.f_438 s_11 hpc_11) hpc_11
    (by rw [h_a1_11, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).1)
    (by rw [h_a1_11, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).2 false)
    with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  have hval_12 : s_12.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by
    rw [h_a1_11, bv64_add_off src1 16 _ rfl] at hrd_12; rw [hrd_12 (by decide)]; simp only [MachineState.getMem, hmem_11]
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hrun_12 := hrun_11.thenDo hr_12
  have hcs_12 : PreservesCalleeSaved s s_12 := hcs_11.step hfr_12 (by decide)
  have h_a2_12 : s_12.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_12 .x12 (by decide), hfr_11 .x12 (by decide), hfr_10 .x12 (by decide), hfr_9 .x12 (by decide), hfr_8 .x12 (by decide), hfr_7 .x12 (by decide), hfr_6 .x12 (by decide), h_a2_5]
  rcases step_ld (Prog.f_439 s_12 hpc_12) hpc_12
    (by rw [h_a2_12, bv64_add_off src2 16 _ rfl]; exact (hsrc2.acc16).1)
    (by rw [h_a2_12, bv64_add_off src2 16 _ rfl]; exact (hsrc2.acc16).2 false)
    with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  have hval_13 : s_13.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src2 + 16))) := by
    rw [h_a2_12, bv64_add_off src2 16 _ rfl] at hrd_13; rw [hrd_13 (by decide)]; simp only [MachineState.getMem, hmem_12]
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hrun_13 := hrun_12.thenDo hr_13
  have hcs_13 : PreservesCalleeSaved s s_13 := hcs_12.step hfr_13 (by decide)
  have h_t0_13 : s_13.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_13 .x5 (by decide), hval_12]
  rcases step_add (regions := regions) (Prog.f_440 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 16))) + (s.getMem (BitVec.ofNat 64 (src2 + 16))))
  have hval_14 : s_14.getReg .x28 = w_14 := by rw [hrd_14 (by decide), h_t0_13, hval_13]
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have hrun_14 := hrun_13.thenDo hr_14
  have hcs_14 : PreservesCalleeSaved s s_14 := hcs_13.step hfr_14 (by decide)
  have h_t0_14 : s_14.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_14 .x5 (by decide), h_t0_13]
  rcases step_sltu (regions := regions) (Prog.f_441 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (if BitVec.ult w_14 (s.getMem (BitVec.ofNat 64 (src1 + 16))) then 1#64 else 0#64)
  have hval_15 : s_15.getReg .x29 = w_15 := by rw [hrd_15 (by decide), hval_14, h_t0_14]
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have hrun_15 := hrun_14.thenDo hr_15
  have hcs_15 : PreservesCalleeSaved s s_15 := hcs_14.step hfr_15 (by decide)
  have h_t3_15 : s_15.getReg .x28 = w_14 := by rw [hfr_15 .x28 (by decide), hval_14]
  have h_t2_15 : s_15.getReg .x7 = w_11 := by rw [hfr_15 .x7 (by decide), hfr_14 .x7 (by decide), hfr_13 .x7 (by decide), hfr_12 .x7 (by decide), hval_11]
  rcases step_add (regions := regions) (Prog.f_442 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (w_14 + w_11)
  have hval_16 : s_16.getReg .x15 = w_16 := by rw [hrd_16 (by decide), h_t3_15, h_t2_15]
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have hrun_16 := hrun_15.thenDo hr_16
  have hcs_16 : PreservesCalleeSaved s s_16 := hcs_15.step hfr_16 (by decide)
  have h_t3_16 : s_16.getReg .x28 = w_14 := by rw [hfr_16 .x28 (by decide), h_t3_15]
  rcases step_sltu (regions := regions) (Prog.f_443 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (if BitVec.ult w_16 w_14 then 1#64 else 0#64)
  have hval_17 : s_17.getReg .x30 = w_17 := by rw [hrd_17 (by decide), hval_16, h_t3_16]
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have hrun_17 := hrun_16.thenDo hr_17
  have hcs_17 : PreservesCalleeSaved s s_17 := hcs_16.step hfr_17 (by decide)
  have h_t4_17 : s_17.getReg .x29 = w_15 := by rw [hfr_17 .x29 (by decide), hfr_16 .x29 (by decide), hval_15]
  rcases step_add (regions := regions) (Prog.f_444 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_15 + w_17)
  have hval_18 : s_18.getReg .x7 = w_18 := by rw [hrd_18 (by decide), h_t4_17, hval_17]
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have hrun_18 := hrun_17.thenDo hr_18
  have hcs_18 : PreservesCalleeSaved s s_18 := hcs_17.step hfr_18 (by decide)
  have h_a1_18 : s_18.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_18 .x11 (by decide), hfr_17 .x11 (by decide), hfr_16 .x11 (by decide), hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), h_a1_11]
  rcases step_ld (Prog.f_445 s_18 hpc_18) hpc_18
    (by rw [h_a1_18, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).1)
    (by rw [h_a1_18, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).2 false)
    with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  have hval_19 : s_19.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by
    rw [h_a1_18, bv64_add_off src1 24 _ rfl] at hrd_19; rw [hrd_19 (by decide)]; simp only [MachineState.getMem, hmem_18]
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have hrun_19 := hrun_18.thenDo hr_19
  have hcs_19 : PreservesCalleeSaved s s_19 := hcs_18.step hfr_19 (by decide)
  have h_a2_19 : s_19.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_19 .x12 (by decide), hfr_18 .x12 (by decide), hfr_17 .x12 (by decide), hfr_16 .x12 (by decide), hfr_15 .x12 (by decide), hfr_14 .x12 (by decide), hfr_13 .x12 (by decide), h_a2_12]
  rcases step_ld (Prog.f_446 s_19 hpc_19) hpc_19
    (by rw [h_a2_19, bv64_add_off src2 24 _ rfl]; exact (hsrc2.acc24).1)
    (by rw [h_a2_19, bv64_add_off src2 24 _ rfl]; exact (hsrc2.acc24).2 false)
    with ⟨s_20, hr_20, hpc_20, hm_20, hrd_20, hfr_20⟩
  have hval_20 : s_20.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src2 + 24))) := by
    rw [h_a2_19, bv64_add_off src2 24 _ rfl] at hrd_20; rw [hrd_20 (by decide)]; simp only [MachineState.getMem, hmem_19]
  have hmem_20 : s_20.mem = s.mem := hm_20.trans hmem_19
  have hrun_20 := hrun_19.thenDo hr_20
  have hcs_20 : PreservesCalleeSaved s s_20 := hcs_19.step hfr_20 (by decide)
  have h_t0_20 : s_20.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by rw [hfr_20 .x5 (by decide), hval_19]
  rcases step_add (regions := regions) (Prog.f_447 s_20 hpc_20) hpc_20 with ⟨s_21, hr_21, hpc_21, hm_21, hrd_21, hfr_21⟩
  let w_21 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 24))) + (s.getMem (BitVec.ofNat 64 (src2 + 24))))
  have hval_21 : s_21.getReg .x16 = w_21 := by rw [hrd_21 (by decide), h_t0_20, hval_20]
  have hmem_21 : s_21.mem = s.mem := hm_21.trans hmem_20
  have hrun_21 := hrun_20.thenDo hr_21
  have hcs_21 : PreservesCalleeSaved s s_21 := hcs_20.step hfr_21 (by decide)
  have h_t2_21 : s_21.getReg .x7 = w_18 := by rw [hfr_21 .x7 (by decide), hfr_20 .x7 (by decide), hfr_19 .x7 (by decide), hval_18]
  rcases step_add (regions := regions) (Prog.f_448 s_21 hpc_21) hpc_21 with ⟨s_22, hr_22, hpc_22, hm_22, hrd_22, hfr_22⟩
  let w_22 : Word := (w_21 + w_18)
  have hval_22 : s_22.getReg .x16 = w_22 := by rw [hrd_22 (by decide), hval_21, h_t2_21]
  have hmem_22 : s_22.mem = s.mem := hm_22.trans hmem_21
  have hrun_22 := hrun_21.thenDo hr_22
  have hcs_22 : PreservesCalleeSaved s s_22 := hcs_21.step hfr_22 (by decide)
  have hfin_a0 : s_22.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_22 .x10 (by decide), hfr_21 .x10 (by decide), hfr_20 .x10 (by decide), hfr_19 .x10 (by decide), hfr_18 .x10 (by decide), hfr_17 .x10 (by decide), hfr_16 .x10 (by decide), hfr_15 .x10 (by decide), hfr_14 .x10 (by decide), hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hfr_9 .x10 (by decide), hfr_8 .x10 (by decide), hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have hfin_a3 : s_22.getReg .x13 = w_3 := by rw [hfr_22 .x13 (by decide), hfr_21 .x13 (by decide), hfr_20 .x13 (by decide), hfr_19 .x13 (by decide), hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hval_3]
  have hfin_a4 : s_22.getReg .x14 = w_9 := by rw [hfr_22 .x14 (by decide), hfr_21 .x14 (by decide), hfr_20 .x14 (by decide), hfr_19 .x14 (by decide), hfr_18 .x14 (by decide), hfr_17 .x14 (by decide), hfr_16 .x14 (by decide), hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hval_9]
  have hfin_a5 : s_22.getReg .x15 = w_16 := by rw [hfr_22 .x15 (by decide), hfr_21 .x15 (by decide), hfr_20 .x15 (by decide), hfr_19 .x15 (by decide), hfr_18 .x15 (by decide), hfr_17 .x15 (by decide), hval_16]
  have hra_fin : s_22.getReg .x1 = pcOf retIdx := (hcs_22 .x1 (by decide)).trans hra
  rcases step_store4_ret (idx := 449) (r0 := .x13) (r1 := .x14) (r2 := .x15) (r3 := .x16)
    (fun st h => Prog.f_449 st h) (fun st h => Prog.f_450 st h) (fun st h => Prog.f_451 st h)
    (fun st h => Prog.f_452 st h) (fun st h => Prog.f_453 st h)
    hpc_22 hfin_a0 hra_fin hret hdst
    with ⟨s_fin, hr_fin, hpc_fin, hread_fin, hmem_fin, hreg_fin⟩
  refine ⟨s_fin, (hrun_22.thenDo hr_fin).mono (by decide), hpc_fin, ?_, ?_, hcs_22.of_all hreg_fin⟩
  · rw [hread_fin, hfin_a3, hfin_a4, hfin_a5, hval_22]
    exact limb4_add_spec
      (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 (src1 + 8)))
      (s.getMem (BitVec.ofNat 64 (src1 + 16))) (s.getMem (BitVec.ofNat 64 (src1 + 24)))
      (s.getMem (BitVec.ofNat 64 src2)) (s.getMem (BitVec.ofNat 64 (src2 + 8)))
      (s.getMem (BitVec.ofNat 64 (src2 + 16))) (s.getMem (BitVec.ofNat 64 (src2 + 24)))
  · exact (MemEqOutside.of_eq hmem_22 dst (dst + 32)).trans hmem_fin


/-! ## 2. `i256_sub` (indices 454..480, 27 cycles) -/

theorem spec_i256_sub {regions : MemoryRegions} {s : State} {retIdx dst src1 src2 : Nat}
    (hpc : s.pc = pcOf Prog.L_i256_sub)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 src2)
    (hdst : ScratchSlot regions dst)
    (hsrc1 : ScratchSlot regions src1)
    (hsrc2 : ScratchSlot regions src2) :
    ∃ s', RunsWithin regions Prog.image s s' 27 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s src1 - read256Bv s src2 ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  change s.pc = pcOf 454 at hpc

  rcases step_ld (Prog.f_454 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).1)
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).2 false)
    with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (s.getMem (BitVec.ofNat 64 src1)) := by
    rw [ha1, bv64_add_zero] at hrd_1; exact hrd_1 (by decide)
  have hcs_1 : PreservesCalleeSaved s s_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a2_1 : s_1.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_455 s_1 hpc_1) hpc_1
    (by rw [h_a2_1, bv64_add_zero]; exact (hsrc2.acc0).1)
    (by rw [h_a2_1, bv64_add_zero]; exact (hsrc2.acc0).2 false)
    with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x6 = (s.getMem (BitVec.ofNat 64 src2)) := by
    rw [h_a2_1, bv64_add_zero] at hrd_2; rw [hrd_2 (by decide)]; simp only [MachineState.getMem, hm_1]
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hrun_2 := hr_1.thenDo hr_2
  have hcs_2 : PreservesCalleeSaved s s_2 := hcs_1.step hfr_2 (by decide)
  have h_t0_2 : s_2.getReg .x5 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_2 .x5 (by decide), hval_1]
  rcases step_sltu (regions := regions) (Prog.f_456 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (if BitVec.ult (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 src2)) then 1#64 else 0#64)
  have hval_3 : s_3.getReg .x7 = w_3 := by rw [hrd_3 (by decide), h_t0_2, hval_2]
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hrun_3 := hrun_2.thenDo hr_3
  have hcs_3 : PreservesCalleeSaved s s_3 := hcs_2.step hfr_3 (by decide)
  have h_t0_3 : s_3.getReg .x5 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_3 .x5 (by decide), h_t0_2]
  have h_t1_3 : s_3.getReg .x6 = (s.getMem (BitVec.ofNat 64 src2)) := by rw [hfr_3 .x6 (by decide), hval_2]
  rcases step_sub (regions := regions) (Prog.f_457 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := ((s.getMem (BitVec.ofNat 64 src1)) - (s.getMem (BitVec.ofNat 64 src2)))
  have hval_4 : s_4.getReg .x13 = w_4 := by rw [hrd_4 (by decide), h_t0_3, h_t1_3]
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hrun_4 := hrun_3.thenDo hr_4
  have hcs_4 : PreservesCalleeSaved s s_4 := hcs_3.step hfr_4 (by decide)
  have h_a1_4 : s_4.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_458 s_4 hpc_4) hpc_4
    (by rw [h_a1_4, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).1)
    (by rw [h_a1_4, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).2 false)
    with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by
    rw [h_a1_4, bv64_add_off src1 8 _ rfl] at hrd_5; rw [hrd_5 (by decide)]; simp only [MachineState.getMem, hmem_4]
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hrun_5 := hrun_4.thenDo hr_5
  have hcs_5 : PreservesCalleeSaved s s_5 := hcs_4.step hfr_5 (by decide)
  have h_a2_5 : s_5.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_5 .x12 (by decide), hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), h_a2_1]
  rcases step_ld (Prog.f_459 s_5 hpc_5) hpc_5
    (by rw [h_a2_5, bv64_add_off src2 8 _ rfl]; exact (hsrc2.acc8).1)
    (by rw [h_a2_5, bv64_add_off src2 8 _ rfl]; exact (hsrc2.acc8).2 false)
    with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by
    rw [h_a2_5, bv64_add_off src2 8 _ rfl] at hrd_6; rw [hrd_6 (by decide)]; simp only [MachineState.getMem, hmem_5]
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hrun_6 := hrun_5.thenDo hr_6
  have hcs_6 : PreservesCalleeSaved s s_6 := hcs_5.step hfr_6 (by decide)
  have h_t0_6 : s_6.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_6 .x5 (by decide), hval_5]
  rcases step_sltu (regions := regions) (Prog.f_460 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (if BitVec.ult (s.getMem (BitVec.ofNat 64 (src1 + 8))) (s.getMem (BitVec.ofNat 64 (src2 + 8))) then 1#64 else 0#64)
  have hval_7 : s_7.getReg .x29 = w_7 := by rw [hrd_7 (by decide), h_t0_6, hval_6]
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hrun_7 := hrun_6.thenDo hr_7
  have hcs_7 : PreservesCalleeSaved s s_7 := hcs_6.step hfr_7 (by decide)
  have h_t0_7 : s_7.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_7 .x5 (by decide), h_t0_6]
  have h_t1_7 : s_7.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by rw [hfr_7 .x6 (by decide), hval_6]
  rcases step_sub (regions := regions) (Prog.f_461 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 8))) - (s.getMem (BitVec.ofNat 64 (src2 + 8))))
  have hval_8 : s_8.getReg .x28 = w_8 := by rw [hrd_8 (by decide), h_t0_7, h_t1_7]
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hrun_8 := hrun_7.thenDo hr_8
  have hcs_8 : PreservesCalleeSaved s s_8 := hcs_7.step hfr_8 (by decide)
  have h_t2_8 : s_8.getReg .x7 = w_3 := by rw [hfr_8 .x7 (by decide), hfr_7 .x7 (by decide), hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hfr_4 .x7 (by decide), hval_3]
  rcases step_sltu (regions := regions) (Prog.f_462 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (if BitVec.ult w_8 w_3 then 1#64 else 0#64)
  have hval_9 : s_9.getReg .x30 = w_9 := by rw [hrd_9 (by decide), hval_8, h_t2_8]
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hrun_9 := hrun_8.thenDo hr_9
  have hcs_9 : PreservesCalleeSaved s s_9 := hcs_8.step hfr_9 (by decide)
  have h_t3_9 : s_9.getReg .x28 = w_8 := by rw [hfr_9 .x28 (by decide), hval_8]
  have h_t2_9 : s_9.getReg .x7 = w_3 := by rw [hfr_9 .x7 (by decide), h_t2_8]
  rcases step_sub (regions := regions) (Prog.f_463 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (w_8 - w_3)
  have hval_10 : s_10.getReg .x14 = w_10 := by rw [hrd_10 (by decide), h_t3_9, h_t2_9]
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hrun_10 := hrun_9.thenDo hr_10
  have hcs_10 : PreservesCalleeSaved s s_10 := hcs_9.step hfr_10 (by decide)
  have h_t4_10 : s_10.getReg .x29 = w_7 := by rw [hfr_10 .x29 (by decide), hfr_9 .x29 (by decide), hfr_8 .x29 (by decide), hval_7]
  have h_t5_10 : s_10.getReg .x30 = w_9 := by rw [hfr_10 .x30 (by decide), hval_9]
  rcases step_add (regions := regions) (Prog.f_464 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (w_7 + w_9)
  have hval_11 : s_11.getReg .x7 = w_11 := by rw [hrd_11 (by decide), h_t4_10, h_t5_10]
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hrun_11 := hrun_10.thenDo hr_11
  have hcs_11 : PreservesCalleeSaved s s_11 := hcs_10.step hfr_11 (by decide)
  have h_a1_11 : s_11.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), h_a1_4]
  rcases step_ld (Prog.f_465 s_11 hpc_11) hpc_11
    (by rw [h_a1_11, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).1)
    (by rw [h_a1_11, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).2 false)
    with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  have hval_12 : s_12.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by
    rw [h_a1_11, bv64_add_off src1 16 _ rfl] at hrd_12; rw [hrd_12 (by decide)]; simp only [MachineState.getMem, hmem_11]
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hrun_12 := hrun_11.thenDo hr_12
  have hcs_12 : PreservesCalleeSaved s s_12 := hcs_11.step hfr_12 (by decide)
  have h_a2_12 : s_12.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_12 .x12 (by decide), hfr_11 .x12 (by decide), hfr_10 .x12 (by decide), hfr_9 .x12 (by decide), hfr_8 .x12 (by decide), hfr_7 .x12 (by decide), hfr_6 .x12 (by decide), h_a2_5]
  rcases step_ld (Prog.f_466 s_12 hpc_12) hpc_12
    (by rw [h_a2_12, bv64_add_off src2 16 _ rfl]; exact (hsrc2.acc16).1)
    (by rw [h_a2_12, bv64_add_off src2 16 _ rfl]; exact (hsrc2.acc16).2 false)
    with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  have hval_13 : s_13.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src2 + 16))) := by
    rw [h_a2_12, bv64_add_off src2 16 _ rfl] at hrd_13; rw [hrd_13 (by decide)]; simp only [MachineState.getMem, hmem_12]
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hrun_13 := hrun_12.thenDo hr_13
  have hcs_13 : PreservesCalleeSaved s s_13 := hcs_12.step hfr_13 (by decide)
  have h_t0_13 : s_13.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_13 .x5 (by decide), hval_12]
  rcases step_sltu (regions := regions) (Prog.f_467 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (if BitVec.ult (s.getMem (BitVec.ofNat 64 (src1 + 16))) (s.getMem (BitVec.ofNat 64 (src2 + 16))) then 1#64 else 0#64)
  have hval_14 : s_14.getReg .x29 = w_14 := by rw [hrd_14 (by decide), h_t0_13, hval_13]
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have hrun_14 := hrun_13.thenDo hr_14
  have hcs_14 : PreservesCalleeSaved s s_14 := hcs_13.step hfr_14 (by decide)
  have h_t0_14 : s_14.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_14 .x5 (by decide), h_t0_13]
  have h_t1_14 : s_14.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src2 + 16))) := by rw [hfr_14 .x6 (by decide), hval_13]
  rcases step_sub (regions := regions) (Prog.f_468 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 16))) - (s.getMem (BitVec.ofNat 64 (src2 + 16))))
  have hval_15 : s_15.getReg .x28 = w_15 := by rw [hrd_15 (by decide), h_t0_14, h_t1_14]
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have hrun_15 := hrun_14.thenDo hr_15
  have hcs_15 : PreservesCalleeSaved s s_15 := hcs_14.step hfr_15 (by decide)
  have h_t2_15 : s_15.getReg .x7 = w_11 := by rw [hfr_15 .x7 (by decide), hfr_14 .x7 (by decide), hfr_13 .x7 (by decide), hfr_12 .x7 (by decide), hval_11]
  rcases step_sltu (regions := regions) (Prog.f_469 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (if BitVec.ult w_15 w_11 then 1#64 else 0#64)
  have hval_16 : s_16.getReg .x30 = w_16 := by rw [hrd_16 (by decide), hval_15, h_t2_15]
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have hrun_16 := hrun_15.thenDo hr_16
  have hcs_16 : PreservesCalleeSaved s s_16 := hcs_15.step hfr_16 (by decide)
  have h_t3_16 : s_16.getReg .x28 = w_15 := by rw [hfr_16 .x28 (by decide), hval_15]
  have h_t2_16 : s_16.getReg .x7 = w_11 := by rw [hfr_16 .x7 (by decide), h_t2_15]
  rcases step_sub (regions := regions) (Prog.f_470 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (w_15 - w_11)
  have hval_17 : s_17.getReg .x15 = w_17 := by rw [hrd_17 (by decide), h_t3_16, h_t2_16]
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have hrun_17 := hrun_16.thenDo hr_17
  have hcs_17 : PreservesCalleeSaved s s_17 := hcs_16.step hfr_17 (by decide)
  have h_t4_17 : s_17.getReg .x29 = w_14 := by rw [hfr_17 .x29 (by decide), hfr_16 .x29 (by decide), hfr_15 .x29 (by decide), hval_14]
  have h_t5_17 : s_17.getReg .x30 = w_16 := by rw [hfr_17 .x30 (by decide), hval_16]
  rcases step_add (regions := regions) (Prog.f_471 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_14 + w_16)
  have hval_18 : s_18.getReg .x7 = w_18 := by rw [hrd_18 (by decide), h_t4_17, h_t5_17]
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have hrun_18 := hrun_17.thenDo hr_18
  have hcs_18 : PreservesCalleeSaved s s_18 := hcs_17.step hfr_18 (by decide)
  have h_a1_18 : s_18.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_18 .x11 (by decide), hfr_17 .x11 (by decide), hfr_16 .x11 (by decide), hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), h_a1_11]
  rcases step_ld (Prog.f_472 s_18 hpc_18) hpc_18
    (by rw [h_a1_18, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).1)
    (by rw [h_a1_18, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).2 false)
    with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  have hval_19 : s_19.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by
    rw [h_a1_18, bv64_add_off src1 24 _ rfl] at hrd_19; rw [hrd_19 (by decide)]; simp only [MachineState.getMem, hmem_18]
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have hrun_19 := hrun_18.thenDo hr_19
  have hcs_19 : PreservesCalleeSaved s s_19 := hcs_18.step hfr_19 (by decide)
  have h_a2_19 : s_19.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_19 .x12 (by decide), hfr_18 .x12 (by decide), hfr_17 .x12 (by decide), hfr_16 .x12 (by decide), hfr_15 .x12 (by decide), hfr_14 .x12 (by decide), hfr_13 .x12 (by decide), h_a2_12]
  rcases step_ld (Prog.f_473 s_19 hpc_19) hpc_19
    (by rw [h_a2_19, bv64_add_off src2 24 _ rfl]; exact (hsrc2.acc24).1)
    (by rw [h_a2_19, bv64_add_off src2 24 _ rfl]; exact (hsrc2.acc24).2 false)
    with ⟨s_20, hr_20, hpc_20, hm_20, hrd_20, hfr_20⟩
  have hval_20 : s_20.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src2 + 24))) := by
    rw [h_a2_19, bv64_add_off src2 24 _ rfl] at hrd_20; rw [hrd_20 (by decide)]; simp only [MachineState.getMem, hmem_19]
  have hmem_20 : s_20.mem = s.mem := hm_20.trans hmem_19
  have hrun_20 := hrun_19.thenDo hr_20
  have hcs_20 : PreservesCalleeSaved s s_20 := hcs_19.step hfr_20 (by decide)
  have h_t0_20 : s_20.getReg .x5 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by rw [hfr_20 .x5 (by decide), hval_19]
  rcases step_sub (regions := regions) (Prog.f_474 s_20 hpc_20) hpc_20 with ⟨s_21, hr_21, hpc_21, hm_21, hrd_21, hfr_21⟩
  let w_21 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 24))) - (s.getMem (BitVec.ofNat 64 (src2 + 24))))
  have hval_21 : s_21.getReg .x16 = w_21 := by rw [hrd_21 (by decide), h_t0_20, hval_20]
  have hmem_21 : s_21.mem = s.mem := hm_21.trans hmem_20
  have hrun_21 := hrun_20.thenDo hr_21
  have hcs_21 : PreservesCalleeSaved s s_21 := hcs_20.step hfr_21 (by decide)
  have h_t2_21 : s_21.getReg .x7 = w_18 := by rw [hfr_21 .x7 (by decide), hfr_20 .x7 (by decide), hfr_19 .x7 (by decide), hval_18]
  rcases step_sub (regions := regions) (Prog.f_475 s_21 hpc_21) hpc_21 with ⟨s_22, hr_22, hpc_22, hm_22, hrd_22, hfr_22⟩
  let w_22 : Word := (w_21 - w_18)
  have hval_22 : s_22.getReg .x16 = w_22 := by rw [hrd_22 (by decide), hval_21, h_t2_21]
  have hmem_22 : s_22.mem = s.mem := hm_22.trans hmem_21
  have hrun_22 := hrun_21.thenDo hr_22
  have hcs_22 : PreservesCalleeSaved s s_22 := hcs_21.step hfr_22 (by decide)
  have hfin_a0 : s_22.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_22 .x10 (by decide), hfr_21 .x10 (by decide), hfr_20 .x10 (by decide), hfr_19 .x10 (by decide), hfr_18 .x10 (by decide), hfr_17 .x10 (by decide), hfr_16 .x10 (by decide), hfr_15 .x10 (by decide), hfr_14 .x10 (by decide), hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hfr_9 .x10 (by decide), hfr_8 .x10 (by decide), hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have hfin_a3 : s_22.getReg .x13 = w_4 := by rw [hfr_22 .x13 (by decide), hfr_21 .x13 (by decide), hfr_20 .x13 (by decide), hfr_19 .x13 (by decide), hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hval_4]
  have hfin_a4 : s_22.getReg .x14 = w_10 := by rw [hfr_22 .x14 (by decide), hfr_21 .x14 (by decide), hfr_20 .x14 (by decide), hfr_19 .x14 (by decide), hfr_18 .x14 (by decide), hfr_17 .x14 (by decide), hfr_16 .x14 (by decide), hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hval_10]
  have hfin_a5 : s_22.getReg .x15 = w_17 := by rw [hfr_22 .x15 (by decide), hfr_21 .x15 (by decide), hfr_20 .x15 (by decide), hfr_19 .x15 (by decide), hfr_18 .x15 (by decide), hval_17]
  have hra_fin : s_22.getReg .x1 = pcOf retIdx := (hcs_22 .x1 (by decide)).trans hra
  rcases step_store4_ret (idx := 476) (r0 := .x13) (r1 := .x14) (r2 := .x15) (r3 := .x16)
    (fun st h => Prog.f_476 st h) (fun st h => Prog.f_477 st h) (fun st h => Prog.f_478 st h)
    (fun st h => Prog.f_479 st h) (fun st h => Prog.f_480 st h)
    hpc_22 hfin_a0 hra_fin hret hdst
    with ⟨s_fin, hr_fin, hpc_fin, hread_fin, hmem_fin, hreg_fin⟩
  refine ⟨s_fin, (hrun_22.thenDo hr_fin).mono (by decide), hpc_fin, ?_, ?_, hcs_22.of_all hreg_fin⟩
  · rw [hread_fin, hfin_a3, hfin_a4, hfin_a5, hval_22]
    exact limb4_sub_spec
      (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 (src1 + 8)))
      (s.getMem (BitVec.ofNat 64 (src1 + 16))) (s.getMem (BitVec.ofNat 64 (src1 + 24)))
      (s.getMem (BitVec.ofNat 64 src2)) (s.getMem (BitVec.ofNat 64 (src2 + 8)))
      (s.getMem (BitVec.ofNat 64 (src2 + 16))) (s.getMem (BitVec.ofNat 64 (src2 + 24)))
  · exact (MemEqOutside.of_eq hmem_22 dst (dst + 32)).trans hmem_fin


/-! ## 3. `i256_neg` (indices 481..503, 23 cycles) -/

theorem spec_i256_neg {regions : MemoryRegions} {s : State} {retIdx dst src1 : Nat}
    (hpc : s.pc = pcOf Prog.L_i256_neg)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (hdst : ScratchSlot regions dst)
    (hsrc1 : ScratchSlot regions src1) :
    ∃ s', RunsWithin regions Prog.image s s' 23 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = -read256Bv s src1 ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  change s.pc = pcOf 481 at hpc

  rcases step_ld (Prog.f_481 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).1)
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).2 false)
    with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x6 = (s.getMem (BitVec.ofNat 64 src1)) := by
    rw [ha1, bv64_add_zero] at hrd_1; exact hrd_1 (by decide)
  have hcs_1 : PreservesCalleeSaved s s_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  rcases step_sltu (regions := regions) (Prog.f_482 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (if BitVec.ult 0#64 (s.getMem (BitVec.ofNat 64 src1)) then 1#64 else 0#64)
  have hval_2 : s_2.getReg .x7 = w_2 := by rw [hrd_2 (by decide), getReg_x0, hval_1]
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hrun_2 := hr_1.thenDo hr_2
  have hcs_2 : PreservesCalleeSaved s s_2 := hcs_1.step hfr_2 (by decide)
  have h_t1_2 : s_2.getReg .x6 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_2 .x6 (by decide), hval_1]
  rcases step_sub (regions := regions) (Prog.f_483 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (0#64 - (s.getMem (BitVec.ofNat 64 src1)))
  have hval_3 : s_3.getReg .x13 = w_3 := by rw [hrd_3 (by decide), getReg_x0, h_t1_2]
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hrun_3 := hrun_2.thenDo hr_3
  have hcs_3 : PreservesCalleeSaved s s_3 := hcs_2.step hfr_3 (by decide)
  have h_a1_3 : s_3.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_484 s_3 hpc_3) hpc_3
    (by rw [h_a1_3, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).1)
    (by rw [h_a1_3, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).2 false)
    with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  have hval_4 : s_4.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by
    rw [h_a1_3, bv64_add_off src1 8 _ rfl] at hrd_4; rw [hrd_4 (by decide)]; simp only [MachineState.getMem, hmem_3]
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hrun_4 := hrun_3.thenDo hr_4
  have hcs_4 : PreservesCalleeSaved s s_4 := hcs_3.step hfr_4 (by decide)
  rcases step_sltu (regions := regions) (Prog.f_485 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (if BitVec.ult 0#64 (s.getMem (BitVec.ofNat 64 (src1 + 8))) then 1#64 else 0#64)
  have hval_5 : s_5.getReg .x29 = w_5 := by rw [hrd_5 (by decide), getReg_x0, hval_4]
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hrun_5 := hrun_4.thenDo hr_5
  have hcs_5 : PreservesCalleeSaved s s_5 := hcs_4.step hfr_5 (by decide)
  have h_t1_5 : s_5.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_5 .x6 (by decide), hval_4]
  rcases step_sub (regions := regions) (Prog.f_486 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (0#64 - (s.getMem (BitVec.ofNat 64 (src1 + 8))))
  have hval_6 : s_6.getReg .x28 = w_6 := by rw [hrd_6 (by decide), getReg_x0, h_t1_5]
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hrun_6 := hrun_5.thenDo hr_6
  have hcs_6 : PreservesCalleeSaved s s_6 := hcs_5.step hfr_6 (by decide)
  have h_t2_6 : s_6.getReg .x7 = w_2 := by rw [hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hfr_4 .x7 (by decide), hfr_3 .x7 (by decide), hval_2]
  rcases step_sltu (regions := regions) (Prog.f_487 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (if BitVec.ult w_6 w_2 then 1#64 else 0#64)
  have hval_7 : s_7.getReg .x30 = w_7 := by rw [hrd_7 (by decide), hval_6, h_t2_6]
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hrun_7 := hrun_6.thenDo hr_7
  have hcs_7 : PreservesCalleeSaved s s_7 := hcs_6.step hfr_7 (by decide)
  have h_t3_7 : s_7.getReg .x28 = w_6 := by rw [hfr_7 .x28 (by decide), hval_6]
  have h_t2_7 : s_7.getReg .x7 = w_2 := by rw [hfr_7 .x7 (by decide), h_t2_6]
  rcases step_sub (regions := regions) (Prog.f_488 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (w_6 - w_2)
  have hval_8 : s_8.getReg .x14 = w_8 := by rw [hrd_8 (by decide), h_t3_7, h_t2_7]
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hrun_8 := hrun_7.thenDo hr_8
  have hcs_8 : PreservesCalleeSaved s s_8 := hcs_7.step hfr_8 (by decide)
  have h_t4_8 : s_8.getReg .x29 = w_5 := by rw [hfr_8 .x29 (by decide), hfr_7 .x29 (by decide), hfr_6 .x29 (by decide), hval_5]
  have h_t5_8 : s_8.getReg .x30 = w_7 := by rw [hfr_8 .x30 (by decide), hval_7]
  rcases step_add (regions := regions) (Prog.f_489 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_5 + w_7)
  have hval_9 : s_9.getReg .x7 = w_9 := by rw [hrd_9 (by decide), h_t4_8, h_t5_8]
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hrun_9 := hrun_8.thenDo hr_9
  have hcs_9 : PreservesCalleeSaved s s_9 := hcs_8.step hfr_9 (by decide)
  have h_a1_9 : s_9.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), h_a1_3]
  rcases step_ld (Prog.f_490 s_9 hpc_9) hpc_9
    (by rw [h_a1_9, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).1)
    (by rw [h_a1_9, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).2 false)
    with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  have hval_10 : s_10.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by
    rw [h_a1_9, bv64_add_off src1 16 _ rfl] at hrd_10; rw [hrd_10 (by decide)]; simp only [MachineState.getMem, hmem_9]
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hrun_10 := hrun_9.thenDo hr_10
  have hcs_10 : PreservesCalleeSaved s s_10 := hcs_9.step hfr_10 (by decide)
  rcases step_sltu (regions := regions) (Prog.f_491 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (if BitVec.ult 0#64 (s.getMem (BitVec.ofNat 64 (src1 + 16))) then 1#64 else 0#64)
  have hval_11 : s_11.getReg .x29 = w_11 := by rw [hrd_11 (by decide), getReg_x0, hval_10]
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hrun_11 := hrun_10.thenDo hr_11
  have hcs_11 : PreservesCalleeSaved s s_11 := hcs_10.step hfr_11 (by decide)
  have h_t1_11 : s_11.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_11 .x6 (by decide), hval_10]
  rcases step_sub (regions := regions) (Prog.f_492 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (0#64 - (s.getMem (BitVec.ofNat 64 (src1 + 16))))
  have hval_12 : s_12.getReg .x28 = w_12 := by rw [hrd_12 (by decide), getReg_x0, h_t1_11]
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hrun_12 := hrun_11.thenDo hr_12
  have hcs_12 : PreservesCalleeSaved s s_12 := hcs_11.step hfr_12 (by decide)
  have h_t2_12 : s_12.getReg .x7 = w_9 := by rw [hfr_12 .x7 (by decide), hfr_11 .x7 (by decide), hfr_10 .x7 (by decide), hval_9]
  rcases step_sltu (regions := regions) (Prog.f_493 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (if BitVec.ult w_12 w_9 then 1#64 else 0#64)
  have hval_13 : s_13.getReg .x30 = w_13 := by rw [hrd_13 (by decide), hval_12, h_t2_12]
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hrun_13 := hrun_12.thenDo hr_13
  have hcs_13 : PreservesCalleeSaved s s_13 := hcs_12.step hfr_13 (by decide)
  have h_t3_13 : s_13.getReg .x28 = w_12 := by rw [hfr_13 .x28 (by decide), hval_12]
  have h_t2_13 : s_13.getReg .x7 = w_9 := by rw [hfr_13 .x7 (by decide), h_t2_12]
  rcases step_sub (regions := regions) (Prog.f_494 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (w_12 - w_9)
  have hval_14 : s_14.getReg .x15 = w_14 := by rw [hrd_14 (by decide), h_t3_13, h_t2_13]
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have hrun_14 := hrun_13.thenDo hr_14
  have hcs_14 : PreservesCalleeSaved s s_14 := hcs_13.step hfr_14 (by decide)
  have h_t4_14 : s_14.getReg .x29 = w_11 := by rw [hfr_14 .x29 (by decide), hfr_13 .x29 (by decide), hfr_12 .x29 (by decide), hval_11]
  have h_t5_14 : s_14.getReg .x30 = w_13 := by rw [hfr_14 .x30 (by decide), hval_13]
  rcases step_add (regions := regions) (Prog.f_495 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_11 + w_13)
  have hval_15 : s_15.getReg .x7 = w_15 := by rw [hrd_15 (by decide), h_t4_14, h_t5_14]
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have hrun_15 := hrun_14.thenDo hr_15
  have hcs_15 : PreservesCalleeSaved s s_15 := hcs_14.step hfr_15 (by decide)
  have h_a1_15 : s_15.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), h_a1_9]
  rcases step_ld (Prog.f_496 s_15 hpc_15) hpc_15
    (by rw [h_a1_15, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).1)
    (by rw [h_a1_15, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).2 false)
    with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  have hval_16 : s_16.getReg .x6 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by
    rw [h_a1_15, bv64_add_off src1 24 _ rfl] at hrd_16; rw [hrd_16 (by decide)]; simp only [MachineState.getMem, hmem_15]
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have hrun_16 := hrun_15.thenDo hr_16
  have hcs_16 : PreservesCalleeSaved s s_16 := hcs_15.step hfr_16 (by decide)
  rcases step_sub (regions := regions) (Prog.f_497 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (0#64 - (s.getMem (BitVec.ofNat 64 (src1 + 24))))
  have hval_17 : s_17.getReg .x16 = w_17 := by rw [hrd_17 (by decide), getReg_x0, hval_16]
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have hrun_17 := hrun_16.thenDo hr_17
  have hcs_17 : PreservesCalleeSaved s s_17 := hcs_16.step hfr_17 (by decide)
  have h_t2_17 : s_17.getReg .x7 = w_15 := by rw [hfr_17 .x7 (by decide), hfr_16 .x7 (by decide), hval_15]
  rcases step_sub (regions := regions) (Prog.f_498 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_17 - w_15)
  have hval_18 : s_18.getReg .x16 = w_18 := by rw [hrd_18 (by decide), hval_17, h_t2_17]
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have hrun_18 := hrun_17.thenDo hr_18
  have hcs_18 : PreservesCalleeSaved s s_18 := hcs_17.step hfr_18 (by decide)
  have hfin_a0 : s_18.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_18 .x10 (by decide), hfr_17 .x10 (by decide), hfr_16 .x10 (by decide), hfr_15 .x10 (by decide), hfr_14 .x10 (by decide), hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hfr_9 .x10 (by decide), hfr_8 .x10 (by decide), hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have hfin_a3 : s_18.getReg .x13 = w_3 := by rw [hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hval_3]
  have hfin_a4 : s_18.getReg .x14 = w_8 := by rw [hfr_18 .x14 (by decide), hfr_17 .x14 (by decide), hfr_16 .x14 (by decide), hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hval_8]
  have hfin_a5 : s_18.getReg .x15 = w_14 := by rw [hfr_18 .x15 (by decide), hfr_17 .x15 (by decide), hfr_16 .x15 (by decide), hfr_15 .x15 (by decide), hval_14]
  have hra_fin : s_18.getReg .x1 = pcOf retIdx := (hcs_18 .x1 (by decide)).trans hra
  rcases step_store4_ret (idx := 499) (r0 := .x13) (r1 := .x14) (r2 := .x15) (r3 := .x16)
    (fun st h => Prog.f_499 st h) (fun st h => Prog.f_500 st h) (fun st h => Prog.f_501 st h)
    (fun st h => Prog.f_502 st h) (fun st h => Prog.f_503 st h)
    hpc_18 hfin_a0 hra_fin hret hdst
    with ⟨s_fin, hr_fin, hpc_fin, hread_fin, hmem_fin, hreg_fin⟩
  refine ⟨s_fin, (hrun_18.thenDo hr_fin).mono (by decide), hpc_fin, ?_, ?_, hcs_18.of_all hreg_fin⟩
  · rw [hread_fin, hfin_a3, hfin_a4, hfin_a5, hval_18]
    exact limb4_neg_spec
      (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 (src1 + 8)))
      (s.getMem (BitVec.ofNat 64 (src1 + 16))) (s.getMem (BitVec.ofNat 64 (src1 + 24)))
  · exact (MemEqOutside.of_eq hmem_18 dst (dst + 32)).trans hmem_fin


/-! ## 4. `i256_lt_u` (indices 504..522, ≤ 19 cycles) -/

private theorem step_lt_limb {regions : MemoryRegions} {s : State}
    {idx nextIdx retIdx src1 src2 off : Nat} {imm : BitVec 12} {boff : BitVec 13}
    (hf0 : ∀ st, st.pc = pcOf idx → fetch Prog.image st = some (.base (.LD .x5 .x11 imm)))
    (hf1 : ∀ st, st.pc = pcOf (idx + 1) → fetch Prog.image st = some (.base (.LD .x6 .x12 imm)))
    (hf2 : ∀ st, st.pc = pcOf (idx + 2) → fetch Prog.image st = some (.base (.BEQ .x5 .x6 boff)))
    (hf3 : ∀ st, st.pc = pcOf (idx + 3) → fetch Prog.image st = some (.base (.SLTU .x10 .x5 .x6)))
    (hf4 : ∀ st, st.pc = pcOf (idx + 4) → fetch Prog.image st = some (.base (.JALR .x0 .x1 0#12)))
    (himm : signExtend12 imm = BitVec.ofNat 64 off)
    (htgt : pcOf (idx + 2) + signExtend13 boff = pcOf nextIdx)
    (hpc : s.pc = pcOf idx)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 src2)
    (hacc1 : accessValid (BitVec.ofNat 64 (src1 + off)) 8 = true ∧
      regions.permits Prog.image (BitVec.ofNat 64 (src1 + off)).toNat 8 false = true)
    (hacc2 : accessValid (BitVec.ofNat 64 (src2 + off)) 8 = true ∧
      regions.permits Prog.image (BitVec.ofNat 64 (src2 + off)).toNat 8 false = true) :
    let x := s.getMem (BitVec.ofNat 64 (src1 + off))
    let y := s.getMem (BitVec.ofNat 64 (src2 + off))
    (x = y → ∃ s', RunsWithin regions Prog.image s s' 3 ∧ s'.pc = pcOf nextIdx ∧
      s'.mem = s.mem ∧ s'.getReg .x1 = pcOf retIdx ∧
      s'.getReg .x11 = BitVec.ofNat 64 src1 ∧ s'.getReg .x12 = BitVec.ofNat 64 src2 ∧
      PreservesCalleeSaved s s') ∧
    (x ≠ y → ∃ s', RunsWithin regions Prog.image s s' 5 ∧ s'.pc = pcOf retIdx ∧
      s'.mem = s.mem ∧ s'.getReg .x10 = (if BitVec.ult x y then 1#64 else 0#64) ∧
      PreservesCalleeSaved s s') := by
  intro x y
  rcases step_ld (hf0 s hpc) hpc (by rw [ha1, bv64_add_off src1 off imm himm]; exact hacc1.1)
    (by rw [ha1, bv64_add_off src1 off imm himm]; exact hacc1.2)
    with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hx1 : s1.getReg .x5 = x := by rw [hrd1 (by decide), ha1, bv64_add_off src1 off imm himm]
  have ha2_1 : s1.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr1 .x12 (by decide), ha2]
  have ha1_1 : s1.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr1 .x11 (by decide), ha1]
  have hcs1 : PreservesCalleeSaved s s1 := (PreservesCalleeSaved.refl s).step hfr1 (by decide)
  rcases step_ld (hf1 s1 hpc1) hpc1 (by rw [ha2_1, bv64_add_off src2 off imm himm]; exact hacc2.1)
    (by rw [ha2_1, bv64_add_off src2 off imm himm]; exact hacc2.2)
    with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hy2 : s2.getReg .x6 = y := by
    rw [hrd2 (by decide), ha2_1, bv64_add_off src2 off imm himm]; simp only [MachineState.getMem, hm1]; rfl
  have hx2 : s2.getReg .x5 = x := by rw [hfr2 .x5 (by decide), hx1]
  have ha1_2 : s2.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr2 .x11 (by decide), ha1_1]
  have ha2_2 : s2.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr2 .x12 (by decide), ha2_1]
  have hcs2 : PreservesCalleeSaved s s2 := hcs1.step hfr2 (by decide)
  have hra2 : s2.getReg .x1 = pcOf retIdx := (hcs2 .x1 (by decide)).trans hra
  have hm12 : s2.mem = s.mem := hm2.trans hm1
  constructor
  · intro heq
    rcases step_beq_true (regions := regions) (hf2 s2 hpc2) hpc2 (by rw [hx2, hy2, heq]) htgt
      with ⟨s3, hr3, hpc3, hm3, hreg3⟩
    exact ⟨s3, (hr1.thenDo hr2).thenDo hr3, hpc3, hm3.trans hm12,
      by rw [hreg3, hra2], by rw [hreg3, ha1_2], by rw [hreg3, ha2_2], hcs2.of_all hreg3⟩
  · intro hne
    rcases step_beq_false (regions := regions) (hf2 s2 hpc2) hpc2 (by rw [hx2, hy2]; exact hne)
      with ⟨s3, hr3, hpc3, hm3, hreg3⟩
    rcases step_sltu (regions := regions) (hf3 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have ha0_4 : s4.getReg .x10 = (if BitVec.ult x y then 1#64 else 0#64) := by
      rw [hrd4 (by decide), hreg3, hreg3, hx2, hy2]
    have hcs4 : PreservesCalleeSaved s s4 := (hcs2.of_all hreg3).step hfr4 (by decide)
    have hra4 : s4.getReg .x1 = pcOf retIdx := (hcs4 .x1 (by decide)).trans hra
    rcases step_jalr_ret (regions := regions) (hf4 s4 hpc4) hpc4 hra4 hret with ⟨s5, hr5, hpc5, hm5, hreg5⟩
    exact ⟨s5, (((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5, hpc5,
      hm5.trans (hm4.trans (hm3.trans hm12)), by rw [hreg5, ha0_4], hcs4.of_all hreg5⟩

theorem spec_i256_lt_u {regions : MemoryRegions} {s : State} {retIdx src1 src2 : Nat}
    (hpc : s.pc = pcOf Prog.L_i256_lt_u)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 src2)
    (hsrc1 : ScratchSlot regions src1)
    (hsrc2 : ScratchSlot regions src2) :
    ∃ s', RunsWithin regions Prog.image s s' 19 ∧
      s'.pc = pcOf retIdx ∧
      s'.mem = s.mem ∧
      s'.getReg .x10 = (if read256Nat s src1 < read256Nat s src2 then 1#64 else 0#64) ∧
      PreservesCalleeSaved s s' := by
  change s.pc = pcOf 504 at hpc
  set x0 := s.getMem (BitVec.ofNat 64 src1)
  set x1 := s.getMem (BitVec.ofNat 64 (src1 + 8))
  set x2 := s.getMem (BitVec.ofNat 64 (src1 + 16))
  set x3 := s.getMem (BitVec.ofNat 64 (src1 + 24))
  set y0 := s.getMem (BitVec.ofNat 64 src2)
  set y1 := s.getMem (BitVec.ofNat 64 (src2 + 8))
  set y2 := s.getMem (BitVec.ofNat 64 (src2 + 16))
  set y3 := s.getMem (BitVec.ofNat 64 (src2 + 24))
  have hiff := limb4_lt_u_spec x0 x1 x2 x3 y0 y1 y2 y3
  have hpack1 : read256Nat s src1 = pack4 x0 x1 x2 x3 := rfl
  have hpack2 : read256Nat s src2 = pack4 y0 y1 y2 y3 := rfl
  rw [hpack1, hpack2]
  have hL3 := step_lt_limb (idx := 504) (nextIdx := 509) (off := 24) (imm := 24#12)
    (fun st h => Prog.f_504 st h) (fun st h => Prog.f_505 st h) (fun st h => Prog.f_506 st h)
    (fun st h => Prog.f_507 st h) (fun st h => Prog.f_508 st h) rfl (by decide)
    hpc hra hret ha1 ha2 ⟨(hsrc1.acc24).1, (hsrc1.acc24).2 false⟩ ⟨(hsrc2.acc24).1, (hsrc2.acc24).2 false⟩
  by_cases h3 : x3 = y3
  · rcases hL3.1 h3 with ⟨s1, hr1, hpc1, hm1, hra1, ha1_1, ha2_1, hcs1⟩
    have hL2 := step_lt_limb (idx := 509) (nextIdx := 514) (off := 16) (imm := 16#12)
      (fun st h => Prog.f_509 st h) (fun st h => Prog.f_510 st h) (fun st h => Prog.f_511 st h)
      (fun st h => Prog.f_512 st h) (fun st h => Prog.f_513 st h) rfl (by decide)
      hpc1 hra1 hret ha1_1 ha2_1 ⟨(hsrc1.acc16).1, (hsrc1.acc16).2 false⟩ ⟨(hsrc2.acc16).1, (hsrc2.acc16).2 false⟩
    have hx2_eq : s1.getMem (BitVec.ofNat 64 (src1 + 16)) = x2 := by simp only [MachineState.getMem, hm1]; rfl
    have hy2_eq : s1.getMem (BitVec.ofNat 64 (src2 + 16)) = y2 := by simp only [MachineState.getMem, hm1]; rfl
    rw [hx2_eq, hy2_eq] at hL2
    by_cases h2 : x2 = y2
    · rcases hL2.1 h2 with ⟨s2, hr2, hpc2, hm2, hra2, ha1_2, ha2_2, hcs2⟩
      have hm20 : s2.mem = s.mem := hm2.trans hm1
      have hL1 := step_lt_limb (idx := 514) (nextIdx := 519) (off := 8) (imm := 8#12)
        (fun st h => Prog.f_514 st h) (fun st h => Prog.f_515 st h) (fun st h => Prog.f_516 st h)
        (fun st h => Prog.f_517 st h) (fun st h => Prog.f_518 st h) rfl (by decide)
        hpc2 hra2 hret ha1_2 ha2_2 ⟨(hsrc1.acc8).1, (hsrc1.acc8).2 false⟩ ⟨(hsrc2.acc8).1, (hsrc2.acc8).2 false⟩
      have hx1_eq : s2.getMem (BitVec.ofNat 64 (src1 + 8)) = x1 := by simp only [MachineState.getMem, hm20]; rfl
      have hy1_eq : s2.getMem (BitVec.ofNat 64 (src2 + 8)) = y1 := by simp only [MachineState.getMem, hm20]; rfl
      rw [hx1_eq, hy1_eq] at hL1
      by_cases h1 : x1 = y1
      · rcases hL1.1 h1 with ⟨s3, hr3, hpc3, hm3, hra3, ha1_3, ha2_3, hcs3⟩
        have hm30 : s3.mem = s.mem := hm3.trans hm20
        rcases step_ld (Prog.f_519 _ hpc3) hpc3 (by rw [ha1_3, bv64_add_zero]; exact (hsrc1.acc0).1)
          (by rw [ha1_3, bv64_add_zero]; exact (hsrc1.acc0).2 false)
          with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
        have hx0_4 : s4.getReg .x5 = x0 := by
          rw [hrd4 (by decide), ha1_3, bv64_add_zero]; simp only [MachineState.getMem, hm30]; rfl
        have ha2_4 : s4.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr4 .x12 (by decide), ha2_3]
        have hcs4 : PreservesCalleeSaved s3 s4 := (PreservesCalleeSaved.refl s3).step hfr4 (by decide)
        rcases step_ld (Prog.f_520 _ hpc4) hpc4 (by rw [ha2_4, bv64_add_zero]; exact (hsrc2.acc0).1)
          (by rw [ha2_4, bv64_add_zero]; exact (hsrc2.acc0).2 false)
          with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
        have hy0_5 : s5.getReg .x6 = y0 := by
          rw [hrd5 (by decide), ha2_4, bv64_add_zero]; simp only [MachineState.getMem, hm4, hm30]; rfl
        have hx0_5 : s5.getReg .x5 = x0 := by rw [hfr5 .x5 (by decide), hx0_4]
        have hcs5 : PreservesCalleeSaved s3 s5 := hcs4.step hfr5 (by decide)
        rcases step_sltu (regions := regions) (Prog.f_521 _ hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
        have ha0_6 : s6.getReg .x10 = (if BitVec.ult x0 y0 then 1#64 else 0#64) := by
          rw [hrd6 (by decide), hx0_5, hy0_5]
        have hcs6 : PreservesCalleeSaved s3 s6 := hcs5.step hfr6 (by decide)
        have hra6 : s6.getReg .x1 = pcOf retIdx := (hcs6 .x1 (by decide)).trans hra3
        rcases step_jalr_ret (regions := regions) (Prog.f_522 _ hpc6) hpc6 hra6 hret with ⟨s7, hr7, hpc7, hm7, hreg7⟩
        refine ⟨s7, ((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo hr7).mono (by decide),
          hpc7, hm7.trans (hm6.trans (hm5.trans (hm4.trans hm30))), ?_,
          ((hcs1.trans hcs2).trans hcs3).trans (hcs6.of_all hreg7)⟩
        have hc : (BitVec.ult x0 y0 = true) ↔ (pack4 x0 x1 x2 x3 < pack4 y0 y1 y2 y3) := by
          rw [hiff]; simp [BitVec.ult, h3, h2, h1]
        rw [hreg7, ha0_6]; simp [hc]
      · rcases hL1.2 h1 with ⟨s3, hr3, hpc3, hm3, ha0_3, hcs3⟩
        refine ⟨s3, ((hr1.thenDo hr2).thenDo hr3).mono (by decide), hpc3, hm3.trans hm20, ?_,
          (hcs1.trans hcs2).trans hcs3⟩
        have hc : (BitVec.ult x1 y1 = true) ↔ (pack4 x0 x1 x2 x3 < pack4 y0 y1 y2 y3) := by
          rw [hiff]; simp [BitVec.ult, h3, h2, h1]
        rw [ha0_3]; simp [hc]
    · rcases hL2.2 h2 with ⟨s2, hr2, hpc2, hm2, ha0_2, hcs2⟩
      refine ⟨s2, (hr1.thenDo hr2).mono (by decide), hpc2, hm2.trans hm1, ?_, hcs1.trans hcs2⟩
      have hc : (BitVec.ult x2 y2 = true) ↔ (pack4 x0 x1 x2 x3 < pack4 y0 y1 y2 y3) := by
        rw [hiff]; simp [BitVec.ult, h3, h2]
      rw [ha0_2]; simp [hc]
  · rcases hL3.2 h3 with ⟨s1, hr1, hpc1, hm1, ha0_1, hcs1⟩
    refine ⟨s1, hr1.mono (by decide), hpc1, hm1, ?_, hcs1⟩
    have hc : (BitVec.ult x3 y3 = true) ↔ (pack4 x0 x1 x2 x3 < pack4 y0 y1 y2 y3) := by
      rw [hiff]; simp [BitVec.ult, h3]
    rw [ha0_1]; exact if_congr hc rfl rfl


/-! ## 5. `i256_mul` (indices 523..594, 88 cycles) -/

theorem spec_i256_mul {regions : MemoryRegions} {s : State} {retIdx dst src1 src2 : Nat}
    (hpc : s.pc = pcOf Prog.L_i256_mul)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 src2)
    (hdst : ScratchSlot regions dst)
    (hsrc1 : ScratchSlot regions src1)
    (hsrc2 : ScratchSlot regions src2) :
    ∃ s', RunsWithin regions Prog.image s s' 88 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s src1 * read256Bv s src2 ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  change s.pc = pcOf 523 at hpc

  rcases step_ld (Prog.f_523 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).1)
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).2 false)
    with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by
    rw [ha1, bv64_add_zero] at hrd_1; exact hrd_1 (by decide)
  have hcs_1 : PreservesCalleeSaved s s_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a1_1 : s_1.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_524 s_1 hpc_1) hpc_1
    (by rw [h_a1_1, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).1)
    (by rw [h_a1_1, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).2 false)
    with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x14 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by
    rw [h_a1_1, bv64_add_off src1 8 _ rfl] at hrd_2; rw [hrd_2 (by decide)]; simp only [MachineState.getMem, hm_1]
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hrun_2 := hr_1.thenDo hr_2
  have hcs_2 : PreservesCalleeSaved s s_2 := hcs_1.step hfr_2 (by decide)
  have h_a1_2 : s_2.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_2 .x11 (by decide), h_a1_1]
  rcases step_ld (Prog.f_525 s_2 hpc_2) hpc_2
    (by rw [h_a1_2, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).1)
    (by rw [h_a1_2, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).2 false)
    with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x15 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by
    rw [h_a1_2, bv64_add_off src1 16 _ rfl] at hrd_3; rw [hrd_3 (by decide)]; simp only [MachineState.getMem, hmem_2]
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hrun_3 := hrun_2.thenDo hr_3
  have hcs_3 : PreservesCalleeSaved s s_3 := hcs_2.step hfr_3 (by decide)
  have h_a1_3 : s_3.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_3 .x11 (by decide), h_a1_2]
  rcases step_ld (Prog.f_526 s_3 hpc_3) hpc_3
    (by rw [h_a1_3, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).1)
    (by rw [h_a1_3, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).2 false)
    with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  have hval_4 : s_4.getReg .x16 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by
    rw [h_a1_3, bv64_add_off src1 24 _ rfl] at hrd_4; rw [hrd_4 (by decide)]; simp only [MachineState.getMem, hmem_3]
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hrun_4 := hrun_3.thenDo hr_4
  have hcs_4 : PreservesCalleeSaved s s_4 := hcs_3.step hfr_4 (by decide)
  have h_a2_4 : s_4.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), hfr_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_527 s_4 hpc_4) hpc_4
    (by rw [h_a2_4, bv64_add_zero]; exact (hsrc2.acc0).1)
    (by rw [h_a2_4, bv64_add_zero]; exact (hsrc2.acc0).2 false)
    with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by
    rw [h_a2_4, bv64_add_zero] at hrd_5; rw [hrd_5 (by decide)]; simp only [MachineState.getMem, hmem_4]
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hrun_5 := hrun_4.thenDo hr_5
  have hcs_5 : PreservesCalleeSaved s s_5 := hcs_4.step hfr_5 (by decide)
  have h_a3_5 : s_5.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hval_1]
  rcases step_mul (regions := regions) (Prog.f_528 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := ((s.getMem (BitVec.ofNat 64 src1)) * (s.getMem (BitVec.ofNat 64 src2)))
  have hval_6 : s_6.getReg .x5 = w_6 := by rw [hrd_6 (by decide), h_a3_5, hval_5]
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hrun_6 := hrun_5.thenDo hr_6
  have hcs_6 : PreservesCalleeSaved s s_6 := hcs_5.step hfr_6 (by decide)
  have h_a3_6 : s_6.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_6 .x13 (by decide), h_a3_5]
  have h_t4_6 : s_6.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by rw [hfr_6 .x29 (by decide), hval_5]
  rcases step_mulhu (regions := regions) (Prog.f_529 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (rv64_mulhu (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 src2)))
  have hval_7 : s_7.getReg .x6 = w_7 := by rw [hrd_7 (by decide), h_a3_6, h_t4_6]
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hrun_7 := hrun_6.thenDo hr_7
  have hcs_7 : PreservesCalleeSaved s s_7 := hcs_6.step hfr_7 (by decide)
  rcases step_addi (regions := regions) (Prog.f_530 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  have hval_8 : s_8.getReg .x7 = 0#64 := by rw [hrd_8 (by decide), getReg_x0]; rfl
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hrun_8 := hrun_7.thenDo hr_8
  have hcs_8 : PreservesCalleeSaved s s_8 := hcs_7.step hfr_8 (by decide)
  rcases step_addi (regions := regions) (Prog.f_531 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  have hval_9 : s_9.getReg .x28 = 0#64 := by rw [hrd_9 (by decide), getReg_x0]; rfl
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hrun_9 := hrun_8.thenDo hr_9
  have hcs_9 : PreservesCalleeSaved s s_9 := hcs_8.step hfr_9 (by decide)
  have h_a4_9 : s_9.getReg .x14 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hval_2]
  have h_t4_9 : s_9.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by rw [hfr_9 .x29 (by decide), hfr_8 .x29 (by decide), hfr_7 .x29 (by decide), h_t4_6]
  rcases step_mul (regions := regions) (Prog.f_532 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 8))) * (s.getMem (BitVec.ofNat 64 src2)))
  have hval_10 : s_10.getReg .x30 = w_10 := by rw [hrd_10 (by decide), h_a4_9, h_t4_9]
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hrun_10 := hrun_9.thenDo hr_10
  have hcs_10 : PreservesCalleeSaved s s_10 := hcs_9.step hfr_10 (by decide)
  have h_a4_10 : s_10.getReg .x14 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_10 .x14 (by decide), h_a4_9]
  have h_t4_10 : s_10.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by rw [hfr_10 .x29 (by decide), h_t4_9]
  rcases step_mulhu (regions := regions) (Prog.f_533 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (rv64_mulhu (s.getMem (BitVec.ofNat 64 (src1 + 8))) (s.getMem (BitVec.ofNat 64 src2)))
  have hval_11 : s_11.getReg .x31 = w_11 := by rw [hrd_11 (by decide), h_a4_10, h_t4_10]
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hrun_11 := hrun_10.thenDo hr_11
  have hcs_11 : PreservesCalleeSaved s s_11 := hcs_10.step hfr_11 (by decide)
  have h_t1_11 : s_11.getReg .x6 = w_7 := by rw [hfr_11 .x6 (by decide), hfr_10 .x6 (by decide), hfr_9 .x6 (by decide), hfr_8 .x6 (by decide), hval_7]
  have h_t5_11 : s_11.getReg .x30 = w_10 := by rw [hfr_11 .x30 (by decide), hval_10]
  rcases step_add (regions := regions) (Prog.f_534 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_7 + w_10)
  have hval_12 : s_12.getReg .x6 = w_12 := by rw [hrd_12 (by decide), h_t1_11, h_t5_11]
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hrun_12 := hrun_11.thenDo hr_12
  have hcs_12 : PreservesCalleeSaved s s_12 := hcs_11.step hfr_12 (by decide)
  have h_t5_12 : s_12.getReg .x30 = w_10 := by rw [hfr_12 .x30 (by decide), h_t5_11]
  rcases step_sltu (regions := regions) (Prog.f_535 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (if BitVec.ult w_12 w_10 then 1#64 else 0#64)
  have hval_13 : s_13.getReg .x3 = w_13 := by rw [hrd_13 (by decide), hval_12, h_t5_12]
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hrun_13 := hrun_12.thenDo hr_13
  have hcs_13 : PreservesCalleeSaved s s_13 := hcs_12.step hfr_13 (by decide)
  have h_t2_13 : s_13.getReg .x7 = 0#64 := by rw [hfr_13 .x7 (by decide), hfr_12 .x7 (by decide), hfr_11 .x7 (by decide), hfr_10 .x7 (by decide), hfr_9 .x7 (by decide), hval_8]
  have h_t6_13 : s_13.getReg .x31 = w_11 := by rw [hfr_13 .x31 (by decide), hfr_12 .x31 (by decide), hval_11]
  rcases step_add (regions := regions) (Prog.f_536 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (0#64 + w_11)
  have hval_14 : s_14.getReg .x4 = w_14 := by rw [hrd_14 (by decide), h_t2_13, h_t6_13]
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have hrun_14 := hrun_13.thenDo hr_14
  have hcs_14 : PreservesCalleeSaved s s_14 := hcs_13.step hfr_14 (by decide)
  have h_t6_14 : s_14.getReg .x31 = w_11 := by rw [hfr_14 .x31 (by decide), h_t6_13]
  rcases step_sltu (regions := regions) (Prog.f_537 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (if BitVec.ult w_14 w_11 then 1#64 else 0#64)
  have hval_15 : s_15.getReg .x17 = w_15 := by rw [hrd_15 (by decide), hval_14, h_t6_14]
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have hrun_15 := hrun_14.thenDo hr_15
  have hcs_15 : PreservesCalleeSaved s s_15 := hcs_14.step hfr_15 (by decide)
  have h_tp_15 : s_15.getReg .x4 = w_14 := by rw [hfr_15 .x4 (by decide), hval_14]
  have h_gp_15 : s_15.getReg .x3 = w_13 := by rw [hfr_15 .x3 (by decide), hfr_14 .x3 (by decide), hval_13]
  rcases step_add (regions := regions) (Prog.f_538 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (w_14 + w_13)
  have hval_16 : s_16.getReg .x7 = w_16 := by rw [hrd_16 (by decide), h_tp_15, h_gp_15]
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have hrun_16 := hrun_15.thenDo hr_16
  have hcs_16 : PreservesCalleeSaved s s_16 := hcs_15.step hfr_16 (by decide)
  have h_tp_16 : s_16.getReg .x4 = w_14 := by rw [hfr_16 .x4 (by decide), h_tp_15]
  rcases step_sltu (regions := regions) (Prog.f_539 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (if BitVec.ult w_16 w_14 then 1#64 else 0#64)
  have hval_17 : s_17.getReg .x3 = w_17 := by rw [hrd_17 (by decide), hval_16, h_tp_16]
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have hrun_17 := hrun_16.thenDo hr_17
  have hcs_17 : PreservesCalleeSaved s s_17 := hcs_16.step hfr_17 (by decide)
  have h_a7_17 : s_17.getReg .x17 = w_15 := by rw [hfr_17 .x17 (by decide), hfr_16 .x17 (by decide), hval_15]
  rcases step_add (regions := regions) (Prog.f_540 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_15 + w_17)
  have hval_18 : s_18.getReg .x3 = w_18 := by rw [hrd_18 (by decide), h_a7_17, hval_17]
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have hrun_18 := hrun_17.thenDo hr_18
  have hcs_18 : PreservesCalleeSaved s s_18 := hcs_17.step hfr_18 (by decide)
  have h_t3_18 : s_18.getReg .x28 = 0#64 := by rw [hfr_18 .x28 (by decide), hfr_17 .x28 (by decide), hfr_16 .x28 (by decide), hfr_15 .x28 (by decide), hfr_14 .x28 (by decide), hfr_13 .x28 (by decide), hfr_12 .x28 (by decide), hfr_11 .x28 (by decide), hfr_10 .x28 (by decide), hval_9]
  rcases step_add (regions := regions) (Prog.f_541 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  let w_19 : Word := (0#64 + w_18)
  have hval_19 : s_19.getReg .x28 = w_19 := by rw [hrd_19 (by decide), h_t3_18, hval_18]
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have hrun_19 := hrun_18.thenDo hr_19
  have hcs_19 : PreservesCalleeSaved s s_19 := hcs_18.step hfr_19 (by decide)
  have h_a5_19 : s_19.getReg .x15 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_19 .x15 (by decide), hfr_18 .x15 (by decide), hfr_17 .x15 (by decide), hfr_16 .x15 (by decide), hfr_15 .x15 (by decide), hfr_14 .x15 (by decide), hfr_13 .x15 (by decide), hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hval_3]
  have h_t4_19 : s_19.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by rw [hfr_19 .x29 (by decide), hfr_18 .x29 (by decide), hfr_17 .x29 (by decide), hfr_16 .x29 (by decide), hfr_15 .x29 (by decide), hfr_14 .x29 (by decide), hfr_13 .x29 (by decide), hfr_12 .x29 (by decide), hfr_11 .x29 (by decide), h_t4_10]
  rcases step_mul (regions := regions) (Prog.f_542 s_19 hpc_19) hpc_19 with ⟨s_20, hr_20, hpc_20, hm_20, hrd_20, hfr_20⟩
  let w_20 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 16))) * (s.getMem (BitVec.ofNat 64 src2)))
  have hval_20 : s_20.getReg .x30 = w_20 := by rw [hrd_20 (by decide), h_a5_19, h_t4_19]
  have hmem_20 : s_20.mem = s.mem := hm_20.trans hmem_19
  have hrun_20 := hrun_19.thenDo hr_20
  have hcs_20 : PreservesCalleeSaved s s_20 := hcs_19.step hfr_20 (by decide)
  have h_a5_20 : s_20.getReg .x15 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_20 .x15 (by decide), h_a5_19]
  have h_t4_20 : s_20.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by rw [hfr_20 .x29 (by decide), h_t4_19]
  rcases step_mulhu (regions := regions) (Prog.f_543 s_20 hpc_20) hpc_20 with ⟨s_21, hr_21, hpc_21, hm_21, hrd_21, hfr_21⟩
  let w_21 : Word := (rv64_mulhu (s.getMem (BitVec.ofNat 64 (src1 + 16))) (s.getMem (BitVec.ofNat 64 src2)))
  have hval_21 : s_21.getReg .x31 = w_21 := by rw [hrd_21 (by decide), h_a5_20, h_t4_20]
  have hmem_21 : s_21.mem = s.mem := hm_21.trans hmem_20
  have hrun_21 := hrun_20.thenDo hr_21
  have hcs_21 : PreservesCalleeSaved s s_21 := hcs_20.step hfr_21 (by decide)
  have h_t2_21 : s_21.getReg .x7 = w_16 := by rw [hfr_21 .x7 (by decide), hfr_20 .x7 (by decide), hfr_19 .x7 (by decide), hfr_18 .x7 (by decide), hfr_17 .x7 (by decide), hval_16]
  have h_t5_21 : s_21.getReg .x30 = w_20 := by rw [hfr_21 .x30 (by decide), hval_20]
  rcases step_add (regions := regions) (Prog.f_544 s_21 hpc_21) hpc_21 with ⟨s_22, hr_22, hpc_22, hm_22, hrd_22, hfr_22⟩
  let w_22 : Word := (w_16 + w_20)
  have hval_22 : s_22.getReg .x7 = w_22 := by rw [hrd_22 (by decide), h_t2_21, h_t5_21]
  have hmem_22 : s_22.mem = s.mem := hm_22.trans hmem_21
  have hrun_22 := hrun_21.thenDo hr_22
  have hcs_22 : PreservesCalleeSaved s s_22 := hcs_21.step hfr_22 (by decide)
  have h_t5_22 : s_22.getReg .x30 = w_20 := by rw [hfr_22 .x30 (by decide), h_t5_21]
  rcases step_sltu (regions := regions) (Prog.f_545 s_22 hpc_22) hpc_22 with ⟨s_23, hr_23, hpc_23, hm_23, hrd_23, hfr_23⟩
  let w_23 : Word := (if BitVec.ult w_22 w_20 then 1#64 else 0#64)
  have hval_23 : s_23.getReg .x3 = w_23 := by rw [hrd_23 (by decide), hval_22, h_t5_22]
  have hmem_23 : s_23.mem = s.mem := hm_23.trans hmem_22
  have hrun_23 := hrun_22.thenDo hr_23
  have hcs_23 : PreservesCalleeSaved s s_23 := hcs_22.step hfr_23 (by decide)
  have h_t3_23 : s_23.getReg .x28 = w_19 := by rw [hfr_23 .x28 (by decide), hfr_22 .x28 (by decide), hfr_21 .x28 (by decide), hfr_20 .x28 (by decide), hval_19]
  have h_t6_23 : s_23.getReg .x31 = w_21 := by rw [hfr_23 .x31 (by decide), hfr_22 .x31 (by decide), hval_21]
  rcases step_add (regions := regions) (Prog.f_546 s_23 hpc_23) hpc_23 with ⟨s_24, hr_24, hpc_24, hm_24, hrd_24, hfr_24⟩
  let w_24 : Word := (w_19 + w_21)
  have hval_24 : s_24.getReg .x4 = w_24 := by rw [hrd_24 (by decide), h_t3_23, h_t6_23]
  have hmem_24 : s_24.mem = s.mem := hm_24.trans hmem_23
  have hrun_24 := hrun_23.thenDo hr_24
  have hcs_24 : PreservesCalleeSaved s s_24 := hcs_23.step hfr_24 (by decide)
  have h_t6_24 : s_24.getReg .x31 = w_21 := by rw [hfr_24 .x31 (by decide), h_t6_23]
  rcases step_sltu (regions := regions) (Prog.f_547 s_24 hpc_24) hpc_24 with ⟨s_25, hr_25, hpc_25, hm_25, hrd_25, hfr_25⟩
  let w_25 : Word := (if BitVec.ult w_24 w_21 then 1#64 else 0#64)
  have hval_25 : s_25.getReg .x17 = w_25 := by rw [hrd_25 (by decide), hval_24, h_t6_24]
  have hmem_25 : s_25.mem = s.mem := hm_25.trans hmem_24
  have hrun_25 := hrun_24.thenDo hr_25
  have hcs_25 : PreservesCalleeSaved s s_25 := hcs_24.step hfr_25 (by decide)
  have h_tp_25 : s_25.getReg .x4 = w_24 := by rw [hfr_25 .x4 (by decide), hval_24]
  have h_gp_25 : s_25.getReg .x3 = w_23 := by rw [hfr_25 .x3 (by decide), hfr_24 .x3 (by decide), hval_23]
  rcases step_add (regions := regions) (Prog.f_548 s_25 hpc_25) hpc_25 with ⟨s_26, hr_26, hpc_26, hm_26, hrd_26, hfr_26⟩
  let w_26 : Word := (w_24 + w_23)
  have hval_26 : s_26.getReg .x28 = w_26 := by rw [hrd_26 (by decide), h_tp_25, h_gp_25]
  have hmem_26 : s_26.mem = s.mem := hm_26.trans hmem_25
  have hrun_26 := hrun_25.thenDo hr_26
  have hcs_26 : PreservesCalleeSaved s s_26 := hcs_25.step hfr_26 (by decide)
  have h_tp_26 : s_26.getReg .x4 = w_24 := by rw [hfr_26 .x4 (by decide), h_tp_25]
  rcases step_sltu (regions := regions) (Prog.f_549 s_26 hpc_26) hpc_26 with ⟨s_27, hr_27, hpc_27, hm_27, hrd_27, hfr_27⟩
  let w_27 : Word := (if BitVec.ult w_26 w_24 then 1#64 else 0#64)
  have hval_27 : s_27.getReg .x3 = w_27 := by rw [hrd_27 (by decide), hval_26, h_tp_26]
  have hmem_27 : s_27.mem = s.mem := hm_27.trans hmem_26
  have hrun_27 := hrun_26.thenDo hr_27
  have hcs_27 : PreservesCalleeSaved s s_27 := hcs_26.step hfr_27 (by decide)
  have h_a7_27 : s_27.getReg .x17 = w_25 := by rw [hfr_27 .x17 (by decide), hfr_26 .x17 (by decide), hval_25]
  rcases step_add (regions := regions) (Prog.f_550 s_27 hpc_27) hpc_27 with ⟨s_28, hr_28, hpc_28, hm_28, hrd_28, hfr_28⟩
  let w_28 : Word := (w_25 + w_27)
  have hval_28 : s_28.getReg .x3 = w_28 := by rw [hrd_28 (by decide), h_a7_27, hval_27]
  have hmem_28 : s_28.mem = s.mem := hm_28.trans hmem_27
  have hrun_28 := hrun_27.thenDo hr_28
  have hcs_28 : PreservesCalleeSaved s s_28 := hcs_27.step hfr_28 (by decide)
  have h_a6_28 : s_28.getReg .x16 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by rw [hfr_28 .x16 (by decide), hfr_27 .x16 (by decide), hfr_26 .x16 (by decide), hfr_25 .x16 (by decide), hfr_24 .x16 (by decide), hfr_23 .x16 (by decide), hfr_22 .x16 (by decide), hfr_21 .x16 (by decide), hfr_20 .x16 (by decide), hfr_19 .x16 (by decide), hfr_18 .x16 (by decide), hfr_17 .x16 (by decide), hfr_16 .x16 (by decide), hfr_15 .x16 (by decide), hfr_14 .x16 (by decide), hfr_13 .x16 (by decide), hfr_12 .x16 (by decide), hfr_11 .x16 (by decide), hfr_10 .x16 (by decide), hfr_9 .x16 (by decide), hfr_8 .x16 (by decide), hfr_7 .x16 (by decide), hfr_6 .x16 (by decide), hfr_5 .x16 (by decide), hval_4]
  have h_t4_28 : s_28.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by rw [hfr_28 .x29 (by decide), hfr_27 .x29 (by decide), hfr_26 .x29 (by decide), hfr_25 .x29 (by decide), hfr_24 .x29 (by decide), hfr_23 .x29 (by decide), hfr_22 .x29 (by decide), hfr_21 .x29 (by decide), h_t4_20]
  rcases step_mul (regions := regions) (Prog.f_551 s_28 hpc_28) hpc_28 with ⟨s_29, hr_29, hpc_29, hm_29, hrd_29, hfr_29⟩
  let w_29 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 24))) * (s.getMem (BitVec.ofNat 64 src2)))
  have hval_29 : s_29.getReg .x30 = w_29 := by rw [hrd_29 (by decide), h_a6_28, h_t4_28]
  have hmem_29 : s_29.mem = s.mem := hm_29.trans hmem_28
  have hrun_29 := hrun_28.thenDo hr_29
  have hcs_29 : PreservesCalleeSaved s s_29 := hcs_28.step hfr_29 (by decide)
  have h_t3_29 : s_29.getReg .x28 = w_26 := by rw [hfr_29 .x28 (by decide), hfr_28 .x28 (by decide), hfr_27 .x28 (by decide), hval_26]
  rcases step_add (regions := regions) (Prog.f_552 s_29 hpc_29) hpc_29 with ⟨s_30, hr_30, hpc_30, hm_30, hrd_30, hfr_30⟩
  let w_30 : Word := (w_26 + w_29)
  have hval_30 : s_30.getReg .x28 = w_30 := by rw [hrd_30 (by decide), h_t3_29, hval_29]
  have hmem_30 : s_30.mem = s.mem := hm_30.trans hmem_29
  have hrun_30 := hrun_29.thenDo hr_30
  have hcs_30 : PreservesCalleeSaved s s_30 := hcs_29.step hfr_30 (by decide)
  have h_a2_30 : s_30.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_30 .x12 (by decide), hfr_29 .x12 (by decide), hfr_28 .x12 (by decide), hfr_27 .x12 (by decide), hfr_26 .x12 (by decide), hfr_25 .x12 (by decide), hfr_24 .x12 (by decide), hfr_23 .x12 (by decide), hfr_22 .x12 (by decide), hfr_21 .x12 (by decide), hfr_20 .x12 (by decide), hfr_19 .x12 (by decide), hfr_18 .x12 (by decide), hfr_17 .x12 (by decide), hfr_16 .x12 (by decide), hfr_15 .x12 (by decide), hfr_14 .x12 (by decide), hfr_13 .x12 (by decide), hfr_12 .x12 (by decide), hfr_11 .x12 (by decide), hfr_10 .x12 (by decide), hfr_9 .x12 (by decide), hfr_8 .x12 (by decide), hfr_7 .x12 (by decide), hfr_6 .x12 (by decide), hfr_5 .x12 (by decide), h_a2_4]
  rcases step_ld (Prog.f_553 s_30 hpc_30) hpc_30
    (by rw [h_a2_30, bv64_add_off src2 8 _ rfl]; exact (hsrc2.acc8).1)
    (by rw [h_a2_30, bv64_add_off src2 8 _ rfl]; exact (hsrc2.acc8).2 false)
    with ⟨s_31, hr_31, hpc_31, hm_31, hrd_31, hfr_31⟩
  have hval_31 : s_31.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by
    rw [h_a2_30, bv64_add_off src2 8 _ rfl] at hrd_31; rw [hrd_31 (by decide)]; simp only [MachineState.getMem, hmem_30]
  have hmem_31 : s_31.mem = s.mem := hm_31.trans hmem_30
  have hrun_31 := hrun_30.thenDo hr_31
  have hcs_31 : PreservesCalleeSaved s s_31 := hcs_30.step hfr_31 (by decide)
  have h_a3_31 : s_31.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_31 .x13 (by decide), hfr_30 .x13 (by decide), hfr_29 .x13 (by decide), hfr_28 .x13 (by decide), hfr_27 .x13 (by decide), hfr_26 .x13 (by decide), hfr_25 .x13 (by decide), hfr_24 .x13 (by decide), hfr_23 .x13 (by decide), hfr_22 .x13 (by decide), hfr_21 .x13 (by decide), hfr_20 .x13 (by decide), hfr_19 .x13 (by decide), hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), h_a3_6]
  rcases step_mul (regions := regions) (Prog.f_554 s_31 hpc_31) hpc_31 with ⟨s_32, hr_32, hpc_32, hm_32, hrd_32, hfr_32⟩
  let w_32 : Word := ((s.getMem (BitVec.ofNat 64 src1)) * (s.getMem (BitVec.ofNat 64 (src2 + 8))))
  have hval_32 : s_32.getReg .x30 = w_32 := by rw [hrd_32 (by decide), h_a3_31, hval_31]
  have hmem_32 : s_32.mem = s.mem := hm_32.trans hmem_31
  have hrun_32 := hrun_31.thenDo hr_32
  have hcs_32 : PreservesCalleeSaved s s_32 := hcs_31.step hfr_32 (by decide)
  have h_a3_32 : s_32.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_32 .x13 (by decide), h_a3_31]
  have h_t4_32 : s_32.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by rw [hfr_32 .x29 (by decide), hval_31]
  rcases step_mulhu (regions := regions) (Prog.f_555 s_32 hpc_32) hpc_32 with ⟨s_33, hr_33, hpc_33, hm_33, hrd_33, hfr_33⟩
  let w_33 : Word := (rv64_mulhu (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 (src2 + 8))))
  have hval_33 : s_33.getReg .x31 = w_33 := by rw [hrd_33 (by decide), h_a3_32, h_t4_32]
  have hmem_33 : s_33.mem = s.mem := hm_33.trans hmem_32
  have hrun_33 := hrun_32.thenDo hr_33
  have hcs_33 : PreservesCalleeSaved s s_33 := hcs_32.step hfr_33 (by decide)
  have h_t1_33 : s_33.getReg .x6 = w_12 := by rw [hfr_33 .x6 (by decide), hfr_32 .x6 (by decide), hfr_31 .x6 (by decide), hfr_30 .x6 (by decide), hfr_29 .x6 (by decide), hfr_28 .x6 (by decide), hfr_27 .x6 (by decide), hfr_26 .x6 (by decide), hfr_25 .x6 (by decide), hfr_24 .x6 (by decide), hfr_23 .x6 (by decide), hfr_22 .x6 (by decide), hfr_21 .x6 (by decide), hfr_20 .x6 (by decide), hfr_19 .x6 (by decide), hfr_18 .x6 (by decide), hfr_17 .x6 (by decide), hfr_16 .x6 (by decide), hfr_15 .x6 (by decide), hfr_14 .x6 (by decide), hfr_13 .x6 (by decide), hval_12]
  have h_t5_33 : s_33.getReg .x30 = w_32 := by rw [hfr_33 .x30 (by decide), hval_32]
  rcases step_add (regions := regions) (Prog.f_556 s_33 hpc_33) hpc_33 with ⟨s_34, hr_34, hpc_34, hm_34, hrd_34, hfr_34⟩
  let w_34 : Word := (w_12 + w_32)
  have hval_34 : s_34.getReg .x6 = w_34 := by rw [hrd_34 (by decide), h_t1_33, h_t5_33]
  have hmem_34 : s_34.mem = s.mem := hm_34.trans hmem_33
  have hrun_34 := hrun_33.thenDo hr_34
  have hcs_34 : PreservesCalleeSaved s s_34 := hcs_33.step hfr_34 (by decide)
  have h_t5_34 : s_34.getReg .x30 = w_32 := by rw [hfr_34 .x30 (by decide), h_t5_33]
  rcases step_sltu (regions := regions) (Prog.f_557 s_34 hpc_34) hpc_34 with ⟨s_35, hr_35, hpc_35, hm_35, hrd_35, hfr_35⟩
  let w_35 : Word := (if BitVec.ult w_34 w_32 then 1#64 else 0#64)
  have hval_35 : s_35.getReg .x3 = w_35 := by rw [hrd_35 (by decide), hval_34, h_t5_34]
  have hmem_35 : s_35.mem = s.mem := hm_35.trans hmem_34
  have hrun_35 := hrun_34.thenDo hr_35
  have hcs_35 : PreservesCalleeSaved s s_35 := hcs_34.step hfr_35 (by decide)
  have h_t2_35 : s_35.getReg .x7 = w_22 := by rw [hfr_35 .x7 (by decide), hfr_34 .x7 (by decide), hfr_33 .x7 (by decide), hfr_32 .x7 (by decide), hfr_31 .x7 (by decide), hfr_30 .x7 (by decide), hfr_29 .x7 (by decide), hfr_28 .x7 (by decide), hfr_27 .x7 (by decide), hfr_26 .x7 (by decide), hfr_25 .x7 (by decide), hfr_24 .x7 (by decide), hfr_23 .x7 (by decide), hval_22]
  have h_t6_35 : s_35.getReg .x31 = w_33 := by rw [hfr_35 .x31 (by decide), hfr_34 .x31 (by decide), hval_33]
  rcases step_add (regions := regions) (Prog.f_558 s_35 hpc_35) hpc_35 with ⟨s_36, hr_36, hpc_36, hm_36, hrd_36, hfr_36⟩
  let w_36 : Word := (w_22 + w_33)
  have hval_36 : s_36.getReg .x4 = w_36 := by rw [hrd_36 (by decide), h_t2_35, h_t6_35]
  have hmem_36 : s_36.mem = s.mem := hm_36.trans hmem_35
  have hrun_36 := hrun_35.thenDo hr_36
  have hcs_36 : PreservesCalleeSaved s s_36 := hcs_35.step hfr_36 (by decide)
  have h_t6_36 : s_36.getReg .x31 = w_33 := by rw [hfr_36 .x31 (by decide), h_t6_35]
  rcases step_sltu (regions := regions) (Prog.f_559 s_36 hpc_36) hpc_36 with ⟨s_37, hr_37, hpc_37, hm_37, hrd_37, hfr_37⟩
  let w_37 : Word := (if BitVec.ult w_36 w_33 then 1#64 else 0#64)
  have hval_37 : s_37.getReg .x17 = w_37 := by rw [hrd_37 (by decide), hval_36, h_t6_36]
  have hmem_37 : s_37.mem = s.mem := hm_37.trans hmem_36
  have hrun_37 := hrun_36.thenDo hr_37
  have hcs_37 : PreservesCalleeSaved s s_37 := hcs_36.step hfr_37 (by decide)
  have h_tp_37 : s_37.getReg .x4 = w_36 := by rw [hfr_37 .x4 (by decide), hval_36]
  have h_gp_37 : s_37.getReg .x3 = w_35 := by rw [hfr_37 .x3 (by decide), hfr_36 .x3 (by decide), hval_35]
  rcases step_add (regions := regions) (Prog.f_560 s_37 hpc_37) hpc_37 with ⟨s_38, hr_38, hpc_38, hm_38, hrd_38, hfr_38⟩
  let w_38 : Word := (w_36 + w_35)
  have hval_38 : s_38.getReg .x7 = w_38 := by rw [hrd_38 (by decide), h_tp_37, h_gp_37]
  have hmem_38 : s_38.mem = s.mem := hm_38.trans hmem_37
  have hrun_38 := hrun_37.thenDo hr_38
  have hcs_38 : PreservesCalleeSaved s s_38 := hcs_37.step hfr_38 (by decide)
  have h_tp_38 : s_38.getReg .x4 = w_36 := by rw [hfr_38 .x4 (by decide), h_tp_37]
  rcases step_sltu (regions := regions) (Prog.f_561 s_38 hpc_38) hpc_38 with ⟨s_39, hr_39, hpc_39, hm_39, hrd_39, hfr_39⟩
  let w_39 : Word := (if BitVec.ult w_38 w_36 then 1#64 else 0#64)
  have hval_39 : s_39.getReg .x3 = w_39 := by rw [hrd_39 (by decide), hval_38, h_tp_38]
  have hmem_39 : s_39.mem = s.mem := hm_39.trans hmem_38
  have hrun_39 := hrun_38.thenDo hr_39
  have hcs_39 : PreservesCalleeSaved s s_39 := hcs_38.step hfr_39 (by decide)
  have h_a7_39 : s_39.getReg .x17 = w_37 := by rw [hfr_39 .x17 (by decide), hfr_38 .x17 (by decide), hval_37]
  rcases step_add (regions := regions) (Prog.f_562 s_39 hpc_39) hpc_39 with ⟨s_40, hr_40, hpc_40, hm_40, hrd_40, hfr_40⟩
  let w_40 : Word := (w_37 + w_39)
  have hval_40 : s_40.getReg .x3 = w_40 := by rw [hrd_40 (by decide), h_a7_39, hval_39]
  have hmem_40 : s_40.mem = s.mem := hm_40.trans hmem_39
  have hrun_40 := hrun_39.thenDo hr_40
  have hcs_40 : PreservesCalleeSaved s s_40 := hcs_39.step hfr_40 (by decide)
  have h_t3_40 : s_40.getReg .x28 = w_30 := by rw [hfr_40 .x28 (by decide), hfr_39 .x28 (by decide), hfr_38 .x28 (by decide), hfr_37 .x28 (by decide), hfr_36 .x28 (by decide), hfr_35 .x28 (by decide), hfr_34 .x28 (by decide), hfr_33 .x28 (by decide), hfr_32 .x28 (by decide), hfr_31 .x28 (by decide), hval_30]
  rcases step_add (regions := regions) (Prog.f_563 s_40 hpc_40) hpc_40 with ⟨s_41, hr_41, hpc_41, hm_41, hrd_41, hfr_41⟩
  let w_41 : Word := (w_30 + w_40)
  have hval_41 : s_41.getReg .x28 = w_41 := by rw [hrd_41 (by decide), h_t3_40, hval_40]
  have hmem_41 : s_41.mem = s.mem := hm_41.trans hmem_40
  have hrun_41 := hrun_40.thenDo hr_41
  have hcs_41 : PreservesCalleeSaved s s_41 := hcs_40.step hfr_41 (by decide)
  have h_a4_41 : s_41.getReg .x14 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_41 .x14 (by decide), hfr_40 .x14 (by decide), hfr_39 .x14 (by decide), hfr_38 .x14 (by decide), hfr_37 .x14 (by decide), hfr_36 .x14 (by decide), hfr_35 .x14 (by decide), hfr_34 .x14 (by decide), hfr_33 .x14 (by decide), hfr_32 .x14 (by decide), hfr_31 .x14 (by decide), hfr_30 .x14 (by decide), hfr_29 .x14 (by decide), hfr_28 .x14 (by decide), hfr_27 .x14 (by decide), hfr_26 .x14 (by decide), hfr_25 .x14 (by decide), hfr_24 .x14 (by decide), hfr_23 .x14 (by decide), hfr_22 .x14 (by decide), hfr_21 .x14 (by decide), hfr_20 .x14 (by decide), hfr_19 .x14 (by decide), hfr_18 .x14 (by decide), hfr_17 .x14 (by decide), hfr_16 .x14 (by decide), hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), h_a4_10]
  have h_t4_41 : s_41.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by rw [hfr_41 .x29 (by decide), hfr_40 .x29 (by decide), hfr_39 .x29 (by decide), hfr_38 .x29 (by decide), hfr_37 .x29 (by decide), hfr_36 .x29 (by decide), hfr_35 .x29 (by decide), hfr_34 .x29 (by decide), hfr_33 .x29 (by decide), h_t4_32]
  rcases step_mul (regions := regions) (Prog.f_564 s_41 hpc_41) hpc_41 with ⟨s_42, hr_42, hpc_42, hm_42, hrd_42, hfr_42⟩
  let w_42 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 8))) * (s.getMem (BitVec.ofNat 64 (src2 + 8))))
  have hval_42 : s_42.getReg .x30 = w_42 := by rw [hrd_42 (by decide), h_a4_41, h_t4_41]
  have hmem_42 : s_42.mem = s.mem := hm_42.trans hmem_41
  have hrun_42 := hrun_41.thenDo hr_42
  have hcs_42 : PreservesCalleeSaved s s_42 := hcs_41.step hfr_42 (by decide)
  have h_a4_42 : s_42.getReg .x14 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_42 .x14 (by decide), h_a4_41]
  have h_t4_42 : s_42.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by rw [hfr_42 .x29 (by decide), h_t4_41]
  rcases step_mulhu (regions := regions) (Prog.f_565 s_42 hpc_42) hpc_42 with ⟨s_43, hr_43, hpc_43, hm_43, hrd_43, hfr_43⟩
  let w_43 : Word := (rv64_mulhu (s.getMem (BitVec.ofNat 64 (src1 + 8))) (s.getMem (BitVec.ofNat 64 (src2 + 8))))
  have hval_43 : s_43.getReg .x31 = w_43 := by rw [hrd_43 (by decide), h_a4_42, h_t4_42]
  have hmem_43 : s_43.mem = s.mem := hm_43.trans hmem_42
  have hrun_43 := hrun_42.thenDo hr_43
  have hcs_43 : PreservesCalleeSaved s s_43 := hcs_42.step hfr_43 (by decide)
  have h_t2_43 : s_43.getReg .x7 = w_38 := by rw [hfr_43 .x7 (by decide), hfr_42 .x7 (by decide), hfr_41 .x7 (by decide), hfr_40 .x7 (by decide), hfr_39 .x7 (by decide), hval_38]
  have h_t5_43 : s_43.getReg .x30 = w_42 := by rw [hfr_43 .x30 (by decide), hval_42]
  rcases step_add (regions := regions) (Prog.f_566 s_43 hpc_43) hpc_43 with ⟨s_44, hr_44, hpc_44, hm_44, hrd_44, hfr_44⟩
  let w_44 : Word := (w_38 + w_42)
  have hval_44 : s_44.getReg .x7 = w_44 := by rw [hrd_44 (by decide), h_t2_43, h_t5_43]
  have hmem_44 : s_44.mem = s.mem := hm_44.trans hmem_43
  have hrun_44 := hrun_43.thenDo hr_44
  have hcs_44 : PreservesCalleeSaved s s_44 := hcs_43.step hfr_44 (by decide)
  have h_t5_44 : s_44.getReg .x30 = w_42 := by rw [hfr_44 .x30 (by decide), h_t5_43]
  rcases step_sltu (regions := regions) (Prog.f_567 s_44 hpc_44) hpc_44 with ⟨s_45, hr_45, hpc_45, hm_45, hrd_45, hfr_45⟩
  let w_45 : Word := (if BitVec.ult w_44 w_42 then 1#64 else 0#64)
  have hval_45 : s_45.getReg .x3 = w_45 := by rw [hrd_45 (by decide), hval_44, h_t5_44]
  have hmem_45 : s_45.mem = s.mem := hm_45.trans hmem_44
  have hrun_45 := hrun_44.thenDo hr_45
  have hcs_45 : PreservesCalleeSaved s s_45 := hcs_44.step hfr_45 (by decide)
  have h_t3_45 : s_45.getReg .x28 = w_41 := by rw [hfr_45 .x28 (by decide), hfr_44 .x28 (by decide), hfr_43 .x28 (by decide), hfr_42 .x28 (by decide), hval_41]
  have h_t6_45 : s_45.getReg .x31 = w_43 := by rw [hfr_45 .x31 (by decide), hfr_44 .x31 (by decide), hval_43]
  rcases step_add (regions := regions) (Prog.f_568 s_45 hpc_45) hpc_45 with ⟨s_46, hr_46, hpc_46, hm_46, hrd_46, hfr_46⟩
  let w_46 : Word := (w_41 + w_43)
  have hval_46 : s_46.getReg .x4 = w_46 := by rw [hrd_46 (by decide), h_t3_45, h_t6_45]
  have hmem_46 : s_46.mem = s.mem := hm_46.trans hmem_45
  have hrun_46 := hrun_45.thenDo hr_46
  have hcs_46 : PreservesCalleeSaved s s_46 := hcs_45.step hfr_46 (by decide)
  have h_t6_46 : s_46.getReg .x31 = w_43 := by rw [hfr_46 .x31 (by decide), h_t6_45]
  rcases step_sltu (regions := regions) (Prog.f_569 s_46 hpc_46) hpc_46 with ⟨s_47, hr_47, hpc_47, hm_47, hrd_47, hfr_47⟩
  let w_47 : Word := (if BitVec.ult w_46 w_43 then 1#64 else 0#64)
  have hval_47 : s_47.getReg .x17 = w_47 := by rw [hrd_47 (by decide), hval_46, h_t6_46]
  have hmem_47 : s_47.mem = s.mem := hm_47.trans hmem_46
  have hrun_47 := hrun_46.thenDo hr_47
  have hcs_47 : PreservesCalleeSaved s s_47 := hcs_46.step hfr_47 (by decide)
  have h_tp_47 : s_47.getReg .x4 = w_46 := by rw [hfr_47 .x4 (by decide), hval_46]
  have h_gp_47 : s_47.getReg .x3 = w_45 := by rw [hfr_47 .x3 (by decide), hfr_46 .x3 (by decide), hval_45]
  rcases step_add (regions := regions) (Prog.f_570 s_47 hpc_47) hpc_47 with ⟨s_48, hr_48, hpc_48, hm_48, hrd_48, hfr_48⟩
  let w_48 : Word := (w_46 + w_45)
  have hval_48 : s_48.getReg .x28 = w_48 := by rw [hrd_48 (by decide), h_tp_47, h_gp_47]
  have hmem_48 : s_48.mem = s.mem := hm_48.trans hmem_47
  have hrun_48 := hrun_47.thenDo hr_48
  have hcs_48 : PreservesCalleeSaved s s_48 := hcs_47.step hfr_48 (by decide)
  have h_tp_48 : s_48.getReg .x4 = w_46 := by rw [hfr_48 .x4 (by decide), h_tp_47]
  rcases step_sltu (regions := regions) (Prog.f_571 s_48 hpc_48) hpc_48 with ⟨s_49, hr_49, hpc_49, hm_49, hrd_49, hfr_49⟩
  let w_49 : Word := (if BitVec.ult w_48 w_46 then 1#64 else 0#64)
  have hval_49 : s_49.getReg .x3 = w_49 := by rw [hrd_49 (by decide), hval_48, h_tp_48]
  have hmem_49 : s_49.mem = s.mem := hm_49.trans hmem_48
  have hrun_49 := hrun_48.thenDo hr_49
  have hcs_49 : PreservesCalleeSaved s s_49 := hcs_48.step hfr_49 (by decide)
  have h_a7_49 : s_49.getReg .x17 = w_47 := by rw [hfr_49 .x17 (by decide), hfr_48 .x17 (by decide), hval_47]
  rcases step_add (regions := regions) (Prog.f_572 s_49 hpc_49) hpc_49 with ⟨s_50, hr_50, hpc_50, hm_50, hrd_50, hfr_50⟩
  let w_50 : Word := (w_47 + w_49)
  have hval_50 : s_50.getReg .x3 = w_50 := by rw [hrd_50 (by decide), h_a7_49, hval_49]
  have hmem_50 : s_50.mem = s.mem := hm_50.trans hmem_49
  have hrun_50 := hrun_49.thenDo hr_50
  have hcs_50 : PreservesCalleeSaved s s_50 := hcs_49.step hfr_50 (by decide)
  have h_a5_50 : s_50.getReg .x15 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_50 .x15 (by decide), hfr_49 .x15 (by decide), hfr_48 .x15 (by decide), hfr_47 .x15 (by decide), hfr_46 .x15 (by decide), hfr_45 .x15 (by decide), hfr_44 .x15 (by decide), hfr_43 .x15 (by decide), hfr_42 .x15 (by decide), hfr_41 .x15 (by decide), hfr_40 .x15 (by decide), hfr_39 .x15 (by decide), hfr_38 .x15 (by decide), hfr_37 .x15 (by decide), hfr_36 .x15 (by decide), hfr_35 .x15 (by decide), hfr_34 .x15 (by decide), hfr_33 .x15 (by decide), hfr_32 .x15 (by decide), hfr_31 .x15 (by decide), hfr_30 .x15 (by decide), hfr_29 .x15 (by decide), hfr_28 .x15 (by decide), hfr_27 .x15 (by decide), hfr_26 .x15 (by decide), hfr_25 .x15 (by decide), hfr_24 .x15 (by decide), hfr_23 .x15 (by decide), hfr_22 .x15 (by decide), hfr_21 .x15 (by decide), h_a5_20]
  have h_t4_50 : s_50.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by rw [hfr_50 .x29 (by decide), hfr_49 .x29 (by decide), hfr_48 .x29 (by decide), hfr_47 .x29 (by decide), hfr_46 .x29 (by decide), hfr_45 .x29 (by decide), hfr_44 .x29 (by decide), hfr_43 .x29 (by decide), h_t4_42]
  rcases step_mul (regions := regions) (Prog.f_573 s_50 hpc_50) hpc_50 with ⟨s_51, hr_51, hpc_51, hm_51, hrd_51, hfr_51⟩
  let w_51 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 16))) * (s.getMem (BitVec.ofNat 64 (src2 + 8))))
  have hval_51 : s_51.getReg .x30 = w_51 := by rw [hrd_51 (by decide), h_a5_50, h_t4_50]
  have hmem_51 : s_51.mem = s.mem := hm_51.trans hmem_50
  have hrun_51 := hrun_50.thenDo hr_51
  have hcs_51 : PreservesCalleeSaved s s_51 := hcs_50.step hfr_51 (by decide)
  have h_t3_51 : s_51.getReg .x28 = w_48 := by rw [hfr_51 .x28 (by decide), hfr_50 .x28 (by decide), hfr_49 .x28 (by decide), hval_48]
  rcases step_add (regions := regions) (Prog.f_574 s_51 hpc_51) hpc_51 with ⟨s_52, hr_52, hpc_52, hm_52, hrd_52, hfr_52⟩
  let w_52 : Word := (w_48 + w_51)
  have hval_52 : s_52.getReg .x28 = w_52 := by rw [hrd_52 (by decide), h_t3_51, hval_51]
  have hmem_52 : s_52.mem = s.mem := hm_52.trans hmem_51
  have hrun_52 := hrun_51.thenDo hr_52
  have hcs_52 : PreservesCalleeSaved s s_52 := hcs_51.step hfr_52 (by decide)
  have h_a2_52 : s_52.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_52 .x12 (by decide), hfr_51 .x12 (by decide), hfr_50 .x12 (by decide), hfr_49 .x12 (by decide), hfr_48 .x12 (by decide), hfr_47 .x12 (by decide), hfr_46 .x12 (by decide), hfr_45 .x12 (by decide), hfr_44 .x12 (by decide), hfr_43 .x12 (by decide), hfr_42 .x12 (by decide), hfr_41 .x12 (by decide), hfr_40 .x12 (by decide), hfr_39 .x12 (by decide), hfr_38 .x12 (by decide), hfr_37 .x12 (by decide), hfr_36 .x12 (by decide), hfr_35 .x12 (by decide), hfr_34 .x12 (by decide), hfr_33 .x12 (by decide), hfr_32 .x12 (by decide), hfr_31 .x12 (by decide), h_a2_30]
  rcases step_ld (Prog.f_575 s_52 hpc_52) hpc_52
    (by rw [h_a2_52, bv64_add_off src2 16 _ rfl]; exact (hsrc2.acc16).1)
    (by rw [h_a2_52, bv64_add_off src2 16 _ rfl]; exact (hsrc2.acc16).2 false)
    with ⟨s_53, hr_53, hpc_53, hm_53, hrd_53, hfr_53⟩
  have hval_53 : s_53.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 16))) := by
    rw [h_a2_52, bv64_add_off src2 16 _ rfl] at hrd_53; rw [hrd_53 (by decide)]; simp only [MachineState.getMem, hmem_52]
  have hmem_53 : s_53.mem = s.mem := hm_53.trans hmem_52
  have hrun_53 := hrun_52.thenDo hr_53
  have hcs_53 : PreservesCalleeSaved s s_53 := hcs_52.step hfr_53 (by decide)
  have h_a3_53 : s_53.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_53 .x13 (by decide), hfr_52 .x13 (by decide), hfr_51 .x13 (by decide), hfr_50 .x13 (by decide), hfr_49 .x13 (by decide), hfr_48 .x13 (by decide), hfr_47 .x13 (by decide), hfr_46 .x13 (by decide), hfr_45 .x13 (by decide), hfr_44 .x13 (by decide), hfr_43 .x13 (by decide), hfr_42 .x13 (by decide), hfr_41 .x13 (by decide), hfr_40 .x13 (by decide), hfr_39 .x13 (by decide), hfr_38 .x13 (by decide), hfr_37 .x13 (by decide), hfr_36 .x13 (by decide), hfr_35 .x13 (by decide), hfr_34 .x13 (by decide), hfr_33 .x13 (by decide), h_a3_32]
  rcases step_mul (regions := regions) (Prog.f_576 s_53 hpc_53) hpc_53 with ⟨s_54, hr_54, hpc_54, hm_54, hrd_54, hfr_54⟩
  let w_54 : Word := ((s.getMem (BitVec.ofNat 64 src1)) * (s.getMem (BitVec.ofNat 64 (src2 + 16))))
  have hval_54 : s_54.getReg .x30 = w_54 := by rw [hrd_54 (by decide), h_a3_53, hval_53]
  have hmem_54 : s_54.mem = s.mem := hm_54.trans hmem_53
  have hrun_54 := hrun_53.thenDo hr_54
  have hcs_54 : PreservesCalleeSaved s s_54 := hcs_53.step hfr_54 (by decide)
  have h_a3_54 : s_54.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_54 .x13 (by decide), h_a3_53]
  have h_t4_54 : s_54.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 16))) := by rw [hfr_54 .x29 (by decide), hval_53]
  rcases step_mulhu (regions := regions) (Prog.f_577 s_54 hpc_54) hpc_54 with ⟨s_55, hr_55, hpc_55, hm_55, hrd_55, hfr_55⟩
  let w_55 : Word := (rv64_mulhu (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 (src2 + 16))))
  have hval_55 : s_55.getReg .x31 = w_55 := by rw [hrd_55 (by decide), h_a3_54, h_t4_54]
  have hmem_55 : s_55.mem = s.mem := hm_55.trans hmem_54
  have hrun_55 := hrun_54.thenDo hr_55
  have hcs_55 : PreservesCalleeSaved s s_55 := hcs_54.step hfr_55 (by decide)
  have h_t2_55 : s_55.getReg .x7 = w_44 := by rw [hfr_55 .x7 (by decide), hfr_54 .x7 (by decide), hfr_53 .x7 (by decide), hfr_52 .x7 (by decide), hfr_51 .x7 (by decide), hfr_50 .x7 (by decide), hfr_49 .x7 (by decide), hfr_48 .x7 (by decide), hfr_47 .x7 (by decide), hfr_46 .x7 (by decide), hfr_45 .x7 (by decide), hval_44]
  have h_t5_55 : s_55.getReg .x30 = w_54 := by rw [hfr_55 .x30 (by decide), hval_54]
  rcases step_add (regions := regions) (Prog.f_578 s_55 hpc_55) hpc_55 with ⟨s_56, hr_56, hpc_56, hm_56, hrd_56, hfr_56⟩
  let w_56 : Word := (w_44 + w_54)
  have hval_56 : s_56.getReg .x7 = w_56 := by rw [hrd_56 (by decide), h_t2_55, h_t5_55]
  have hmem_56 : s_56.mem = s.mem := hm_56.trans hmem_55
  have hrun_56 := hrun_55.thenDo hr_56
  have hcs_56 : PreservesCalleeSaved s s_56 := hcs_55.step hfr_56 (by decide)
  have h_t5_56 : s_56.getReg .x30 = w_54 := by rw [hfr_56 .x30 (by decide), h_t5_55]
  rcases step_sltu (regions := regions) (Prog.f_579 s_56 hpc_56) hpc_56 with ⟨s_57, hr_57, hpc_57, hm_57, hrd_57, hfr_57⟩
  let w_57 : Word := (if BitVec.ult w_56 w_54 then 1#64 else 0#64)
  have hval_57 : s_57.getReg .x3 = w_57 := by rw [hrd_57 (by decide), hval_56, h_t5_56]
  have hmem_57 : s_57.mem = s.mem := hm_57.trans hmem_56
  have hrun_57 := hrun_56.thenDo hr_57
  have hcs_57 : PreservesCalleeSaved s s_57 := hcs_56.step hfr_57 (by decide)
  have h_t3_57 : s_57.getReg .x28 = w_52 := by rw [hfr_57 .x28 (by decide), hfr_56 .x28 (by decide), hfr_55 .x28 (by decide), hfr_54 .x28 (by decide), hfr_53 .x28 (by decide), hval_52]
  have h_t6_57 : s_57.getReg .x31 = w_55 := by rw [hfr_57 .x31 (by decide), hfr_56 .x31 (by decide), hval_55]
  rcases step_add (regions := regions) (Prog.f_580 s_57 hpc_57) hpc_57 with ⟨s_58, hr_58, hpc_58, hm_58, hrd_58, hfr_58⟩
  let w_58 : Word := (w_52 + w_55)
  have hval_58 : s_58.getReg .x4 = w_58 := by rw [hrd_58 (by decide), h_t3_57, h_t6_57]
  have hmem_58 : s_58.mem = s.mem := hm_58.trans hmem_57
  have hrun_58 := hrun_57.thenDo hr_58
  have hcs_58 : PreservesCalleeSaved s s_58 := hcs_57.step hfr_58 (by decide)
  have h_t6_58 : s_58.getReg .x31 = w_55 := by rw [hfr_58 .x31 (by decide), h_t6_57]
  rcases step_sltu (regions := regions) (Prog.f_581 s_58 hpc_58) hpc_58 with ⟨s_59, hr_59, hpc_59, hm_59, hrd_59, hfr_59⟩
  let w_59 : Word := (if BitVec.ult w_58 w_55 then 1#64 else 0#64)
  have hval_59 : s_59.getReg .x17 = w_59 := by rw [hrd_59 (by decide), hval_58, h_t6_58]
  have hmem_59 : s_59.mem = s.mem := hm_59.trans hmem_58
  have hrun_59 := hrun_58.thenDo hr_59
  have hcs_59 : PreservesCalleeSaved s s_59 := hcs_58.step hfr_59 (by decide)
  have h_tp_59 : s_59.getReg .x4 = w_58 := by rw [hfr_59 .x4 (by decide), hval_58]
  have h_gp_59 : s_59.getReg .x3 = w_57 := by rw [hfr_59 .x3 (by decide), hfr_58 .x3 (by decide), hval_57]
  rcases step_add (regions := regions) (Prog.f_582 s_59 hpc_59) hpc_59 with ⟨s_60, hr_60, hpc_60, hm_60, hrd_60, hfr_60⟩
  let w_60 : Word := (w_58 + w_57)
  have hval_60 : s_60.getReg .x28 = w_60 := by rw [hrd_60 (by decide), h_tp_59, h_gp_59]
  have hmem_60 : s_60.mem = s.mem := hm_60.trans hmem_59
  have hrun_60 := hrun_59.thenDo hr_60
  have hcs_60 : PreservesCalleeSaved s s_60 := hcs_59.step hfr_60 (by decide)
  have h_tp_60 : s_60.getReg .x4 = w_58 := by rw [hfr_60 .x4 (by decide), h_tp_59]
  rcases step_sltu (regions := regions) (Prog.f_583 s_60 hpc_60) hpc_60 with ⟨s_61, hr_61, hpc_61, hm_61, hrd_61, hfr_61⟩
  let w_61 : Word := (if BitVec.ult w_60 w_58 then 1#64 else 0#64)
  have hval_61 : s_61.getReg .x3 = w_61 := by rw [hrd_61 (by decide), hval_60, h_tp_60]
  have hmem_61 : s_61.mem = s.mem := hm_61.trans hmem_60
  have hrun_61 := hrun_60.thenDo hr_61
  have hcs_61 : PreservesCalleeSaved s s_61 := hcs_60.step hfr_61 (by decide)
  have h_a7_61 : s_61.getReg .x17 = w_59 := by rw [hfr_61 .x17 (by decide), hfr_60 .x17 (by decide), hval_59]
  rcases step_add (regions := regions) (Prog.f_584 s_61 hpc_61) hpc_61 with ⟨s_62, hr_62, hpc_62, hm_62, hrd_62, hfr_62⟩
  let w_62 : Word := (w_59 + w_61)
  have hval_62 : s_62.getReg .x3 = w_62 := by rw [hrd_62 (by decide), h_a7_61, hval_61]
  have hmem_62 : s_62.mem = s.mem := hm_62.trans hmem_61
  have hrun_62 := hrun_61.thenDo hr_62
  have hcs_62 : PreservesCalleeSaved s s_62 := hcs_61.step hfr_62 (by decide)
  have h_a4_62 : s_62.getReg .x14 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_62 .x14 (by decide), hfr_61 .x14 (by decide), hfr_60 .x14 (by decide), hfr_59 .x14 (by decide), hfr_58 .x14 (by decide), hfr_57 .x14 (by decide), hfr_56 .x14 (by decide), hfr_55 .x14 (by decide), hfr_54 .x14 (by decide), hfr_53 .x14 (by decide), hfr_52 .x14 (by decide), hfr_51 .x14 (by decide), hfr_50 .x14 (by decide), hfr_49 .x14 (by decide), hfr_48 .x14 (by decide), hfr_47 .x14 (by decide), hfr_46 .x14 (by decide), hfr_45 .x14 (by decide), hfr_44 .x14 (by decide), hfr_43 .x14 (by decide), h_a4_42]
  have h_t4_62 : s_62.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 16))) := by rw [hfr_62 .x29 (by decide), hfr_61 .x29 (by decide), hfr_60 .x29 (by decide), hfr_59 .x29 (by decide), hfr_58 .x29 (by decide), hfr_57 .x29 (by decide), hfr_56 .x29 (by decide), hfr_55 .x29 (by decide), h_t4_54]
  rcases step_mul (regions := regions) (Prog.f_585 s_62 hpc_62) hpc_62 with ⟨s_63, hr_63, hpc_63, hm_63, hrd_63, hfr_63⟩
  let w_63 : Word := ((s.getMem (BitVec.ofNat 64 (src1 + 8))) * (s.getMem (BitVec.ofNat 64 (src2 + 16))))
  have hval_63 : s_63.getReg .x30 = w_63 := by rw [hrd_63 (by decide), h_a4_62, h_t4_62]
  have hmem_63 : s_63.mem = s.mem := hm_63.trans hmem_62
  have hrun_63 := hrun_62.thenDo hr_63
  have hcs_63 : PreservesCalleeSaved s s_63 := hcs_62.step hfr_63 (by decide)
  have h_t3_63 : s_63.getReg .x28 = w_60 := by rw [hfr_63 .x28 (by decide), hfr_62 .x28 (by decide), hfr_61 .x28 (by decide), hval_60]
  rcases step_add (regions := regions) (Prog.f_586 s_63 hpc_63) hpc_63 with ⟨s_64, hr_64, hpc_64, hm_64, hrd_64, hfr_64⟩
  let w_64 : Word := (w_60 + w_63)
  have hval_64 : s_64.getReg .x28 = w_64 := by rw [hrd_64 (by decide), h_t3_63, hval_63]
  have hmem_64 : s_64.mem = s.mem := hm_64.trans hmem_63
  have hrun_64 := hrun_63.thenDo hr_64
  have hcs_64 : PreservesCalleeSaved s s_64 := hcs_63.step hfr_64 (by decide)
  have h_a2_64 : s_64.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_64 .x12 (by decide), hfr_63 .x12 (by decide), hfr_62 .x12 (by decide), hfr_61 .x12 (by decide), hfr_60 .x12 (by decide), hfr_59 .x12 (by decide), hfr_58 .x12 (by decide), hfr_57 .x12 (by decide), hfr_56 .x12 (by decide), hfr_55 .x12 (by decide), hfr_54 .x12 (by decide), hfr_53 .x12 (by decide), h_a2_52]
  rcases step_ld (Prog.f_587 s_64 hpc_64) hpc_64
    (by rw [h_a2_64, bv64_add_off src2 24 _ rfl]; exact (hsrc2.acc24).1)
    (by rw [h_a2_64, bv64_add_off src2 24 _ rfl]; exact (hsrc2.acc24).2 false)
    with ⟨s_65, hr_65, hpc_65, hm_65, hrd_65, hfr_65⟩
  have hval_65 : s_65.getReg .x29 = (s.getMem (BitVec.ofNat 64 (src2 + 24))) := by
    rw [h_a2_64, bv64_add_off src2 24 _ rfl] at hrd_65; rw [hrd_65 (by decide)]; simp only [MachineState.getMem, hmem_64]
  have hmem_65 : s_65.mem = s.mem := hm_65.trans hmem_64
  have hrun_65 := hrun_64.thenDo hr_65
  have hcs_65 : PreservesCalleeSaved s s_65 := hcs_64.step hfr_65 (by decide)
  have h_a3_65 : s_65.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_65 .x13 (by decide), hfr_64 .x13 (by decide), hfr_63 .x13 (by decide), hfr_62 .x13 (by decide), hfr_61 .x13 (by decide), hfr_60 .x13 (by decide), hfr_59 .x13 (by decide), hfr_58 .x13 (by decide), hfr_57 .x13 (by decide), hfr_56 .x13 (by decide), hfr_55 .x13 (by decide), h_a3_54]
  rcases step_mul (regions := regions) (Prog.f_588 s_65 hpc_65) hpc_65 with ⟨s_66, hr_66, hpc_66, hm_66, hrd_66, hfr_66⟩
  let w_66 : Word := ((s.getMem (BitVec.ofNat 64 src1)) * (s.getMem (BitVec.ofNat 64 (src2 + 24))))
  have hval_66 : s_66.getReg .x30 = w_66 := by rw [hrd_66 (by decide), h_a3_65, hval_65]
  have hmem_66 : s_66.mem = s.mem := hm_66.trans hmem_65
  have hrun_66 := hrun_65.thenDo hr_66
  have hcs_66 : PreservesCalleeSaved s s_66 := hcs_65.step hfr_66 (by decide)
  have h_t3_66 : s_66.getReg .x28 = w_64 := by rw [hfr_66 .x28 (by decide), hfr_65 .x28 (by decide), hval_64]
  rcases step_add (regions := regions) (Prog.f_589 s_66 hpc_66) hpc_66 with ⟨s_67, hr_67, hpc_67, hm_67, hrd_67, hfr_67⟩
  let w_67 : Word := (w_64 + w_66)
  have hval_67 : s_67.getReg .x28 = w_67 := by rw [hrd_67 (by decide), h_t3_66, hval_66]
  have hmem_67 : s_67.mem = s.mem := hm_67.trans hmem_66
  have hrun_67 := hrun_66.thenDo hr_67
  have hcs_67 : PreservesCalleeSaved s s_67 := hcs_66.step hfr_67 (by decide)
  have hfin_a0 : s_67.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_67 .x10 (by decide), hfr_66 .x10 (by decide), hfr_65 .x10 (by decide), hfr_64 .x10 (by decide), hfr_63 .x10 (by decide), hfr_62 .x10 (by decide), hfr_61 .x10 (by decide), hfr_60 .x10 (by decide), hfr_59 .x10 (by decide), hfr_58 .x10 (by decide), hfr_57 .x10 (by decide), hfr_56 .x10 (by decide), hfr_55 .x10 (by decide), hfr_54 .x10 (by decide), hfr_53 .x10 (by decide), hfr_52 .x10 (by decide), hfr_51 .x10 (by decide), hfr_50 .x10 (by decide), hfr_49 .x10 (by decide), hfr_48 .x10 (by decide), hfr_47 .x10 (by decide), hfr_46 .x10 (by decide), hfr_45 .x10 (by decide), hfr_44 .x10 (by decide), hfr_43 .x10 (by decide), hfr_42 .x10 (by decide), hfr_41 .x10 (by decide), hfr_40 .x10 (by decide), hfr_39 .x10 (by decide), hfr_38 .x10 (by decide), hfr_37 .x10 (by decide), hfr_36 .x10 (by decide), hfr_35 .x10 (by decide), hfr_34 .x10 (by decide), hfr_33 .x10 (by decide), hfr_32 .x10 (by decide), hfr_31 .x10 (by decide), hfr_30 .x10 (by decide), hfr_29 .x10 (by decide), hfr_28 .x10 (by decide), hfr_27 .x10 (by decide), hfr_26 .x10 (by decide), hfr_25 .x10 (by decide), hfr_24 .x10 (by decide), hfr_23 .x10 (by decide), hfr_22 .x10 (by decide), hfr_21 .x10 (by decide), hfr_20 .x10 (by decide), hfr_19 .x10 (by decide), hfr_18 .x10 (by decide), hfr_17 .x10 (by decide), hfr_16 .x10 (by decide), hfr_15 .x10 (by decide), hfr_14 .x10 (by decide), hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hfr_9 .x10 (by decide), hfr_8 .x10 (by decide), hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have hfin_t0 : s_67.getReg .x5 = w_6 := by rw [hfr_67 .x5 (by decide), hfr_66 .x5 (by decide), hfr_65 .x5 (by decide), hfr_64 .x5 (by decide), hfr_63 .x5 (by decide), hfr_62 .x5 (by decide), hfr_61 .x5 (by decide), hfr_60 .x5 (by decide), hfr_59 .x5 (by decide), hfr_58 .x5 (by decide), hfr_57 .x5 (by decide), hfr_56 .x5 (by decide), hfr_55 .x5 (by decide), hfr_54 .x5 (by decide), hfr_53 .x5 (by decide), hfr_52 .x5 (by decide), hfr_51 .x5 (by decide), hfr_50 .x5 (by decide), hfr_49 .x5 (by decide), hfr_48 .x5 (by decide), hfr_47 .x5 (by decide), hfr_46 .x5 (by decide), hfr_45 .x5 (by decide), hfr_44 .x5 (by decide), hfr_43 .x5 (by decide), hfr_42 .x5 (by decide), hfr_41 .x5 (by decide), hfr_40 .x5 (by decide), hfr_39 .x5 (by decide), hfr_38 .x5 (by decide), hfr_37 .x5 (by decide), hfr_36 .x5 (by decide), hfr_35 .x5 (by decide), hfr_34 .x5 (by decide), hfr_33 .x5 (by decide), hfr_32 .x5 (by decide), hfr_31 .x5 (by decide), hfr_30 .x5 (by decide), hfr_29 .x5 (by decide), hfr_28 .x5 (by decide), hfr_27 .x5 (by decide), hfr_26 .x5 (by decide), hfr_25 .x5 (by decide), hfr_24 .x5 (by decide), hfr_23 .x5 (by decide), hfr_22 .x5 (by decide), hfr_21 .x5 (by decide), hfr_20 .x5 (by decide), hfr_19 .x5 (by decide), hfr_18 .x5 (by decide), hfr_17 .x5 (by decide), hfr_16 .x5 (by decide), hfr_15 .x5 (by decide), hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hfr_9 .x5 (by decide), hfr_8 .x5 (by decide), hfr_7 .x5 (by decide), hval_6]
  have hfin_t1 : s_67.getReg .x6 = w_34 := by rw [hfr_67 .x6 (by decide), hfr_66 .x6 (by decide), hfr_65 .x6 (by decide), hfr_64 .x6 (by decide), hfr_63 .x6 (by decide), hfr_62 .x6 (by decide), hfr_61 .x6 (by decide), hfr_60 .x6 (by decide), hfr_59 .x6 (by decide), hfr_58 .x6 (by decide), hfr_57 .x6 (by decide), hfr_56 .x6 (by decide), hfr_55 .x6 (by decide), hfr_54 .x6 (by decide), hfr_53 .x6 (by decide), hfr_52 .x6 (by decide), hfr_51 .x6 (by decide), hfr_50 .x6 (by decide), hfr_49 .x6 (by decide), hfr_48 .x6 (by decide), hfr_47 .x6 (by decide), hfr_46 .x6 (by decide), hfr_45 .x6 (by decide), hfr_44 .x6 (by decide), hfr_43 .x6 (by decide), hfr_42 .x6 (by decide), hfr_41 .x6 (by decide), hfr_40 .x6 (by decide), hfr_39 .x6 (by decide), hfr_38 .x6 (by decide), hfr_37 .x6 (by decide), hfr_36 .x6 (by decide), hfr_35 .x6 (by decide), hval_34]
  have hfin_t2 : s_67.getReg .x7 = w_56 := by rw [hfr_67 .x7 (by decide), hfr_66 .x7 (by decide), hfr_65 .x7 (by decide), hfr_64 .x7 (by decide), hfr_63 .x7 (by decide), hfr_62 .x7 (by decide), hfr_61 .x7 (by decide), hfr_60 .x7 (by decide), hfr_59 .x7 (by decide), hfr_58 .x7 (by decide), hfr_57 .x7 (by decide), hval_56]
  have hra_fin : s_67.getReg .x1 = pcOf retIdx := (hcs_67 .x1 (by decide)).trans hra
  rcases step_store4_ret (idx := 590) (r0 := .x5) (r1 := .x6) (r2 := .x7) (r3 := .x28)
    (fun st h => Prog.f_590 st h) (fun st h => Prog.f_591 st h) (fun st h => Prog.f_592 st h)
    (fun st h => Prog.f_593 st h) (fun st h => Prog.f_594 st h)
    hpc_67 hfin_a0 hra_fin hret hdst
    with ⟨s_fin, hr_fin, hpc_fin, hread_fin, hmem_fin, hreg_fin⟩
  refine ⟨s_fin, (hrun_67.thenDo hr_fin).mono (by decide), hpc_fin, ?_, ?_, hcs_67.of_all hreg_fin⟩
  · rw [hread_fin, hfin_t0, hfin_t1, hfin_t2, hval_67]
    -- Step-by-step peel of the 10 schoolbook limb products via acc_add_at3 / acc_add_at2 / acc_add_at1!
    have hm_init : pack4Bv w_6 w_7 0#64 0#64 =
        BitVec.ofNat 256 ((s.getMem (BitVec.ofNat 64 src1)).toNat * (s.getMem (BitVec.ofNat 64 src2)).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [pack4Bv_toNat, BitVec.toNat_ofNat]
      have hmul := mul_mulhu_nat (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 src2))
      have hlt : (s.getMem (BitVec.ofNat 64 src1)).toNat * (s.getMem (BitVec.ofNat 64 src2)).toNat < 2 ^ 256 := by
        have := (s.getMem (BitVec.ofNat 64 src1)).isLt; have := (s.getMem (BitVec.ofNat 64 src2)).isLt; nlinarith
      rw [Nat.mod_eq_of_lt hlt]; unfold pack4; dsimp only [w_6, w_7]; simp only [BitVec.toNat_zero, mul_zero, add_zero]; linarith
    have hp1 : pack4Bv w_6 w_12 w_16 w_19 = pack4Bv w_6 w_7 0#64 0#64 +
        BitVec.ofNat 256 (2 ^ 64 * ((s.getMem (BitVec.ofNat 64 (src1 + 8))).toNat * (s.getMem (BitVec.ofNat 64 src2)).toNat)) := by
      have h := acc_add_at1 w_6 w_7 0#64 0#64 w_10 w_11
      have hm := mul_mulhu_nat (s.getMem (BitVec.ofNat 64 (src1 + 8))) (s.getMem (BitVec.ofNat 64 src2))
      change pack4Bv w_6 w_12 w_16 w_19 = pack4Bv w_6 w_7 0#64 0#64 + BitVec.ofNat 256 (2 ^ 64 * (w_10.toNat + 2 ^ 64 * w_11.toNat)) at h
      dsimp only [w_10, w_11] at h; rw [hm] at h; exact h
    have hp2 : pack4Bv w_6 w_12 w_22 w_26 = pack4Bv w_6 w_12 w_16 w_19 +
        BitVec.ofNat 256 (2 ^ 128 * ((s.getMem (BitVec.ofNat 64 (src1 + 16))).toNat * (s.getMem (BitVec.ofNat 64 src2)).toNat)) := by
      have h := acc_add_at2 w_6 w_12 w_16 w_19 w_20 w_21
      have hm := mul_mulhu_nat (s.getMem (BitVec.ofNat 64 (src1 + 16))) (s.getMem (BitVec.ofNat 64 src2))
      change pack4Bv w_6 w_12 w_22 w_26 = pack4Bv w_6 w_12 w_16 w_19 + BitVec.ofNat 256 (2 ^ 128 * (w_20.toNat + 2 ^ 64 * w_21.toNat)) at h
      dsimp only [w_20, w_21] at h; rw [hm] at h; exact h
    have hp3 : pack4Bv w_6 w_12 w_22 w_30 = pack4Bv w_6 w_12 w_22 w_26 +
        BitVec.ofNat 256 (2 ^ 192 * w_29.toNat) := acc_add_at3 w_6 w_12 w_22 w_26 w_29
    have hp4 : pack4Bv w_6 w_34 w_38 w_41 = pack4Bv w_6 w_12 w_22 w_30 +
        BitVec.ofNat 256 (2 ^ 64 * ((s.getMem (BitVec.ofNat 64 src1)).toNat * (s.getMem (BitVec.ofNat 64 (src2 + 8))).toNat)) := by
      have h := acc_add_at1 w_6 w_12 w_22 w_30 w_32 w_33
      have hm := mul_mulhu_nat (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 (src2 + 8)))
      change pack4Bv w_6 w_34 w_38 w_41 = pack4Bv w_6 w_12 w_22 w_30 + BitVec.ofNat 256 (2 ^ 64 * (w_32.toNat + 2 ^ 64 * w_33.toNat)) at h
      dsimp only [w_32, w_33] at h; rw [hm] at h; exact h
    have hp5 : pack4Bv w_6 w_34 w_44 w_48 = pack4Bv w_6 w_34 w_38 w_41 +
        BitVec.ofNat 256 (2 ^ 128 * ((s.getMem (BitVec.ofNat 64 (src1 + 8))).toNat * (s.getMem (BitVec.ofNat 64 (src2 + 8))).toNat)) := by
      have h := acc_add_at2 w_6 w_34 w_38 w_41 w_42 w_43
      have hm := mul_mulhu_nat (s.getMem (BitVec.ofNat 64 (src1 + 8))) (s.getMem (BitVec.ofNat 64 (src2 + 8)))
      change pack4Bv w_6 w_34 w_44 w_48 = pack4Bv w_6 w_34 w_38 w_41 + BitVec.ofNat 256 (2 ^ 128 * (w_42.toNat + 2 ^ 64 * w_43.toNat)) at h
      dsimp only [w_42, w_43] at h; rw [hm] at h; exact h
    have hp6 : pack4Bv w_6 w_34 w_44 w_52 = pack4Bv w_6 w_34 w_44 w_48 +
        BitVec.ofNat 256 (2 ^ 192 * w_51.toNat) := acc_add_at3 w_6 w_34 w_44 w_48 w_51
    have hp7 : pack4Bv w_6 w_34 w_56 w_60 = pack4Bv w_6 w_34 w_44 w_52 +
        BitVec.ofNat 256 (2 ^ 128 * ((s.getMem (BitVec.ofNat 64 src1)).toNat * (s.getMem (BitVec.ofNat 64 (src2 + 16))).toNat)) := by
      have h := acc_add_at2 w_6 w_34 w_44 w_52 w_54 w_55
      have hm := mul_mulhu_nat (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 (src2 + 16)))
      change pack4Bv w_6 w_34 w_56 w_60 = pack4Bv w_6 w_34 w_44 w_52 + BitVec.ofNat 256 (2 ^ 128 * (w_54.toNat + 2 ^ 64 * w_55.toNat)) at h
      dsimp only [w_54, w_55] at h; rw [hm] at h; exact h
    have hp8 : pack4Bv w_6 w_34 w_56 w_64 = pack4Bv w_6 w_34 w_56 w_60 +
        BitVec.ofNat 256 (2 ^ 192 * w_63.toNat) := acc_add_at3 w_6 w_34 w_56 w_60 w_63
    have hp9 : pack4Bv w_6 w_34 w_56 w_67 = pack4Bv w_6 w_34 w_56 w_64 +
        BitVec.ofNat 256 (2 ^ 192 * w_66.toNat) := acc_add_at3 w_6 w_34 w_56 w_64 w_66
    rw [hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, hm_init]
    exact (pack4Bv_mul_decomp
      (s.getMem (BitVec.ofNat 64 src1)) (s.getMem (BitVec.ofNat 64 (src1 + 8)))
      (s.getMem (BitVec.ofNat 64 (src1 + 16))) (s.getMem (BitVec.ofNat 64 (src1 + 24)))
      (s.getMem (BitVec.ofNat 64 src2)) (s.getMem (BitVec.ofNat 64 (src2 + 8)))
      (s.getMem (BitVec.ofNat 64 (src2 + 16))) (s.getMem (BitVec.ofNat 64 (src2 + 24)))).symm
  · exact (MemEqOutside.of_eq hmem_67 dst (dst + 32)).trans hmem_fin


/-! ## 6. `i256_udiv` (indices 595..658, ≤ 11800 cycles) -/

private theorem step_udiv_shift {regions : MemoryRegions} {s : State}
    {a0v a1v q0 q1 q2 q3 r0 r1 r2 r3 d0 d1 d2 d3 : Word}
    (hpc : s.pc = pcOf 608)
    (ha0 : s.getReg .x10 = a0v) (ha1 : s.getReg .x11 = a1v)
    (hq0 : s.getReg .x13 = q0) (hq1 : s.getReg .x14 = q1) (hq2 : s.getReg .x15 = q2) (hq3 : s.getReg .x16 = q3)
    (hr0 : s.getReg .x5 = r0) (hr1 : s.getReg .x6 = r1) (hr2 : s.getReg .x7 = r2) (hr3 : s.getReg .x28 = r3)
    (hd0 : s.getReg .x29 = d0) (hd1 : s.getReg .x30 = d1) (hd2 : s.getReg .x31 = d2) (hd3 : s.getReg .x17 = d3) :
    ∃ s' r0' r1' r2' r3' q0' q1' q2' q3',
      RunsWithin regions Prog.image s s' 22 ∧ s'.pc = pcOf 630 ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = a0v ∧ s'.getReg .x11 = a1v ∧
      s'.getReg .x5 = r0' ∧ s'.getReg .x6 = r1' ∧ s'.getReg .x7 = r2' ∧ s'.getReg .x28 = r3' ∧
      s'.getReg .x13 = q0' ∧ s'.getReg .x14 = q1' ∧ s'.getReg .x15 = q2' ∧ s'.getReg .x16 = q3' ∧
      s'.getReg .x29 = d0 ∧ s'.getReg .x30 = d1 ∧ s'.getReg .x31 = d2 ∧ s'.getReg .x17 = d3 ∧
      PreservesCalleeSaved s s' ∧
      pack4 r0' r1' r2' r3' = (2 * pack4 r0 r1 r2 r3 + pack4 q0 q1 q2 q3 / 2 ^ 255) % 2 ^ 256 ∧
      pack4 q0' q1' q2' q3' = (2 * pack4 q0 q1 q2 q3) % 2 ^ 256 ∧
      q0'.toNat % 2 = 0 := by

  rcases step_srli (regions := regions) (Prog.f_608 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (q3 >>> 63)
  have hval_1 : s_1.getReg .x3 = w_1 := by rw [hrd_1 (by decide), hq3]; rfl
  have hcs_1 : PreservesCalleeSaved s s_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_t3_1 : s_1.getReg .x28 = r3 := by rw [hfr_1 .x28 (by decide), hr3]
  rcases step_slli (regions := regions) (Prog.f_609 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (r3 <<< 1)
  have hval_2 : s_2.getReg .x28 = w_2 := by rw [hrd_2 (by decide), h_t3_1]; rfl
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hrun_2 := hr_1.thenDo hr_2
  have hcs_2 : PreservesCalleeSaved s s_2 := hcs_1.step hfr_2 (by decide)
  have h_t2_2 : s_2.getReg .x7 = r2 := by rw [hfr_2 .x7 (by decide), hfr_1 .x7 (by decide), hr2]
  rcases step_srli (regions := regions) (Prog.f_610 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (r2 >>> 63)
  have hval_3 : s_3.getReg .x4 = w_3 := by rw [hrd_3 (by decide), h_t2_2]; rfl
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hrun_3 := hrun_2.thenDo hr_3
  have hcs_3 : PreservesCalleeSaved s s_3 := hcs_2.step hfr_3 (by decide)
  have h_t3_3 : s_3.getReg .x28 = w_2 := by rw [hfr_3 .x28 (by decide), hval_2]
  rcases step_or (regions := regions) (Prog.f_611 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (w_2 ||| w_3)
  have hval_4 : s_4.getReg .x28 = w_4 := by rw [hrd_4 (by decide), h_t3_3, hval_3]
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hrun_4 := hrun_3.thenDo hr_4
  have hcs_4 : PreservesCalleeSaved s s_4 := hcs_3.step hfr_4 (by decide)
  have h_t2_4 : s_4.getReg .x7 = r2 := by rw [hfr_4 .x7 (by decide), hfr_3 .x7 (by decide), h_t2_2]
  rcases step_slli (regions := regions) (Prog.f_612 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (r2 <<< 1)
  have hval_5 : s_5.getReg .x7 = w_5 := by rw [hrd_5 (by decide), h_t2_4]; rfl
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hrun_5 := hrun_4.thenDo hr_5
  have hcs_5 : PreservesCalleeSaved s s_5 := hcs_4.step hfr_5 (by decide)
  have h_t1_5 : s_5.getReg .x6 = r1 := by rw [hfr_5 .x6 (by decide), hfr_4 .x6 (by decide), hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), hfr_1 .x6 (by decide), hr1]
  rcases step_srli (regions := regions) (Prog.f_613 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (r1 >>> 63)
  have hval_6 : s_6.getReg .x4 = w_6 := by rw [hrd_6 (by decide), h_t1_5]; rfl
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hrun_6 := hrun_5.thenDo hr_6
  have hcs_6 : PreservesCalleeSaved s s_6 := hcs_5.step hfr_6 (by decide)
  have h_t2_6 : s_6.getReg .x7 = w_5 := by rw [hfr_6 .x7 (by decide), hval_5]
  rcases step_or (regions := regions) (Prog.f_614 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_5 ||| w_6)
  have hval_7 : s_7.getReg .x7 = w_7 := by rw [hrd_7 (by decide), h_t2_6, hval_6]
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hrun_7 := hrun_6.thenDo hr_7
  have hcs_7 : PreservesCalleeSaved s s_7 := hcs_6.step hfr_7 (by decide)
  have h_t1_7 : s_7.getReg .x6 = r1 := by rw [hfr_7 .x6 (by decide), hfr_6 .x6 (by decide), h_t1_5]
  rcases step_slli (regions := regions) (Prog.f_615 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (r1 <<< 1)
  have hval_8 : s_8.getReg .x6 = w_8 := by rw [hrd_8 (by decide), h_t1_7]; rfl
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hrun_8 := hrun_7.thenDo hr_8
  have hcs_8 : PreservesCalleeSaved s s_8 := hcs_7.step hfr_8 (by decide)
  have h_t0_8 : s_8.getReg .x5 = r0 := by rw [hfr_8 .x5 (by decide), hfr_7 .x5 (by decide), hfr_6 .x5 (by decide), hfr_5 .x5 (by decide), hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), hr0]
  rcases step_srli (regions := regions) (Prog.f_616 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (r0 >>> 63)
  have hval_9 : s_9.getReg .x4 = w_9 := by rw [hrd_9 (by decide), h_t0_8]; rfl
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hrun_9 := hrun_8.thenDo hr_9
  have hcs_9 : PreservesCalleeSaved s s_9 := hcs_8.step hfr_9 (by decide)
  have h_t1_9 : s_9.getReg .x6 = w_8 := by rw [hfr_9 .x6 (by decide), hval_8]
  rcases step_or (regions := regions) (Prog.f_617 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (w_8 ||| w_9)
  have hval_10 : s_10.getReg .x6 = w_10 := by rw [hrd_10 (by decide), h_t1_9, hval_9]
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hrun_10 := hrun_9.thenDo hr_10
  have hcs_10 : PreservesCalleeSaved s s_10 := hcs_9.step hfr_10 (by decide)
  have h_t0_10 : s_10.getReg .x5 = r0 := by rw [hfr_10 .x5 (by decide), hfr_9 .x5 (by decide), h_t0_8]
  rcases step_slli (regions := regions) (Prog.f_618 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (r0 <<< 1)
  have hval_11 : s_11.getReg .x5 = w_11 := by rw [hrd_11 (by decide), h_t0_10]; rfl
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hrun_11 := hrun_10.thenDo hr_11
  have hcs_11 : PreservesCalleeSaved s s_11 := hcs_10.step hfr_11 (by decide)
  have h_gp_11 : s_11.getReg .x3 = w_1 := by rw [hfr_11 .x3 (by decide), hfr_10 .x3 (by decide), hfr_9 .x3 (by decide), hfr_8 .x3 (by decide), hfr_7 .x3 (by decide), hfr_6 .x3 (by decide), hfr_5 .x3 (by decide), hfr_4 .x3 (by decide), hfr_3 .x3 (by decide), hfr_2 .x3 (by decide), hval_1]
  rcases step_or (regions := regions) (Prog.f_619 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_11 ||| w_1)
  have hval_12 : s_12.getReg .x5 = w_12 := by rw [hrd_12 (by decide), hval_11, h_gp_11]
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hrun_12 := hrun_11.thenDo hr_12
  have hcs_12 : PreservesCalleeSaved s s_12 := hcs_11.step hfr_12 (by decide)
  have h_a6_12 : s_12.getReg .x16 = q3 := by rw [hfr_12 .x16 (by decide), hfr_11 .x16 (by decide), hfr_10 .x16 (by decide), hfr_9 .x16 (by decide), hfr_8 .x16 (by decide), hfr_7 .x16 (by decide), hfr_6 .x16 (by decide), hfr_5 .x16 (by decide), hfr_4 .x16 (by decide), hfr_3 .x16 (by decide), hfr_2 .x16 (by decide), hfr_1 .x16 (by decide), hq3]
  rcases step_slli (regions := regions) (Prog.f_620 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (q3 <<< 1)
  have hval_13 : s_13.getReg .x16 = w_13 := by rw [hrd_13 (by decide), h_a6_12]; rfl
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hrun_13 := hrun_12.thenDo hr_13
  have hcs_13 : PreservesCalleeSaved s s_13 := hcs_12.step hfr_13 (by decide)
  have h_a5_13 : s_13.getReg .x15 = q2 := by rw [hfr_13 .x15 (by decide), hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), hq2]
  rcases step_srli (regions := regions) (Prog.f_621 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (q2 >>> 63)
  have hval_14 : s_14.getReg .x4 = w_14 := by rw [hrd_14 (by decide), h_a5_13]; rfl
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have hrun_14 := hrun_13.thenDo hr_14
  have hcs_14 : PreservesCalleeSaved s s_14 := hcs_13.step hfr_14 (by decide)
  have h_a6_14 : s_14.getReg .x16 = w_13 := by rw [hfr_14 .x16 (by decide), hval_13]
  rcases step_or (regions := regions) (Prog.f_622 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_13 ||| w_14)
  have hval_15 : s_15.getReg .x16 = w_15 := by rw [hrd_15 (by decide), h_a6_14, hval_14]
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have hrun_15 := hrun_14.thenDo hr_15
  have hcs_15 : PreservesCalleeSaved s s_15 := hcs_14.step hfr_15 (by decide)
  have h_a5_15 : s_15.getReg .x15 = q2 := by rw [hfr_15 .x15 (by decide), hfr_14 .x15 (by decide), h_a5_13]
  rcases step_slli (regions := regions) (Prog.f_623 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (q2 <<< 1)
  have hval_16 : s_16.getReg .x15 = w_16 := by rw [hrd_16 (by decide), h_a5_15]; rfl
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have hrun_16 := hrun_15.thenDo hr_16
  have hcs_16 : PreservesCalleeSaved s s_16 := hcs_15.step hfr_16 (by decide)
  have h_a4_16 : s_16.getReg .x14 = q1 := by rw [hfr_16 .x14 (by decide), hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), hq1]
  rcases step_srli (regions := regions) (Prog.f_624 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (q1 >>> 63)
  have hval_17 : s_17.getReg .x4 = w_17 := by rw [hrd_17 (by decide), h_a4_16]; rfl
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have hrun_17 := hrun_16.thenDo hr_17
  have hcs_17 : PreservesCalleeSaved s s_17 := hcs_16.step hfr_17 (by decide)
  have h_a5_17 : s_17.getReg .x15 = w_16 := by rw [hfr_17 .x15 (by decide), hval_16]
  rcases step_or (regions := regions) (Prog.f_625 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_16 ||| w_17)
  have hval_18 : s_18.getReg .x15 = w_18 := by rw [hrd_18 (by decide), h_a5_17, hval_17]
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have hrun_18 := hrun_17.thenDo hr_18
  have hcs_18 : PreservesCalleeSaved s s_18 := hcs_17.step hfr_18 (by decide)
  have h_a4_18 : s_18.getReg .x14 = q1 := by rw [hfr_18 .x14 (by decide), hfr_17 .x14 (by decide), h_a4_16]
  rcases step_slli (regions := regions) (Prog.f_626 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  let w_19 : Word := (q1 <<< 1)
  have hval_19 : s_19.getReg .x14 = w_19 := by rw [hrd_19 (by decide), h_a4_18]; rfl
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have hrun_19 := hrun_18.thenDo hr_19
  have hcs_19 : PreservesCalleeSaved s s_19 := hcs_18.step hfr_19 (by decide)
  have h_a3_19 : s_19.getReg .x13 = q0 := by rw [hfr_19 .x13 (by decide), hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), hq0]
  rcases step_srli (regions := regions) (Prog.f_627 s_19 hpc_19) hpc_19 with ⟨s_20, hr_20, hpc_20, hm_20, hrd_20, hfr_20⟩
  let w_20 : Word := (q0 >>> 63)
  have hval_20 : s_20.getReg .x4 = w_20 := by rw [hrd_20 (by decide), h_a3_19]; rfl
  have hmem_20 : s_20.mem = s.mem := hm_20.trans hmem_19
  have hrun_20 := hrun_19.thenDo hr_20
  have hcs_20 : PreservesCalleeSaved s s_20 := hcs_19.step hfr_20 (by decide)
  have h_a4_20 : s_20.getReg .x14 = w_19 := by rw [hfr_20 .x14 (by decide), hval_19]
  rcases step_or (regions := regions) (Prog.f_628 s_20 hpc_20) hpc_20 with ⟨s_21, hr_21, hpc_21, hm_21, hrd_21, hfr_21⟩
  let w_21 : Word := (w_19 ||| w_20)
  have hval_21 : s_21.getReg .x14 = w_21 := by rw [hrd_21 (by decide), h_a4_20, hval_20]
  have hmem_21 : s_21.mem = s.mem := hm_21.trans hmem_20
  have hrun_21 := hrun_20.thenDo hr_21
  have hcs_21 : PreservesCalleeSaved s s_21 := hcs_20.step hfr_21 (by decide)
  have h_a3_21 : s_21.getReg .x13 = q0 := by rw [hfr_21 .x13 (by decide), hfr_20 .x13 (by decide), h_a3_19]
  rcases step_slli (regions := regions) (Prog.f_629 s_21 hpc_21) hpc_21 with ⟨s_22, hr_22, hpc_22, hm_22, hrd_22, hfr_22⟩
  let w_22 : Word := (q0 <<< 1)
  have hval_22 : s_22.getReg .x13 = w_22 := by rw [hrd_22 (by decide), h_a3_21]; rfl
  have hmem_22 : s_22.mem = s.mem := hm_22.trans hmem_21
  have hrun_22 := hrun_21.thenDo hr_22
  have hcs_22 : PreservesCalleeSaved s s_22 := hcs_21.step hfr_22 (by decide)
  have hfin_a0 : s_22.getReg .x10 = a0v := by rw [hfr_22 .x10 (by decide), hfr_21 .x10 (by decide), hfr_20 .x10 (by decide), hfr_19 .x10 (by decide), hfr_18 .x10 (by decide), hfr_17 .x10 (by decide), hfr_16 .x10 (by decide), hfr_15 .x10 (by decide), hfr_14 .x10 (by decide), hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hfr_9 .x10 (by decide), hfr_8 .x10 (by decide), hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have hfin_a1 : s_22.getReg .x11 = a1v := by rw [hfr_22 .x11 (by decide), hfr_21 .x11 (by decide), hfr_20 .x11 (by decide), hfr_19 .x11 (by decide), hfr_18 .x11 (by decide), hfr_17 .x11 (by decide), hfr_16 .x11 (by decide), hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  have hfin_a4 : s_22.getReg .x14 = w_21 := by rw [hfr_22 .x14 (by decide), hval_21]
  have hfin_a5 : s_22.getReg .x15 = w_18 := by rw [hfr_22 .x15 (by decide), hfr_21 .x15 (by decide), hfr_20 .x15 (by decide), hfr_19 .x15 (by decide), hval_18]
  have hfin_a6 : s_22.getReg .x16 = w_15 := by rw [hfr_22 .x16 (by decide), hfr_21 .x16 (by decide), hfr_20 .x16 (by decide), hfr_19 .x16 (by decide), hfr_18 .x16 (by decide), hfr_17 .x16 (by decide), hfr_16 .x16 (by decide), hval_15]
  have hfin_t0 : s_22.getReg .x5 = w_12 := by rw [hfr_22 .x5 (by decide), hfr_21 .x5 (by decide), hfr_20 .x5 (by decide), hfr_19 .x5 (by decide), hfr_18 .x5 (by decide), hfr_17 .x5 (by decide), hfr_16 .x5 (by decide), hfr_15 .x5 (by decide), hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hval_12]
  have hfin_t1 : s_22.getReg .x6 = w_10 := by rw [hfr_22 .x6 (by decide), hfr_21 .x6 (by decide), hfr_20 .x6 (by decide), hfr_19 .x6 (by decide), hfr_18 .x6 (by decide), hfr_17 .x6 (by decide), hfr_16 .x6 (by decide), hfr_15 .x6 (by decide), hfr_14 .x6 (by decide), hfr_13 .x6 (by decide), hfr_12 .x6 (by decide), hfr_11 .x6 (by decide), hval_10]
  have hfin_t2 : s_22.getReg .x7 = w_7 := by rw [hfr_22 .x7 (by decide), hfr_21 .x7 (by decide), hfr_20 .x7 (by decide), hfr_19 .x7 (by decide), hfr_18 .x7 (by decide), hfr_17 .x7 (by decide), hfr_16 .x7 (by decide), hfr_15 .x7 (by decide), hfr_14 .x7 (by decide), hfr_13 .x7 (by decide), hfr_12 .x7 (by decide), hfr_11 .x7 (by decide), hfr_10 .x7 (by decide), hfr_9 .x7 (by decide), hfr_8 .x7 (by decide), hval_7]
  have hfin_t3 : s_22.getReg .x28 = w_4 := by rw [hfr_22 .x28 (by decide), hfr_21 .x28 (by decide), hfr_20 .x28 (by decide), hfr_19 .x28 (by decide), hfr_18 .x28 (by decide), hfr_17 .x28 (by decide), hfr_16 .x28 (by decide), hfr_15 .x28 (by decide), hfr_14 .x28 (by decide), hfr_13 .x28 (by decide), hfr_12 .x28 (by decide), hfr_11 .x28 (by decide), hfr_10 .x28 (by decide), hfr_9 .x28 (by decide), hfr_8 .x28 (by decide), hfr_7 .x28 (by decide), hfr_6 .x28 (by decide), hfr_5 .x28 (by decide), hval_4]
  have hfin_t4 : s_22.getReg .x29 = d0 := by rw [hfr_22 .x29 (by decide), hfr_21 .x29 (by decide), hfr_20 .x29 (by decide), hfr_19 .x29 (by decide), hfr_18 .x29 (by decide), hfr_17 .x29 (by decide), hfr_16 .x29 (by decide), hfr_15 .x29 (by decide), hfr_14 .x29 (by decide), hfr_13 .x29 (by decide), hfr_12 .x29 (by decide), hfr_11 .x29 (by decide), hfr_10 .x29 (by decide), hfr_9 .x29 (by decide), hfr_8 .x29 (by decide), hfr_7 .x29 (by decide), hfr_6 .x29 (by decide), hfr_5 .x29 (by decide), hfr_4 .x29 (by decide), hfr_3 .x29 (by decide), hfr_2 .x29 (by decide), hfr_1 .x29 (by decide), hd0]
  have hfin_t5 : s_22.getReg .x30 = d1 := by rw [hfr_22 .x30 (by decide), hfr_21 .x30 (by decide), hfr_20 .x30 (by decide), hfr_19 .x30 (by decide), hfr_18 .x30 (by decide), hfr_17 .x30 (by decide), hfr_16 .x30 (by decide), hfr_15 .x30 (by decide), hfr_14 .x30 (by decide), hfr_13 .x30 (by decide), hfr_12 .x30 (by decide), hfr_11 .x30 (by decide), hfr_10 .x30 (by decide), hfr_9 .x30 (by decide), hfr_8 .x30 (by decide), hfr_7 .x30 (by decide), hfr_6 .x30 (by decide), hfr_5 .x30 (by decide), hfr_4 .x30 (by decide), hfr_3 .x30 (by decide), hfr_2 .x30 (by decide), hfr_1 .x30 (by decide), hd1]
  have hfin_t6 : s_22.getReg .x31 = d2 := by rw [hfr_22 .x31 (by decide), hfr_21 .x31 (by decide), hfr_20 .x31 (by decide), hfr_19 .x31 (by decide), hfr_18 .x31 (by decide), hfr_17 .x31 (by decide), hfr_16 .x31 (by decide), hfr_15 .x31 (by decide), hfr_14 .x31 (by decide), hfr_13 .x31 (by decide), hfr_12 .x31 (by decide), hfr_11 .x31 (by decide), hfr_10 .x31 (by decide), hfr_9 .x31 (by decide), hfr_8 .x31 (by decide), hfr_7 .x31 (by decide), hfr_6 .x31 (by decide), hfr_5 .x31 (by decide), hfr_4 .x31 (by decide), hfr_3 .x31 (by decide), hfr_2 .x31 (by decide), hfr_1 .x31 (by decide), hd2]
  have hfin_a7 : s_22.getReg .x17 = d3 := by rw [hfr_22 .x17 (by decide), hfr_21 .x17 (by decide), hfr_20 .x17 (by decide), hfr_19 .x17 (by decide), hfr_18 .x17 (by decide), hfr_17 .x17 (by decide), hfr_16 .x17 (by decide), hfr_15 .x17 (by decide), hfr_14 .x17 (by decide), hfr_13 .x17 (by decide), hfr_12 .x17 (by decide), hfr_11 .x17 (by decide), hfr_10 .x17 (by decide), hfr_9 .x17 (by decide), hfr_8 .x17 (by decide), hfr_7 .x17 (by decide), hfr_6 .x17 (by decide), hfr_5 .x17 (by decide), hfr_4 .x17 (by decide), hfr_3 .x17 (by decide), hfr_2 .x17 (by decide), hfr_1 .x17 (by decide), hd3]
  refine ⟨s_22, w_12, w_10, w_7, w_4,
    w_22, w_21, w_18, w_15,
    hrun_22.mono (by decide), hpc_22, hmem_22,
    hfin_a0, hfin_a1,
    hfin_t0, hfin_t1, hfin_t2, hfin_t3,
    hval_22, hfin_a4, hfin_a5, hfin_a6,
    hfin_t4, hfin_t5, hfin_t6, hfin_a7, hcs_22, ?_, ?_, ?_⟩
  · have htop : w_1.toNat = pack4 q0 q1 q2 q3 / 2 ^ 255 := by
      dsimp only [w_1]; rw [srli63_toNat]
      unfold pack4; have := q0.isLt; have := q1.isLt; have := q2.isLt; have := q3.isLt; omega
    have hbit : w_1.toNat ≤ 1 := by rw [htop]; have := pack4_lt q0 q1 q2 q3; omega
    have hsh := limb4_shl1_with_bit r0 r1 r2 r3 w_1 hbit
    rw [htop] at hsh; exact hsh
  · exact limb4_shl1_zero q0 q1 q2 q3
  · dsimp only [w_22]; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

private theorem step_udiv_cmp {regions : MemoryRegions} {s : State}
    {r0 r1 r2 r3 d0 d1 d2 d3 : Word}
    (hpc : s.pc = pcOf 630)
    (hr0 : s.getReg .x5 = r0) (hr1 : s.getReg .x6 = r1) (hr2 : s.getReg .x7 = r2) (hr3 : s.getReg .x28 = r3)
    (hd0 : s.getReg .x29 = d0) (hd1 : s.getReg .x30 = d1) (hd2 : s.getReg .x31 = d2) (hd3 : s.getReg .x17 = d3) :
    (pack4 r0 r1 r2 r3 < pack4 d0 d1 d2 d3 →
      ∃ s', RunsWithin regions Prog.image s s' 7 ∧ s'.pc = pcOf 652 ∧ s'.mem = s.mem ∧ ∀ r, s'.getReg r = s.getReg r) ∧
    (pack4 d0 d1 d2 d3 ≤ pack4 r0 r1 r2 r3 →
      ∃ s', RunsWithin regions Prog.image s s' 7 ∧ s'.pc = pcOf 637 ∧ s'.mem = s.mem ∧ ∀ r, s'.getReg r = s.getReg r) := by
  have hiff := limb4_lt_u_spec r0 r1 r2 r3 d0 d1 d2 d3
  have hult : ∀ a b : Word, BitVec.ult a b = true ↔ a.toNat < b.toNat := fun a b => by
    simp [BitVec.ult]
  have hultf : ∀ a b : Word, BitVec.ult a b = false ↔ b.toNat ≤ a.toNat := fun a b => by
    simp [BitVec.ult]
  constructor
  · intro hlt
    rw [hiff] at hlt
    rcases hlt with h3 | ⟨heq3, h2 | ⟨heq2, h1 | ⟨heq1, h0⟩⟩⟩
    · rcases step_bltu_true (regions := regions) (target := 652) (Prog.f_630 _ hpc) hpc (by rw [hr3, hd3, hult]; exact h3) (by decide)
        with ⟨s1, hr1', hpc1, hm1, hreg1⟩
      exact ⟨s1, hr1'.mono (by decide), hpc1, hm1, hreg1⟩
    · rcases step_bltu_false (regions := regions) (Prog.f_630 _ hpc) hpc (by rw [hr3, hd3, hultf, heq3]) with ⟨s1, hr1', hpc1, hm1, hreg1⟩
      rcases step_bne_false (regions := regions) (Prog.f_631 _ hpc1) hpc1 (by rw [hreg1, hreg1, hr3, hd3, heq3]) with ⟨s2, hr2', hpc2, hm2, hreg2⟩
      rcases step_bltu_true (regions := regions) (target := 652) (Prog.f_632 _ hpc2) hpc2 (by rw [hreg2, hreg2, hreg1, hreg1, hr2, hd2, hult]; exact h2) (by decide)
        with ⟨s3, hr3', hpc3, hm3, hreg3⟩
      exact ⟨s3, ((hr1'.thenDo hr2').thenDo hr3').mono (by decide), hpc3, hm3.trans (hm2.trans hm1),
        fun r => by rw [hreg3, hreg2, hreg1]⟩
    · rcases step_bltu_false (regions := regions) (Prog.f_630 _ hpc) hpc (by rw [hr3, hd3, hultf, heq3]) with ⟨s1, hr1', hpc1, hm1, hreg1⟩
      rcases step_bne_false (regions := regions) (Prog.f_631 _ hpc1) hpc1 (by rw [hreg1, hreg1, hr3, hd3, heq3]) with ⟨s2, hr2', hpc2, hm2, hreg2⟩
      rcases step_bltu_false (regions := regions) (Prog.f_632 _ hpc2) hpc2 (by rw [hreg2, hreg2, hreg1, hreg1, hr2, hd2, hultf, heq2])
        with ⟨s3, hr3', hpc3, hm3, hreg3⟩
      rcases step_bne_false (regions := regions) (Prog.f_633 _ hpc3) hpc3 (by rw [hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr2, hd2, heq2])
        with ⟨s4, hr4', hpc4, hm4, hreg4⟩
      rcases step_bltu_true (regions := regions) (target := 652) (Prog.f_634 _ hpc4) hpc4 (by rw [hreg4, hreg4, hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr1, hd1, hult]; exact h1) (by decide)
        with ⟨s5, hr5', hpc5, hm5, hreg5⟩
      exact ⟨s5, ((((hr1'.thenDo hr2').thenDo hr3').thenDo hr4').thenDo hr5').mono (by decide), hpc5,
        hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), fun r => by rw [hreg5, hreg4, hreg3, hreg2, hreg1]⟩
    · rcases step_bltu_false (regions := regions) (Prog.f_630 _ hpc) hpc (by rw [hr3, hd3, hultf, heq3]) with ⟨s1, hr1', hpc1, hm1, hreg1⟩
      rcases step_bne_false (regions := regions) (Prog.f_631 _ hpc1) hpc1 (by rw [hreg1, hreg1, hr3, hd3, heq3]) with ⟨s2, hr2', hpc2, hm2, hreg2⟩
      rcases step_bltu_false (regions := regions) (Prog.f_632 _ hpc2) hpc2 (by rw [hreg2, hreg2, hreg1, hreg1, hr2, hd2, hultf, heq2])
        with ⟨s3, hr3', hpc3, hm3, hreg3⟩
      rcases step_bne_false (regions := regions) (Prog.f_633 _ hpc3) hpc3 (by rw [hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr2, hd2, heq2])
        with ⟨s4, hr4', hpc4, hm4, hreg4⟩
      rcases step_bltu_false (regions := regions) (Prog.f_634 _ hpc4) hpc4 (by rw [hreg4, hreg4, hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr1, hd1, hultf, heq1])
        with ⟨s5, hr5', hpc5, hm5, hreg5⟩
      rcases step_bne_false (regions := regions) (Prog.f_635 _ hpc5) hpc5 (by rw [hreg5, hreg5, hreg4, hreg4, hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr1, hd1, heq1])
        with ⟨s6, hr6', hpc6, hm6, hreg6⟩
      rcases step_bltu_true (regions := regions) (target := 652) (Prog.f_636 _ hpc6) hpc6 (by rw [hreg6, hreg6, hreg5, hreg5, hreg4, hreg4, hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr0, hd0, hult]; exact h0) (by decide)
        with ⟨s7, hr7', hpc7, hm7, hreg7⟩
      exact ⟨s7, ((((((hr1'.thenDo hr2').thenDo hr3').thenDo hr4').thenDo hr5').thenDo hr6').thenDo hr7').mono (by decide),
        hpc7, hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
        fun r => by rw [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]⟩
  · intro hge
    have hnlt : ¬(pack4 r0 r1 r2 r3 < pack4 d0 d1 d2 d3) := by omega
    rw [hiff] at hnlt
    have h3ge : d3.toNat ≤ r3.toNat := by by_contra hc; exact hnlt (Or.inl (by omega))
    rcases step_bltu_false (regions := regions) (Prog.f_630 _ hpc) hpc (by rw [hr3, hd3, hultf]; exact h3ge) with ⟨s1, hr1', hpc1, hm1, hreg1⟩
    by_cases heq3 : r3 = d3
    · rcases step_bne_false (regions := regions) (Prog.f_631 _ hpc1) hpc1 (by rw [hreg1, hreg1, hr3, hd3, heq3]) with ⟨s2, hr2', hpc2, hm2, hreg2⟩
      have h2ge : d2.toNat ≤ r2.toNat := by by_contra hc; exact hnlt (Or.inr ⟨heq3, Or.inl (by omega)⟩)
      rcases step_bltu_false (regions := regions) (Prog.f_632 _ hpc2) hpc2 (by rw [hreg2, hreg2, hreg1, hreg1, hr2, hd2, hultf]; exact h2ge)
        with ⟨s3, hr3', hpc3, hm3, hreg3⟩
      by_cases heq2 : r2 = d2
      · rcases step_bne_false (regions := regions) (Prog.f_633 _ hpc3) hpc3 (by rw [hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr2, hd2, heq2])
          with ⟨s4, hr4', hpc4, hm4, hreg4⟩
        have h1ge : d1.toNat ≤ r1.toNat := by by_contra hc; exact hnlt (Or.inr ⟨heq3, Or.inr ⟨heq2, Or.inl (by omega)⟩⟩)
        rcases step_bltu_false (regions := regions) (Prog.f_634 _ hpc4) hpc4 (by rw [hreg4, hreg4, hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr1, hd1, hultf]; exact h1ge)
          with ⟨s5, hr5', hpc5, hm5, hreg5⟩
        by_cases heq1 : r1 = d1
        · rcases step_bne_false (regions := regions) (Prog.f_635 _ hpc5) hpc5 (by rw [hreg5, hreg5, hreg4, hreg4, hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr1, hd1, heq1])
            with ⟨s6, hr6', hpc6, hm6, hreg6⟩
          have h0ge : d0.toNat ≤ r0.toNat := by by_contra hc; exact hnlt (Or.inr ⟨heq3, Or.inr ⟨heq2, Or.inr ⟨heq1, by omega⟩⟩⟩)
          rcases step_bltu_false (regions := regions) (Prog.f_636 _ hpc6) hpc6 (by rw [hreg6, hreg6, hreg5, hreg5, hreg4, hreg4, hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr0, hd0, hultf]; exact h0ge)
            with ⟨s7, hr7', hpc7, hm7, hreg7⟩
          exact ⟨s7, ((((((hr1'.thenDo hr2').thenDo hr3').thenDo hr4').thenDo hr5').thenDo hr6').thenDo hr7').mono (by decide),
            hpc7, hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
            fun r => by rw [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]⟩
        · rcases step_bne_true (regions := regions) (target := 637) (Prog.f_635 _ hpc5) hpc5 (by rw [hreg5, hreg5, hreg4, hreg4, hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr1, hd1]; exact heq1) (by decide)
            with ⟨s6, hr6', hpc6, hm6, hreg6⟩
          exact ⟨s6, (((((hr1'.thenDo hr2').thenDo hr3').thenDo hr4').thenDo hr5').thenDo hr6').mono (by decide),
            hpc6, hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))),
            fun r => by rw [hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]⟩
      · rcases step_bne_true (regions := regions) (target := 637) (Prog.f_633 _ hpc3) hpc3 (by rw [hreg3, hreg3, hreg2, hreg2, hreg1, hreg1, hr2, hd2]; exact heq2) (by decide)
          with ⟨s4, hr4', hpc4, hm4, hreg4⟩
        exact ⟨s4, (((hr1'.thenDo hr2').thenDo hr3').thenDo hr4').mono (by decide),
          hpc4, hm4.trans (hm3.trans (hm2.trans hm1)), fun r => by rw [hreg4, hreg3, hreg2, hreg1]⟩
    · rcases step_bne_true (regions := regions) (target := 637) (Prog.f_631 _ hpc1) hpc1 (by rw [hreg1, hreg1, hr3, hd3]; exact heq3) (by decide)
        with ⟨s2, hr2', hpc2, hm2, hreg2⟩
      exact ⟨s2, (hr1'.thenDo hr2').mono (by decide), hpc2, hm2.trans hm1, fun r => by rw [hreg2, hreg1]⟩

private theorem step_udiv_sub {regions : MemoryRegions} {s : State}
    {a0v a1v q0 q1 q2 q3 r0 r1 r2 r3 d0 d1 d2 d3 : Word}
    (hpc : s.pc = pcOf 637)
    (ha0 : s.getReg .x10 = a0v) (ha1 : s.getReg .x11 = a1v)
    (hq0 : s.getReg .x13 = q0) (hq1 : s.getReg .x14 = q1) (hq2 : s.getReg .x15 = q2) (hq3 : s.getReg .x16 = q3)
    (hr0 : s.getReg .x5 = r0) (hr1 : s.getReg .x6 = r1) (hr2 : s.getReg .x7 = r2) (hr3 : s.getReg .x28 = r3)
    (hd0 : s.getReg .x29 = d0) (hd1 : s.getReg .x30 = d1) (hd2 : s.getReg .x31 = d2) (hd3 : s.getReg .x17 = d3)
    (hge : pack4 d0 d1 d2 d3 ≤ pack4 r0 r1 r2 r3)
    (heven : q0.toNat % 2 = 0) :
    ∃ s' r0' r1' r2' r3' q0',
      RunsWithin regions Prog.image s s' 15 ∧ s'.pc = pcOf 652 ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = a0v ∧ s'.getReg .x11 = a1v ∧
      s'.getReg .x5 = r0' ∧ s'.getReg .x6 = r1' ∧ s'.getReg .x7 = r2' ∧ s'.getReg .x28 = r3' ∧
      s'.getReg .x13 = q0' ∧ s'.getReg .x14 = q1 ∧ s'.getReg .x15 = q2 ∧ s'.getReg .x16 = q3 ∧
      s'.getReg .x29 = d0 ∧ s'.getReg .x30 = d1 ∧ s'.getReg .x31 = d2 ∧ s'.getReg .x17 = d3 ∧
      PreservesCalleeSaved s s' ∧
      pack4 r0' r1' r2' r3' = pack4 r0 r1 r2 r3 - pack4 d0 d1 d2 d3 ∧
      pack4 q0' q1 q2 q3 = pack4 q0 q1 q2 q3 + 1 := by

  rcases step_sltu (regions := regions) (Prog.f_637 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (if BitVec.ult r0 d0 then 1#64 else 0#64)
  have hval_1 : s_1.getReg .x3 = w_1 := by rw [hrd_1 (by decide), hr0, hd0]
  have hcs_1 : PreservesCalleeSaved s s_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_t0_1 : s_1.getReg .x5 = r0 := by rw [hfr_1 .x5 (by decide), hr0]
  have h_t4_1 : s_1.getReg .x29 = d0 := by rw [hfr_1 .x29 (by decide), hd0]
  rcases step_sub (regions := regions) (Prog.f_638 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (r0 - d0)
  have hval_2 : s_2.getReg .x5 = w_2 := by rw [hrd_2 (by decide), h_t0_1, h_t4_1]
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hrun_2 := hr_1.thenDo hr_2
  have hcs_2 : PreservesCalleeSaved s s_2 := hcs_1.step hfr_2 (by decide)
  have h_t1_2 : s_2.getReg .x6 = r1 := by rw [hfr_2 .x6 (by decide), hfr_1 .x6 (by decide), hr1]
  have h_t5_2 : s_2.getReg .x30 = d1 := by rw [hfr_2 .x30 (by decide), hfr_1 .x30 (by decide), hd1]
  rcases step_sltu (regions := regions) (Prog.f_639 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (if BitVec.ult r1 d1 then 1#64 else 0#64)
  have hval_3 : s_3.getReg .x12 = w_3 := by rw [hrd_3 (by decide), h_t1_2, h_t5_2]
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hrun_3 := hrun_2.thenDo hr_3
  have hcs_3 : PreservesCalleeSaved s s_3 := hcs_2.step hfr_3 (by decide)
  have h_t1_3 : s_3.getReg .x6 = r1 := by rw [hfr_3 .x6 (by decide), h_t1_2]
  have h_t5_3 : s_3.getReg .x30 = d1 := by rw [hfr_3 .x30 (by decide), h_t5_2]
  rcases step_sub (regions := regions) (Prog.f_640 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (r1 - d1)
  have hval_4 : s_4.getReg .x4 = w_4 := by rw [hrd_4 (by decide), h_t1_3, h_t5_3]
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hrun_4 := hrun_3.thenDo hr_4
  have hcs_4 : PreservesCalleeSaved s s_4 := hcs_3.step hfr_4 (by decide)
  have h_gp_4 : s_4.getReg .x3 = w_1 := by rw [hfr_4 .x3 (by decide), hfr_3 .x3 (by decide), hfr_2 .x3 (by decide), hval_1]
  rcases step_sltu (regions := regions) (Prog.f_641 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (if BitVec.ult w_4 w_1 then 1#64 else 0#64)
  have hval_5 : s_5.getReg .x6 = w_5 := by rw [hrd_5 (by decide), hval_4, h_gp_4]
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hrun_5 := hrun_4.thenDo hr_5
  have hcs_5 : PreservesCalleeSaved s s_5 := hcs_4.step hfr_5 (by decide)
  have h_a2_5 : s_5.getReg .x12 = w_3 := by rw [hfr_5 .x12 (by decide), hfr_4 .x12 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_642 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (w_3 + w_5)
  have hval_6 : s_6.getReg .x12 = w_6 := by rw [hrd_6 (by decide), h_a2_5, hval_5]
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hrun_6 := hrun_5.thenDo hr_6
  have hcs_6 : PreservesCalleeSaved s s_6 := hcs_5.step hfr_6 (by decide)
  have h_tp_6 : s_6.getReg .x4 = w_4 := by rw [hfr_6 .x4 (by decide), hfr_5 .x4 (by decide), hval_4]
  have h_gp_6 : s_6.getReg .x3 = w_1 := by rw [hfr_6 .x3 (by decide), hfr_5 .x3 (by decide), h_gp_4]
  rcases step_sub (regions := regions) (Prog.f_643 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_4 - w_1)
  have hval_7 : s_7.getReg .x6 = w_7 := by rw [hrd_7 (by decide), h_tp_6, h_gp_6]
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hrun_7 := hrun_6.thenDo hr_7
  have hcs_7 : PreservesCalleeSaved s s_7 := hcs_6.step hfr_7 (by decide)
  have h_t2_7 : s_7.getReg .x7 = r2 := by rw [hfr_7 .x7 (by decide), hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hfr_4 .x7 (by decide), hfr_3 .x7 (by decide), hfr_2 .x7 (by decide), hfr_1 .x7 (by decide), hr2]
  have h_t6_7 : s_7.getReg .x31 = d2 := by rw [hfr_7 .x31 (by decide), hfr_6 .x31 (by decide), hfr_5 .x31 (by decide), hfr_4 .x31 (by decide), hfr_3 .x31 (by decide), hfr_2 .x31 (by decide), hfr_1 .x31 (by decide), hd2]
  rcases step_sltu (regions := regions) (Prog.f_644 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult r2 d2 then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x3 = w_8 := by rw [hrd_8 (by decide), h_t2_7, h_t6_7]
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hrun_8 := hrun_7.thenDo hr_8
  have hcs_8 : PreservesCalleeSaved s s_8 := hcs_7.step hfr_8 (by decide)
  have h_t2_8 : s_8.getReg .x7 = r2 := by rw [hfr_8 .x7 (by decide), h_t2_7]
  have h_t6_8 : s_8.getReg .x31 = d2 := by rw [hfr_8 .x31 (by decide), h_t6_7]
  rcases step_sub (regions := regions) (Prog.f_645 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (r2 - d2)
  have hval_9 : s_9.getReg .x4 = w_9 := by rw [hrd_9 (by decide), h_t2_8, h_t6_8]
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hrun_9 := hrun_8.thenDo hr_9
  have hcs_9 : PreservesCalleeSaved s s_9 := hcs_8.step hfr_9 (by decide)
  have h_a2_9 : s_9.getReg .x12 = w_6 := by rw [hfr_9 .x12 (by decide), hfr_8 .x12 (by decide), hfr_7 .x12 (by decide), hval_6]
  rcases step_sltu (regions := regions) (Prog.f_646 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (if BitVec.ult w_9 w_6 then 1#64 else 0#64)
  have hval_10 : s_10.getReg .x7 = w_10 := by rw [hrd_10 (by decide), hval_9, h_a2_9]
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hrun_10 := hrun_9.thenDo hr_10
  have hcs_10 : PreservesCalleeSaved s s_10 := hcs_9.step hfr_10 (by decide)
  have h_gp_10 : s_10.getReg .x3 = w_8 := by rw [hfr_10 .x3 (by decide), hfr_9 .x3 (by decide), hval_8]
  rcases step_add (regions := regions) (Prog.f_647 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (w_8 + w_10)
  have hval_11 : s_11.getReg .x3 = w_11 := by rw [hrd_11 (by decide), h_gp_10, hval_10]
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hrun_11 := hrun_10.thenDo hr_11
  have hcs_11 : PreservesCalleeSaved s s_11 := hcs_10.step hfr_11 (by decide)
  have h_tp_11 : s_11.getReg .x4 = w_9 := by rw [hfr_11 .x4 (by decide), hfr_10 .x4 (by decide), hval_9]
  have h_a2_11 : s_11.getReg .x12 = w_6 := by rw [hfr_11 .x12 (by decide), hfr_10 .x12 (by decide), h_a2_9]
  rcases step_sub (regions := regions) (Prog.f_648 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_9 - w_6)
  have hval_12 : s_12.getReg .x7 = w_12 := by rw [hrd_12 (by decide), h_tp_11, h_a2_11]
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hrun_12 := hrun_11.thenDo hr_12
  have hcs_12 : PreservesCalleeSaved s s_12 := hcs_11.step hfr_12 (by decide)
  have h_t3_12 : s_12.getReg .x28 = r3 := by rw [hfr_12 .x28 (by decide), hfr_11 .x28 (by decide), hfr_10 .x28 (by decide), hfr_9 .x28 (by decide), hfr_8 .x28 (by decide), hfr_7 .x28 (by decide), hfr_6 .x28 (by decide), hfr_5 .x28 (by decide), hfr_4 .x28 (by decide), hfr_3 .x28 (by decide), hfr_2 .x28 (by decide), hfr_1 .x28 (by decide), hr3]
  have h_a7_12 : s_12.getReg .x17 = d3 := by rw [hfr_12 .x17 (by decide), hfr_11 .x17 (by decide), hfr_10 .x17 (by decide), hfr_9 .x17 (by decide), hfr_8 .x17 (by decide), hfr_7 .x17 (by decide), hfr_6 .x17 (by decide), hfr_5 .x17 (by decide), hfr_4 .x17 (by decide), hfr_3 .x17 (by decide), hfr_2 .x17 (by decide), hfr_1 .x17 (by decide), hd3]
  rcases step_sub (regions := regions) (Prog.f_649 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (r3 - d3)
  have hval_13 : s_13.getReg .x28 = w_13 := by rw [hrd_13 (by decide), h_t3_12, h_a7_12]
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hrun_13 := hrun_12.thenDo hr_13
  have hcs_13 : PreservesCalleeSaved s s_13 := hcs_12.step hfr_13 (by decide)
  have h_gp_13 : s_13.getReg .x3 = w_11 := by rw [hfr_13 .x3 (by decide), hfr_12 .x3 (by decide), hval_11]
  rcases step_sub (regions := regions) (Prog.f_650 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (w_13 - w_11)
  have hval_14 : s_14.getReg .x28 = w_14 := by rw [hrd_14 (by decide), hval_13, h_gp_13]
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have hrun_14 := hrun_13.thenDo hr_14
  have hcs_14 : PreservesCalleeSaved s s_14 := hcs_13.step hfr_14 (by decide)
  have h_a3_14 : s_14.getReg .x13 = q0 := by rw [hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), hq0]
  rcases step_ori (regions := regions) (Prog.f_651 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (q0 ||| 1#64)
  have hval_15 : s_15.getReg .x13 = w_15 := by rw [hrd_15 (by decide), h_a3_14]; rfl
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have hrun_15 := hrun_14.thenDo hr_15
  have hcs_15 : PreservesCalleeSaved s s_15 := hcs_14.step hfr_15 (by decide)
  have hfin_a0 : s_15.getReg .x10 = a0v := by rw [hfr_15 .x10 (by decide), hfr_14 .x10 (by decide), hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hfr_9 .x10 (by decide), hfr_8 .x10 (by decide), hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have hfin_a1 : s_15.getReg .x11 = a1v := by rw [hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  have hfin_a4 : s_15.getReg .x14 = q1 := by rw [hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), hq1]
  have hfin_a5 : s_15.getReg .x15 = q2 := by rw [hfr_15 .x15 (by decide), hfr_14 .x15 (by decide), hfr_13 .x15 (by decide), hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), hq2]
  have hfin_a6 : s_15.getReg .x16 = q3 := by rw [hfr_15 .x16 (by decide), hfr_14 .x16 (by decide), hfr_13 .x16 (by decide), hfr_12 .x16 (by decide), hfr_11 .x16 (by decide), hfr_10 .x16 (by decide), hfr_9 .x16 (by decide), hfr_8 .x16 (by decide), hfr_7 .x16 (by decide), hfr_6 .x16 (by decide), hfr_5 .x16 (by decide), hfr_4 .x16 (by decide), hfr_3 .x16 (by decide), hfr_2 .x16 (by decide), hfr_1 .x16 (by decide), hq3]
  have hfin_t0 : s_15.getReg .x5 = w_2 := by rw [hfr_15 .x5 (by decide), hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hfr_9 .x5 (by decide), hfr_8 .x5 (by decide), hfr_7 .x5 (by decide), hfr_6 .x5 (by decide), hfr_5 .x5 (by decide), hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hval_2]
  have hfin_t1 : s_15.getReg .x6 = w_7 := by rw [hfr_15 .x6 (by decide), hfr_14 .x6 (by decide), hfr_13 .x6 (by decide), hfr_12 .x6 (by decide), hfr_11 .x6 (by decide), hfr_10 .x6 (by decide), hfr_9 .x6 (by decide), hfr_8 .x6 (by decide), hval_7]
  have hfin_t2 : s_15.getReg .x7 = w_12 := by rw [hfr_15 .x7 (by decide), hfr_14 .x7 (by decide), hfr_13 .x7 (by decide), hval_12]
  have hfin_t3 : s_15.getReg .x28 = w_14 := by rw [hfr_15 .x28 (by decide), hval_14]
  have hfin_t4 : s_15.getReg .x29 = d0 := by rw [hfr_15 .x29 (by decide), hfr_14 .x29 (by decide), hfr_13 .x29 (by decide), hfr_12 .x29 (by decide), hfr_11 .x29 (by decide), hfr_10 .x29 (by decide), hfr_9 .x29 (by decide), hfr_8 .x29 (by decide), hfr_7 .x29 (by decide), hfr_6 .x29 (by decide), hfr_5 .x29 (by decide), hfr_4 .x29 (by decide), hfr_3 .x29 (by decide), hfr_2 .x29 (by decide), h_t4_1]
  have hfin_t5 : s_15.getReg .x30 = d1 := by rw [hfr_15 .x30 (by decide), hfr_14 .x30 (by decide), hfr_13 .x30 (by decide), hfr_12 .x30 (by decide), hfr_11 .x30 (by decide), hfr_10 .x30 (by decide), hfr_9 .x30 (by decide), hfr_8 .x30 (by decide), hfr_7 .x30 (by decide), hfr_6 .x30 (by decide), hfr_5 .x30 (by decide), hfr_4 .x30 (by decide), h_t5_3]
  have hfin_t6 : s_15.getReg .x31 = d2 := by rw [hfr_15 .x31 (by decide), hfr_14 .x31 (by decide), hfr_13 .x31 (by decide), hfr_12 .x31 (by decide), hfr_11 .x31 (by decide), hfr_10 .x31 (by decide), hfr_9 .x31 (by decide), h_t6_8]
  have hfin_a7 : s_15.getReg .x17 = d3 := by rw [hfr_15 .x17 (by decide), hfr_14 .x17 (by decide), hfr_13 .x17 (by decide), h_a7_12]
  refine ⟨s_15, w_2, w_7, w_12, w_14, w_15,
    hrun_15.mono (by decide), hpc_15, hmem_15,
    hfin_a0, hfin_a1,
    hfin_t0, hfin_t1, hfin_t2, hfin_t3,
    hval_15, hfin_a4, hfin_a5, hfin_a6,
    hfin_t4, hfin_t5, hfin_t6, hfin_a7, hcs_15, ?_, ?_⟩
  · have hsub := limb4_sub_spec r0 r1 r2 r3 d0 d1 d2 d3
    have hnat := congrArg BitVec.toNat hsub
    rw [pack4Bv_toNat, BitVec.toNat_sub, pack4Bv_toNat, pack4Bv_toNat] at hnat
    have hlt_r := pack4_lt r0 r1 r2 r3
    have hlt_d := pack4_lt d0 d1 d2 d3
    have hmod : (2 ^ 256 - pack4 d0 d1 d2 d3 + pack4 r0 r1 r2 r3) % 2 ^ 256 =
        pack4 r0 r1 r2 r3 - pack4 d0 d1 d2 d3 := by omega
    rw [hmod] at hnat
    exact hnat
  · have hor1 : (q0 ||| 1#64).toNat = q0.toNat + 1 := by
      have hm : q0.toNat = 2 * (q0.toNat / 2) := by omega
      rw [BitVec.toNat_or, show (1#64 : Word).toNat = 1 from rfl, hm]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        have h1b : (1 : Nat).testBit (k + 1) = false := by
          apply Nat.testBit_lt_two_pow
          have h2 : 2 ≤ 2 ^ (k + 1) := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le k))
            simpa using this
          clear * - h2; omega
        simp only [h1b, Bool.or_false, Nat.testBit_succ]
        rw [show (2 * (q0.toNat / 2) + 1) / 2 = q0.toNat / 2 by omega,
            show (2 * (q0.toNat / 2)) / 2 = q0.toNat / 2 by omega]
    unfold pack4; dsimp only [w_15]; rw [hor1]; omega

/-- Loop invariant for `udiv_loop` (indices 608..653) with `n` remaining iterations (`1 ≤ n ≤ 256`). -/
private theorem udiv_loop_spec {regions : MemoryRegions} (n : Nat) :
    ∀ {s : State} {a0v q0 q1 q2 q3 r0 r1 r2 r3 d0 d1 d2 d3 : Word} (A : Nat),
      1 ≤ n → n ≤ 256 →
      s.pc = pcOf 608 →
      s.getReg .x10 = a0v → s.getReg .x11 = BitVec.ofNat 64 n →
      s.getReg .x13 = q0 → s.getReg .x14 = q1 → s.getReg .x15 = q2 → s.getReg .x16 = q3 →
      s.getReg .x5 = r0 → s.getReg .x6 = r1 → s.getReg .x7 = r2 → s.getReg .x28 = r3 →
      s.getReg .x29 = d0 → s.getReg .x30 = d1 → s.getReg .x31 = d2 → s.getReg .x17 = d3 →
      0 < pack4 d0 d1 d2 d3 →
      pack4 r0 r1 r2 r3 < pack4 d0 d1 d2 d3 →
      pack4 r0 r1 r2 r3 + pack4 d0 d1 d2 d3 * (pack4 q0 q1 q2 q3 % 2 ^ (256 - n)) = A / 2 ^ n →
      pack4 q0 q1 q2 q3 / 2 ^ (256 - n) = A % 2 ^ n →
      A < 2 ^ 256 →
      ∃ s' q0' q1' q2' q3',
        RunsWithin regions Prog.image s s' (46 * n) ∧ s'.pc = pcOf 654 ∧ s'.mem = s.mem ∧
        s'.getReg .x10 = a0v ∧
        s'.getReg .x13 = q0' ∧ s'.getReg .x14 = q1' ∧ s'.getReg .x15 = q2' ∧ s'.getReg .x16 = q3' ∧
        PreservesCalleeSaved s s' ∧
        pack4 q0' q1' q2' q3' = A / pack4 d0 d1 d2 d3 := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1; omega
  | succ m ih =>
    intro s a0v q0 q1 q2 q3 r0 r1 r2 r3 d0 d1 d2 d3 A _ hm hpc ha0 ha1
      hq0 hq1 hq2 hq3 hr0 hr1 hr2 hr3 hd0 hd1 hd2 hd3 hDpos hRlt hinv hrem hAlt
    set D := pack4 d0 d1 d2 d3
    set R := pack4 r0 r1 r2 r3
    set Q := pack4 q0 q1 q2 q3
    have hDlt : D < 2 ^ 256 := pack4_lt d0 d1 d2 d3
    have hQlt : Q < 2 ^ 256 := pack4_lt q0 q1 q2 q3
    rcases step_udiv_shift hpc ha0 ha1 hq0 hq1 hq2 hq3 hr0 hr1 hr2 hr3 hd0 hd1 hd2 hd3
      with ⟨s1, r0', r1', r2', r3', q0', q1', q2', q3', hr_sh, hpc1, hm1,
        ha0_1, ha1_1, hr0_1, hr1_1, hr2_1, hr3_1, hq0_1, hq1_1, hq2_1, hq3_1,
        hd0_1, hd1_1, hd2_1, hd3_1, hcs1, hR1_eq, hQ1_eq, heven1⟩
    set R1 := pack4 r0' r1' r2' r3'
    set Q1 := pack4 q0' q1' q2' q3'
    -- Extract the top bit `bit = Q / 2^255 = (A / 2^m) % 2`
    have hpow_split : 2 ^ 255 = 2 ^ (256 - (m + 1)) * 2 ^ m := by
      rw [← Nat.pow_add]; congr 1; omega
    have hbit_eq : Q / 2 ^ 255 = (A / 2 ^ m) % 2 := by
      have h1 : Q / 2 ^ 255 = (Q / 2 ^ (256 - (m + 1))) / 2 ^ m := by
        rw [Nat.div_div_eq_div_mul, ← hpow_split]
      rw [h1, hrem, Nat.pow_succ, Nat.mod_mul_right_div_self]
    have hbit_le : Q / 2 ^ 255 ≤ 1 := by
      have : (A / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [hbit_eq]; clear * - this; omega
    have hR1_noovf : 2 * R + Q / 2 ^ 255 < 2 ^ 256 := by
      have hAdiv : A / 2 ^ (m + 1) < 2 ^ 255 := by
        have h256 : 2 ^ 256 = 2 ^ (m + 1) * 2 ^ (255 - m) := by rw [← Nat.pow_add]; congr 1; clear * - hm; omega
        have : A < 2 ^ (m + 1) * 2 ^ (255 - m) := h256 ▸ hAlt
        have hlt1 : A / 2 ^ (m + 1) < 2 ^ (255 - m) := Nat.div_lt_of_lt_mul this
        have hle2 : 2 ^ (255 - m) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by clear * - hm; omega)
        exact lt_of_lt_of_le hlt1 hle2
      have hR_le : R ≤ A / 2 ^ (m + 1) := by
        have := Nat.le_add_right R (D * (Q % 2 ^ (256 - (m + 1))))
        rwa [hinv] at this
      clear * - hR_le hAdiv hbit_le; omega
    have hR1_val : R1 = 2 * R + (A / 2 ^ m) % 2 := by
      rw [hR1_eq, Nat.mod_eq_of_lt hR1_noovf, hbit_eq]
    have hdiv_step : 2 * (A / 2 ^ (m + 1)) + (A / 2 ^ m) % 2 = A / 2 ^ m := by
      have : A / 2 ^ (m + 1) = (A / 2 ^ m) / 2 := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
      rw [this]; exact Nat.div_add_mod (A / 2 ^ m) 2
    -- Split Q1 into low `256 - m` bits (2 * q_lo) and high `m` bits (A % 2^m)
    have hq_lo_eq : Q1 % 2 ^ (256 - m) = 2 * (Q % 2 ^ (256 - (m + 1))) := by
      have hpow1 : 2 ^ (256 - m) = 2 * 2 ^ (256 - (m + 1)) := by
        have : 256 - m = (256 - (m + 1)) + 1 := by clear * - hm; omega
        rw [this, Nat.pow_succ]; ring
      have hdvd : 2 ^ (256 - m) ∣ 2 ^ 256 := Nat.pow_dvd_pow 2 (by clear * - hm; omega)
      rw [hQ1_eq, Nat.mod_mod_of_dvd _ hdvd, hpow1, Nat.mul_mod_mul_left]
    have hq_hi_eq : Q1 / 2 ^ (256 - m) = A % 2 ^ m := by
      have hpow1 : 2 ^ (256 - m) = 2 * 2 ^ (256 - (m + 1)) := by
        have : 256 - m = (256 - (m + 1)) + 1 := by clear * - hm; omega
        rw [this, Nat.pow_succ]; ring
      have h256 : 2 ^ 256 = 2 ^ (256 - m) * 2 ^ m := by rw [← Nat.pow_add]; congr 1; clear * - hm; omega
      have hQ1_div : Q1 / 2 ^ (256 - m) = (2 * Q / 2 ^ (256 - m)) % 2 ^ m := by
        rw [hQ1_eq, h256, Nat.mod_mul_right_div_self]
      rw [hQ1_div, hpow1, Nat.mul_div_mul_left _ _ (by decide : 0 < 2), hrem]
      have hdvd : 2 ^ m ∣ 2 ^ (m + 1) := Nat.pow_dvd_pow 2 (by clear * -; omega)
      exact Nat.mod_mod_of_dvd A hdvd
    -- Now compare R1 with D and conditionally subtract!
    have hcmp := step_udiv_cmp (regions := regions) hpc1 hr0_1 hr1_1 hr2_1 hr3_1 hd0_1 hd1_1 hd2_1 hd3_1
    have hbranch : ∃ s2 r0'' r1'' r2'' r3'' q0'',
        RunsWithin regions Prog.image s1 s2 22 ∧ s2.pc = pcOf 652 ∧ s2.mem = s.mem ∧
        s2.getReg .x10 = a0v ∧ s2.getReg .x11 = BitVec.ofNat 64 (m + 1) ∧
        s2.getReg .x5 = r0'' ∧ s2.getReg .x6 = r1'' ∧ s2.getReg .x7 = r2'' ∧ s2.getReg .x28 = r3'' ∧
        s2.getReg .x13 = q0'' ∧ s2.getReg .x14 = q1' ∧ s2.getReg .x15 = q2' ∧ s2.getReg .x16 = q3' ∧
        s2.getReg .x29 = d0 ∧ s2.getReg .x30 = d1 ∧ s2.getReg .x31 = d2 ∧ s2.getReg .x17 = d3 ∧
        PreservesCalleeSaved s s2 ∧
        pack4 r0'' r1'' r2'' r3'' < D ∧
        pack4 r0'' r1'' r2'' r3'' + D * (pack4 q0'' q1' q2' q3' % 2 ^ (256 - m)) = A / 2 ^ m ∧
        pack4 q0'' q1' q2' q3' / 2 ^ (256 - m) = A % 2 ^ m := by
      by_cases hlt : R1 < D
      · rcases hcmp.1 hlt with ⟨s2, hr_c, hpc2, hm2, hreg2⟩
        refine ⟨s2, r0', r1', r2', r3', q0', hr_c.mono (by decide), hpc2, hm2.trans hm1,
          by rw [hreg2, ha0_1], by rw [hreg2, ha1_1],
          by rw [hreg2, hr0_1], by rw [hreg2, hr1_1], by rw [hreg2, hr2_1], by rw [hreg2, hr3_1],
          by rw [hreg2, hq0_1], by rw [hreg2, hq1_1], by rw [hreg2, hq2_1], by rw [hreg2, hq3_1],
          by rw [hreg2, hd0_1], by rw [hreg2, hd1_1], by rw [hreg2, hd2_1], by rw [hreg2, hd3_1],
          hcs1.of_all hreg2, hlt, ?_, hq_hi_eq⟩
        change R1 + D * (Q1 % 2 ^ (256 - m)) = A / 2 ^ m
        rw [hq_lo_eq, hR1_val]
        have hstep_alg : 2 * R + (A / 2 ^ m) % 2 + D * (2 * (Q % 2 ^ (256 - (m + 1)))) =
            2 * (R + D * (Q % 2 ^ (256 - (m + 1)))) + (A / 2 ^ m) % 2 := by ring
        rw [hstep_alg, hinv, hdiv_step]
      · have hge : D ≤ R1 := Nat.le_of_not_lt hlt
        rcases hcmp.2 hge with ⟨s2a, hr_c, hpc2a, hm2a, hreg2a⟩
        rcases step_udiv_sub hpc2a (by rw [hreg2a, ha0_1]) (by rw [hreg2a, ha1_1])
          (by rw [hreg2a, hq0_1]) (by rw [hreg2a, hq1_1]) (by rw [hreg2a, hq2_1]) (by rw [hreg2a, hq3_1])
          (by rw [hreg2a, hr0_1]) (by rw [hreg2a, hr1_1]) (by rw [hreg2a, hr2_1]) (by rw [hreg2a, hr3_1])
          (by rw [hreg2a, hd0_1]) (by rw [hreg2a, hd1_1]) (by rw [hreg2a, hd2_1]) (by rw [hreg2a, hd3_1])
          hge heven1
          with ⟨s2, r0'', r1'', r2'', r3'', q0'', hr_sub, hpc2, hm2b,
            ha0_2, ha1_2, hr0_2, hr1_2, hr2_2, hr3_2, hq0_2, hq1_2, hq2_2, hq3_2,
            hd0_2, hd1_2, hd2_2, hd3_2, hcs2, hR2_eq, hQ2_eq⟩
        have hlt_pow : 2 * (Q % 2 ^ (256 - (m + 1))) + 1 < 2 ^ (256 - m) := by
          have hpow1 : 2 ^ (256 - m) = 2 * 2 ^ (256 - (m + 1)) := by
            have : 256 - m = (256 - (m + 1)) + 1 := by clear * - hm; omega
            rw [this, Nat.pow_succ]; ring
          have hmlt := Nat.mod_lt Q (by positivity : 0 < 2 ^ (256 - (m + 1)))
          clear * - hpow1 hmlt; omega
        have hQ1_decomp : Q1 + 1 = 2 ^ (256 - m) * (Q1 / 2 ^ (256 - m)) + (2 * (Q % 2 ^ (256 - (m + 1))) + 1) := by
          have hdiv := Nat.div_add_mod Q1 (2 ^ (256 - m))
          rw [← hq_lo_eq, ← Nat.add_assoc, hdiv]
        have hQ2_mod : pack4 q0'' q1' q2' q3' % 2 ^ (256 - m) = 2 * (Q % 2 ^ (256 - (m + 1))) + 1 := by
          rw [hQ2_eq, hQ1_decomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_pow]
        have hQ2_div : pack4 q0'' q1' q2' q3' / 2 ^ (256 - m) = A % 2 ^ m := by
          rw [hQ2_eq, hQ1_decomp, Nat.mul_add_div (by positivity : 0 < 2 ^ (256 - m)), Nat.div_eq_of_lt hlt_pow, add_zero, hq_hi_eq]
        refine ⟨s2, r0'', r1'', r2'', r3'', q0'', (hr_c.thenDo hr_sub).mono (by decide), hpc2, hm2b.trans (hm2a.trans hm1),
          ha0_2, ha1_2, hr0_2, hr1_2, hr2_2, hr3_2, hq0_2, hq1_2, hq2_2, hq3_2,
          hd0_2, hd1_2, hd2_2, hd3_2, (hcs1.of_all hreg2a).trans hcs2, ?_, ?_, hQ2_div⟩
        · rw [hR2_eq]; change R1 - D < D; rw [hR1_val]
          have hbmod : (A / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
          clear * - hRlt hbmod hge hR1_val; omega
        · rw [hR2_eq, hQ2_mod]; change R1 - D + D * (2 * (Q % 2 ^ (256 - (m + 1))) + 1) = A / 2 ^ m
          have h1 : R1 - D + D * (2 * (Q % 2 ^ (256 - (m + 1))) + 1) =
              R1 + D * (2 * (Q % 2 ^ (256 - (m + 1)))) := by
            have hmul : D * (2 * (Q % 2 ^ (256 - (m + 1))) + 1) = D * (2 * (Q % 2 ^ (256 - (m + 1)))) + D := by ring
            rw [hmul]; clear * - hge; omega
          rw [h1, hR1_val]
          have hstep_alg : 2 * R + (A / 2 ^ m) % 2 + D * (2 * (Q % 2 ^ (256 - (m + 1)))) =
              2 * (R + D * (Q % 2 ^ (256 - (m + 1)))) + (A / 2 ^ m) % 2 := by ring
          rw [hstep_alg, hinv, hdiv_step]
    rcases hbranch with ⟨s2, r0'', r1'', r2'', r3'', q0'', hr_br, hpc2, hm2, ha0_2, ha1_2, hr0_2, hr1_2, hr2_2, hr3_2,
      hq0_2, hq1_2, hq2_2, hq3_2, hd0_2, hd1_2, hd2_2, hd3_2, hcs2, hR2_lt, hinv2, hrem2⟩
    -- Decrement a1 (652) and branch if nonzero (653)
    rcases step_addi (regions := regions) (Prog.f_652 _ hpc2) hpc2 with ⟨s3, hr_dec, hpc3, hm3, hrd3, hfr3⟩
    have ha1_3 : s3.getReg .x11 = BitVec.ofNat 64 m := by
      rw [hrd3 (by decide), ha1_2, bv64_add_neg1]
    have hcs3 : PreservesCalleeSaved s s3 := hcs2.step hfr3 (by decide)
    cases m with
    | zero =>
      rcases step_bne_false (regions := regions) (Prog.f_653 _ hpc3) hpc3 (by rw [ha1_3, getReg_x0])
        with ⟨s4, hr_end, hpc4, hm4, hreg4⟩
      have hq_done : pack4 q0'' q1' q2' q3' = A / D := by
        have hlt_q := pack4_lt q0'' q1' q2' q3'
        have hmod256 : pack4 q0'' q1' q2' q3' % 2 ^ 256 = pack4 q0'' q1' q2' q3' := Nat.mod_eq_of_lt hlt_q
        simp only [Nat.sub_zero, pow_zero, Nat.div_one, hmod256] at hinv2
        rw [← hinv2, Nat.add_comm, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hR2_lt, add_zero]
      refine ⟨s4, q0'', q1', q2', q3',
        (((hr_sh.thenDo hr_br).thenDo hr_dec).thenDo hr_end).mono (by decide),
        hpc4, hm4.trans (hm3.trans hm2),
        by rw [hreg4, hfr3 .x10 (by decide), ha0_2],
        by rw [hreg4, hfr3 .x13 (by decide), hq0_2],
        by rw [hreg4, hfr3 .x14 (by decide), hq1_2],
        by rw [hreg4, hfr3 .x15 (by decide), hq2_2],
        by rw [hreg4, hfr3 .x16 (by decide), hq3_2],
        hcs3.of_all hreg4, hq_done⟩
    | succ m' =>
      have hne0 : BitVec.ofNat 64 (m' + 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this; clear * - hm this; omega
      rcases step_bne_true (regions := regions) (target := 608) (Prog.f_653 _ hpc3) hpc3 (by rw [ha1_3, getReg_x0]; exact hne0) (by decide)
        with ⟨s4, hr_lp, hpc4, hm4, hreg4⟩
      rcases ih A (by clear * -; omega) (by clear * - hm; omega) hpc4
        (by rw [hreg4, hfr3 .x10 (by decide), ha0_2])
        (by rw [hreg4, ha1_3])
        (by rw [hreg4, hfr3 .x13 (by decide), hq0_2])
        (by rw [hreg4, hfr3 .x14 (by decide), hq1_2])
        (by rw [hreg4, hfr3 .x15 (by decide), hq2_2])
        (by rw [hreg4, hfr3 .x16 (by decide), hq3_2])
        (by rw [hreg4, hfr3 .x5 (by decide), hr0_2])
        (by rw [hreg4, hfr3 .x6 (by decide), hr1_2])
        (by rw [hreg4, hfr3 .x7 (by decide), hr2_2])
        (by rw [hreg4, hfr3 .x28 (by decide), hr3_2])
        (by rw [hreg4, hfr3 .x29 (by decide), hd0_2])
        (by rw [hreg4, hfr3 .x30 (by decide), hd1_2])
        (by rw [hreg4, hfr3 .x31 (by decide), hd2_2])
        (by rw [hreg4, hfr3 .x17 (by decide), hd3_2])
        hDpos hR2_lt hinv2 hrem2 hAlt
        with ⟨s5, q0f, q1f, q2f, q3f, hr_rest, hpc5, hm5, ha0_5, hq0_5, hq1_5, hq2_5, hq3_5, hcs5, hq_fin⟩
      refine ⟨s5, q0f, q1f, q2f, q3f,
        ((((hr_sh.thenDo hr_br).thenDo hr_dec).thenDo hr_lp).thenDo hr_rest).mono (Nat.le_of_eq (by ring)),
        hpc5, hm5.trans (hm4.trans (hm3.trans hm2)),
        ha0_5, hq0_5, hq1_5, hq2_5, hq3_5,
        (hcs3.of_all hreg4).trans hcs5, hq_fin⟩

theorem spec_i256_udiv {regions : MemoryRegions} {s : State} {retIdx dst src1 src2 : Nat}
    (hpc : s.pc = pcOf Prog.L_i256_udiv)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 src2)
    (hdst : ScratchSlot regions dst)
    (hsrc1 : ScratchSlot regions src1)
    (hsrc2 : ScratchSlot regions src2)
    (hDpos : 0 < read256Nat s src2) :
    ∃ s', RunsWithin regions Prog.image s s' 11800 ∧
      s'.pc = pcOf retIdx ∧
      read256Nat s' dst = read256Nat s src1 / read256Nat s src2 ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  change s.pc = pcOf 595 at hpc

  rcases step_ld (Prog.f_595 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).1)
    (by rw [ha1, bv64_add_zero]; exact (hsrc1.acc0).2 false)
    with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by
    rw [ha1, bv64_add_zero] at hrd_1; exact hrd_1 (by decide)
  have hcs_1 : PreservesCalleeSaved s s_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a1_1 : s_1.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_596 s_1 hpc_1) hpc_1
    (by rw [h_a1_1, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).1)
    (by rw [h_a1_1, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).2 false)
    with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x14 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by
    rw [h_a1_1, bv64_add_off src1 8 _ rfl] at hrd_2; rw [hrd_2 (by decide)]; simp only [MachineState.getMem, hm_1]
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hrun_2 := hr_1.thenDo hr_2
  have hcs_2 : PreservesCalleeSaved s s_2 := hcs_1.step hfr_2 (by decide)
  have h_a1_2 : s_2.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_2 .x11 (by decide), h_a1_1]
  rcases step_ld (Prog.f_597 s_2 hpc_2) hpc_2
    (by rw [h_a1_2, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).1)
    (by rw [h_a1_2, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).2 false)
    with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x15 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by
    rw [h_a1_2, bv64_add_off src1 16 _ rfl] at hrd_3; rw [hrd_3 (by decide)]; simp only [MachineState.getMem, hmem_2]
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hrun_3 := hrun_2.thenDo hr_3
  have hcs_3 : PreservesCalleeSaved s s_3 := hcs_2.step hfr_3 (by decide)
  have h_a1_3 : s_3.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hfr_3 .x11 (by decide), h_a1_2]
  rcases step_ld (Prog.f_598 s_3 hpc_3) hpc_3
    (by rw [h_a1_3, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).1)
    (by rw [h_a1_3, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).2 false)
    with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  have hval_4 : s_4.getReg .x16 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by
    rw [h_a1_3, bv64_add_off src1 24 _ rfl] at hrd_4; rw [hrd_4 (by decide)]; simp only [MachineState.getMem, hmem_3]
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hrun_4 := hrun_3.thenDo hr_4
  have hcs_4 : PreservesCalleeSaved s s_4 := hcs_3.step hfr_4 (by decide)
  have h_a2_4 : s_4.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), hfr_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_599 s_4 hpc_4) hpc_4
    (by rw [h_a2_4, bv64_add_zero]; exact (hsrc2.acc0).1)
    (by rw [h_a2_4, bv64_add_zero]; exact (hsrc2.acc0).2 false)
    with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by
    rw [h_a2_4, bv64_add_zero] at hrd_5; rw [hrd_5 (by decide)]; simp only [MachineState.getMem, hmem_4]
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hrun_5 := hrun_4.thenDo hr_5
  have hcs_5 : PreservesCalleeSaved s s_5 := hcs_4.step hfr_5 (by decide)
  have h_a2_5 : s_5.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_5 .x12 (by decide), h_a2_4]
  rcases step_ld (Prog.f_600 s_5 hpc_5) hpc_5
    (by rw [h_a2_5, bv64_add_off src2 8 _ rfl]; exact (hsrc2.acc8).1)
    (by rw [h_a2_5, bv64_add_off src2 8 _ rfl]; exact (hsrc2.acc8).2 false)
    with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x30 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by
    rw [h_a2_5, bv64_add_off src2 8 _ rfl] at hrd_6; rw [hrd_6 (by decide)]; simp only [MachineState.getMem, hmem_5]
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hrun_6 := hrun_5.thenDo hr_6
  have hcs_6 : PreservesCalleeSaved s s_6 := hcs_5.step hfr_6 (by decide)
  have h_a2_6 : s_6.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_6 .x12 (by decide), h_a2_5]
  rcases step_ld (Prog.f_601 s_6 hpc_6) hpc_6
    (by rw [h_a2_6, bv64_add_off src2 16 _ rfl]; exact (hsrc2.acc16).1)
    (by rw [h_a2_6, bv64_add_off src2 16 _ rfl]; exact (hsrc2.acc16).2 false)
    with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  have hval_7 : s_7.getReg .x31 = (s.getMem (BitVec.ofNat 64 (src2 + 16))) := by
    rw [h_a2_6, bv64_add_off src2 16 _ rfl] at hrd_7; rw [hrd_7 (by decide)]; simp only [MachineState.getMem, hmem_6]
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hrun_7 := hrun_6.thenDo hr_7
  have hcs_7 : PreservesCalleeSaved s s_7 := hcs_6.step hfr_7 (by decide)
  have h_a2_7 : s_7.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hfr_7 .x12 (by decide), h_a2_6]
  rcases step_ld (Prog.f_602 s_7 hpc_7) hpc_7
    (by rw [h_a2_7, bv64_add_off src2 24 _ rfl]; exact (hsrc2.acc24).1)
    (by rw [h_a2_7, bv64_add_off src2 24 _ rfl]; exact (hsrc2.acc24).2 false)
    with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  have hval_8 : s_8.getReg .x17 = (s.getMem (BitVec.ofNat 64 (src2 + 24))) := by
    rw [h_a2_7, bv64_add_off src2 24 _ rfl] at hrd_8; rw [hrd_8 (by decide)]; simp only [MachineState.getMem, hmem_7]
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hrun_8 := hrun_7.thenDo hr_8
  have hcs_8 : PreservesCalleeSaved s s_8 := hcs_7.step hfr_8 (by decide)
  rcases step_addi (regions := regions) (Prog.f_603 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  have hval_9 : s_9.getReg .x5 = 0#64 := by rw [hrd_9 (by decide), getReg_x0]; rfl
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hrun_9 := hrun_8.thenDo hr_9
  have hcs_9 : PreservesCalleeSaved s s_9 := hcs_8.step hfr_9 (by decide)
  rcases step_addi (regions := regions) (Prog.f_604 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  have hval_10 : s_10.getReg .x6 = 0#64 := by rw [hrd_10 (by decide), getReg_x0]; rfl
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hrun_10 := hrun_9.thenDo hr_10
  have hcs_10 : PreservesCalleeSaved s s_10 := hcs_9.step hfr_10 (by decide)
  rcases step_addi (regions := regions) (Prog.f_605 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  have hval_11 : s_11.getReg .x7 = 0#64 := by rw [hrd_11 (by decide), getReg_x0]; rfl
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hrun_11 := hrun_10.thenDo hr_11
  have hcs_11 : PreservesCalleeSaved s s_11 := hcs_10.step hfr_11 (by decide)
  rcases step_addi (regions := regions) (Prog.f_606 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  have hval_12 : s_12.getReg .x28 = 0#64 := by rw [hrd_12 (by decide), getReg_x0]; rfl
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hrun_12 := hrun_11.thenDo hr_12
  have hcs_12 : PreservesCalleeSaved s s_12 := hcs_11.step hfr_12 (by decide)
  rcases step_addi (regions := regions) (Prog.f_607 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  have hval_13 : s_13.getReg .x11 = 256#64 := by rw [hrd_13 (by decide), getReg_x0]; rfl
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hrun_13 := hrun_12.thenDo hr_13
  have hcs_13 : PreservesCalleeSaved s s_13 := hcs_12.step hfr_13 (by decide)
  have hfin_a0 : s_13.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hfr_9 .x10 (by decide), hfr_8 .x10 (by decide), hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have hfin_a3 : s_13.getReg .x13 = (s.getMem (BitVec.ofNat 64 src1)) := by rw [hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hval_1]
  have hfin_a4 : s_13.getReg .x14 = (s.getMem (BitVec.ofNat 64 (src1 + 8))) := by rw [hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hval_2]
  have hfin_a5 : s_13.getReg .x15 = (s.getMem (BitVec.ofNat 64 (src1 + 16))) := by rw [hfr_13 .x15 (by decide), hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hval_3]
  have hfin_a6 : s_13.getReg .x16 = (s.getMem (BitVec.ofNat 64 (src1 + 24))) := by rw [hfr_13 .x16 (by decide), hfr_12 .x16 (by decide), hfr_11 .x16 (by decide), hfr_10 .x16 (by decide), hfr_9 .x16 (by decide), hfr_8 .x16 (by decide), hfr_7 .x16 (by decide), hfr_6 .x16 (by decide), hfr_5 .x16 (by decide), hval_4]
  have hfin_t0 : s_13.getReg .x5 = 0#64 := by rw [hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hval_9]
  have hfin_t1 : s_13.getReg .x6 = 0#64 := by rw [hfr_13 .x6 (by decide), hfr_12 .x6 (by decide), hfr_11 .x6 (by decide), hval_10]
  have hfin_t2 : s_13.getReg .x7 = 0#64 := by rw [hfr_13 .x7 (by decide), hfr_12 .x7 (by decide), hval_11]
  have hfin_t3 : s_13.getReg .x28 = 0#64 := by rw [hfr_13 .x28 (by decide), hval_12]
  have hfin_t4 : s_13.getReg .x29 = (s.getMem (BitVec.ofNat 64 src2)) := by rw [hfr_13 .x29 (by decide), hfr_12 .x29 (by decide), hfr_11 .x29 (by decide), hfr_10 .x29 (by decide), hfr_9 .x29 (by decide), hfr_8 .x29 (by decide), hfr_7 .x29 (by decide), hfr_6 .x29 (by decide), hval_5]
  have hfin_t5 : s_13.getReg .x30 = (s.getMem (BitVec.ofNat 64 (src2 + 8))) := by rw [hfr_13 .x30 (by decide), hfr_12 .x30 (by decide), hfr_11 .x30 (by decide), hfr_10 .x30 (by decide), hfr_9 .x30 (by decide), hfr_8 .x30 (by decide), hfr_7 .x30 (by decide), hval_6]
  have hfin_t6 : s_13.getReg .x31 = (s.getMem (BitVec.ofNat 64 (src2 + 16))) := by rw [hfr_13 .x31 (by decide), hfr_12 .x31 (by decide), hfr_11 .x31 (by decide), hfr_10 .x31 (by decide), hfr_9 .x31 (by decide), hfr_8 .x31 (by decide), hval_7]
  have hfin_a7 : s_13.getReg .x17 = (s.getMem (BitVec.ofNat 64 (src2 + 24))) := by rw [hfr_13 .x17 (by decide), hfr_12 .x17 (by decide), hfr_11 .x17 (by decide), hfr_10 .x17 (by decide), hfr_9 .x17 (by decide), hval_8]
  have hAlt : read256Nat s src1 < 2 ^ 256 := read256Nat_lt s src1
  have hR0 : pack4 0#64 0#64 0#64 0#64 = 0 := rfl
  rcases udiv_loop_spec 256 (read256Nat s src1) (by decide) (by decide) hpc_13
    hfin_a0 hval_13
    hfin_a3 hfin_a4 hfin_a5 hfin_a6
    hfin_t0 hfin_t1 hfin_t2 hfin_t3
    hfin_t4 hfin_t5 hfin_t6 hfin_a7
    hDpos (by rw [hR0]; exact hDpos)
    (by rw [hR0]; simp only [Nat.sub_self, pow_zero, Nat.mod_one, mul_zero, add_zero, Nat.div_eq_of_lt hAlt])
    (by simp only [Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hAlt]; rfl)
    hAlt
    with ⟨s_lp, q0f, q1f, q2f, q3f, hr_lp, hpc_lp, hm_lp, ha0_lp, hq0_lp, hq1_lp, hq2_lp, hq3_lp, hcs_lp, hq_fin⟩
  have hra_lp : s_lp.getReg .x1 = pcOf retIdx := ((hcs_13.trans hcs_lp) .x1 (by decide)).trans hra
  rcases step_store4_ret (idx := 654) (r0 := .x13) (r1 := .x14) (r2 := .x15) (r3 := .x16)
    (fun st h => Prog.f_654 st h) (fun st h => Prog.f_655 st h) (fun st h => Prog.f_656 st h)
    (fun st h => Prog.f_657 st h) (fun st h => Prog.f_658 st h)
    hpc_lp ha0_lp hra_lp hret hdst
    with ⟨s_fin, hr_fin, hpc_fin, hread_fin, hmem_fin, hreg_fin⟩
  refine ⟨s_fin, ((hrun_13.thenDo hr_lp).thenDo hr_fin).mono (by decide), hpc_fin, ?_, ?_,
    (hcs_13.trans hcs_lp).of_all hreg_fin⟩
  · have hnat := congrArg BitVec.toNat hread_fin
    rw [read256Bv_toNat, hq0_lp, hq1_lp, hq2_lp, hq3_lp, pack4Bv_toNat] at hnat
    exact hnat.trans hq_fin
  · exact (MemEqOutside.of_eq (hm_lp.trans hmem_13) dst (dst + 32)).trans hmem_fin


/-! ## 7. `i256_sdiv` (indices 659..674, ≤ 11870 cycles) -/

/-- Sign bit of limb 3 agrees with the sign of `read256Int`. -/
theorem limb3_slt_zero_iff {s : State} {addr : Nat} :
    BitVec.slt (s.getMem (BitVec.ofNat 64 (addr + 24))) 0#64 = true ↔ read256Int s addr < 0 := by
  set w3 := s.getMem (BitVec.ofNat 64 (addr + 24))
  have hlt0 := (s.getMem (BitVec.ofNat 64 addr)).isLt
  have hlt1 := (s.getMem (BitVec.ofNat 64 (addr + 8))).isLt
  have hlt2 := (s.getMem (BitVec.ofNat 64 (addr + 16))).isLt
  have hlt3 := w3.isLt
  have hslt : BitVec.slt w3 0#64 = true ↔ 2 ^ 63 ≤ w3.toNat := by
    rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond]
    split_ifs <;> omega
  have hint : read256Int s addr < 0 ↔ 2 ^ 255 ≤ read256Nat s addr := by
    unfold read256Int
    rw [BitVec.toInt_eq_toNat_cond, read256Bv_toNat]
    have := read256Nat_lt s addr
    split_ifs <;> omega
  rw [hslt, hint]; unfold read256Nat; dsimp only [w3] at *; omega

theorem read256Nat_of_nonneg {s : State} {addr : Nat} {x : Int}
    (hx : read256Int s addr = x) (hnn : 0 ≤ x) :
    read256Nat s addr = x.toNat := by
  have hlt := read256Nat_lt s addr
  unfold read256Int at hx
  rw [BitVec.toInt_eq_toNat_cond, read256Bv_toNat] at hx
  split_ifs at hx <;> omega

theorem read256Int_neg_of_lt {s s' : State} {src dst : Nat} {x : Int}
    (hx : read256Int s src = x) (hlo : -(2 ^ 255) < x)
    (hneg : read256Bv s' dst = -read256Bv s src) :
    read256Int s' dst = -x := by
  have hlt : read256Int s src < 2 ^ 255 := by
    unfold read256Int; rw [BitVec.toInt_eq_toNat_cond, read256Bv_toNat]
    have := read256Nat_lt s src; split_ifs <;> omega
  have hbv : read256Bv s src = BitVec.ofInt 256 x := by
    rw [← hx]; unfold read256Int; exact (BitVec.ofInt_toInt (x := read256Bv s src)).symm
  rw [hbv, ← BitVec.ofInt_neg] at hneg
  exact read256Int_eq_of_ofInt hneg (by omega) (by omega)

/-- Exact signed division (`d ∣ x`, `0 < d < 2^255`, `-(2^255) < x < 2^255`).
`dst`, `src1`, `src2` must all lie below `s0 + OFF_TMP3` (`1408`) so `TMP3` and `TMP4` do not alias them. -/
theorem spec_i256_sdiv {regions : MemoryRegions} {s : State} {retIdx s0 dst src1 src2 : Nat}
    {x d : Int}
    (hlay : ValidScratch regions s0)
    (hpc : s.pc = pcOf Prog.L_i256_sdiv)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 src2)
    (hdst : ScratchSlot regions dst)
    (hsrc1 : ScratchSlot regions src1)
    (hsrc2 : ScratchSlot regions src2)
    (hdst_lt : dst + 32 ≤ s0 + Prog.OFF_TMP3)
    (hsrc1_lt : src1 + 32 ≤ s0 + Prog.OFF_TMP3)
    (hsrc2_lt : src2 + 32 ≤ s0 + Prog.OFF_TMP3)
    (hx : read256Int s src1 = x) (hd : read256Int s src2 = d)
    (hx_lo : -(2 ^ 255) < x) (hx_hi : x < 2 ^ 255)
    (hd_pos : 0 < d) (hd_hi : d < 2 ^ 255)
    (hdvd : d ∣ x) :
    ∃ s', RunsWithin regions Prog.image s s' 11870 ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = x / d ∧
      (∀ a : Word, (a.toNat < dst ∨ dst + 32 ≤ a.toNat) →
        (a.toNat < s0 + Prog.OFF_TMP3 ∨ s0 + Prog.OFF_TMP4 + 24 ≤ a.toNat) →
        s'.getMem a = s.getMem a) ∧
      PreservesCalleeSaved s s' := by
  change s.pc = pcOf 659 at hpc
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hd_nat : read256Nat s src2 = d.toNat := read256Nat_of_nonneg hd (le_of_lt hd_pos)
  have hd_nat_pos : 0 < read256Nat s src2 := by omega
  rcases step_ld (Prog.f_659 _ hpc) hpc
    (by rw [ha1, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).1)
    (by rw [ha1, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).2 false)
    with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = s.getMem (BitVec.ofNat 64 (src1 + 24)) := by
    rw [hrd1 (by decide), ha1, bv64_add_off src1 24 _ rfl]
  have hcs1 : PreservesCalleeSaved s s1 := (PreservesCalleeSaved.refl s).step hfr1 (by decide)
  by_cases hnn : 0 ≤ x
  · have hge : BitVec.slt (s1.getReg .x5) (s1.getReg .x0) = false := by
      rw [ht0_1, getReg_x0]; by_contra hc
      have hlt : BitVec.slt (s.getMem (BitVec.ofNat 64 (src1 + 24))) 0#64 = true := by
        cases h : BitVec.slt (s.getMem (BitVec.ofNat 64 (src1 + 24))) 0#64 <;> simp_all
      have := limb3_slt_zero_iff.mp hlt; omega
    rcases step_bge_true (regions := regions) (target := Prog.L_i256_udiv) (Prog.f_660 _ hpc1) hpc1 hge (by decide) with ⟨s2, hr2, hpc2, hm2, hreg2⟩
    have hm20 : s2.mem = s.mem := hm2.trans hm1
    rcases spec_i256_udiv hpc2
      (by rw [hreg2, hcs1 .x1 (by decide), hra]) hret
      (by rw [hreg2, hfr1 .x10 (by decide), ha0])
      (by rw [hreg2, hfr1 .x11 (by decide), ha1])
      (by rw [hreg2, hfr1 .x12 (by decide), ha2])
      hdst hsrc1 hsrc2 (by simp only [read256Nat, MachineState.getMem, hm20]; exact hd_nat_pos)
      with ⟨s3, hr3, hpc3, hq3, hmem3, hcs3⟩
    refine ⟨s3, ((hr1.thenDo hr2).thenDo hr3).mono (by decide), hpc3, ?_, ?_, (hcs1.of_all hreg2).trans hcs3⟩
    · have hx_nat : read256Nat s2 src1 = x.toNat := by
        simp only [read256Nat, MachineState.getMem, hm20]; exact read256Nat_of_nonneg hx hnn
      have hd_nat2 : read256Nat s2 src2 = d.toNat := by
        simp only [read256Nat, MachineState.getMem, hm20]; exact hd_nat
      rw [hx_nat, hd_nat2] at hq3
      have hq_lt : x.toNat / d.toNat < 2 ^ 255 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
      have hq_int : ((x.toNat / d.toNat : Nat) : Int) = x / d := by
        rcases hdvd with ⟨q, hq⟩
        have hqnn : 0 ≤ q := by nlinarith
        have h1 : x.toNat = d.toNat * q.toNat := by
          have hz : (x.toNat : Int) = (d.toNat : Int) * (q.toNat : Int) := by
            rw [Int.toNat_of_nonneg hnn, Int.toNat_of_nonneg (le_of_lt hd_pos), Int.toNat_of_nonneg hqnn]; exact hq
          exact_mod_cast hz
        rw [h1, Nat.mul_div_right _ (by omega), hq, Int.mul_ediv_cancel_left _ hd_pos.ne']; omega
      unfold read256Int; rw [BitVec.toInt_eq_toNat_cond, read256Bv_toNat, hq3]
      rw [if_pos (by omega)]; exact hq_int
    · intro a ha _; rw [hmem3 a ha]; simp only [MachineState.getMem, hm20]
  · have hlt_x : x < 0 := by omega
    have hslt : BitVec.slt (s1.getReg .x5) (s1.getReg .x0) = true := by
      rw [ht0_1, getReg_x0]; exact limb3_slt_zero_iff.mpr (by omega)
    rcases step_bge_false (regions := regions) (Prog.f_660 _ hpc1) hpc1 hslt with ⟨s2, hr2, hpc2, hm2, hreg2⟩
    have hm20 : s2.mem = s.mem := hm2.trans hm1
    have hcs2 : PreservesCalleeSaved s s2 := hcs1.of_all hreg2
    have hs0_2 : s2.getReg .x8 = BitVec.ofNat 64 s0 := (hcs2 .x8 (by decide)).trans hs0
    have hra_2 : s2.getReg .x1 = pcOf retIdx := (hcs2 .x1 (by decide)).trans hra
    have ha0_2 : s2.getReg .x10 = BitVec.ofNat 64 dst := by rw [hreg2, hfr1 .x10 (by decide), ha0]
    have ha1_2 : s2.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hreg2, hfr1 .x11 (by decide), ha1]
    have ha2_2 : s2.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hreg2, hfr1 .x12 (by decide), ha2]
    have hslot3 : ScratchSlot regions (s0 + 1408) :=
      ⟨s0, 1408, hlay, rfl, by decide, by decide⟩
    have hslot4 : ScratchSlot regions (s0 + 1440) :=
      ⟨s0, 1440, hlay, rfl, by decide, by decide⟩
    -- 661..663: save ra, a0, a2 into TMP4+0, +8, +16
    rcases step_sd (Prog.f_661 _ hpc2) hpc2
      (by rw [hs0_2, bv64_add_off s0 1440 _ rfl]; exact (hslot4.acc0).1)
      (by rw [hs0_2, bv64_add_off s0 1440 _ rfl]; exact (hslot4.acc0).2 true)
      with ⟨s3, hr3, hpc3, hm3_eq, hm3_ne, hreg3⟩
    rw [hs0_2, bv64_add_off s0 1440 _ rfl, hra_2] at hm3_eq; rw [hs0_2, bv64_add_off s0 1440 _ rfl] at hm3_ne
    rcases step_sd (Prog.f_662 _ hpc3) hpc3
      (by rw [hreg3, hs0_2, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).1)
      (by rw [hreg3, hs0_2, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).2 true)
      with ⟨s4, hr4, hpc4, hm4_eq, hm4_ne, hreg4⟩
    rw [hreg3, hs0_2, bv64_add_off s0 1448 _ rfl, hreg3, ha0_2] at hm4_eq
    rw [hreg3, hs0_2, bv64_add_off s0 1448 _ rfl] at hm4_ne
    rcases step_sd (Prog.f_663 _ hpc4) hpc4
      (by rw [hreg4, hreg3, hs0_2, bv64_add_off s0 1456 _ rfl]; exact (hslot4.acc16).1)
      (by rw [hreg4, hreg3, hs0_2, bv64_add_off s0 1456 _ rfl]; exact (hslot4.acc16).2 true)
      with ⟨s5, hr5, hpc5, hm5_eq, hm5_ne, hreg5⟩
    rw [hreg4, hreg3, hs0_2, bv64_add_off s0 1456 _ rfl, hreg4, hreg3, ha2_2] at hm5_eq
    rw [hreg4, hreg3, hs0_2, bv64_add_off s0 1456 _ rfl] at hm5_ne
    have hmem5_out : MemEqOutside s s5 (s0 + 1440) (s0 + 1464) := by
      intro a ha
      have hna0 : a ≠ BitVec.ofNat 64 (s0 + 1440) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
      have hna1 : a ≠ BitVec.ofNat 64 (s0 + 1448) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
      have hna2 : a ≠ BitVec.ofNat 64 (s0 + 1456) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
      rw [hm5_ne a hna2, hm4_ne a hna1, hm3_ne a hna0]; simp only [MachineState.getMem, hm20]
    have hcs5 : PreservesCalleeSaved s s5 := ((hcs2.of_all hreg3).of_all hreg4).of_all hreg5
    -- 664: addi a0, s0, 1408; 665: call i256_neg -> returns to 666
    rcases step_addi (regions := regions) (Prog.f_664 _ hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    have ha0_6 : s6.getReg .x10 = BitVec.ofNat 64 (s0 + 1408) := by
      rw [hrd6 (by decide), hreg5, hreg4, hreg3, hs0_2, bv64_add_off s0 1408 _ rfl]
    have ha1_6 : s6.getReg .x11 = BitVec.ofNat 64 src1 := by
      rw [hfr6 .x11 (by decide), hreg5, hreg4, hreg3, ha1_2]
    rcases step_jal (regions := regions) (Prog.f_665 _ hpc6) hpc6 (by decide : pcOf 665 + signExtend21 _ = pcOf Prog.L_i256_neg)
      with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    have hmem7_eq : s7.mem = s5.mem := hm7.trans hm6
    rcases spec_i256_neg hpc7 (hrd7 (by decide)) (by decide)
      (by rw [hfr7 .x10 (by decide), ha0_6])
      (by rw [hfr7 .x11 (by decide), ha1_6])
      hslot3 hsrc1
      with ⟨s8, hr8, hpc8, hneg8, hmem8, hcs8⟩
    have hs0_8 : s8.getReg .x8 = BitVec.ofNat 64 s0 := by
      rw [hcs8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hcs5 .x8 (by decide), hs0]
    have htmp3_int : read256Int s8 (s0 + 1408) = -x := by
      have hsrc1_eq : read256Bv s7 src1 = read256Bv s src1 := by
        unfold read256Bv; congr 1
        have hmo := hmem5_out.trans (MemEqOutside.of_eq hmem7_eq (s0 + 1440) (s0 + 1464))
        exact read256Nat_of_memEqOutside hmo hsrc1.hlt (Or.inl (by unfold Prog.OFF_TMP3 at hsrc1_lt; omega))
      rw [hsrc1_eq] at hneg8
      exact read256Int_neg_of_lt hx hx_lo hneg8
    -- 666..669: load a0, set a1=TMP3, load a2, call i256_udiv -> returns to 670
    have htmp4_preserved : ∀ d, d ∈ [0, 8, 16] →
        s8.getMem (BitVec.ofNat 64 (s0 + 1440 + d)) = s5.getMem (BitVec.ofNat 64 (s0 + 1440 + d)) := by
      intro d hd
      have hd16 : d ≤ 16 := by simp at hd; omega
      have h1 := hmem8 (BitVec.ofNat 64 (s0 + 1440 + d))
        (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
      rw [h1]; simp only [MachineState.getMem, hmem7_eq]
    have hne40_48 : BitVec.ofNat 64 (s0 + 1440) ≠ BitVec.ofNat 64 (s0 + 1448) := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have hne40_56 : BitVec.ofNat 64 (s0 + 1440) ≠ BitVec.ofNat 64 (s0 + 1456) := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have hne48_56 : BitVec.ofNat 64 (s0 + 1448) ≠ BitVec.ofNat 64 (s0 + 1456) := by
      intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    have ht4_0 : s8.getMem (BitVec.ofNat 64 (s0 + 1440)) = pcOf retIdx := by
      rw [htmp4_preserved 0 (by decide), hm5_ne _ hne40_56, hm4_ne _ hne40_48, hm3_eq]
    have ht4_8 : s8.getMem (BitVec.ofNat 64 (s0 + 1448)) = BitVec.ofNat 64 dst := by
      rw [htmp4_preserved 8 (by decide), hm5_ne _ hne48_56, hm4_eq]
    have ht4_16 : s8.getMem (BitVec.ofNat 64 (s0 + 1456)) = BitVec.ofNat 64 src2 := by
      rw [htmp4_preserved 16 (by decide), hm5_eq]
    rcases step_ld (Prog.f_666 _ hpc8) hpc8
      (by rw [hs0_8, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).1)
      (by rw [hs0_8, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).2 false)
      with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
    have ha0_9 : s9.getReg .x10 = BitVec.ofNat 64 dst := by
      rw [hrd9 (by decide), hs0_8, bv64_add_off s0 1448 _ rfl, ht4_8]
    have hs0_9 : s9.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr9 .x8 (by decide), hs0_8]
    rcases step_addi (regions := regions) (Prog.f_667 _ hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
    have ha1_10 : s10.getReg .x11 = BitVec.ofNat 64 (s0 + 1408) := by
      rw [hrd10 (by decide), hs0_9, bv64_add_off s0 1408 _ rfl]
    have hs0_10 : s10.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr10 .x8 (by decide), hs0_9]
    have ha0_10 : s10.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr10 .x10 (by decide), ha0_9]
    rcases step_ld (Prog.f_668 _ hpc10) hpc10
      (by rw [hs0_10, bv64_add_off s0 1456 _ rfl]; exact (hslot4.acc16).1)
      (by rw [hs0_10, bv64_add_off s0 1456 _ rfl]; exact (hslot4.acc16).2 false)
      with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
    have ha2_11 : s11.getReg .x12 = BitVec.ofNat 64 src2 := by
      rw [hrd11 (by decide), hs0_10, bv64_add_off s0 1456 _ rfl]; simp only [MachineState.getMem, hm10, hm9]; exact ht4_16
    rcases step_jal (regions := regions) (Prog.f_669 _ hpc11) hpc11 (by decide : pcOf 669 + signExtend21 _ = pcOf Prog.L_i256_udiv)
      with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
    have hmem12_eq : s12.mem = s8.mem := hm12.trans (hm11.trans (hm10.trans hm9))
    have hsrc2_12 : read256Nat s12 src2 = d.toNat := by
      have hmo : MemEqOutside s s12 (s0 + 1408) (s0 + 1464) := by
        intro a ha
        simp only [MachineState.getMem, hmem12_eq]; change s8.getMem a = _
        rw [hmem8 a (by omega)]; simp only [MachineState.getMem, hmem7_eq]
        exact hmem5_out a (by omega)
      rw [read256Nat_of_memEqOutside hmo hsrc2.hlt (Or.inl (by unfold Prog.OFF_TMP3 at hsrc2_lt; omega)), hd_nat]
    have htmp3_12 : read256Nat s12 (s0 + 1408) = (-x).toNat := by
      simp only [read256Nat, MachineState.getMem, hmem12_eq]
      exact read256Nat_of_nonneg htmp3_int (by omega)
    rcases spec_i256_udiv hpc12 (hrd12 (by decide)) (by decide)
      (by rw [hfr12 .x10 (by decide), hfr11 .x10 (by decide), ha0_10])
      (by rw [hfr12 .x11 (by decide), hfr11 .x11 (by decide), ha1_10])
      (by rw [hfr12 .x12 (by decide), ha2_11])
      hdst hslot3 hsrc2 (by rw [hsrc2_12]; omega)
      with ⟨s13, hr13, hpc13, hq13, hmem13, hcs13⟩
    rw [htmp3_12, hsrc2_12] at hq13
    -- 670..674: load a0, mv a1 a0, call i256_neg -> returns to 673, load ra, ret!
    have hs0_13 : s13.getReg .x8 = BitVec.ofNat 64 s0 := by
      rw [hcs13 .x8 (by decide), hfr12 .x8 (by decide), hfr11 .x8 (by decide), hs0_10]
    have ht4_13_0 : s13.getMem (BitVec.ofNat 64 (s0 + 1440)) = pcOf retIdx := by
      rw [hmem13 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold Prog.OFF_TMP3 at hdst_lt; omega))]
      simp only [MachineState.getMem, hmem12_eq]; exact ht4_0
    have ht4_13_8 : s13.getMem (BitVec.ofNat 64 (s0 + 1448)) = BitVec.ofNat 64 dst := by
      rw [hmem13 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold Prog.OFF_TMP3 at hdst_lt; omega))]
      simp only [MachineState.getMem, hmem12_eq]; exact ht4_8
    rcases step_ld (Prog.f_670 _ hpc13) hpc13
      (by rw [hs0_13, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).1)
      (by rw [hs0_13, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).2 false)
      with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
    have ha0_14 : s14.getReg .x10 = BitVec.ofNat 64 dst := by
      rw [hrd14 (by decide), hs0_13, bv64_add_off s0 1448 _ rfl, ht4_13_8]
    rcases step_addi (regions := regions) (Prog.f_671 _ hpc14) hpc14 with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
    have ha1_15 : s15.getReg .x11 = BitVec.ofNat 64 dst := by
      rw [hrd15 (by decide), ha0_14, bv64_add_zero]
    have ha0_15 : s15.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr15 .x10 (by decide), ha0_14]
    rcases step_jal (regions := regions) (Prog.f_672 _ hpc15) hpc15 (by decide : pcOf 672 + signExtend21 _ = pcOf Prog.L_i256_neg)
      with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
    have hmem16_eq : s16.mem = s13.mem := hm16.trans (hm15.trans hm14)
    rcases spec_i256_neg hpc16 (hrd16 (by decide)) (by decide)
      (by rw [hfr16 .x10 (by decide), ha0_15])
      (by rw [hfr16 .x11 (by decide), ha1_15])
      hdst hdst
      with ⟨s17, hr17, hpc17, hneg17, hmem17, hcs17⟩
    have hs0_17 : s17.getReg .x8 = BitVec.ofNat 64 s0 := by
      rw [hcs17 .x8 (by decide), hfr16 .x8 (by decide), hfr15 .x8 (by decide), hfr14 .x8 (by decide), hs0_13]
    have ht4_17_0 : s17.getMem (BitVec.ofNat 64 (s0 + 1440)) = pcOf retIdx := by
      rw [hmem17 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; unfold Prog.OFF_TMP3 at hdst_lt; omega))]
      simp only [MachineState.getMem, hmem16_eq]; exact ht4_13_0
    rcases step_ld (Prog.f_673 _ hpc17) hpc17
      (by rw [hs0_17, bv64_add_off s0 1440 _ rfl]; exact (hslot4.acc0).1)
      (by rw [hs0_17, bv64_add_off s0 1440 _ rfl]; exact (hslot4.acc0).2 false)
      with ⟨s18, hr18, hpc18, hm18, hrd18, hfr18⟩
    have hra_18 : s18.getReg .x1 = pcOf retIdx := by
      rw [hrd18 (by decide), hs0_17, bv64_add_off s0 1440 _ rfl, ht4_17_0]
    rcases step_jalr_ret (regions := regions) (Prog.f_674 _ hpc18) hpc18 hra_18 hret with ⟨s19, hr19, hpc19, hm19, hreg19⟩
    have hrun_all : RunsWithin regions Prog.image s s19 11870 :=
      (((((((((((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10).thenDo hr11).thenDo hr12).thenDo hr13).thenDo hr14).thenDo hr15).thenDo hr16).thenDo hr17).thenDo hr18).thenDo hr19 |>.mono (by decide)
    refine ⟨s19, hrun_all, hpc19, ?_, ?_, ?_⟩
    · have hq13_int : read256Int s16 dst = (((-x).toNat / d.toNat : Nat) : Int) := by
        unfold read256Int; rw [BitVec.toInt_eq_toNat_cond, read256Bv_toNat]
        have hnat16 : read256Nat s16 dst = (-x).toNat / d.toNat := by
          simp only [read256Nat, MachineState.getMem, hmem16_eq]; exact hq13
        rw [hnat16]
        have hlt255 : (-x).toNat / d.toNat < 2 ^ 255 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
        rw [if_pos (by omega)]
      have hneg19 : read256Bv s19 dst = -read256Bv s16 dst := by
        have : s19.mem = s17.mem := hm19.trans hm18
        simp only [read256Bv, read256Nat, MachineState.getMem, this]; exact hneg17
      have hres := read256Int_neg_of_lt hq13_int (by omega) hneg19
      rw [hres]
      rcases hdvd with ⟨q, hq⟩
      have hqneg : q ≤ 0 := by nlinarith
      have h1 : (-x).toNat = d.toNat * (-q).toNat := by
        have hz : ((-x).toNat : Int) = (d.toNat : Int) * ((-q).toNat : Int) := by
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (le_of_lt hd_pos), Int.toNat_of_nonneg (by omega)]
          linarith
        exact_mod_cast hz
      rw [h1, Nat.mul_div_right _ (by omega), hq, Int.mul_ediv_cancel_left _ hd_pos.ne']; omega
    · intro a ha htmp
      have h19 : s19.getMem a = s17.getMem a := by simp only [MachineState.getMem, hm19, hm18]
      rw [h19, hmem17 a ha]; simp only [MachineState.getMem, hmem16_eq]; change s13.getMem a = _
      rw [hmem13 a ha]; simp only [MachineState.getMem, hmem12_eq]; change s8.getMem a = _
      rw [hmem8 a (by unfold Prog.OFF_TMP3 Prog.OFF_TMP4 at htmp; omega)]
      simp only [MachineState.getMem, hmem7_eq]; change s5.getMem a = _
      exact hmem5_out a (by unfold Prog.OFF_TMP3 Prog.OFF_TMP4 at htmp; omega)
    · intro r hr
      by_cases hr1' : r = .x1
      · subst hr1'; rw [hreg19, hra_18, hra]
      · rw [hreg19, hfr18 r (by simpa using hr1'), hcs17 r hr,
          hfr16 r (by simpa using hr1'), hfr15 r (by intro h; simp [CalleeSavedRegs] at hr; simp_all),
          hfr14 r (by intro h; simp [CalleeSavedRegs] at hr; simp_all), hcs13 r hr,
          hfr12 r (by simpa using hr1'), hfr11 r (by intro h; simp [CalleeSavedRegs] at hr; simp_all),
          hfr10 r (by intro h; simp [CalleeSavedRegs] at hr; simp_all),
          hfr9 r (by intro h; simp [CalleeSavedRegs] at hr; simp_all), hcs8 r hr,
          hfr7 r (by simpa using hr1'), hfr6 r (by intro h; simp [CalleeSavedRegs] at hr; simp_all),
          hcs5 r hr]

/-! ## 8. `i256_round_div` (indices 675..713, ≤ 12000 cycles) -/

/-- Round-half-away-from-zero signed division (`roundDivSym a b`), matching `i256_round_div`. -/
def roundDivSym (a b : Int) : Int :=
  if 0 ≤ a then ((2 * a.natAbs + b.natAbs) / (2 * b.natAbs) : Nat)
  else -(((2 * a.natAbs + b.natAbs) / (2 * b.natAbs) : Nat) : Int)

theorem roundDivSym_spec {a b : Int} (hb : 0 < b) :
    |2 * (a - roundDivSym a b * b)| ≤ b := by
  unfold roundDivSym
  have hb_nat : 0 < b.natAbs := by omega
  set q := (2 * a.natAbs + b.natAbs) / (2 * b.natAbs)
  set r := (2 * a.natAbs + b.natAbs) % (2 * b.natAbs)
  have hdiv : 2 * b.natAbs * q + r = 2 * a.natAbs + b.natAbs := Nat.div_add_mod _ _
  have hrlt : r < 2 * b.natAbs := Nat.mod_lt _ (by omega)
  have hbeq : (b.natAbs : Int) = b := by omega
  have hmul : (2 * b.natAbs * q : Int) = 2 * ((q : Int) * b) := by nlinarith
  have hdivZ : (2 * b.natAbs * q : Int) + (r : Int) = 2 * (a.natAbs : Int) + (b.natAbs : Int) := by exact_mod_cast hdiv
  split_ifs with ha
  · rw [abs_le]; omega
  · rw [neg_mul, abs_le]; omega

theorem roundDivSym_abs_le {a b : Int} (hb : 0 < b) :
    |roundDivSym a b| ≤ |a| / b + 1 := by
  unfold roundDivSym
  have hb_nat : 0 < b.natAbs := by omega
  set q := (2 * a.natAbs + b.natAbs) / (2 * b.natAbs)
  have hq : q ≤ a.natAbs / b.natAbs + 1 := by
    have h1 : 2 * a.natAbs + b.natAbs < 2 * b.natAbs * (a.natAbs / b.natAbs + 2) := by
      have := Nat.div_add_mod a.natAbs b.natAbs
      have := Nat.mod_lt a.natAbs hb_nat
      nlinarith
    have := Nat.div_lt_of_lt_mul h1
    omega
  have habs_div : |a| / b = ((a.natAbs / b.natAbs : Nat) : Int) := by
    have h1 : |a| = (a.natAbs : Int) := Int.abs_eq_natAbs a
    have h2 : b = (b.natAbs : Int) := by omega
    rw [h1, h2]; exact (Int.natCast_ediv a.natAbs b.natAbs).symm
  rw [habs_div]
  split_ifs
  · rw [abs_of_nonneg (Int.natCast_nonneg q)]; omega
  · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg q)]; omega

theorem spec_i256_round_div {regions : MemoryRegions} {s : State} {retIdx s0 src1 src2 : Nat}
    {x d : Int}
    (hlay : ValidScratch regions s0)
    (hpc : s.pc = pcOf Prog.L_i256_round_div)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 src1)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 src2)
    (hsrc1 : ScratchSlot regions src1)
    (hsrc2 : ScratchSlot regions src2)
    (hsrc1_lt : src1 + 32 ≤ s0 + Prog.OFF_TMP4)
    (hsrc2_lt : src2 + 32 ≤ s0 + Prog.OFF_TMP4)
    (hx : read256Int s src1 = x) (hd : read256Int s src2 = d)
    (hx_lo : -(2 ^ 255) < x) (hx_hi : x < 2 ^ 255)
    (hd_pos : 0 < d) (hd_hi : 2 * d < 2 ^ 256)
    (hnum_hi : 2 * |x| + d < 2 ^ 256)
    (hq_hi : |roundDivSym x d| < 2 ^ 63) :
    ∃ s', RunsWithin regions Prog.image s s' 12000 ∧
      s'.pc = pcOf retIdx ∧
      s'.getReg .x10 = BitVec.ofInt 64 (roundDivSym x d) ∧
      MemEqOutside s s' (s0 + Prog.OFF_TMP4) (s0 + Prog.OFF_TMP6 + 32) ∧
      PreservesCalleeSaved s s' := by
  change s.pc = pcOf 675 at hpc
  have hxeq : (x.natAbs : Int) = |x| := (Int.abs_eq_natAbs x).symm
  have hdeq : (d.natAbs : Int) = d := by omega
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot4 : ScratchSlot regions (s0 + 1440) := ⟨s0, 1440, hlay, rfl, by decide, by decide⟩
  have hslot5 : ScratchSlot regions (s0 + 1472) := ⟨s0, 1472, hlay, rfl, by decide, by decide⟩
  have hslot6 : ScratchSlot regions (s0 + 1504) := ⟨s0, 1504, hlay, rfl, by decide, by decide⟩
  have hne40_48 : BitVec.ofNat 64 (s0 + 1440) ≠ BitVec.ofNat 64 (s0 + 1448) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hne40_56 : BitVec.ofNat 64 (s0 + 1440) ≠ BitVec.ofNat 64 (s0 + 1456) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  have hne48_56 : BitVec.ofNat 64 (s0 + 1448) ≠ BitVec.ofNat 64 (s0 + 1456) := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
  -- 675..680: save ra, a2; sign = (limb3 < 0); save sign; a0 = TMP5
  rcases step_sd (Prog.f_675 _ hpc) hpc
    (by rw [hs0, bv64_add_off s0 1440 _ rfl]; exact (hslot4.acc0).1)
    (by rw [hs0, bv64_add_off s0 1440 _ rfl]; exact (hslot4.acc0).2 true)
    with ⟨s1, hr1, hpc1, hm1_eq, hm1_ne, hreg1⟩
  rw [hs0, bv64_add_off s0 1440 _ rfl, hra] at hm1_eq; rw [hs0, bv64_add_off s0 1440 _ rfl] at hm1_ne
  rcases step_sd (Prog.f_676 _ hpc1) hpc1
    (by rw [hreg1, hs0, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).1)
    (by rw [hreg1, hs0, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).2 true)
    with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
  rw [hreg1, hs0, bv64_add_off s0 1448 _ rfl, hreg1, ha2] at hm2_eq
  rw [hreg1, hs0, bv64_add_off s0 1448 _ rfl] at hm2_ne
  rcases step_ld (Prog.f_677 _ hpc2) hpc2
    (by rw [hreg2, hreg1, ha1, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).1)
    (by rw [hreg2, hreg1, ha1, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).2 false)
    with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have hmem2_out : MemEqOutside s s2 (s0 + 1440) (s0 + 1536) := by
    intro a ha
    have hna0 : a ≠ BitVec.ofNat 64 (s0 + 1440) := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    have hna1 : a ≠ BitVec.ofNat 64 (s0 + 1448) := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    rw [hm2_ne a hna1, hm1_ne a hna0]
  have hlimb3_2 : s2.getMem (BitVec.ofNat 64 (src1 + 24)) = s.getMem (BitVec.ofNat 64 (src1 + 24)) :=
    hmem2_out _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsrc1.hlt; omega)]; unfold Prog.OFF_TMP4 at hsrc1_lt; omega))
  have ht0_3 : s3.getReg .x5 = s.getMem (BitVec.ofNat 64 (src1 + 24)) := by
    rw [hrd3 (by decide), hreg2, hreg1, ha1, bv64_add_off src1 24 _ rfl, hlimb3_2]
  rcases step_slt (regions := regions) (Prog.f_678 _ hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  set sgn : Word := if x < 0 then 1#64 else 0#64
  have ht0_4 : s4.getReg .x5 = sgn := by
    rw [hrd4 (by decide), ht0_3, getReg_x0]
    by_cases hxneg : x < 0
    · have h1 : BitVec.slt (s.getMem (BitVec.ofNat 64 (src1 + 24))) 0#64 = true :=
        limb3_slt_zero_iff.mpr (hx.symm ▸ hxneg)
      simp [sgn, hxneg, h1]
    · have h1 : BitVec.slt (s.getMem (BitVec.ofNat 64 (src1 + 24))) 0#64 = false := by
        cases h : BitVec.slt (s.getMem (BitVec.ofNat 64 (src1 + 24))) 0#64
        · rfl
        · exfalso; exact hxneg (hx ▸ limb3_slt_zero_iff.mp h)
      simp [sgn, hxneg, h1]
  have hs0_4 : s4.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr4 .x8 (by decide), hfr3 .x8 (by decide), hreg2, hreg1, hs0]
  rcases step_sd (Prog.f_679 _ hpc4) hpc4
    (by rw [hs0_4, bv64_add_off s0 1456 _ rfl]; exact (hslot4.acc16).1)
    (by rw [hs0_4, bv64_add_off s0 1456 _ rfl]; exact (hslot4.acc16).2 true)
    with ⟨s5, hr5, hpc5, hm5_eq, hm5_ne, hreg5⟩
  rw [hs0_4, bv64_add_off s0 1456 _ rfl, ht0_4] at hm5_eq
  rw [hs0_4, bv64_add_off s0 1456 _ rfl] at hm5_ne
  rcases step_addi (regions := regions) (Prog.f_680 _ hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have ha0_6 : s6.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by
    rw [hrd6 (by decide), hreg5, hs0_4, bv64_add_off s0 1472 _ rfl]
  have ha1_6 : s6.getReg .x11 = BitVec.ofNat 64 src1 := by
    rw [hfr6 .x11 (by decide), hreg5, hfr4 .x11 (by decide), hfr3 .x11 (by decide), hreg2, hreg1, ha1]
  have ht0_6 : s6.getReg .x5 = sgn := by rw [hfr6 .x5 (by decide), hreg5, ht0_4]
  have hmem6_out : MemEqOutside s s6 (s0 + 1440) (s0 + 1536) := by
    intro a ha
    have hna2 : a ≠ BitVec.ofNat 64 (s0 + 1456) := by
      intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
    simp only [MachineState.getMem, hm6]; change s5.getMem a = _
    rw [hm5_ne a hna2]; simp only [MachineState.getMem, hm4, hm3]
    exact hmem2_out a ha
  have hcs6 : PreservesCalleeSaved s s6 :=
    ((((PreservesCalleeSaved.refl s).of_all hreg1).of_all hreg2).step hfr3 (by decide)
      |>.step hfr4 (by decide) |>.of_all hreg5 |>.step hfr6 (by decide))
  have ht4_6_0 : s6.getMem (BitVec.ofNat 64 (s0 + 1440)) = pcOf retIdx := by
    simp only [MachineState.getMem, hm6]; change s5.getMem _ = _
    rw [hm5_ne _ hne40_56]; simp only [MachineState.getMem, hm4, hm3]; change s2.getMem _ = _
    rw [hm2_ne _ hne40_48, hm1_eq]
  have ht4_6_8 : s6.getMem (BitVec.ofNat 64 (s0 + 1448)) = BitVec.ofNat 64 src2 := by
    simp only [MachineState.getMem, hm6]; change s5.getMem _ = _
    rw [hm5_ne _ hne48_56]; simp only [MachineState.getMem, hm4, hm3]; exact hm2_eq
  have ht4_6_16 : s6.getMem (BitVec.ofNat 64 (s0 + 1456)) = sgn := by
    simp only [MachineState.getMem, hm6]; exact hm5_eq
  -- 681..691: branch to compute `TMP5 = |x|`
  have habs_stage : ∃ s7, RunsWithin regions Prog.image s6 s7 26 ∧ s7.pc = pcOf 692 ∧
      read256Nat s7 (s0 + 1472) = x.natAbs ∧
      MemEqOutside s6 s7 (s0 + 1472) (s0 + 1504) ∧
      PreservesSRegs s6 s7 := by
    by_cases hxneg : x < 0
    · have hsgn1 : sgn = 1#64 := by simp [sgn, hxneg]
      rcases step_beq_false (regions := regions) (Prog.f_681 _ hpc6) hpc6 (by rw [ht0_6, hsgn1, getReg_x0]; decide)
        with ⟨s6a, hr6a, hpc6a, hm6a, hreg6a⟩
      rcases step_jal (regions := regions) (Prog.f_682 _ hpc6a) hpc6a (by decide : pcOf 682 + signExtend21 _ = pcOf Prog.L_i256_neg)
        with ⟨s6b, hr6b, hpc6b, hm6b, hrd6b, hfr6b⟩
      rcases spec_i256_neg hpc6b (hrd6b (by decide)) (by decide)
        (by rw [hfr6b .x10 (by decide), hreg6a, ha0_6])
        (by rw [hfr6b .x11 (by decide), hreg6a, ha1_6])
        hslot5 hsrc1
        with ⟨s6c, hr6c, hpc6c, hneg6c, hmem6c, hcs6c⟩
      rcases step_jal (regions := regions) (Prog.f_683 _ hpc6c) hpc6c (by decide : pcOf 683 + signExtend21 _ = pcOf 692)
        with ⟨s7, hr6d, hpc7, hm6d, _, hfr6d⟩
      have hsrc1_eq : read256Bv s6b src1 = read256Bv s src1 := by
        unfold read256Bv; congr 1
        have hmo := hmem6_out.trans (MemEqOutside.of_eq (hm6b.trans hm6a) (s0 + 1440) (s0 + 1536))
        exact read256Nat_of_memEqOutside hmo hsrc1.hlt (Or.inl (by unfold Prog.OFF_TMP4 at hsrc1_lt; omega))
      rw [hsrc1_eq] at hneg6c
      have hint7 : read256Int s7 (s0 + 1472) = -x := by
        have : read256Bv s7 (s0 + 1472) = -read256Bv s src1 := by
          simp only [read256Bv, read256Nat, MachineState.getMem, hm6d]; exact hneg6c
        exact read256Int_neg_of_lt hx hx_lo this
      refine ⟨s7, (((hr6a.thenDo hr6b).thenDo hr6c).thenDo hr6d).mono (by decide), hpc7, ?_, ?_, ?_⟩
      · have := read256Nat_of_nonneg hint7 (by omega); omega
      · exact (MemEqOutside.of_eq (hm6b.trans hm6a) (s0 + 1472) (s0 + 1504)).trans
          (hmem6c.trans (MemEqOutside.of_eq hm6d (s0 + 1472) (s0 + 1504)))
      · exact ((((PreservesSRegs.refl s6).of_all hreg6a).step hfr6b (by decide)).trans hcs6c.sregs).step hfr6d (by decide)
    · have hsgn0 : sgn = 0#64 := by simp [sgn, hxneg]
      rcases step_beq_true (regions := regions) (target := 684) (Prog.f_681 _ hpc6) hpc6 (by rw [ht0_6, hsgn0, getReg_x0]) (by decide)
        with ⟨sa, hra', hpca, hma, hrega⟩
      have ha0_a : sa.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hrega, ha0_6]
      have ha1_a : sa.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hrega, ha1_6]
      have hsrc1_a : ∀ d, d ∈ [0, 8, 16, 24] →
          sa.getMem (BitVec.ofNat 64 (src1 + d)) = s.getMem (BitVec.ofNat 64 (src1 + d)) := by
        intro d hd; have hd24 : d ≤ 24 := by simp at hd; omega
        simp only [MachineState.getMem, hma]
        exact hmem6_out _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsrc1.hlt; omega)]; unfold Prog.OFF_TMP4 at hsrc1_lt; omega))
      -- Copy 4 limbs from src1 to TMP5 (684..691)
      rcases step_ld (Prog.f_684 _ hpca) hpca (by rw [ha1_a, bv64_add_zero]; exact (hsrc1.acc0).1)
        (by rw [ha1_a, bv64_add_zero]; exact (hsrc1.acc0).2 false)
        with ⟨sb1, hrb1, hpcb1, hmb1, hrdb1, hfrb1⟩
      have ha0_b1 : sb1.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hfrb1 .x10 (by decide), ha0_a]
      rcases step_sd (Prog.f_685 _ hpcb1) hpcb1 (by rw [ha0_b1, bv64_add_zero]; exact (hslot5.acc0).1)
        (by rw [ha0_b1, bv64_add_zero]; exact (hslot5.acc0).2 true)
        with ⟨sb2, hrb2, hpcb2, hmb2_eq, hmb2_ne, hregb2⟩
      rw [ha0_b1, bv64_add_zero, hrdb1 (by decide), ha1_a, bv64_add_zero] at hmb2_eq
      rw [ha0_b1, bv64_add_zero] at hmb2_ne
      have ha1_b2 : sb2.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hregb2, hfrb1 .x11 (by decide), ha1_a]
      rcases step_ld (Prog.f_686 _ hpcb2) hpcb2 (by rw [ha1_b2, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).1)
        (by rw [ha1_b2, bv64_add_off src1 8 _ rfl]; exact (hsrc1.acc8).2 false)
        with ⟨sb3, hrb3, hpcb3, hmb3, hrdb3, hfrb3⟩
      have ha0_b3 : sb3.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hfrb3 .x10 (by decide), hregb2, ha0_b1]
      rcases step_sd (Prog.f_687 _ hpcb3) hpcb3 (by rw [ha0_b3, bv64_add_off (s0 + 1472) 8 _ rfl]; exact (hslot5.acc8).1)
        (by rw [ha0_b3, bv64_add_off (s0 + 1472) 8 _ rfl]; exact (hslot5.acc8).2 true)
        with ⟨sb4, hrb4, hpcb4, hmb4_eq, hmb4_ne, hregb4⟩
      rw [ha0_b3, bv64_add_off (s0 + 1472) 8 _ rfl, hrdb3 (by decide), ha1_b2, bv64_add_off src1 8 _ rfl] at hmb4_eq
      rw [ha0_b3, bv64_add_off (s0 + 1472) 8 _ rfl] at hmb4_ne
      have ha1_b4 : sb4.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hregb4, hfrb3 .x11 (by decide), ha1_b2]
      rcases step_ld (Prog.f_688 _ hpcb4) hpcb4 (by rw [ha1_b4, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).1)
        (by rw [ha1_b4, bv64_add_off src1 16 _ rfl]; exact (hsrc1.acc16).2 false)
        with ⟨sb5, hrb5, hpcb5, hmb5, hrdb5, hfrb5⟩
      have ha0_b5 : sb5.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hfrb5 .x10 (by decide), hregb4, ha0_b3]
      rcases step_sd (Prog.f_689 _ hpcb5) hpcb5 (by rw [ha0_b5, bv64_add_off (s0 + 1472) 16 _ rfl]; exact (hslot5.acc16).1)
        (by rw [ha0_b5, bv64_add_off (s0 + 1472) 16 _ rfl]; exact (hslot5.acc16).2 true)
        with ⟨sb6, hrb6, hpcb6, hmb6_eq, hmb6_ne, hregb6⟩
      rw [ha0_b5, bv64_add_off (s0 + 1472) 16 _ rfl, hrdb5 (by decide), ha1_b4, bv64_add_off src1 16 _ rfl] at hmb6_eq
      rw [ha0_b5, bv64_add_off (s0 + 1472) 16 _ rfl] at hmb6_ne
      have ha1_b6 : sb6.getReg .x11 = BitVec.ofNat 64 src1 := by rw [hregb6, hfrb5 .x11 (by decide), ha1_b4]
      rcases step_ld (Prog.f_690 _ hpcb6) hpcb6 (by rw [ha1_b6, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).1)
        (by rw [ha1_b6, bv64_add_off src1 24 _ rfl]; exact (hsrc1.acc24).2 false)
        with ⟨sb7, hrb7, hpcb7, hmb7, hrdb7, hfrb7⟩
      have ha0_b7 : sb7.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hfrb7 .x10 (by decide), hregb6, ha0_b5]
      rcases step_sd (Prog.f_691 _ hpcb7) hpcb7 (by rw [ha0_b7, bv64_add_off (s0 + 1472) 24 _ rfl]; exact (hslot5.acc24).1)
        (by rw [ha0_b7, bv64_add_off (s0 + 1472) 24 _ rfl]; exact (hslot5.acc24).2 true)
        with ⟨s7, hrb8, hpc7, hmb8_eq, hmb8_ne, hregb8⟩
      rw [ha0_b7, bv64_add_off (s0 + 1472) 24 _ rfl, hrdb7 (by decide), ha1_b6, bv64_add_off src1 24 _ rfl] at hmb8_eq
      rw [ha0_b7, bv64_add_off (s0 + 1472) 24 _ rfl] at hmb8_ne
      have hne_addr : ∀ u v : Nat, u < 2 ^ 64 → v < 2 ^ 64 → u ≠ v → BitVec.ofNat 64 u ≠ BitVec.ofNat 64 v := by
        intro u v hu hv hne h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this; exact hne this
      have hdisj_src1 : ∀ d1 d2, d1 ≤ 24 → d2 ≤ 24 → BitVec.ofNat 64 (src1 + d1) ≠ BitVec.ofNat 64 (s0 + 1472 + d2) := by
        intro d1 d2 hd1 hd2
        exact hne_addr _ _ (by have := hsrc1.hlt; omega) (by omega) (by unfold Prog.OFF_TMP4 at hsrc1_lt; omega)
      have hrun_pos : RunsWithin regions Prog.image s6 s7 26 :=
        ((((((((hra'.thenDo hrb1).thenDo hrb2).thenDo hrb3).thenDo hrb4).thenDo hrb5).thenDo hrb6).thenDo hrb7).thenDo hrb8).mono (by decide)
      refine ⟨s7, hrun_pos, hpc7, ?_, ?_, ?_⟩
      · have hg0 : s7.getMem (BitVec.ofNat 64 (s0 + 1472)) = s.getMem (BitVec.ofNat 64 src1) := by
          rw [hmb8_ne _ (hne_addr _ _ (by omega) (by omega) (by omega))]
          simp only [MachineState.getMem, hmb7]; change sb6.getMem _ = _
          rw [hmb6_ne _ (hne_addr _ _ (by omega) (by omega) (by omega))]
          simp only [MachineState.getMem, hmb5]; change sb4.getMem _ = _
          rw [hmb4_ne _ (hne_addr _ _ (by omega) (by omega) (by omega))]
          simp only [MachineState.getMem, hmb3]; change sb2.getMem _ = _
          rw [hmb2_eq]; exact hsrc1_a 0 (by decide)
        have hg1 : s7.getMem (BitVec.ofNat 64 (s0 + 1472 + 8)) = s.getMem (BitVec.ofNat 64 (src1 + 8)) := by
          rw [hmb8_ne _ (hne_addr _ _ (by omega) (by omega) (by omega))]
          simp only [MachineState.getMem, hmb7]; change sb6.getMem _ = _
          rw [hmb6_ne _ (hne_addr _ _ (by omega) (by omega) (by omega))]
          simp only [MachineState.getMem, hmb5]; change sb4.getMem _ = _
          rw [hmb4_eq, hmb2_ne _ (hdisj_src1 8 0 (by omega) (by omega))]
          simp only [MachineState.getMem, hmb1]; exact hsrc1_a 8 (by decide)
        have hg2 : s7.getMem (BitVec.ofNat 64 (s0 + 1472 + 16)) = s.getMem (BitVec.ofNat 64 (src1 + 16)) := by
          rw [hmb8_ne _ (hne_addr _ _ (by omega) (by omega) (by omega))]
          simp only [MachineState.getMem, hmb7]; change sb6.getMem _ = _
          rw [hmb6_eq, hmb4_ne _ (hdisj_src1 16 8 (by omega) (by omega))]
          simp only [MachineState.getMem, hmb3]; change sb2.getMem _ = _
          rw [hmb2_ne _ (hdisj_src1 16 0 (by omega) (by omega))]
          simp only [MachineState.getMem, hmb1]; exact hsrc1_a 16 (by decide)
        have hg3 : s7.getMem (BitVec.ofNat 64 (s0 + 1472 + 24)) = s.getMem (BitVec.ofNat 64 (src1 + 24)) := by
          rw [hmb8_eq, hmb6_ne _ (hdisj_src1 24 16 (by omega) (by omega))]
          simp only [MachineState.getMem, hmb5]; change sb4.getMem _ = _
          rw [hmb4_ne _ (hdisj_src1 24 8 (by omega) (by omega))]
          simp only [MachineState.getMem, hmb3]; change sb2.getMem _ = _
          rw [hmb2_ne _ (hdisj_src1 24 0 (by omega) (by omega))]
          simp only [MachineState.getMem, hmb1]; exact hsrc1_a 24 (by decide)
        have hnat7 : read256Nat s7 (s0 + 1472) = read256Nat s src1 := by
          unfold read256Nat; rw [hg0, hg1, hg2, hg3]
        rw [hnat7, read256Nat_of_nonneg hx (by omega)]; omega
      · intro a ha
        have hna : ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (s0 + 1472 + d) := by
          intro d hd h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
        have hna0 : a ≠ BitVec.ofNat 64 (s0 + 1472) := by
          intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha; omega
        rw [hmb8_ne a (hna 24 (by omega))]; simp only [MachineState.getMem, hmb7]; change sb6.getMem a = _
        rw [hmb6_ne a (hna 16 (by omega))]; simp only [MachineState.getMem, hmb5]; change sb4.getMem a = _
        rw [hmb4_ne a (hna 8 (by omega))]; simp only [MachineState.getMem, hmb3]; change sb2.getMem a = _
        rw [hmb2_ne a hna0]; simp only [MachineState.getMem, hmb1, hma]
      · exact (((((PreservesSRegs.refl s6).of_all hrega).step hfrb1 (by decide)).of_all hregb2
          |>.step hfrb3 (by decide) |>.of_all hregb4 |>.step hfrb5 (by decide)
          |>.of_all hregb6 |>.step hfrb7 (by decide) |>.of_all hregb8))
  rcases habs_stage with ⟨s7, hr7, hpc7, htmp5_abs, hmem7, hsregs7⟩
  have hs0_7 : s7.getReg .x8 = BitVec.ofNat 64 s0 := (hsregs7 .x8 (by decide)).trans (hcs6 .x8 (by decide) |>.trans hs0)
  have hmem7_out : MemEqOutside s s7 (s0 + 1440) (s0 + 1536) :=
    hmem6_out.trans (hmem7.widen (by omega) (by omega))
  have ht4_7_0 : s7.getMem (BitVec.ofNat 64 (s0 + 1440)) = pcOf retIdx := by
    rw [hmem7 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; exact ht4_6_0
  have ht4_7_8 : s7.getMem (BitVec.ofNat 64 (s0 + 1448)) = BitVec.ofNat 64 src2 := by
    rw [hmem7 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; exact ht4_6_8
  have ht4_7_16 : s7.getMem (BitVec.ofNat 64 (s0 + 1456)) = sgn := by
    rw [hmem7 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; exact ht4_6_16
  -- 692..695: TMP5 = 2 * |x|
  rcases step_addi (regions := regions) (Prog.f_692 _ hpc7) hpc7 with ⟨s8a, hr8a, hpc8a, hm8a, hrd8a, hfr8a⟩
  have ha0_8a : s8a.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hrd8a (by decide), hs0_7, bv64_add_off s0 1472 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_693 _ hpc8a) hpc8a with ⟨s8b, hr8b, hpc8b, hm8b, hrd8b, hfr8b⟩
  have ha1_8b : s8b.getReg .x11 = BitVec.ofNat 64 (s0 + 1472) := by rw [hrd8b (by decide), ha0_8a, bv64_add_zero]
  have ha0_8b : s8b.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hfr8b .x10 (by decide), ha0_8a]
  rcases step_addi (regions := regions) (Prog.f_694 _ hpc8b) hpc8b with ⟨s8c, hr8c, hpc8c, hm8c, hrd8c, hfr8c⟩
  have ha2_8c : s8c.getReg .x12 = BitVec.ofNat 64 (s0 + 1472) := by rw [hrd8c (by decide), ha0_8b, bv64_add_zero]
  rcases step_jal (regions := regions) (Prog.f_695 _ hpc8c) hpc8c (by decide : pcOf 695 + signExtend21 _ = pcOf Prog.L_i256_add)
    with ⟨s8d, hr8d, hpc8d, hm8d, hrd8d, hfr8d⟩
  have hm8d_7 : s8d.mem = s7.mem := hm8d.trans (hm8c.trans (hm8b.trans hm8a))
  rcases spec_i256_add hpc8d (hrd8d (by decide)) (by decide)
    (by rw [hfr8d .x10 (by decide), hfr8c .x10 (by decide), ha0_8b])
    (by rw [hfr8d .x11 (by decide), hfr8c .x11 (by decide), ha1_8b])
    (by rw [hfr8d .x12 (by decide), ha2_8c])
    hslot5 hslot5 hslot5
    with ⟨s8, hr8, hpc8, hadd8, hmem8, hcs8⟩
  have htmp5_8 : read256Nat s8 (s0 + 1472) = 2 * x.natAbs := by
    have hnat := congrArg BitVec.toNat hadd8
    rw [read256Bv_toNat, BitVec.toNat_add, read256Bv_toNat] at hnat
    have h7eq : read256Nat s8d (s0 + 1472) = x.natAbs := by
      simp only [read256Nat, MachineState.getMem, hm8d_7]; exact htmp5_abs
    rw [h7eq] at hnat
    have hlt256 : x.natAbs + x.natAbs < 2 ^ 256 := by omega
    rw [Nat.mod_eq_of_lt hlt256] at hnat; omega
  have hsregs8 : PreservesSRegs s7 s8 :=
    ((((PreservesSRegs.refl s7).step hfr8a (by decide)).step hfr8b (by decide)).step hfr8c (by decide)
      |>.step hfr8d (by decide)).trans hcs8.sregs
  have hs0_8 : s8.getReg .x8 = BitVec.ofNat 64 s0 := (hsregs8 .x8 (by decide)).trans hs0_7
  have hmem8_7 : MemEqOutside s7 s8 (s0 + 1472) (s0 + 1504) :=
    (MemEqOutside.of_eq hm8d_7 _ _).trans hmem8
  -- 696..699: TMP5 = 2 * |x| + d
  rcases step_addi (regions := regions) (Prog.f_696 _ hpc8) hpc8 with ⟨s9a, hr9a, hpc9a, hm9a, hrd9a, hfr9a⟩
  have ha0_9a : s9a.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hrd9a (by decide), hs0_8, bv64_add_off s0 1472 _ rfl]
  rcases step_addi (regions := regions) (Prog.f_697 _ hpc9a) hpc9a with ⟨s9b, hr9b, hpc9b, hm9b, hrd9b, hfr9b⟩
  have ha1_9b : s9b.getReg .x11 = BitVec.ofNat 64 (s0 + 1472) := by rw [hrd9b (by decide), ha0_9a, bv64_add_zero]
  have ha0_9b : s9b.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hfr9b .x10 (by decide), ha0_9a]
  have hs0_9b : s9b.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr9b .x8 (by decide), hfr9a .x8 (by decide), hs0_8]
  rcases step_ld (Prog.f_698 _ hpc9b) hpc9b
    (by rw [hs0_9b, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).1)
    (by rw [hs0_9b, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).2 false)
    with ⟨s9c, hr9c, hpc9c, hm9c, hrd9c, hfr9c⟩
  have ha2_9c : s9c.getReg .x12 = BitVec.ofNat 64 src2 := by
    rw [hrd9c (by decide), hs0_9b, bv64_add_off s0 1448 _ rfl]
    simp only [MachineState.getMem, hm9b, hm9a]; change s8.getMem _ = _
    rw [hmem8_7 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; exact ht4_7_8
  rcases step_jal (regions := regions) (Prog.f_699 _ hpc9c) hpc9c (by decide : pcOf 699 + signExtend21 _ = pcOf Prog.L_i256_add)
    with ⟨s9d, hr9d, hpc9d, hm9d, hrd9d, hfr9d⟩
  have hm9d_8 : s9d.mem = s8.mem := hm9d.trans (hm9c.trans (hm9b.trans hm9a))
  rcases spec_i256_add hpc9d (hrd9d (by decide)) (by decide)
    (by rw [hfr9d .x10 (by decide), hfr9c .x10 (by decide), ha0_9b])
    (by rw [hfr9d .x11 (by decide), hfr9c .x11 (by decide), ha1_9b])
    (by rw [hfr9d .x12 (by decide), ha2_9c])
    hslot5 hslot5 hsrc2
    with ⟨s9, hr9, hpc9, hadd9, hmem9, hcs9⟩
  have hmem9_7 : MemEqOutside s7 s9 (s0 + 1472) (s0 + 1504) :=
    hmem8_7.trans ((MemEqOutside.of_eq hm9d_8 _ _).trans hmem9)
  have hd_nat : read256Nat s src2 = d.natAbs := by
    have := read256Nat_of_nonneg hd (le_of_lt hd_pos); omega
  have htmp5_9 : read256Nat s9 (s0 + 1472) = 2 * x.natAbs + d.natAbs := by
    have hnat := congrArg BitVec.toNat hadd9
    rw [read256Bv_toNat, BitVec.toNat_add, read256Bv_toNat, read256Bv_toNat] at hnat
    have h8eq : read256Nat s9d (s0 + 1472) = 2 * x.natAbs := by
      simp only [read256Nat, MachineState.getMem, hm9d_8]; exact htmp5_8
    have hsrc2_eq : read256Nat s9d src2 = d.natAbs := by
      have hmo := (hmem7_out.trans (hmem8_7.widen (by omega) (by omega))).trans (MemEqOutside.of_eq hm9d_8 _ _)
      rw [read256Nat_of_memEqOutside hmo hsrc2.hlt (Or.inl (by unfold Prog.OFF_TMP4 at hsrc2_lt; omega)), hd_nat]
    rw [h8eq, hsrc2_eq] at hnat
    have hlt256 : 2 * x.natAbs + d.natAbs < 2 ^ 256 := by omega
    rw [Nat.mod_eq_of_lt hlt256] at hnat; exact hnat
  have hsregs9 : PreservesSRegs s7 s9 :=
    hsregs8.trans (((((PreservesSRegs.refl s8).step hfr9a (by decide)).step hfr9b (by decide)).step hfr9c (by decide)
      |>.step hfr9d (by decide)).trans hcs9.sregs)
  have hs0_9 : s9.getReg .x8 = BitVec.ofNat 64 s0 := (hsregs9 .x8 (by decide)).trans hs0_7
  -- 700..703: TMP6 = 2 * d
  rcases step_addi (regions := regions) (Prog.f_700 _ hpc9) hpc9 with ⟨s10a, hr10a, hpc10a, hm10a, hrd10a, hfr10a⟩
  have ha0_10a : s10a.getReg .x10 = BitVec.ofNat 64 (s0 + 1504) := by rw [hrd10a (by decide), hs0_9, bv64_add_off s0 1504 _ rfl]
  have hs0_10a : s10a.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr10a .x8 (by decide), hs0_9]
  rcases step_ld (Prog.f_701 _ hpc10a) hpc10a
    (by rw [hs0_10a, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).1)
    (by rw [hs0_10a, bv64_add_off s0 1448 _ rfl]; exact (hslot4.acc8).2 false)
    with ⟨s10b, hr10b, hpc10b, hm10b, hrd10b, hfr10b⟩
  have ha1_10b : s10b.getReg .x11 = BitVec.ofNat 64 src2 := by
    rw [hrd10b (by decide), hs0_10a, bv64_add_off s0 1448 _ rfl]
    simp only [MachineState.getMem, hm10a]; change s9.getMem _ = _
    rw [hmem9_7 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; exact ht4_7_8
  rcases step_addi (regions := regions) (Prog.f_702 _ hpc10b) hpc10b with ⟨s10c, hr10c, hpc10c, hm10c, hrd10c, hfr10c⟩
  have ha2_10c : s10c.getReg .x12 = BitVec.ofNat 64 src2 := by rw [hrd10c (by decide), ha1_10b, bv64_add_zero]
  rcases step_jal (regions := regions) (Prog.f_703 _ hpc10c) hpc10c (by decide : pcOf 703 + signExtend21 _ = pcOf Prog.L_i256_add)
    with ⟨s10d, hr10d, hpc10d, hm10d, hrd10d, hfr10d⟩
  have hm10d_9 : s10d.mem = s9.mem := hm10d.trans (hm10c.trans (hm10b.trans hm10a))
  rcases spec_i256_add hpc10d (hrd10d (by decide)) (by decide)
    (by rw [hfr10d .x10 (by decide), hfr10c .x10 (by decide), hfr10b .x10 (by decide), ha0_10a])
    (by rw [hfr10d .x11 (by decide), hfr10c .x11 (by decide), ha1_10b])
    (by rw [hfr10d .x12 (by decide), ha2_10c])
    hslot6 hsrc2 hsrc2
    with ⟨s10, hr10, hpc10, hadd10, hmem10, hcs10⟩
  have hmem10_9 : MemEqOutside s9 s10 (s0 + 1504) (s0 + 1536) :=
    (MemEqOutside.of_eq hm10d_9 _ _).trans hmem10
  have hmem10_7 : MemEqOutside s7 s10 (s0 + 1472) (s0 + 1536) :=
    (hmem9_7.widen (by omega) (by omega)).trans (hmem10_9.widen (by omega) (by omega))
  have htmp6_10 : read256Nat s10 (s0 + 1504) = 2 * d.natAbs := by
    have hnat := congrArg BitVec.toNat hadd10
    rw [read256Bv_toNat, BitVec.toNat_add, read256Bv_toNat] at hnat
    have hsrc2_eq : read256Nat s10d src2 = d.natAbs := by
      have hmo := (hmem7_out.trans (hmem9_7.widen (by omega) (by omega))).trans (MemEqOutside.of_eq hm10d_9 _ _)
      rw [read256Nat_of_memEqOutside hmo hsrc2.hlt (Or.inl (by unfold Prog.OFF_TMP4 at hsrc2_lt; omega)), hd_nat]
    rw [hsrc2_eq] at hnat
    have hlt256 : d.natAbs + d.natAbs < 2 ^ 256 := by omega
    rw [Nat.mod_eq_of_lt hlt256] at hnat; omega
  have htmp5_10 : read256Nat s10 (s0 + 1472) = 2 * x.natAbs + d.natAbs := by
    rw [read256Nat_of_memEqOutside hmem10_9 hslot5.hlt (Or.inl (by omega)), htmp5_9]
  have hsregs10 : PreservesSRegs s7 s10 :=
    hsregs9.trans (((((PreservesSRegs.refl s9).step hfr10a (by decide)).step hfr10b (by decide)).step hfr10c (by decide)
      |>.step hfr10d (by decide)).trans hcs10.sregs)
  have hs0_10 : s10.getReg .x8 = BitVec.ofNat 64 s0 := (hsregs10 .x8 (by decide)).trans hs0_7
  -- 704..707: TMP5 = TMP5 / TMP6
  rcases step_addi (regions := regions) (Prog.f_704 _ hpc10) hpc10 with ⟨s11a, hr11a, hpc11a, hm11a, hrd11a, hfr11a⟩
  have ha0_11a : s11a.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hrd11a (by decide), hs0_10, bv64_add_off s0 1472 _ rfl]
  have hs0_11a : s11a.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr11a .x8 (by decide), hs0_10]
  rcases step_addi (regions := regions) (Prog.f_705 _ hpc11a) hpc11a with ⟨s11b, hr11b, hpc11b, hm11b, hrd11b, hfr11b⟩
  have ha1_11b : s11b.getReg .x11 = BitVec.ofNat 64 (s0 + 1472) := by rw [hrd11b (by decide), ha0_11a, bv64_add_zero]
  have ha0_11b : s11b.getReg .x10 = BitVec.ofNat 64 (s0 + 1472) := by rw [hfr11b .x10 (by decide), ha0_11a]
  have hs0_11b : s11b.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr11b .x8 (by decide), hs0_11a]
  rcases step_addi (regions := regions) (Prog.f_706 _ hpc11b) hpc11b with ⟨s11c, hr11c, hpc11c, hm11c, hrd11c, hfr11c⟩
  have ha2_11c : s11c.getReg .x12 = BitVec.ofNat 64 (s0 + 1504) := by rw [hrd11c (by decide), hs0_11b, bv64_add_off s0 1504 _ rfl]
  rcases step_jal (regions := regions) (Prog.f_707 _ hpc11c) hpc11c (by decide : pcOf 707 + signExtend21 _ = pcOf Prog.L_i256_udiv)
    with ⟨s11d, hr11d, hpc11d, hm11d, hrd11d, hfr11d⟩
  have hm11d_10 : s11d.mem = s10.mem := hm11d.trans (hm11c.trans (hm11b.trans hm11a))
  rcases spec_i256_udiv hpc11d (hrd11d (by decide)) (by decide)
    (by rw [hfr11d .x10 (by decide), hfr11c .x10 (by decide), ha0_11b])
    (by rw [hfr11d .x11 (by decide), hfr11c .x11 (by decide), ha1_11b])
    (by rw [hfr11d .x12 (by decide), ha2_11c])
    hslot5 hslot5 hslot6 (by rw [read256Nat_of_mem_eq hm11d_10, htmp6_10]; omega)
    with ⟨s11, hr11, hpc11, hdiv11, hmem11, hcs11⟩
  have hqnat : read256Nat s11 (s0 + 1472) = (2 * x.natAbs + d.natAbs) / (2 * d.natAbs) := by
    rw [read256Nat_of_mem_eq hm11d_10, read256Nat_of_mem_eq hm11d_10, htmp5_10, htmp6_10] at hdiv11
    exact hdiv11
  set qN : Nat := (2 * x.natAbs + d.natAbs) / (2 * d.natAbs)
  have hqN_lt : qN < 2 ^ 63 := by
    have h1 : |roundDivSym x d| = (qN : Int) := by
      unfold roundDivSym; split_ifs
      · exact abs_of_nonneg (Int.natCast_nonneg qN)
      · rw [abs_neg]; exact abs_of_nonneg (Int.natCast_nonneg qN)
    omega
  have hlimb0_11 : s11.getMem (BitVec.ofNat 64 (s0 + 1472)) = BitVec.ofNat 64 qN := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold read256Nat at hqnat
    have h0 := (s11.getMem (BitVec.ofNat 64 (s0 + 1472))).isLt
    omega
  have hsregs11 : PreservesSRegs s7 s11 :=
    hsregs10.trans (((((PreservesSRegs.refl s10).step hfr11a (by decide)).step hfr11b (by decide)).step hfr11c (by decide)
      |>.step hfr11d (by decide)).trans hcs11.sregs)
  have hs0_11 : s11.getReg .x8 = BitVec.ofNat 64 s0 := (hsregs11 .x8 (by decide)).trans hs0_7
  have hmem11_7 : MemEqOutside s7 s11 (s0 + 1472) (s0 + 1536) :=
    hmem10_7.trans ((MemEqOutside.of_eq hm11d_10 _ _).trans (hmem11.widen (by omega) (by omega)))
  -- 708..713: load a0, load sign, negate if sign != 0, load ra, ret!
  rcases step_ld (Prog.f_708 _ hpc11) hpc11
    (by rw [hs0_11, bv64_add_off s0 1472 _ rfl]; exact (hslot5.acc0).1)
    (by rw [hs0_11, bv64_add_off s0 1472 _ rfl]; exact (hslot5.acc0).2 false)
    with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
  have ha0_12 : s12.getReg .x10 = BitVec.ofNat 64 qN := by
    rw [hrd12 (by decide), hs0_11, bv64_add_off s0 1472 _ rfl, hlimb0_11]
  have hs0_12 : s12.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr12 .x8 (by decide), hs0_11]
  rcases step_ld (Prog.f_709 _ hpc12) hpc12
    (by rw [hs0_12, bv64_add_off s0 1456 _ rfl]; exact (hslot4.acc16).1)
    (by rw [hs0_12, bv64_add_off s0 1456 _ rfl]; exact (hslot4.acc16).2 false)
    with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
  have ht0_13 : s13.getReg .x5 = sgn := by
    rw [hrd13 (by decide), hs0_12, bv64_add_off s0 1456 _ rfl]
    simp only [MachineState.getMem, hm12]; change s11.getMem _ = _
    rw [hmem11_7 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; exact ht4_7_16
  have ha0_13 : s13.getReg .x10 = BitVec.ofNat 64 qN := by rw [hfr13 .x10 (by decide), ha0_12]
  have hs0_13 : s13.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr13 .x8 (by decide), hs0_12]
  have hsgn_stage : ∃ s14, RunsWithin regions Prog.image s13 s14 2 ∧ s14.pc = pcOf 712 ∧
      s14.mem = s13.mem ∧ s14.getReg .x10 = BitVec.ofInt 64 (roundDivSym x d) ∧
      PreservesSRegs s13 s14 := by
    by_cases hxneg : x < 0
    · have hsgn1 : sgn = 1#64 := by simp [sgn, hxneg]
      rcases step_beq_false (regions := regions) (Prog.f_710 _ hpc13) hpc13 (by rw [ht0_13, hsgn1, getReg_x0]; decide)
        with ⟨s13a, hr13a, hpc13a, hm13a, hreg13a⟩
      rcases step_sub (regions := regions) (Prog.f_711 _ hpc13a) hpc13a with ⟨s14, hr13b, hpc14, hm13b, hrd13b, hfr13b⟩
      refine ⟨s14, (hr13a.thenDo hr13b).mono (by decide), hpc14, hm13b.trans hm13a, ?_,
        ((PreservesSRegs.refl s13).of_all hreg13a).step hfr13b (by decide)⟩
      rw [hrd13b (by decide), getReg_x0, hreg13a, ha0_13, BitVec.zero_sub]
      unfold roundDivSym; rw [if_neg (by omega)]; rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
    · have hsgn0 : sgn = 0#64 := by simp [sgn, hxneg]
      rcases step_beq_true (regions := regions) (target := 712) (Prog.f_710 _ hpc13) hpc13 (by rw [ht0_13, hsgn0, getReg_x0]) (by decide)
        with ⟨s14, hr13a, hpc14, hm13a, hreg13a⟩
      refine ⟨s14, hr13a.mono (by decide), hpc14, hm13a, ?_, (PreservesSRegs.refl s13).of_all hreg13a⟩
      rw [hreg13a, ha0_13]; unfold roundDivSym; rw [if_pos (by omega), BitVec.ofInt_natCast]
  rcases hsgn_stage with ⟨s14, hr14, hpc14, hm14, ha0_14, hsregs14⟩
  have hs0_14 : s14.getReg .x8 = BitVec.ofNat 64 s0 := (hsregs14 .x8 (by decide)).trans hs0_13
  rcases step_ld (Prog.f_712 _ hpc14) hpc14
    (by rw [hs0_14, bv64_add_off s0 1440 _ rfl]; exact (hslot4.acc0).1)
    (by rw [hs0_14, bv64_add_off s0 1440 _ rfl]; exact (hslot4.acc0).2 false)
    with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
  have hra_15 : s15.getReg .x1 = pcOf retIdx := by
    rw [hrd15 (by decide), hs0_14, bv64_add_off s0 1440 _ rfl]
    simp only [MachineState.getMem, hm14, hm13, hm12]; change s11.getMem _ = _
    rw [hmem11_7 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; exact ht4_7_0
  rcases step_jalr_ret (regions := regions) (Prog.f_713 _ hpc15) hpc15 hra_15 hret with ⟨s16, hr16, hpc16, hm16, hreg16⟩
  have hrun_tot : RunsWithin regions Prog.image s s16 12000 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7
      |>.thenDo hr8a |>.thenDo hr8b |>.thenDo hr8c |>.thenDo hr8d |>.thenDo hr8
      |>.thenDo hr9a |>.thenDo hr9b |>.thenDo hr9c |>.thenDo hr9d |>.thenDo hr9
      |>.thenDo hr10a |>.thenDo hr10b |>.thenDo hr10c |>.thenDo hr10d |>.thenDo hr10
      |>.thenDo hr11a |>.thenDo hr11b |>.thenDo hr11c |>.thenDo hr11d |>.thenDo hr11
      |>.thenDo hr12 |>.thenDo hr13 |>.thenDo hr14 |>.thenDo hr15 |>.thenDo hr16).mono (by decide)
  refine ⟨s16, hrun_tot, hpc16, by rw [hreg16, hfr15 .x10 (by decide), ha0_14], ?_, ?_⟩
  · have hmo : MemEqOutside s s16 (s0 + 1440) (s0 + 1536) :=
      (hmem7_out.trans (hmem11_7.widen (by omega) (by omega))).trans
        (MemEqOutside.of_eq (hm16.trans (hm15.trans (hm14.trans (hm13.trans hm12)))) _ _)
    exact hmo
  · apply PreservesCalleeSaved.of_ra_sregs (by rw [hreg16, hra_15, hra])
    exact (((((hcs6.sregs.trans hsregs7).trans hsregs11).step hfr12 (by decide)).step hfr13 (by decide)).trans hsregs14
      |>.step hfr15 (by decide) |>.of_all hreg16)

end HermiteSVP.Dim4

