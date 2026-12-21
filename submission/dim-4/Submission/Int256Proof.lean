import Submission.LimbMath

namespace HermiteSVP.Dim4

open HermiteSVP.Riscv RiscvZkvm.Rv64 HermiteSVP.Starter

/-!
# Verified v2 256-Bit Integer & Division Subroutines

Opaque-state specifications for all v2 subroutines in `Submission.Program`:
- `spec_tri_ptr` (`≤ 9` cycles): lower-triangle address helper
- `spec_i256_add` (`≤ 55` cycles): rolled 4-limb 256-bit add (aliasing-safe)
- `spec_i256_sub` (`≤ 55` cycles): rolled 4-limb 256-bit sub (aliasing-safe)
- `spec_i256_lt` (`≤ 30` cycles): signed 256-bit less-than
- `spec_i256_mul` (`≤ 250` cycles): rolled 4×4 low-256-bit multiply
- `spec_udiv248_r31` (`≤ 355` cyc for `N < 2^124`, `≤ 668` cyc for `N < 2^248`):
  register-resident radix-`2^31` hardware-`DIVU` division
- `spec_i256_div_exact` (`≤ 401` / `≤ 714` cycles) and
  `spec_i256_round_div` (`≤ 423` cycles): unified signed & rounding division
-/

def SRegs : List Reg :=
  [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

def PreservesSRegs (s s' : State) : Prop :=
  ∀ r ∈ SRegs, s'.getReg r = s.getReg r

theorem PreservesSRegs.refl (s : State) : PreservesSRegs s s := fun _ _ => rfl
theorem PreservesSRegs.trans {s1 s2 s3 : State} (h1 : PreservesSRegs s1 s2) (h2 : PreservesSRegs s2 s3) :
    PreservesSRegs s1 s3 := fun r hr => (h2 r hr).trans (h1 r hr)
theorem PreservesSRegs.step {s0 s1 s2 : State} {rd : Reg}
    (h1 : PreservesSRegs s0 s1) (h2 : RegsEqExcept s1 s2 [rd]) (hrd : rd ∉ SRegs) :
    PreservesSRegs s0 s2 := fun r hr => by
  have hne : r ≠ rd := fun heq => hrd (heq ▸ hr)
  rw [h2 r (by simpa using hne), h1 r hr]
theorem PreservesSRegs.of_all {s0 s1 s2 : State}
    (h1 : PreservesSRegs s0 s1) (h2 : ∀ r, s2.getReg r = s1.getReg r) :
    PreservesSRegs s0 s2 := fun r hr => (h2 r).trans (h1 r hr)

def CalleeSavedRegs : List Reg :=
  [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

def PreservesCalleeSaved (s s' : State) : Prop :=
  ∀ r ∈ CalleeSavedRegs, s'.getReg r = s.getReg r

theorem PreservesCalleeSaved.refl (s : State) : PreservesCalleeSaved s s := fun _ _ => rfl
theorem PreservesCalleeSaved.trans {s1 s2 s3 : State} (h1 : PreservesCalleeSaved s1 s2)
    (h2 : PreservesCalleeSaved s2 s3) : PreservesCalleeSaved s1 s3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)
theorem PreservesCalleeSaved.step {s0 s1 s2 : State} {rd : Reg}
    (h1 : PreservesCalleeSaved s0 s1) (h2 : RegsEqExcept s1 s2 [rd]) (hrd : rd ∉ CalleeSavedRegs) :
    PreservesCalleeSaved s0 s2 := fun r hr => by
  have hne : r ≠ rd := fun heq => hrd (heq ▸ hr)
  rw [h2 r (by simpa using hne), h1 r hr]
theorem PreservesCalleeSaved.of_all {s0 s1 s2 : State}
    (h1 : PreservesCalleeSaved s0 s1) (h2 : ∀ r, s2.getReg r = s1.getReg r) :
    PreservesCalleeSaved s0 s2 := fun r hr => (h2 r).trans (h1 r hr)
theorem PreservesCalleeSaved.sregs {s s' : State} (h : PreservesCalleeSaved s s') :
    PreservesSRegs s s' := fun r hr => by
  apply h r; simp only [CalleeSavedRegs, SRegs] at hr ⊢; exact List.mem_cons_of_mem .x1 hr

def S09Regs : List Reg :=
  [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]

def PreservesS09 (s s' : State) : Prop :=
  ∀ r ∈ S09Regs, s'.getReg r = s.getReg r

theorem PreservesS09.refl (s : State) : PreservesS09 s s := fun _ _ => rfl
theorem PreservesS09.trans {s1 s2 s3 : State} (h1 : PreservesS09 s1 s2) (h2 : PreservesS09 s2 s3) :
    PreservesS09 s1 s3 := fun r hr => (h2 r hr).trans (h1 r hr)
theorem PreservesS09.step {s0 s1 s2 : State} {rd : Reg}
    (h1 : PreservesS09 s0 s1) (h2 : RegsEqExcept s1 s2 [rd]) (hrd : rd ∉ S09Regs) :
    PreservesS09 s0 s2 := fun r hr => by
  have hne : r ≠ rd := fun heq => hrd (heq ▸ hr)
  rw [h2 r (by simpa using hne), h1 r hr]
theorem PreservesS09.of_all {s0 s1 s2 : State}
    (h1 : PreservesS09 s0 s1) (h2 : ∀ r, s2.getReg r = s1.getReg r) :
    PreservesS09 s0 s2 := fun r hr => (h2 r).trans (h1 r hr)
theorem PreservesSRegs.s09 {s s' : State} (h : PreservesSRegs s s') : PreservesS09 s s' :=
  fun r hr => h r (by simp only [S09Regs, SRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
theorem PreservesCalleeSaved.s09 {s s' : State} (h : PreservesCalleeSaved s s') : PreservesS09 s s' :=
  h.sregs.s09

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

theorem bv64_add_neg8 (m : Nat) :
    BitVec.ofNat 64 (m + 8) + signExtend12 4088#12 = BitVec.ofNat 64 m := by
  have h : signExtend12 4088#12 = -8#64 := rfl
  rw [h, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 8 + (-8#64) = 0#64 from rfl, BitVec.add_zero]

theorem getMem_of_mem_eq {s1 s2 : State} (h : s1.mem = s2.mem) (a : Word) :
    s1.getMem a = s2.getMem a := by simp [MachineState.getMem, h]

theorem read256Nat_of_mem_eq {s1 s2 : State} {addr : Nat} (h : s1.mem = s2.mem) :
    read256Nat s1 addr = read256Nat s2 addr := by
  simp [read256Nat, MachineState.getMem, h]

theorem read256Int_of_mem_eq {s1 s2 : State} {addr : Nat} (h : s1.mem = s2.mem) :
    read256Int s1 addr = read256Int s2 addr := by
  simp [read256Int, read256Bv, read256Nat_of_mem_eq h]

/-- A 32-byte (4-limb) 256-bit slot inside the valid 512-byte scratch region. -/
def ScratchSlot (regions : MemoryRegions) (addr : Nat) : Prop :=
  ∃ s0 off : Nat, ValidScratch regions s0 ∧ addr = s0 + off ∧ off % 8 = 0 ∧ off + 32 ≤ Prog.SCRATCH_BYTES

theorem ScratchSlot.hlt {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    addr + 32 < 2 ^ 64 := by
  rcases h with ⟨s0, off, ⟨_, _, _, hlt⟩, rfl, _, hb⟩; omega

theorem ScratchSlot.acc_limb {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr)
    (i : Nat) (hi : i < 4) :
    accessValid (BitVec.ofNat 64 (addr + 8 * i)) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 (addr + 8 * i)).toNat 8 store = true := by
  rcases h with ⟨s0, off, hlay, rfl, hal, hb⟩
  have h := scratch_access_ok (image := Prog.image) hlay (off := off + 8 * i) (by omega) (by unfold Prog.SCRATCH_BYTES at *; omega)
  rwa [← Nat.add_assoc] at h

theorem ScratchSlot.acc0 {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    accessValid (BitVec.ofNat 64 addr) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 addr).toNat 8 store = true := by
  simpa using h.acc_limb 0 (by omega)

theorem ScratchSlot.acc8 {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    accessValid (BitVec.ofNat 64 (addr + 8)) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 (addr + 8)).toNat 8 store = true :=
  h.acc_limb 1 (by omega)

theorem ScratchSlot.acc16 {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    accessValid (BitVec.ofNat 64 (addr + 16)) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 (addr + 16)).toNat 8 store = true :=
  h.acc_limb 2 (by omega)

theorem ScratchSlot.acc24 {regions : MemoryRegions} {addr : Nat} (h : ScratchSlot regions addr) :
    accessValid (BitVec.ofNat 64 (addr + 24)) 8 = true ∧
    ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 (addr + 24)).toNat 8 store = true :=
  h.acc_limb 3 (by omega)

/-- Lower-triangle slot index `r*(r+1)/2 + c` for `0 ≤ c ≤ r < 4`. -/
def triIdx (r c : Nat) : Nat := r * (r + 1) / 2 + c

def triAddr (s0 r c : Nat) : Nat := s0 + Prog.OFF_M + 32 * triIdx r c

theorem triIdx_lt (r c : Nat) (hr : r < 4) (hc : c ≤ r) : triIdx r c < 10 := by
  unfold triIdx; interval_cases r <;> omega

theorem triIdx_inj {r1 c1 r2 c2 : Nat} (hr1 : r1 < 4) (hc1 : c1 ≤ r1)
    (hr2 : r2 < 4) (hc2 : c2 ≤ r2) (heq : triIdx r1 c1 = triIdx r2 c2) :
    r1 = r2 ∧ c1 = c2 := by
  unfold triIdx at heq
  interval_cases r1 <;> interval_cases r2 <;> omega

theorem ScratchSlot.tri {regions : MemoryRegions} {s0 r c : Nat}
    (hlay : ValidScratch regions s0) (hr : r < 4) (hc : c ≤ r) :
    ScratchSlot regions (triAddr s0 r c) := by
  refine ⟨s0, Prog.OFF_M + 32 * triIdx r c, hlay, by unfold triAddr; omega, ?_, ?_⟩
  · unfold Prog.OFF_M; omega
  · have := triIdx_lt r c hr hc; unfold Prog.OFF_M Prog.SCRATCH_BYTES; omega

theorem ScratchSlot.tmp0 {regions : MemoryRegions} {s0 : Nat} (hlay : ValidScratch regions s0) :
    ScratchSlot regions (s0 + Prog.OFF_TMP0) :=
  ⟨s0, Prog.OFF_TMP0, hlay, rfl, by unfold Prog.OFF_TMP0; omega, by unfold Prog.OFF_TMP0 Prog.SCRATCH_BYTES; omega⟩

theorem ScratchSlot.tmp1 {regions : MemoryRegions} {s0 : Nat} (hlay : ValidScratch regions s0) :
    ScratchSlot regions (s0 + Prog.OFF_TMP1) :=
  ⟨s0, Prog.OFF_TMP1, hlay, rfl, by unfold Prog.OFF_TMP1; omega, by unfold Prog.OFF_TMP1 Prog.SCRATCH_BYTES; omega⟩

theorem bv64_ne_of_nat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro heq
  have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact hne this

theorem memEqOutside_of_store {s1 s2 : State} {lo hi addr : Nat}
    (hmo : ∀ a, a ≠ BitVec.ofNat 64 addr → s2.getMem a = s1.getMem a)
    (hlo : lo ≤ addr) (hhi : addr < hi) (hlt : hi < 2 ^ 64) :
    MemEqOutside s1 s2 lo hi := by
  intro a hout
  apply hmo
  intro heq
  have ht : a.toNat = addr := by
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem memEqOutside_of_mem_eq {s1 s2 : State} {lo hi : Nat} (h : s2.mem = s1.mem) :
    MemEqOutside s1 s2 lo hi := fun a _ => by simp [MachineState.getMem, h]

/-! ## 1. `tri_ptr`: Lower-Triangle Address Computation -/
theorem spec_tri_ptr (regions : MemoryRegions) (s : State) (s0 r c retIdx : Nat)
    (hpc : s.pc = pcOf 258)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 r)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 c)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hr : r < 4) (hc : c ≤ r) :
    ∃ s', RunsWithin regions Prog.image s s' 9 ∧
      s'.pc = pcOf retIdx ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 (triAddr s0 r c) ∧
      RegsEqExcept s s' [.x5, .x10] := by
  rcases step_addi (regions := regions) (Prog.f_258 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (BitVec.ofNat 64 r + signExtend12 1#12) := by rw [hrd_1 (by decide), ha0]
  have h_a0_1 : s_1.getReg .x10 = BitVec.ofNat 64 r := by rw [hfr_1 .x10 (by decide), ha0]
  rcases step_mul (regions := regions) (Prog.f_259 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x5 = ((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) := by rw [hrd_2 (by decide), hval_1, h_a0_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  rcases step_srli (regions := regions) (Prog.f_260 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x5 = (((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) := by rw [hrd_3 (by decide), hval_2]; rfl
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a1_3 : s_3.getReg .x11 = BitVec.ofNat 64 c := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_add (regions := regions) (Prog.f_261 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  have hval_4 : s_4.getReg .x5 = ((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) := by rw [hrd_4 (by decide), hval_3, h_a1_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  rcases step_slli (regions := regions) (Prog.f_262 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x5 = (((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) := by rw [hrd_5 (by decide), hval_4]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  rcases step_addi (regions := regions) (Prog.f_263 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x5 = ((((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) + signExtend12 128#12) := by rw [hrd_6 (by decide), hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_s0_6 : s_6.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_6 .x8 (by decide), hfr_5 .x8 (by decide), hfr_4 .x8 (by decide), hfr_3 .x8 (by decide), hfr_2 .x8 (by decide), hfr_1 .x8 (by decide), hs0]
  rcases step_add (regions := regions) (Prog.f_264 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  have hval_7 : s_7.getReg .x10 = (BitVec.ofNat 64 s0 + ((((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) + signExtend12 128#12)) := by rw [hrd_7 (by decide), h_s0_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_ra_7 : s_7.getReg .x1 = pcOf retIdx := by rw [hfr_7 .x1 (by decide), hfr_6 .x1 (by decide), hfr_5 .x1 (by decide), hfr_4 .x1 (by decide), hfr_3 .x1 (by decide), hfr_2 .x1 (by decide), hfr_1 .x1 (by decide), hra]
  rcases step_jalr_ret (regions := regions) (Prog.f_265 s_7 hpc_7) hpc_7 h_ra_7 hret with ⟨s_8, hr_8, hpc_8, hm_8, hfr_8⟩
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_a0_8 : s_8.getReg .x10 = (BitVec.ofNat 64 s0 + ((((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) + signExtend12 128#12)) := by rw [hfr_8 .x10, hval_7]
  have ha0_eq : s_8.getReg .x10 = BitVec.ofNat 64 (triAddr s0 r c) := by
    rw [h_a0_8]
    unfold triAddr triIdx Prog.OFF_M
    have hoff : ((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1 + BitVec.ofNat 64 c) <<< 5 + signExtend12 128#12) =
        BitVec.ofNat 64 (128 + 32 * (r * (r + 1) / 2 + c)) := by
      interval_cases r <;> interval_cases c <;> decide
    rw [hoff, ← BitVec.ofNat_add, Nat.add_assoc]
  have hregs : RegsEqExcept s s_8 [.x5, .x10] := by
    intro reg hreg
    have hne5 : reg ≠ .x5 := by intro h; exact hreg (by simp [h])
    have hne10 : reg ≠ .x10 := by intro h; exact hreg (by simp [h])
    rw [hfr_8 reg, hfr_7 reg (by simp [hne5, hne10]), hfr_6 reg (by simp [hne5, hne10]), hfr_5 reg (by simp [hne5, hne10]), hfr_4 reg (by simp [hne5, hne10]), hfr_3 reg (by simp [hne5, hne10]), hfr_2 reg (by simp [hne5, hne10]), hfr_1 reg (by simp [hne5, hne10])]
  exact ⟨s_8, hrun_8, hpc_8, hmem_8, ha0_eq, hregs⟩

private theorem read256Bv_eq_pack4Bv (s : State) (addr : Nat) :
    read256Bv s addr = pack4Bv (s.getMem (BitVec.ofNat 64 addr))
      (s.getMem (BitVec.ofNat 64 (addr + 8))) (s.getMem (BitVec.ofNat 64 (addr + 16)))
      (s.getMem (BitVec.ofNat 64 (addr + 24))) := by
  unfold read256Bv pack4Bv read256Nat pack4; rfl

private theorem bv_or_eq_add_of_carry {a b : Word}
    (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) (hnot : ¬(a = 1#64 ∧ b = 1#64)) :
    (a ||| b) = a + b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private theorem bv_add_01_of_not_both {a b : Word}
    (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) (hnot : ¬(a = 1#64 ∧ b = 1#64)) :
    a + b = 0#64 ∨ a + b = 1#64 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private theorem add_carry_not_both (x y c : Word) (hc : c = 0#64 ∨ c = 1#64) :
    ¬((if BitVec.ult (x + y) x then 1#64 else 0#64) = 1#64 ∧
      (if BitVec.ult ((x + y) + c) (x + y) then 1#64 else 0#64) = 1#64) := by
  intro ⟨h1, h2⟩
  have hlt1 : BitVec.ult (x + y) x = true := by split_ifs at h1 <;> simp_all
  have hlt2 : BitVec.ult ((x + y) + c) (x + y) = true := by split_ifs at h2 <;> simp_all
  have h1n := add_carry_nat x y; rw [hlt1] at h1n; simp at h1n
  have h2n := add_carry_nat (x + y) c; rw [hlt2] at h2n; simp at h2n
  have hx := x.isLt; have hy := y.isLt
  have hcn : c.toNat ≤ 1 := by rcases hc with rfl | rfl <;> decide
  omega

private theorem sub_borrow_not_both (x y b : Word) (hb : b = 0#64 ∨ b = 1#64) :
    ¬((if BitVec.ult x y then 1#64 else 0#64) = 1#64 ∧
      (if BitVec.ult (x - y) b then 1#64 else 0#64) = 1#64) := by
  intro ⟨h1, h2⟩
  have hlt1 : BitVec.ult x y = true := by split_ifs at h1 <;> simp_all
  have hlt2 : BitVec.ult (x - y) b = true := by split_ifs at h2 <;> simp_all
  have h1n := sub_borrow_nat x y; rw [hlt1] at h1n; simp at h1n
  have h2n := sub_borrow_nat (x - y) b; rw [hlt2] at h2n; simp at h2n
  have hx := x.isLt; have hy := y.isLt
  have hbn : b.toNat ≤ 1 := by rcases hb with rfl | rfl <;> decide
  omega

theorem spec_i256_add (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 266)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (halx : dst = x ∨ dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (haly : dst = y ∨ dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 27 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s x + read256Bv s y ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  have hdst_lt := hdst.hlt; have hx_lt := hx.hlt; have hy_lt := hy.hlt
  let x0 := s.getMem (BitVec.ofNat 64 x)
  let x1 := s.getMem (BitVec.ofNat 64 (x + 8))
  let x2 := s.getMem (BitVec.ofNat 64 (x + 16))
  let x3 := s.getMem (BitVec.ofNat 64 (x + 24))
  let y0 := s.getMem (BitVec.ofNat 64 y)
  let y1 := s.getMem (BitVec.ofNat 64 (y + 8))
  let y2 := s.getMem (BitVec.ofNat 64 (y + 16))
  let y3 := s.getMem (BitVec.ofNat 64 (y + 24))
  have hne_limb : ∀ i j : Nat, i < j → j < 4 →
      (∀ z : Nat, z + 32 < 2 ^ 64 → (dst = z ∨ dst + 32 ≤ z ∨ z + 32 ≤ dst) →
        BitVec.ofNat 64 (z + 8 * j) ≠ BitVec.ofNat 64 (dst + 8 * i)) := fun i j hij hj z hz hal =>
    bv64_ne_of_nat_ne (by omega) (by omega) (by rcases hal with rfl | h | h <;> omega)
  rcases step_ld (Prog.f_266 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact hx.acc0.1)
    (by rw [ha1, bv64_add_zero]; exact hx.acc0.2 false)
    with ⟨s_i256_add_1, hr_i256_add_1, hpc_i256_add_1, hm_i256_add_1, hrd_i256_add_1, hfr_i256_add_1⟩
  have hval_i256_add_1 : s_i256_add_1.getReg .x5 = x0 := by rw [hrd_i256_add_1 (by decide), ha1, bv64_add_zero]
  have hp_i256_add_1 := (PreservesCalleeSaved.refl s).step hfr_i256_add_1 (by decide)
  have h_i256_add_a2_1 : s_i256_add_1.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_i256_add_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_267 s_i256_add_1 hpc_i256_add_1) hpc_i256_add_1
    (by rw [h_i256_add_a2_1, bv64_add_zero]; exact hy.acc0.1)
    (by rw [h_i256_add_a2_1, bv64_add_zero]; exact hy.acc0.2 false)
    with ⟨s_i256_add_2, hr_i256_add_2, hpc_i256_add_2, hm_i256_add_2, hrd_i256_add_2, hfr_i256_add_2⟩
  have hval_i256_add_2 : s_i256_add_2.getReg .x6 = y0 := by rw [hrd_i256_add_2 (by decide), h_i256_add_a2_1, bv64_add_zero, getMem_of_mem_eq hm_i256_add_1]
  have hrun_i256_add_2 := RunsWithin.thenDo hr_i256_add_1 hr_i256_add_2
  have hmem_i256_add_2 : s_i256_add_2.mem = s.mem := hm_i256_add_2.trans hm_i256_add_1
  have hp_i256_add_2 := hp_i256_add_1.step hfr_i256_add_2 (by decide)
  have h_i256_add_t0_2 : s_i256_add_2.getReg .x5 = x0 := by rw [hfr_i256_add_2 .x5 (by decide), hval_i256_add_1]
  rcases step_add (regions := regions) (Prog.f_268 s_i256_add_2 hpc_i256_add_2) hpc_i256_add_2 with ⟨s_i256_add_3, hr_i256_add_3, hpc_i256_add_3, hm_i256_add_3, hrd_i256_add_3, hfr_i256_add_3⟩
  let w_i256_add_3 : Word := (x0 + y0)
  have hval_i256_add_3 : s_i256_add_3.getReg .x7 = w_i256_add_3 := by rw [hrd_i256_add_3 (by decide), h_i256_add_t0_2, hval_i256_add_2]
  have hrun_i256_add_3 := RunsWithin.thenDo hrun_i256_add_2 hr_i256_add_3
  have hmem_i256_add_3 : s_i256_add_3.mem = s.mem := hm_i256_add_3.trans hmem_i256_add_2
  have hp_i256_add_3 := hp_i256_add_2.step hfr_i256_add_3 (by decide)
  have h_i256_add_t0_3 : s_i256_add_3.getReg .x5 = x0 := by rw [hfr_i256_add_3 .x5 (by decide), h_i256_add_t0_2]
  rcases step_sltu (regions := regions) (Prog.f_269 s_i256_add_3 hpc_i256_add_3) hpc_i256_add_3 with ⟨s_i256_add_4, hr_i256_add_4, hpc_i256_add_4, hm_i256_add_4, hrd_i256_add_4, hfr_i256_add_4⟩
  let w_i256_add_4 : Word := (if BitVec.ult w_i256_add_3 x0 then 1#64 else 0#64)
  have hval_i256_add_4 : s_i256_add_4.getReg .x28 = w_i256_add_4 := by rw [hrd_i256_add_4 (by decide), hval_i256_add_3, h_i256_add_t0_3]
  have hrun_i256_add_4 := RunsWithin.thenDo hrun_i256_add_3 hr_i256_add_4
  have hmem_i256_add_4 : s_i256_add_4.mem = s.mem := hm_i256_add_4.trans hmem_i256_add_3
  have hp_i256_add_4 := hp_i256_add_3.step hfr_i256_add_4 (by decide)
  have h_i256_add_t2_4 : s_i256_add_4.getReg .x7 = w_i256_add_3 := by rw [hfr_i256_add_4 .x7 (by decide), hval_i256_add_3]
  have h_i256_add_a0_4 : s_i256_add_4.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_i256_add_4 .x10 (by decide), hfr_i256_add_3 .x10 (by decide), hfr_i256_add_2 .x10 (by decide), hfr_i256_add_1 .x10 (by decide), ha0]
  rcases step_sd (Prog.f_270 s_i256_add_4 hpc_i256_add_4) hpc_i256_add_4
    (by rw [h_i256_add_a0_4, bv64_add_zero]; exact hdst.acc0.1)
    (by rw [h_i256_add_a0_4, bv64_add_zero]; exact hdst.acc0.2 true)
    with ⟨s_i256_add_5, hr_i256_add_5, hpc_i256_add_5, hms_i256_add_5, hmo_i256_add_5, hfr_i256_add_5⟩
  have hrun_i256_add_5 := RunsWithin.thenDo hrun_i256_add_4 hr_i256_add_5
  have hp_i256_add_5 := hp_i256_add_4.of_all hfr_i256_add_5
  rw [h_i256_add_a0_4, bv64_add_zero, h_i256_add_t2_4] at hms_i256_add_5
  rw [h_i256_add_a0_4, bv64_add_zero] at hmo_i256_add_5
  have h_i256_add_a1_5 : s_i256_add_5.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_i256_add_5 .x11, hfr_i256_add_4 .x11 (by decide), hfr_i256_add_3 .x11 (by decide), hfr_i256_add_2 .x11 (by decide), hfr_i256_add_1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_271 s_i256_add_5 hpc_i256_add_5) hpc_i256_add_5
    (by rw [h_i256_add_a1_5, bv64_add_off _ 8 _ rfl]; exact hx.acc8.1)
    (by rw [h_i256_add_a1_5, bv64_add_off _ 8 _ rfl]; exact hx.acc8.2 false)
    with ⟨s_i256_add_6, hr_i256_add_6, hpc_i256_add_6, hm_i256_add_6, hrd_i256_add_6, hfr_i256_add_6⟩
  have hval_i256_add_6 : s_i256_add_6.getReg .x5 = x1 := by rw [hrd_i256_add_6 (by decide), h_i256_add_a1_5, bv64_add_off _ 8 _ rfl, hmo_i256_add_5 _ (by simpa using hne_limb 0 1 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_add_4, getMem_of_mem_eq hm_i256_add_3, getMem_of_mem_eq hm_i256_add_2, getMem_of_mem_eq hm_i256_add_1]
  have hrun_i256_add_6 := RunsWithin.thenDo hrun_i256_add_5 hr_i256_add_6
  have hp_i256_add_6 := hp_i256_add_5.step hfr_i256_add_6 (by decide)
  have h_i256_add_a2_6 : s_i256_add_6.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_i256_add_6 .x12 (by decide), hfr_i256_add_5 .x12, hfr_i256_add_4 .x12 (by decide), hfr_i256_add_3 .x12 (by decide), hfr_i256_add_2 .x12 (by decide), h_i256_add_a2_1]
  rcases step_ld (Prog.f_272 s_i256_add_6 hpc_i256_add_6) hpc_i256_add_6
    (by rw [h_i256_add_a2_6, bv64_add_off _ 8 _ rfl]; exact hy.acc8.1)
    (by rw [h_i256_add_a2_6, bv64_add_off _ 8 _ rfl]; exact hy.acc8.2 false)
    with ⟨s_i256_add_7, hr_i256_add_7, hpc_i256_add_7, hm_i256_add_7, hrd_i256_add_7, hfr_i256_add_7⟩
  have hval_i256_add_7 : s_i256_add_7.getReg .x6 = y1 := by rw [hrd_i256_add_7 (by decide), h_i256_add_a2_6, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq hm_i256_add_6, hmo_i256_add_5 _ (by simpa using hne_limb 0 1 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_add_4, getMem_of_mem_eq hm_i256_add_3, getMem_of_mem_eq hm_i256_add_2, getMem_of_mem_eq hm_i256_add_1]
  have hrun_i256_add_7 := RunsWithin.thenDo hrun_i256_add_6 hr_i256_add_7
  have hp_i256_add_7 := hp_i256_add_6.step hfr_i256_add_7 (by decide)
  have h_i256_add_t0_7 : s_i256_add_7.getReg .x5 = x1 := by rw [hfr_i256_add_7 .x5 (by decide), hval_i256_add_6]
  rcases step_add (regions := regions) (Prog.f_273 s_i256_add_7 hpc_i256_add_7) hpc_i256_add_7 with ⟨s_i256_add_8, hr_i256_add_8, hpc_i256_add_8, hm_i256_add_8, hrd_i256_add_8, hfr_i256_add_8⟩
  let w_i256_add_8 : Word := (x1 + y1)
  have hval_i256_add_8 : s_i256_add_8.getReg .x7 = w_i256_add_8 := by rw [hrd_i256_add_8 (by decide), h_i256_add_t0_7, hval_i256_add_7]
  have hrun_i256_add_8 := RunsWithin.thenDo hrun_i256_add_7 hr_i256_add_8
  have hp_i256_add_8 := hp_i256_add_7.step hfr_i256_add_8 (by decide)
  have h_i256_add_t0_8 : s_i256_add_8.getReg .x5 = x1 := by rw [hfr_i256_add_8 .x5 (by decide), h_i256_add_t0_7]
  rcases step_sltu (regions := regions) (Prog.f_274 s_i256_add_8 hpc_i256_add_8) hpc_i256_add_8 with ⟨s_i256_add_9, hr_i256_add_9, hpc_i256_add_9, hm_i256_add_9, hrd_i256_add_9, hfr_i256_add_9⟩
  let w_i256_add_9 : Word := (if BitVec.ult w_i256_add_8 x1 then 1#64 else 0#64)
  have hval_i256_add_9 : s_i256_add_9.getReg .x29 = w_i256_add_9 := by rw [hrd_i256_add_9 (by decide), hval_i256_add_8, h_i256_add_t0_8]
  have hrun_i256_add_9 := RunsWithin.thenDo hrun_i256_add_8 hr_i256_add_9
  have hp_i256_add_9 := hp_i256_add_8.step hfr_i256_add_9 (by decide)
  have h_i256_add_t2_9 : s_i256_add_9.getReg .x7 = w_i256_add_8 := by rw [hfr_i256_add_9 .x7 (by decide), hval_i256_add_8]
  have h_i256_add_t3_9 : s_i256_add_9.getReg .x28 = w_i256_add_4 := by rw [hfr_i256_add_9 .x28 (by decide), hfr_i256_add_8 .x28 (by decide), hfr_i256_add_7 .x28 (by decide), hfr_i256_add_6 .x28 (by decide), hfr_i256_add_5 .x28, hval_i256_add_4]
  rcases step_add (regions := regions) (Prog.f_275 s_i256_add_9 hpc_i256_add_9) hpc_i256_add_9 with ⟨s_i256_add_10, hr_i256_add_10, hpc_i256_add_10, hm_i256_add_10, hrd_i256_add_10, hfr_i256_add_10⟩
  let w_i256_add_10 : Word := (w_i256_add_8 + w_i256_add_4)
  have hval_i256_add_10 : s_i256_add_10.getReg .x30 = w_i256_add_10 := by rw [hrd_i256_add_10 (by decide), h_i256_add_t2_9, h_i256_add_t3_9]
  have hrun_i256_add_10 := RunsWithin.thenDo hrun_i256_add_9 hr_i256_add_10
  have hp_i256_add_10 := hp_i256_add_9.step hfr_i256_add_10 (by decide)
  have h_i256_add_t2_10 : s_i256_add_10.getReg .x7 = w_i256_add_8 := by rw [hfr_i256_add_10 .x7 (by decide), h_i256_add_t2_9]
  rcases step_sltu (regions := regions) (Prog.f_276 s_i256_add_10 hpc_i256_add_10) hpc_i256_add_10 with ⟨s_i256_add_11, hr_i256_add_11, hpc_i256_add_11, hm_i256_add_11, hrd_i256_add_11, hfr_i256_add_11⟩
  let w_i256_add_11 : Word := (if BitVec.ult w_i256_add_10 w_i256_add_8 then 1#64 else 0#64)
  have hval_i256_add_11 : s_i256_add_11.getReg .x28 = w_i256_add_11 := by rw [hrd_i256_add_11 (by decide), hval_i256_add_10, h_i256_add_t2_10]
  have hrun_i256_add_11 := RunsWithin.thenDo hrun_i256_add_10 hr_i256_add_11
  have hp_i256_add_11 := hp_i256_add_10.step hfr_i256_add_11 (by decide)
  have h_i256_add_t4_11 : s_i256_add_11.getReg .x29 = w_i256_add_9 := by rw [hfr_i256_add_11 .x29 (by decide), hfr_i256_add_10 .x29 (by decide), hval_i256_add_9]
  rcases step_or (regions := regions) (Prog.f_277 s_i256_add_11 hpc_i256_add_11) hpc_i256_add_11 with ⟨s_i256_add_12, hr_i256_add_12, hpc_i256_add_12, hm_i256_add_12, hrd_i256_add_12, hfr_i256_add_12⟩
  let w_i256_add_12 : Word := (w_i256_add_11 ||| w_i256_add_9)
  have hval_i256_add_12 : s_i256_add_12.getReg .x28 = w_i256_add_12 := by rw [hrd_i256_add_12 (by decide), hval_i256_add_11, h_i256_add_t4_11]
  have hrun_i256_add_12 := RunsWithin.thenDo hrun_i256_add_11 hr_i256_add_12
  have hp_i256_add_12 := hp_i256_add_11.step hfr_i256_add_12 (by decide)
  have h_i256_add_t5_12 : s_i256_add_12.getReg .x30 = w_i256_add_10 := by rw [hfr_i256_add_12 .x30 (by decide), hfr_i256_add_11 .x30 (by decide), hval_i256_add_10]
  have h_i256_add_a0_12 : s_i256_add_12.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_i256_add_12 .x10 (by decide), hfr_i256_add_11 .x10 (by decide), hfr_i256_add_10 .x10 (by decide), hfr_i256_add_9 .x10 (by decide), hfr_i256_add_8 .x10 (by decide), hfr_i256_add_7 .x10 (by decide), hfr_i256_add_6 .x10 (by decide), hfr_i256_add_5 .x10, h_i256_add_a0_4]
  rcases step_sd (Prog.f_278 s_i256_add_12 hpc_i256_add_12) hpc_i256_add_12
    (by rw [h_i256_add_a0_12, bv64_add_off _ 8 _ rfl]; exact hdst.acc8.1)
    (by rw [h_i256_add_a0_12, bv64_add_off _ 8 _ rfl]; exact hdst.acc8.2 true)
    with ⟨s_i256_add_13, hr_i256_add_13, hpc_i256_add_13, hms_i256_add_13, hmo_i256_add_13, hfr_i256_add_13⟩
  have hrun_i256_add_13 := RunsWithin.thenDo hrun_i256_add_12 hr_i256_add_13
  have hp_i256_add_13 := hp_i256_add_12.of_all hfr_i256_add_13
  rw [h_i256_add_a0_12, bv64_add_off _ 8 _ rfl, h_i256_add_t5_12] at hms_i256_add_13
  rw [h_i256_add_a0_12, bv64_add_off _ 8 _ rfl] at hmo_i256_add_13
  have h_i256_add_a1_13 : s_i256_add_13.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_i256_add_13 .x11, hfr_i256_add_12 .x11 (by decide), hfr_i256_add_11 .x11 (by decide), hfr_i256_add_10 .x11 (by decide), hfr_i256_add_9 .x11 (by decide), hfr_i256_add_8 .x11 (by decide), hfr_i256_add_7 .x11 (by decide), hfr_i256_add_6 .x11 (by decide), h_i256_add_a1_5]
  rcases step_ld (Prog.f_279 s_i256_add_13 hpc_i256_add_13) hpc_i256_add_13
    (by rw [h_i256_add_a1_13, bv64_add_off _ 16 _ rfl]; exact hx.acc16.1)
    (by rw [h_i256_add_a1_13, bv64_add_off _ 16 _ rfl]; exact hx.acc16.2 false)
    with ⟨s_i256_add_14, hr_i256_add_14, hpc_i256_add_14, hm_i256_add_14, hrd_i256_add_14, hfr_i256_add_14⟩
  have hval_i256_add_14 : s_i256_add_14.getReg .x5 = x2 := by rw [hrd_i256_add_14 (by decide), h_i256_add_a1_13, bv64_add_off _ 16 _ rfl, hmo_i256_add_13 _ (by simpa using hne_limb 1 2 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_add_12, getMem_of_mem_eq hm_i256_add_11, getMem_of_mem_eq hm_i256_add_10, getMem_of_mem_eq hm_i256_add_9, getMem_of_mem_eq hm_i256_add_8, getMem_of_mem_eq hm_i256_add_7, getMem_of_mem_eq hm_i256_add_6, hmo_i256_add_5 _ (by simpa using hne_limb 0 2 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_add_4, getMem_of_mem_eq hm_i256_add_3, getMem_of_mem_eq hm_i256_add_2, getMem_of_mem_eq hm_i256_add_1]
  have hrun_i256_add_14 := RunsWithin.thenDo hrun_i256_add_13 hr_i256_add_14
  have hp_i256_add_14 := hp_i256_add_13.step hfr_i256_add_14 (by decide)
  have h_i256_add_a2_14 : s_i256_add_14.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_i256_add_14 .x12 (by decide), hfr_i256_add_13 .x12, hfr_i256_add_12 .x12 (by decide), hfr_i256_add_11 .x12 (by decide), hfr_i256_add_10 .x12 (by decide), hfr_i256_add_9 .x12 (by decide), hfr_i256_add_8 .x12 (by decide), hfr_i256_add_7 .x12 (by decide), h_i256_add_a2_6]
  rcases step_ld (Prog.f_280 s_i256_add_14 hpc_i256_add_14) hpc_i256_add_14
    (by rw [h_i256_add_a2_14, bv64_add_off _ 16 _ rfl]; exact hy.acc16.1)
    (by rw [h_i256_add_a2_14, bv64_add_off _ 16 _ rfl]; exact hy.acc16.2 false)
    with ⟨s_i256_add_15, hr_i256_add_15, hpc_i256_add_15, hm_i256_add_15, hrd_i256_add_15, hfr_i256_add_15⟩
  have hval_i256_add_15 : s_i256_add_15.getReg .x6 = y2 := by rw [hrd_i256_add_15 (by decide), h_i256_add_a2_14, bv64_add_off _ 16 _ rfl, getMem_of_mem_eq hm_i256_add_14, hmo_i256_add_13 _ (by simpa using hne_limb 1 2 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_add_12, getMem_of_mem_eq hm_i256_add_11, getMem_of_mem_eq hm_i256_add_10, getMem_of_mem_eq hm_i256_add_9, getMem_of_mem_eq hm_i256_add_8, getMem_of_mem_eq hm_i256_add_7, getMem_of_mem_eq hm_i256_add_6, hmo_i256_add_5 _ (by simpa using hne_limb 0 2 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_add_4, getMem_of_mem_eq hm_i256_add_3, getMem_of_mem_eq hm_i256_add_2, getMem_of_mem_eq hm_i256_add_1]
  have hrun_i256_add_15 := RunsWithin.thenDo hrun_i256_add_14 hr_i256_add_15
  have hp_i256_add_15 := hp_i256_add_14.step hfr_i256_add_15 (by decide)
  have h_i256_add_t0_15 : s_i256_add_15.getReg .x5 = x2 := by rw [hfr_i256_add_15 .x5 (by decide), hval_i256_add_14]
  rcases step_add (regions := regions) (Prog.f_281 s_i256_add_15 hpc_i256_add_15) hpc_i256_add_15 with ⟨s_i256_add_16, hr_i256_add_16, hpc_i256_add_16, hm_i256_add_16, hrd_i256_add_16, hfr_i256_add_16⟩
  let w_i256_add_16 : Word := (x2 + y2)
  have hval_i256_add_16 : s_i256_add_16.getReg .x7 = w_i256_add_16 := by rw [hrd_i256_add_16 (by decide), h_i256_add_t0_15, hval_i256_add_15]
  have hrun_i256_add_16 := RunsWithin.thenDo hrun_i256_add_15 hr_i256_add_16
  have hp_i256_add_16 := hp_i256_add_15.step hfr_i256_add_16 (by decide)
  have h_i256_add_t0_16 : s_i256_add_16.getReg .x5 = x2 := by rw [hfr_i256_add_16 .x5 (by decide), h_i256_add_t0_15]
  rcases step_sltu (regions := regions) (Prog.f_282 s_i256_add_16 hpc_i256_add_16) hpc_i256_add_16 with ⟨s_i256_add_17, hr_i256_add_17, hpc_i256_add_17, hm_i256_add_17, hrd_i256_add_17, hfr_i256_add_17⟩
  let w_i256_add_17 : Word := (if BitVec.ult w_i256_add_16 x2 then 1#64 else 0#64)
  have hval_i256_add_17 : s_i256_add_17.getReg .x29 = w_i256_add_17 := by rw [hrd_i256_add_17 (by decide), hval_i256_add_16, h_i256_add_t0_16]
  have hrun_i256_add_17 := RunsWithin.thenDo hrun_i256_add_16 hr_i256_add_17
  have hp_i256_add_17 := hp_i256_add_16.step hfr_i256_add_17 (by decide)
  have h_i256_add_t2_17 : s_i256_add_17.getReg .x7 = w_i256_add_16 := by rw [hfr_i256_add_17 .x7 (by decide), hval_i256_add_16]
  have h_i256_add_t3_17 : s_i256_add_17.getReg .x28 = w_i256_add_12 := by rw [hfr_i256_add_17 .x28 (by decide), hfr_i256_add_16 .x28 (by decide), hfr_i256_add_15 .x28 (by decide), hfr_i256_add_14 .x28 (by decide), hfr_i256_add_13 .x28, hval_i256_add_12]
  rcases step_add (regions := regions) (Prog.f_283 s_i256_add_17 hpc_i256_add_17) hpc_i256_add_17 with ⟨s_i256_add_18, hr_i256_add_18, hpc_i256_add_18, hm_i256_add_18, hrd_i256_add_18, hfr_i256_add_18⟩
  let w_i256_add_18 : Word := (w_i256_add_16 + w_i256_add_12)
  have hval_i256_add_18 : s_i256_add_18.getReg .x30 = w_i256_add_18 := by rw [hrd_i256_add_18 (by decide), h_i256_add_t2_17, h_i256_add_t3_17]
  have hrun_i256_add_18 := RunsWithin.thenDo hrun_i256_add_17 hr_i256_add_18
  have hp_i256_add_18 := hp_i256_add_17.step hfr_i256_add_18 (by decide)
  have h_i256_add_t2_18 : s_i256_add_18.getReg .x7 = w_i256_add_16 := by rw [hfr_i256_add_18 .x7 (by decide), h_i256_add_t2_17]
  rcases step_sltu (regions := regions) (Prog.f_284 s_i256_add_18 hpc_i256_add_18) hpc_i256_add_18 with ⟨s_i256_add_19, hr_i256_add_19, hpc_i256_add_19, hm_i256_add_19, hrd_i256_add_19, hfr_i256_add_19⟩
  let w_i256_add_19 : Word := (if BitVec.ult w_i256_add_18 w_i256_add_16 then 1#64 else 0#64)
  have hval_i256_add_19 : s_i256_add_19.getReg .x28 = w_i256_add_19 := by rw [hrd_i256_add_19 (by decide), hval_i256_add_18, h_i256_add_t2_18]
  have hrun_i256_add_19 := RunsWithin.thenDo hrun_i256_add_18 hr_i256_add_19
  have hp_i256_add_19 := hp_i256_add_18.step hfr_i256_add_19 (by decide)
  have h_i256_add_t4_19 : s_i256_add_19.getReg .x29 = w_i256_add_17 := by rw [hfr_i256_add_19 .x29 (by decide), hfr_i256_add_18 .x29 (by decide), hval_i256_add_17]
  rcases step_or (regions := regions) (Prog.f_285 s_i256_add_19 hpc_i256_add_19) hpc_i256_add_19 with ⟨s_i256_add_20, hr_i256_add_20, hpc_i256_add_20, hm_i256_add_20, hrd_i256_add_20, hfr_i256_add_20⟩
  let w_i256_add_20 : Word := (w_i256_add_19 ||| w_i256_add_17)
  have hval_i256_add_20 : s_i256_add_20.getReg .x28 = w_i256_add_20 := by rw [hrd_i256_add_20 (by decide), hval_i256_add_19, h_i256_add_t4_19]
  have hrun_i256_add_20 := RunsWithin.thenDo hrun_i256_add_19 hr_i256_add_20
  have hp_i256_add_20 := hp_i256_add_19.step hfr_i256_add_20 (by decide)
  have h_i256_add_t5_20 : s_i256_add_20.getReg .x30 = w_i256_add_18 := by rw [hfr_i256_add_20 .x30 (by decide), hfr_i256_add_19 .x30 (by decide), hval_i256_add_18]
  have h_i256_add_a0_20 : s_i256_add_20.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_i256_add_20 .x10 (by decide), hfr_i256_add_19 .x10 (by decide), hfr_i256_add_18 .x10 (by decide), hfr_i256_add_17 .x10 (by decide), hfr_i256_add_16 .x10 (by decide), hfr_i256_add_15 .x10 (by decide), hfr_i256_add_14 .x10 (by decide), hfr_i256_add_13 .x10, h_i256_add_a0_12]
  rcases step_sd (Prog.f_286 s_i256_add_20 hpc_i256_add_20) hpc_i256_add_20
    (by rw [h_i256_add_a0_20, bv64_add_off _ 16 _ rfl]; exact hdst.acc16.1)
    (by rw [h_i256_add_a0_20, bv64_add_off _ 16 _ rfl]; exact hdst.acc16.2 true)
    with ⟨s_i256_add_21, hr_i256_add_21, hpc_i256_add_21, hms_i256_add_21, hmo_i256_add_21, hfr_i256_add_21⟩
  have hrun_i256_add_21 := RunsWithin.thenDo hrun_i256_add_20 hr_i256_add_21
  have hp_i256_add_21 := hp_i256_add_20.of_all hfr_i256_add_21
  rw [h_i256_add_a0_20, bv64_add_off _ 16 _ rfl, h_i256_add_t5_20] at hms_i256_add_21
  rw [h_i256_add_a0_20, bv64_add_off _ 16 _ rfl] at hmo_i256_add_21
  have h_i256_add_a1_21 : s_i256_add_21.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_i256_add_21 .x11, hfr_i256_add_20 .x11 (by decide), hfr_i256_add_19 .x11 (by decide), hfr_i256_add_18 .x11 (by decide), hfr_i256_add_17 .x11 (by decide), hfr_i256_add_16 .x11 (by decide), hfr_i256_add_15 .x11 (by decide), hfr_i256_add_14 .x11 (by decide), h_i256_add_a1_13]
  rcases step_ld (Prog.f_287 s_i256_add_21 hpc_i256_add_21) hpc_i256_add_21
    (by rw [h_i256_add_a1_21, bv64_add_off _ 24 _ rfl]; exact hx.acc24.1)
    (by rw [h_i256_add_a1_21, bv64_add_off _ 24 _ rfl]; exact hx.acc24.2 false)
    with ⟨s_i256_add_22, hr_i256_add_22, hpc_i256_add_22, hm_i256_add_22, hrd_i256_add_22, hfr_i256_add_22⟩
  have hval_i256_add_22 : s_i256_add_22.getReg .x5 = x3 := by rw [hrd_i256_add_22 (by decide), h_i256_add_a1_21, bv64_add_off _ 24 _ rfl, hmo_i256_add_21 _ (by simpa using hne_limb 2 3 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_add_20, getMem_of_mem_eq hm_i256_add_19, getMem_of_mem_eq hm_i256_add_18, getMem_of_mem_eq hm_i256_add_17, getMem_of_mem_eq hm_i256_add_16, getMem_of_mem_eq hm_i256_add_15, getMem_of_mem_eq hm_i256_add_14, hmo_i256_add_13 _ (by simpa using hne_limb 1 3 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_add_12, getMem_of_mem_eq hm_i256_add_11, getMem_of_mem_eq hm_i256_add_10, getMem_of_mem_eq hm_i256_add_9, getMem_of_mem_eq hm_i256_add_8, getMem_of_mem_eq hm_i256_add_7, getMem_of_mem_eq hm_i256_add_6, hmo_i256_add_5 _ (by simpa using hne_limb 0 3 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_add_4, getMem_of_mem_eq hm_i256_add_3, getMem_of_mem_eq hm_i256_add_2, getMem_of_mem_eq hm_i256_add_1]
  have hrun_i256_add_22 := RunsWithin.thenDo hrun_i256_add_21 hr_i256_add_22
  have hp_i256_add_22 := hp_i256_add_21.step hfr_i256_add_22 (by decide)
  have h_i256_add_a2_22 : s_i256_add_22.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_i256_add_22 .x12 (by decide), hfr_i256_add_21 .x12, hfr_i256_add_20 .x12 (by decide), hfr_i256_add_19 .x12 (by decide), hfr_i256_add_18 .x12 (by decide), hfr_i256_add_17 .x12 (by decide), hfr_i256_add_16 .x12 (by decide), hfr_i256_add_15 .x12 (by decide), h_i256_add_a2_14]
  rcases step_ld (Prog.f_288 s_i256_add_22 hpc_i256_add_22) hpc_i256_add_22
    (by rw [h_i256_add_a2_22, bv64_add_off _ 24 _ rfl]; exact hy.acc24.1)
    (by rw [h_i256_add_a2_22, bv64_add_off _ 24 _ rfl]; exact hy.acc24.2 false)
    with ⟨s_i256_add_23, hr_i256_add_23, hpc_i256_add_23, hm_i256_add_23, hrd_i256_add_23, hfr_i256_add_23⟩
  have hval_i256_add_23 : s_i256_add_23.getReg .x6 = y3 := by rw [hrd_i256_add_23 (by decide), h_i256_add_a2_22, bv64_add_off _ 24 _ rfl, getMem_of_mem_eq hm_i256_add_22, hmo_i256_add_21 _ (by simpa using hne_limb 2 3 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_add_20, getMem_of_mem_eq hm_i256_add_19, getMem_of_mem_eq hm_i256_add_18, getMem_of_mem_eq hm_i256_add_17, getMem_of_mem_eq hm_i256_add_16, getMem_of_mem_eq hm_i256_add_15, getMem_of_mem_eq hm_i256_add_14, hmo_i256_add_13 _ (by simpa using hne_limb 1 3 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_add_12, getMem_of_mem_eq hm_i256_add_11, getMem_of_mem_eq hm_i256_add_10, getMem_of_mem_eq hm_i256_add_9, getMem_of_mem_eq hm_i256_add_8, getMem_of_mem_eq hm_i256_add_7, getMem_of_mem_eq hm_i256_add_6, hmo_i256_add_5 _ (by simpa using hne_limb 0 3 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_add_4, getMem_of_mem_eq hm_i256_add_3, getMem_of_mem_eq hm_i256_add_2, getMem_of_mem_eq hm_i256_add_1]
  have hrun_i256_add_23 := RunsWithin.thenDo hrun_i256_add_22 hr_i256_add_23
  have hp_i256_add_23 := hp_i256_add_22.step hfr_i256_add_23 (by decide)
  have h_i256_add_t0_23 : s_i256_add_23.getReg .x5 = x3 := by rw [hfr_i256_add_23 .x5 (by decide), hval_i256_add_22]
  rcases step_add (regions := regions) (Prog.f_289 s_i256_add_23 hpc_i256_add_23) hpc_i256_add_23 with ⟨s_i256_add_24, hr_i256_add_24, hpc_i256_add_24, hm_i256_add_24, hrd_i256_add_24, hfr_i256_add_24⟩
  let w_i256_add_24 : Word := (x3 + y3)
  have hval_i256_add_24 : s_i256_add_24.getReg .x7 = w_i256_add_24 := by rw [hrd_i256_add_24 (by decide), h_i256_add_t0_23, hval_i256_add_23]
  have hrun_i256_add_24 := RunsWithin.thenDo hrun_i256_add_23 hr_i256_add_24
  have hp_i256_add_24 := hp_i256_add_23.step hfr_i256_add_24 (by decide)
  have h_i256_add_t3_24 : s_i256_add_24.getReg .x28 = w_i256_add_20 := by rw [hfr_i256_add_24 .x28 (by decide), hfr_i256_add_23 .x28 (by decide), hfr_i256_add_22 .x28 (by decide), hfr_i256_add_21 .x28, hval_i256_add_20]
  rcases step_add (regions := regions) (Prog.f_290 s_i256_add_24 hpc_i256_add_24) hpc_i256_add_24 with ⟨s_i256_add_25, hr_i256_add_25, hpc_i256_add_25, hm_i256_add_25, hrd_i256_add_25, hfr_i256_add_25⟩
  let w_i256_add_25 : Word := (w_i256_add_24 + w_i256_add_20)
  have hval_i256_add_25 : s_i256_add_25.getReg .x7 = w_i256_add_25 := by rw [hrd_i256_add_25 (by decide), hval_i256_add_24, h_i256_add_t3_24]
  have hrun_i256_add_25 := RunsWithin.thenDo hrun_i256_add_24 hr_i256_add_25
  have hp_i256_add_25 := hp_i256_add_24.step hfr_i256_add_25 (by decide)
  have h_i256_add_a0_25 : s_i256_add_25.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_i256_add_25 .x10 (by decide), hfr_i256_add_24 .x10 (by decide), hfr_i256_add_23 .x10 (by decide), hfr_i256_add_22 .x10 (by decide), hfr_i256_add_21 .x10, h_i256_add_a0_20]
  rcases step_sd (Prog.f_291 s_i256_add_25 hpc_i256_add_25) hpc_i256_add_25
    (by rw [h_i256_add_a0_25, bv64_add_off _ 24 _ rfl]; exact hdst.acc24.1)
    (by rw [h_i256_add_a0_25, bv64_add_off _ 24 _ rfl]; exact hdst.acc24.2 true)
    with ⟨s_i256_add_26, hr_i256_add_26, hpc_i256_add_26, hms_i256_add_26, hmo_i256_add_26, hfr_i256_add_26⟩
  have hrun_i256_add_26 := RunsWithin.thenDo hrun_i256_add_25 hr_i256_add_26
  have hp_i256_add_26 := hp_i256_add_25.of_all hfr_i256_add_26
  rw [h_i256_add_a0_25, bv64_add_off _ 24 _ rfl, hval_i256_add_25] at hms_i256_add_26
  rw [h_i256_add_a0_25, bv64_add_off _ 24 _ rfl] at hmo_i256_add_26
  have h_i256_add_ra_26 : s_i256_add_26.getReg .x1 = pcOf retIdx := by rw [hfr_i256_add_26 .x1, hfr_i256_add_25 .x1 (by decide), hfr_i256_add_24 .x1 (by decide), hfr_i256_add_23 .x1 (by decide), hfr_i256_add_22 .x1 (by decide), hfr_i256_add_21 .x1, hfr_i256_add_20 .x1 (by decide), hfr_i256_add_19 .x1 (by decide), hfr_i256_add_18 .x1 (by decide), hfr_i256_add_17 .x1 (by decide), hfr_i256_add_16 .x1 (by decide), hfr_i256_add_15 .x1 (by decide), hfr_i256_add_14 .x1 (by decide), hfr_i256_add_13 .x1, hfr_i256_add_12 .x1 (by decide), hfr_i256_add_11 .x1 (by decide), hfr_i256_add_10 .x1 (by decide), hfr_i256_add_9 .x1 (by decide), hfr_i256_add_8 .x1 (by decide), hfr_i256_add_7 .x1 (by decide), hfr_i256_add_6 .x1 (by decide), hfr_i256_add_5 .x1, hfr_i256_add_4 .x1 (by decide), hfr_i256_add_3 .x1 (by decide), hfr_i256_add_2 .x1 (by decide), hfr_i256_add_1 .x1 (by decide), hra]
  rcases step_jalr_ret (regions := regions) (Prog.f_292 s_i256_add_26 hpc_i256_add_26) hpc_i256_add_26 h_i256_add_ra_26 hret with ⟨s_i256_add_27, hr_i256_add_27, hpc_i256_add_27, hm_i256_add_27, hfr_i256_add_27⟩
  have hrun_i256_add_27 := RunsWithin.thenDo hrun_i256_add_26 hr_i256_add_27
  have hp_i256_add_27 := hp_i256_add_26.of_all hfr_i256_add_27
  have hm_out : MemEqOutside s s_i256_add_27 dst (dst + 32) := (((((((((((((((((((((((((((memEqOutside_of_mem_eq hm_i256_add_1).trans (memEqOutside_of_mem_eq hm_i256_add_2)).trans (memEqOutside_of_mem_eq hm_i256_add_3)).trans (memEqOutside_of_mem_eq hm_i256_add_4)).trans (memEqOutside_of_store hmo_i256_add_5 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_i256_add_6)).trans (memEqOutside_of_mem_eq hm_i256_add_7)).trans (memEqOutside_of_mem_eq hm_i256_add_8)).trans (memEqOutside_of_mem_eq hm_i256_add_9)).trans (memEqOutside_of_mem_eq hm_i256_add_10)).trans (memEqOutside_of_mem_eq hm_i256_add_11)).trans (memEqOutside_of_mem_eq hm_i256_add_12)).trans (memEqOutside_of_store hmo_i256_add_13 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_i256_add_14)).trans (memEqOutside_of_mem_eq hm_i256_add_15)).trans (memEqOutside_of_mem_eq hm_i256_add_16)).trans (memEqOutside_of_mem_eq hm_i256_add_17)).trans (memEqOutside_of_mem_eq hm_i256_add_18)).trans (memEqOutside_of_mem_eq hm_i256_add_19)).trans (memEqOutside_of_mem_eq hm_i256_add_20)).trans (memEqOutside_of_store hmo_i256_add_21 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_i256_add_22)).trans (memEqOutside_of_mem_eq hm_i256_add_23)).trans (memEqOutside_of_mem_eq hm_i256_add_24)).trans (memEqOutside_of_mem_eq hm_i256_add_25)).trans (memEqOutside_of_store hmo_i256_add_26 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_i256_add_27))
  have hl0 : s_i256_add_27.getMem (BitVec.ofNat 64 dst) = w_i256_add_3 := by rw [getMem_of_mem_eq hm_i256_add_27, hmo_i256_add_26 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_add_25, getMem_of_mem_eq hm_i256_add_24, getMem_of_mem_eq hm_i256_add_23, getMem_of_mem_eq hm_i256_add_22, hmo_i256_add_21 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_add_20, getMem_of_mem_eq hm_i256_add_19, getMem_of_mem_eq hm_i256_add_18, getMem_of_mem_eq hm_i256_add_17, getMem_of_mem_eq hm_i256_add_16, getMem_of_mem_eq hm_i256_add_15, getMem_of_mem_eq hm_i256_add_14, hmo_i256_add_13 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_add_12, getMem_of_mem_eq hm_i256_add_11, getMem_of_mem_eq hm_i256_add_10, getMem_of_mem_eq hm_i256_add_9, getMem_of_mem_eq hm_i256_add_8, getMem_of_mem_eq hm_i256_add_7, getMem_of_mem_eq hm_i256_add_6, hms_i256_add_5]
  have hl1 : s_i256_add_27.getMem (BitVec.ofNat 64 (dst + 8)) = w_i256_add_10 := by rw [getMem_of_mem_eq hm_i256_add_27, hmo_i256_add_26 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_add_25, getMem_of_mem_eq hm_i256_add_24, getMem_of_mem_eq hm_i256_add_23, getMem_of_mem_eq hm_i256_add_22, hmo_i256_add_21 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_add_20, getMem_of_mem_eq hm_i256_add_19, getMem_of_mem_eq hm_i256_add_18, getMem_of_mem_eq hm_i256_add_17, getMem_of_mem_eq hm_i256_add_16, getMem_of_mem_eq hm_i256_add_15, getMem_of_mem_eq hm_i256_add_14, hms_i256_add_13]
  have hl2 : s_i256_add_27.getMem (BitVec.ofNat 64 (dst + 16)) = w_i256_add_18 := by rw [getMem_of_mem_eq hm_i256_add_27, hmo_i256_add_26 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_add_25, getMem_of_mem_eq hm_i256_add_24, getMem_of_mem_eq hm_i256_add_23, getMem_of_mem_eq hm_i256_add_22, hms_i256_add_21]
  have hl3 : s_i256_add_27.getMem (BitVec.ofNat 64 (dst + 24)) = w_i256_add_25 := by rw [getMem_of_mem_eq hm_i256_add_27, hms_i256_add_26]
  have hc0_01 : w_i256_add_4 = 0#64 ∨ w_i256_add_4 = 1#64 := by dsimp [w_i256_add_4]; split_ifs <;> simp
  have hc1_eq : w_i256_add_12 = w_i256_add_9 + w_i256_add_11 := by
    have hnb := add_carry_not_both x1 y1 w_i256_add_4 hc0_01
    rw [show w_i256_add_12 = w_i256_add_11 ||| w_i256_add_9 from rfl, BitVec.or_comm]
    exact bv_or_eq_add_of_carry (by dsimp [w_i256_add_9]; split_ifs <;> simp) (by dsimp [w_i256_add_11]; split_ifs <;> simp) hnb
  have hc1_01 : w_i256_add_12 = 0#64 ∨ w_i256_add_12 = 1#64 := by
    rw [hc1_eq]
    exact bv_add_01_of_not_both (by dsimp [w_i256_add_9]; split_ifs <;> simp) (by dsimp [w_i256_add_11]; split_ifs <;> simp) (add_carry_not_both x1 y1 w_i256_add_4 hc0_01)
  have hc2_eq : w_i256_add_20 = w_i256_add_17 + w_i256_add_19 := by
    have hnb := add_carry_not_both x2 y2 w_i256_add_12 hc1_01
    rw [show w_i256_add_20 = w_i256_add_19 ||| w_i256_add_17 from rfl, BitVec.or_comm]
    exact bv_or_eq_add_of_carry (by dsimp [w_i256_add_17]; split_ifs <;> simp) (by dsimp [w_i256_add_19]; split_ifs <;> simp) hnb
  have hval : read256Bv s_i256_add_27 dst = read256Bv s x + read256Bv s y := by
    rw [read256Bv_eq_pack4Bv, read256Bv_eq_pack4Bv, read256Bv_eq_pack4Bv, hl0, hl1, hl2, hl3]
    have hspec := limb4_add_spec x0 x1 x2 x3 y0 y1 y2 y3
    dsimp only at hspec
    rw [show w_i256_add_25 = (x3 + y3) + w_i256_add_20 from rfl, hc2_eq]
    rw [show w_i256_add_18 = (x2 + y2) + w_i256_add_12 from rfl,
        show w_i256_add_19 = (if BitVec.ult ((x2 + y2) + w_i256_add_12) (x2 + y2) then 1#64 else 0#64) from rfl,
        hc1_eq]
    exact hspec
  exact ⟨s_i256_add_27, RunsWithin.mono hrun_i256_add_27 (by decide), hpc_i256_add_27, hval, hm_out, hp_i256_add_27⟩
theorem spec_i256_sub (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 293)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (halx : dst = x ∨ dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (haly : dst = y ∨ dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 27 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s x - read256Bv s y ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  have hdst_lt := hdst.hlt; have hx_lt := hx.hlt; have hy_lt := hy.hlt
  let x0 := s.getMem (BitVec.ofNat 64 x)
  let x1 := s.getMem (BitVec.ofNat 64 (x + 8))
  let x2 := s.getMem (BitVec.ofNat 64 (x + 16))
  let x3 := s.getMem (BitVec.ofNat 64 (x + 24))
  let y0 := s.getMem (BitVec.ofNat 64 y)
  let y1 := s.getMem (BitVec.ofNat 64 (y + 8))
  let y2 := s.getMem (BitVec.ofNat 64 (y + 16))
  let y3 := s.getMem (BitVec.ofNat 64 (y + 24))
  have hne_limb : ∀ i j : Nat, i < j → j < 4 →
      (∀ z : Nat, z + 32 < 2 ^ 64 → (dst = z ∨ dst + 32 ≤ z ∨ z + 32 ≤ dst) →
        BitVec.ofNat 64 (z + 8 * j) ≠ BitVec.ofNat 64 (dst + 8 * i)) := fun i j hij hj z hz hal =>
    bv64_ne_of_nat_ne (by omega) (by omega) (by rcases hal with rfl | h | h <;> omega)
  rcases step_ld (Prog.f_293 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact hx.acc0.1)
    (by rw [ha1, bv64_add_zero]; exact hx.acc0.2 false)
    with ⟨s_i256_sub_1, hr_i256_sub_1, hpc_i256_sub_1, hm_i256_sub_1, hrd_i256_sub_1, hfr_i256_sub_1⟩
  have hval_i256_sub_1 : s_i256_sub_1.getReg .x5 = x0 := by rw [hrd_i256_sub_1 (by decide), ha1, bv64_add_zero]
  have hp_i256_sub_1 := (PreservesCalleeSaved.refl s).step hfr_i256_sub_1 (by decide)
  have h_i256_sub_a2_1 : s_i256_sub_1.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_i256_sub_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_294 s_i256_sub_1 hpc_i256_sub_1) hpc_i256_sub_1
    (by rw [h_i256_sub_a2_1, bv64_add_zero]; exact hy.acc0.1)
    (by rw [h_i256_sub_a2_1, bv64_add_zero]; exact hy.acc0.2 false)
    with ⟨s_i256_sub_2, hr_i256_sub_2, hpc_i256_sub_2, hm_i256_sub_2, hrd_i256_sub_2, hfr_i256_sub_2⟩
  have hval_i256_sub_2 : s_i256_sub_2.getReg .x6 = y0 := by rw [hrd_i256_sub_2 (by decide), h_i256_sub_a2_1, bv64_add_zero, getMem_of_mem_eq hm_i256_sub_1]
  have hrun_i256_sub_2 := RunsWithin.thenDo hr_i256_sub_1 hr_i256_sub_2
  have hmem_i256_sub_2 : s_i256_sub_2.mem = s.mem := hm_i256_sub_2.trans hm_i256_sub_1
  have hp_i256_sub_2 := hp_i256_sub_1.step hfr_i256_sub_2 (by decide)
  have h_i256_sub_t0_2 : s_i256_sub_2.getReg .x5 = x0 := by rw [hfr_i256_sub_2 .x5 (by decide), hval_i256_sub_1]
  rcases step_sub (regions := regions) (Prog.f_295 s_i256_sub_2 hpc_i256_sub_2) hpc_i256_sub_2 with ⟨s_i256_sub_3, hr_i256_sub_3, hpc_i256_sub_3, hm_i256_sub_3, hrd_i256_sub_3, hfr_i256_sub_3⟩
  let w_i256_sub_3 : Word := (x0 - y0)
  have hval_i256_sub_3 : s_i256_sub_3.getReg .x7 = w_i256_sub_3 := by rw [hrd_i256_sub_3 (by decide), h_i256_sub_t0_2, hval_i256_sub_2]
  have hrun_i256_sub_3 := RunsWithin.thenDo hrun_i256_sub_2 hr_i256_sub_3
  have hmem_i256_sub_3 : s_i256_sub_3.mem = s.mem := hm_i256_sub_3.trans hmem_i256_sub_2
  have hp_i256_sub_3 := hp_i256_sub_2.step hfr_i256_sub_3 (by decide)
  have h_i256_sub_t0_3 : s_i256_sub_3.getReg .x5 = x0 := by rw [hfr_i256_sub_3 .x5 (by decide), h_i256_sub_t0_2]
  have h_i256_sub_t1_3 : s_i256_sub_3.getReg .x6 = y0 := by rw [hfr_i256_sub_3 .x6 (by decide), hval_i256_sub_2]
  rcases step_sltu (regions := regions) (Prog.f_296 s_i256_sub_3 hpc_i256_sub_3) hpc_i256_sub_3 with ⟨s_i256_sub_4, hr_i256_sub_4, hpc_i256_sub_4, hm_i256_sub_4, hrd_i256_sub_4, hfr_i256_sub_4⟩
  let w_i256_sub_4 : Word := (if BitVec.ult x0 y0 then 1#64 else 0#64)
  have hval_i256_sub_4 : s_i256_sub_4.getReg .x28 = w_i256_sub_4 := by rw [hrd_i256_sub_4 (by decide), h_i256_sub_t0_3, h_i256_sub_t1_3]
  have hrun_i256_sub_4 := RunsWithin.thenDo hrun_i256_sub_3 hr_i256_sub_4
  have hmem_i256_sub_4 : s_i256_sub_4.mem = s.mem := hm_i256_sub_4.trans hmem_i256_sub_3
  have hp_i256_sub_4 := hp_i256_sub_3.step hfr_i256_sub_4 (by decide)
  have h_i256_sub_t2_4 : s_i256_sub_4.getReg .x7 = w_i256_sub_3 := by rw [hfr_i256_sub_4 .x7 (by decide), hval_i256_sub_3]
  have h_i256_sub_a0_4 : s_i256_sub_4.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_i256_sub_4 .x10 (by decide), hfr_i256_sub_3 .x10 (by decide), hfr_i256_sub_2 .x10 (by decide), hfr_i256_sub_1 .x10 (by decide), ha0]
  rcases step_sd (Prog.f_297 s_i256_sub_4 hpc_i256_sub_4) hpc_i256_sub_4
    (by rw [h_i256_sub_a0_4, bv64_add_zero]; exact hdst.acc0.1)
    (by rw [h_i256_sub_a0_4, bv64_add_zero]; exact hdst.acc0.2 true)
    with ⟨s_i256_sub_5, hr_i256_sub_5, hpc_i256_sub_5, hms_i256_sub_5, hmo_i256_sub_5, hfr_i256_sub_5⟩
  have hrun_i256_sub_5 := RunsWithin.thenDo hrun_i256_sub_4 hr_i256_sub_5
  have hp_i256_sub_5 := hp_i256_sub_4.of_all hfr_i256_sub_5
  rw [h_i256_sub_a0_4, bv64_add_zero, h_i256_sub_t2_4] at hms_i256_sub_5
  rw [h_i256_sub_a0_4, bv64_add_zero] at hmo_i256_sub_5
  have h_i256_sub_a1_5 : s_i256_sub_5.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_i256_sub_5 .x11, hfr_i256_sub_4 .x11 (by decide), hfr_i256_sub_3 .x11 (by decide), hfr_i256_sub_2 .x11 (by decide), hfr_i256_sub_1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_298 s_i256_sub_5 hpc_i256_sub_5) hpc_i256_sub_5
    (by rw [h_i256_sub_a1_5, bv64_add_off _ 8 _ rfl]; exact hx.acc8.1)
    (by rw [h_i256_sub_a1_5, bv64_add_off _ 8 _ rfl]; exact hx.acc8.2 false)
    with ⟨s_i256_sub_6, hr_i256_sub_6, hpc_i256_sub_6, hm_i256_sub_6, hrd_i256_sub_6, hfr_i256_sub_6⟩
  have hval_i256_sub_6 : s_i256_sub_6.getReg .x5 = x1 := by rw [hrd_i256_sub_6 (by decide), h_i256_sub_a1_5, bv64_add_off _ 8 _ rfl, hmo_i256_sub_5 _ (by simpa using hne_limb 0 1 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_sub_4, getMem_of_mem_eq hm_i256_sub_3, getMem_of_mem_eq hm_i256_sub_2, getMem_of_mem_eq hm_i256_sub_1]
  have hrun_i256_sub_6 := RunsWithin.thenDo hrun_i256_sub_5 hr_i256_sub_6
  have hp_i256_sub_6 := hp_i256_sub_5.step hfr_i256_sub_6 (by decide)
  have h_i256_sub_a2_6 : s_i256_sub_6.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_i256_sub_6 .x12 (by decide), hfr_i256_sub_5 .x12, hfr_i256_sub_4 .x12 (by decide), hfr_i256_sub_3 .x12 (by decide), hfr_i256_sub_2 .x12 (by decide), h_i256_sub_a2_1]
  rcases step_ld (Prog.f_299 s_i256_sub_6 hpc_i256_sub_6) hpc_i256_sub_6
    (by rw [h_i256_sub_a2_6, bv64_add_off _ 8 _ rfl]; exact hy.acc8.1)
    (by rw [h_i256_sub_a2_6, bv64_add_off _ 8 _ rfl]; exact hy.acc8.2 false)
    with ⟨s_i256_sub_7, hr_i256_sub_7, hpc_i256_sub_7, hm_i256_sub_7, hrd_i256_sub_7, hfr_i256_sub_7⟩
  have hval_i256_sub_7 : s_i256_sub_7.getReg .x6 = y1 := by rw [hrd_i256_sub_7 (by decide), h_i256_sub_a2_6, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq hm_i256_sub_6, hmo_i256_sub_5 _ (by simpa using hne_limb 0 1 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_sub_4, getMem_of_mem_eq hm_i256_sub_3, getMem_of_mem_eq hm_i256_sub_2, getMem_of_mem_eq hm_i256_sub_1]
  have hrun_i256_sub_7 := RunsWithin.thenDo hrun_i256_sub_6 hr_i256_sub_7
  have hp_i256_sub_7 := hp_i256_sub_6.step hfr_i256_sub_7 (by decide)
  have h_i256_sub_t0_7 : s_i256_sub_7.getReg .x5 = x1 := by rw [hfr_i256_sub_7 .x5 (by decide), hval_i256_sub_6]
  rcases step_sub (regions := regions) (Prog.f_300 s_i256_sub_7 hpc_i256_sub_7) hpc_i256_sub_7 with ⟨s_i256_sub_8, hr_i256_sub_8, hpc_i256_sub_8, hm_i256_sub_8, hrd_i256_sub_8, hfr_i256_sub_8⟩
  let w_i256_sub_8 : Word := (x1 - y1)
  have hval_i256_sub_8 : s_i256_sub_8.getReg .x7 = w_i256_sub_8 := by rw [hrd_i256_sub_8 (by decide), h_i256_sub_t0_7, hval_i256_sub_7]
  have hrun_i256_sub_8 := RunsWithin.thenDo hrun_i256_sub_7 hr_i256_sub_8
  have hp_i256_sub_8 := hp_i256_sub_7.step hfr_i256_sub_8 (by decide)
  have h_i256_sub_t0_8 : s_i256_sub_8.getReg .x5 = x1 := by rw [hfr_i256_sub_8 .x5 (by decide), h_i256_sub_t0_7]
  have h_i256_sub_t1_8 : s_i256_sub_8.getReg .x6 = y1 := by rw [hfr_i256_sub_8 .x6 (by decide), hval_i256_sub_7]
  rcases step_sltu (regions := regions) (Prog.f_301 s_i256_sub_8 hpc_i256_sub_8) hpc_i256_sub_8 with ⟨s_i256_sub_9, hr_i256_sub_9, hpc_i256_sub_9, hm_i256_sub_9, hrd_i256_sub_9, hfr_i256_sub_9⟩
  let w_i256_sub_9 : Word := (if BitVec.ult x1 y1 then 1#64 else 0#64)
  have hval_i256_sub_9 : s_i256_sub_9.getReg .x29 = w_i256_sub_9 := by rw [hrd_i256_sub_9 (by decide), h_i256_sub_t0_8, h_i256_sub_t1_8]
  have hrun_i256_sub_9 := RunsWithin.thenDo hrun_i256_sub_8 hr_i256_sub_9
  have hp_i256_sub_9 := hp_i256_sub_8.step hfr_i256_sub_9 (by decide)
  have h_i256_sub_t2_9 : s_i256_sub_9.getReg .x7 = w_i256_sub_8 := by rw [hfr_i256_sub_9 .x7 (by decide), hval_i256_sub_8]
  have h_i256_sub_t3_9 : s_i256_sub_9.getReg .x28 = w_i256_sub_4 := by rw [hfr_i256_sub_9 .x28 (by decide), hfr_i256_sub_8 .x28 (by decide), hfr_i256_sub_7 .x28 (by decide), hfr_i256_sub_6 .x28 (by decide), hfr_i256_sub_5 .x28, hval_i256_sub_4]
  rcases step_sltu (regions := regions) (Prog.f_302 s_i256_sub_9 hpc_i256_sub_9) hpc_i256_sub_9 with ⟨s_i256_sub_10, hr_i256_sub_10, hpc_i256_sub_10, hm_i256_sub_10, hrd_i256_sub_10, hfr_i256_sub_10⟩
  let w_i256_sub_10 : Word := (if BitVec.ult w_i256_sub_8 w_i256_sub_4 then 1#64 else 0#64)
  have hval_i256_sub_10 : s_i256_sub_10.getReg .x30 = w_i256_sub_10 := by rw [hrd_i256_sub_10 (by decide), h_i256_sub_t2_9, h_i256_sub_t3_9]
  have hrun_i256_sub_10 := RunsWithin.thenDo hrun_i256_sub_9 hr_i256_sub_10
  have hp_i256_sub_10 := hp_i256_sub_9.step hfr_i256_sub_10 (by decide)
  have h_i256_sub_t2_10 : s_i256_sub_10.getReg .x7 = w_i256_sub_8 := by rw [hfr_i256_sub_10 .x7 (by decide), h_i256_sub_t2_9]
  have h_i256_sub_t3_10 : s_i256_sub_10.getReg .x28 = w_i256_sub_4 := by rw [hfr_i256_sub_10 .x28 (by decide), h_i256_sub_t3_9]
  rcases step_sub (regions := regions) (Prog.f_303 s_i256_sub_10 hpc_i256_sub_10) hpc_i256_sub_10 with ⟨s_i256_sub_11, hr_i256_sub_11, hpc_i256_sub_11, hm_i256_sub_11, hrd_i256_sub_11, hfr_i256_sub_11⟩
  let w_i256_sub_11 : Word := (w_i256_sub_8 - w_i256_sub_4)
  have hval_i256_sub_11 : s_i256_sub_11.getReg .x7 = w_i256_sub_11 := by rw [hrd_i256_sub_11 (by decide), h_i256_sub_t2_10, h_i256_sub_t3_10]
  have hrun_i256_sub_11 := RunsWithin.thenDo hrun_i256_sub_10 hr_i256_sub_11
  have hp_i256_sub_11 := hp_i256_sub_10.step hfr_i256_sub_11 (by decide)
  have h_i256_sub_t4_11 : s_i256_sub_11.getReg .x29 = w_i256_sub_9 := by rw [hfr_i256_sub_11 .x29 (by decide), hfr_i256_sub_10 .x29 (by decide), hval_i256_sub_9]
  have h_i256_sub_t5_11 : s_i256_sub_11.getReg .x30 = w_i256_sub_10 := by rw [hfr_i256_sub_11 .x30 (by decide), hval_i256_sub_10]
  rcases step_or (regions := regions) (Prog.f_304 s_i256_sub_11 hpc_i256_sub_11) hpc_i256_sub_11 with ⟨s_i256_sub_12, hr_i256_sub_12, hpc_i256_sub_12, hm_i256_sub_12, hrd_i256_sub_12, hfr_i256_sub_12⟩
  let w_i256_sub_12 : Word := (w_i256_sub_9 ||| w_i256_sub_10)
  have hval_i256_sub_12 : s_i256_sub_12.getReg .x28 = w_i256_sub_12 := by rw [hrd_i256_sub_12 (by decide), h_i256_sub_t4_11, h_i256_sub_t5_11]
  have hrun_i256_sub_12 := RunsWithin.thenDo hrun_i256_sub_11 hr_i256_sub_12
  have hp_i256_sub_12 := hp_i256_sub_11.step hfr_i256_sub_12 (by decide)
  have h_i256_sub_t2_12 : s_i256_sub_12.getReg .x7 = w_i256_sub_11 := by rw [hfr_i256_sub_12 .x7 (by decide), hval_i256_sub_11]
  have h_i256_sub_a0_12 : s_i256_sub_12.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_i256_sub_12 .x10 (by decide), hfr_i256_sub_11 .x10 (by decide), hfr_i256_sub_10 .x10 (by decide), hfr_i256_sub_9 .x10 (by decide), hfr_i256_sub_8 .x10 (by decide), hfr_i256_sub_7 .x10 (by decide), hfr_i256_sub_6 .x10 (by decide), hfr_i256_sub_5 .x10, h_i256_sub_a0_4]
  rcases step_sd (Prog.f_305 s_i256_sub_12 hpc_i256_sub_12) hpc_i256_sub_12
    (by rw [h_i256_sub_a0_12, bv64_add_off _ 8 _ rfl]; exact hdst.acc8.1)
    (by rw [h_i256_sub_a0_12, bv64_add_off _ 8 _ rfl]; exact hdst.acc8.2 true)
    with ⟨s_i256_sub_13, hr_i256_sub_13, hpc_i256_sub_13, hms_i256_sub_13, hmo_i256_sub_13, hfr_i256_sub_13⟩
  have hrun_i256_sub_13 := RunsWithin.thenDo hrun_i256_sub_12 hr_i256_sub_13
  have hp_i256_sub_13 := hp_i256_sub_12.of_all hfr_i256_sub_13
  rw [h_i256_sub_a0_12, bv64_add_off _ 8 _ rfl, h_i256_sub_t2_12] at hms_i256_sub_13
  rw [h_i256_sub_a0_12, bv64_add_off _ 8 _ rfl] at hmo_i256_sub_13
  have h_i256_sub_a1_13 : s_i256_sub_13.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_i256_sub_13 .x11, hfr_i256_sub_12 .x11 (by decide), hfr_i256_sub_11 .x11 (by decide), hfr_i256_sub_10 .x11 (by decide), hfr_i256_sub_9 .x11 (by decide), hfr_i256_sub_8 .x11 (by decide), hfr_i256_sub_7 .x11 (by decide), hfr_i256_sub_6 .x11 (by decide), h_i256_sub_a1_5]
  rcases step_ld (Prog.f_306 s_i256_sub_13 hpc_i256_sub_13) hpc_i256_sub_13
    (by rw [h_i256_sub_a1_13, bv64_add_off _ 16 _ rfl]; exact hx.acc16.1)
    (by rw [h_i256_sub_a1_13, bv64_add_off _ 16 _ rfl]; exact hx.acc16.2 false)
    with ⟨s_i256_sub_14, hr_i256_sub_14, hpc_i256_sub_14, hm_i256_sub_14, hrd_i256_sub_14, hfr_i256_sub_14⟩
  have hval_i256_sub_14 : s_i256_sub_14.getReg .x5 = x2 := by rw [hrd_i256_sub_14 (by decide), h_i256_sub_a1_13, bv64_add_off _ 16 _ rfl, hmo_i256_sub_13 _ (by simpa using hne_limb 1 2 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_sub_12, getMem_of_mem_eq hm_i256_sub_11, getMem_of_mem_eq hm_i256_sub_10, getMem_of_mem_eq hm_i256_sub_9, getMem_of_mem_eq hm_i256_sub_8, getMem_of_mem_eq hm_i256_sub_7, getMem_of_mem_eq hm_i256_sub_6, hmo_i256_sub_5 _ (by simpa using hne_limb 0 2 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_sub_4, getMem_of_mem_eq hm_i256_sub_3, getMem_of_mem_eq hm_i256_sub_2, getMem_of_mem_eq hm_i256_sub_1]
  have hrun_i256_sub_14 := RunsWithin.thenDo hrun_i256_sub_13 hr_i256_sub_14
  have hp_i256_sub_14 := hp_i256_sub_13.step hfr_i256_sub_14 (by decide)
  have h_i256_sub_a2_14 : s_i256_sub_14.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_i256_sub_14 .x12 (by decide), hfr_i256_sub_13 .x12, hfr_i256_sub_12 .x12 (by decide), hfr_i256_sub_11 .x12 (by decide), hfr_i256_sub_10 .x12 (by decide), hfr_i256_sub_9 .x12 (by decide), hfr_i256_sub_8 .x12 (by decide), hfr_i256_sub_7 .x12 (by decide), h_i256_sub_a2_6]
  rcases step_ld (Prog.f_307 s_i256_sub_14 hpc_i256_sub_14) hpc_i256_sub_14
    (by rw [h_i256_sub_a2_14, bv64_add_off _ 16 _ rfl]; exact hy.acc16.1)
    (by rw [h_i256_sub_a2_14, bv64_add_off _ 16 _ rfl]; exact hy.acc16.2 false)
    with ⟨s_i256_sub_15, hr_i256_sub_15, hpc_i256_sub_15, hm_i256_sub_15, hrd_i256_sub_15, hfr_i256_sub_15⟩
  have hval_i256_sub_15 : s_i256_sub_15.getReg .x6 = y2 := by rw [hrd_i256_sub_15 (by decide), h_i256_sub_a2_14, bv64_add_off _ 16 _ rfl, getMem_of_mem_eq hm_i256_sub_14, hmo_i256_sub_13 _ (by simpa using hne_limb 1 2 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_sub_12, getMem_of_mem_eq hm_i256_sub_11, getMem_of_mem_eq hm_i256_sub_10, getMem_of_mem_eq hm_i256_sub_9, getMem_of_mem_eq hm_i256_sub_8, getMem_of_mem_eq hm_i256_sub_7, getMem_of_mem_eq hm_i256_sub_6, hmo_i256_sub_5 _ (by simpa using hne_limb 0 2 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_sub_4, getMem_of_mem_eq hm_i256_sub_3, getMem_of_mem_eq hm_i256_sub_2, getMem_of_mem_eq hm_i256_sub_1]
  have hrun_i256_sub_15 := RunsWithin.thenDo hrun_i256_sub_14 hr_i256_sub_15
  have hp_i256_sub_15 := hp_i256_sub_14.step hfr_i256_sub_15 (by decide)
  have h_i256_sub_t0_15 : s_i256_sub_15.getReg .x5 = x2 := by rw [hfr_i256_sub_15 .x5 (by decide), hval_i256_sub_14]
  rcases step_sub (regions := regions) (Prog.f_308 s_i256_sub_15 hpc_i256_sub_15) hpc_i256_sub_15 with ⟨s_i256_sub_16, hr_i256_sub_16, hpc_i256_sub_16, hm_i256_sub_16, hrd_i256_sub_16, hfr_i256_sub_16⟩
  let w_i256_sub_16 : Word := (x2 - y2)
  have hval_i256_sub_16 : s_i256_sub_16.getReg .x7 = w_i256_sub_16 := by rw [hrd_i256_sub_16 (by decide), h_i256_sub_t0_15, hval_i256_sub_15]
  have hrun_i256_sub_16 := RunsWithin.thenDo hrun_i256_sub_15 hr_i256_sub_16
  have hp_i256_sub_16 := hp_i256_sub_15.step hfr_i256_sub_16 (by decide)
  have h_i256_sub_t0_16 : s_i256_sub_16.getReg .x5 = x2 := by rw [hfr_i256_sub_16 .x5 (by decide), h_i256_sub_t0_15]
  have h_i256_sub_t1_16 : s_i256_sub_16.getReg .x6 = y2 := by rw [hfr_i256_sub_16 .x6 (by decide), hval_i256_sub_15]
  rcases step_sltu (regions := regions) (Prog.f_309 s_i256_sub_16 hpc_i256_sub_16) hpc_i256_sub_16 with ⟨s_i256_sub_17, hr_i256_sub_17, hpc_i256_sub_17, hm_i256_sub_17, hrd_i256_sub_17, hfr_i256_sub_17⟩
  let w_i256_sub_17 : Word := (if BitVec.ult x2 y2 then 1#64 else 0#64)
  have hval_i256_sub_17 : s_i256_sub_17.getReg .x29 = w_i256_sub_17 := by rw [hrd_i256_sub_17 (by decide), h_i256_sub_t0_16, h_i256_sub_t1_16]
  have hrun_i256_sub_17 := RunsWithin.thenDo hrun_i256_sub_16 hr_i256_sub_17
  have hp_i256_sub_17 := hp_i256_sub_16.step hfr_i256_sub_17 (by decide)
  have h_i256_sub_t2_17 : s_i256_sub_17.getReg .x7 = w_i256_sub_16 := by rw [hfr_i256_sub_17 .x7 (by decide), hval_i256_sub_16]
  have h_i256_sub_t3_17 : s_i256_sub_17.getReg .x28 = w_i256_sub_12 := by rw [hfr_i256_sub_17 .x28 (by decide), hfr_i256_sub_16 .x28 (by decide), hfr_i256_sub_15 .x28 (by decide), hfr_i256_sub_14 .x28 (by decide), hfr_i256_sub_13 .x28, hval_i256_sub_12]
  rcases step_sltu (regions := regions) (Prog.f_310 s_i256_sub_17 hpc_i256_sub_17) hpc_i256_sub_17 with ⟨s_i256_sub_18, hr_i256_sub_18, hpc_i256_sub_18, hm_i256_sub_18, hrd_i256_sub_18, hfr_i256_sub_18⟩
  let w_i256_sub_18 : Word := (if BitVec.ult w_i256_sub_16 w_i256_sub_12 then 1#64 else 0#64)
  have hval_i256_sub_18 : s_i256_sub_18.getReg .x30 = w_i256_sub_18 := by rw [hrd_i256_sub_18 (by decide), h_i256_sub_t2_17, h_i256_sub_t3_17]
  have hrun_i256_sub_18 := RunsWithin.thenDo hrun_i256_sub_17 hr_i256_sub_18
  have hp_i256_sub_18 := hp_i256_sub_17.step hfr_i256_sub_18 (by decide)
  have h_i256_sub_t2_18 : s_i256_sub_18.getReg .x7 = w_i256_sub_16 := by rw [hfr_i256_sub_18 .x7 (by decide), h_i256_sub_t2_17]
  have h_i256_sub_t3_18 : s_i256_sub_18.getReg .x28 = w_i256_sub_12 := by rw [hfr_i256_sub_18 .x28 (by decide), h_i256_sub_t3_17]
  rcases step_sub (regions := regions) (Prog.f_311 s_i256_sub_18 hpc_i256_sub_18) hpc_i256_sub_18 with ⟨s_i256_sub_19, hr_i256_sub_19, hpc_i256_sub_19, hm_i256_sub_19, hrd_i256_sub_19, hfr_i256_sub_19⟩
  let w_i256_sub_19 : Word := (w_i256_sub_16 - w_i256_sub_12)
  have hval_i256_sub_19 : s_i256_sub_19.getReg .x7 = w_i256_sub_19 := by rw [hrd_i256_sub_19 (by decide), h_i256_sub_t2_18, h_i256_sub_t3_18]
  have hrun_i256_sub_19 := RunsWithin.thenDo hrun_i256_sub_18 hr_i256_sub_19
  have hp_i256_sub_19 := hp_i256_sub_18.step hfr_i256_sub_19 (by decide)
  have h_i256_sub_t4_19 : s_i256_sub_19.getReg .x29 = w_i256_sub_17 := by rw [hfr_i256_sub_19 .x29 (by decide), hfr_i256_sub_18 .x29 (by decide), hval_i256_sub_17]
  have h_i256_sub_t5_19 : s_i256_sub_19.getReg .x30 = w_i256_sub_18 := by rw [hfr_i256_sub_19 .x30 (by decide), hval_i256_sub_18]
  rcases step_or (regions := regions) (Prog.f_312 s_i256_sub_19 hpc_i256_sub_19) hpc_i256_sub_19 with ⟨s_i256_sub_20, hr_i256_sub_20, hpc_i256_sub_20, hm_i256_sub_20, hrd_i256_sub_20, hfr_i256_sub_20⟩
  let w_i256_sub_20 : Word := (w_i256_sub_17 ||| w_i256_sub_18)
  have hval_i256_sub_20 : s_i256_sub_20.getReg .x28 = w_i256_sub_20 := by rw [hrd_i256_sub_20 (by decide), h_i256_sub_t4_19, h_i256_sub_t5_19]
  have hrun_i256_sub_20 := RunsWithin.thenDo hrun_i256_sub_19 hr_i256_sub_20
  have hp_i256_sub_20 := hp_i256_sub_19.step hfr_i256_sub_20 (by decide)
  have h_i256_sub_t2_20 : s_i256_sub_20.getReg .x7 = w_i256_sub_19 := by rw [hfr_i256_sub_20 .x7 (by decide), hval_i256_sub_19]
  have h_i256_sub_a0_20 : s_i256_sub_20.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_i256_sub_20 .x10 (by decide), hfr_i256_sub_19 .x10 (by decide), hfr_i256_sub_18 .x10 (by decide), hfr_i256_sub_17 .x10 (by decide), hfr_i256_sub_16 .x10 (by decide), hfr_i256_sub_15 .x10 (by decide), hfr_i256_sub_14 .x10 (by decide), hfr_i256_sub_13 .x10, h_i256_sub_a0_12]
  rcases step_sd (Prog.f_313 s_i256_sub_20 hpc_i256_sub_20) hpc_i256_sub_20
    (by rw [h_i256_sub_a0_20, bv64_add_off _ 16 _ rfl]; exact hdst.acc16.1)
    (by rw [h_i256_sub_a0_20, bv64_add_off _ 16 _ rfl]; exact hdst.acc16.2 true)
    with ⟨s_i256_sub_21, hr_i256_sub_21, hpc_i256_sub_21, hms_i256_sub_21, hmo_i256_sub_21, hfr_i256_sub_21⟩
  have hrun_i256_sub_21 := RunsWithin.thenDo hrun_i256_sub_20 hr_i256_sub_21
  have hp_i256_sub_21 := hp_i256_sub_20.of_all hfr_i256_sub_21
  rw [h_i256_sub_a0_20, bv64_add_off _ 16 _ rfl, h_i256_sub_t2_20] at hms_i256_sub_21
  rw [h_i256_sub_a0_20, bv64_add_off _ 16 _ rfl] at hmo_i256_sub_21
  have h_i256_sub_a1_21 : s_i256_sub_21.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_i256_sub_21 .x11, hfr_i256_sub_20 .x11 (by decide), hfr_i256_sub_19 .x11 (by decide), hfr_i256_sub_18 .x11 (by decide), hfr_i256_sub_17 .x11 (by decide), hfr_i256_sub_16 .x11 (by decide), hfr_i256_sub_15 .x11 (by decide), hfr_i256_sub_14 .x11 (by decide), h_i256_sub_a1_13]
  rcases step_ld (Prog.f_314 s_i256_sub_21 hpc_i256_sub_21) hpc_i256_sub_21
    (by rw [h_i256_sub_a1_21, bv64_add_off _ 24 _ rfl]; exact hx.acc24.1)
    (by rw [h_i256_sub_a1_21, bv64_add_off _ 24 _ rfl]; exact hx.acc24.2 false)
    with ⟨s_i256_sub_22, hr_i256_sub_22, hpc_i256_sub_22, hm_i256_sub_22, hrd_i256_sub_22, hfr_i256_sub_22⟩
  have hval_i256_sub_22 : s_i256_sub_22.getReg .x5 = x3 := by rw [hrd_i256_sub_22 (by decide), h_i256_sub_a1_21, bv64_add_off _ 24 _ rfl, hmo_i256_sub_21 _ (by simpa using hne_limb 2 3 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_sub_20, getMem_of_mem_eq hm_i256_sub_19, getMem_of_mem_eq hm_i256_sub_18, getMem_of_mem_eq hm_i256_sub_17, getMem_of_mem_eq hm_i256_sub_16, getMem_of_mem_eq hm_i256_sub_15, getMem_of_mem_eq hm_i256_sub_14, hmo_i256_sub_13 _ (by simpa using hne_limb 1 3 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_sub_12, getMem_of_mem_eq hm_i256_sub_11, getMem_of_mem_eq hm_i256_sub_10, getMem_of_mem_eq hm_i256_sub_9, getMem_of_mem_eq hm_i256_sub_8, getMem_of_mem_eq hm_i256_sub_7, getMem_of_mem_eq hm_i256_sub_6, hmo_i256_sub_5 _ (by simpa using hne_limb 0 3 (by omega) (by omega) x hx_lt halx), getMem_of_mem_eq hm_i256_sub_4, getMem_of_mem_eq hm_i256_sub_3, getMem_of_mem_eq hm_i256_sub_2, getMem_of_mem_eq hm_i256_sub_1]
  have hrun_i256_sub_22 := RunsWithin.thenDo hrun_i256_sub_21 hr_i256_sub_22
  have hp_i256_sub_22 := hp_i256_sub_21.step hfr_i256_sub_22 (by decide)
  have h_i256_sub_a2_22 : s_i256_sub_22.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_i256_sub_22 .x12 (by decide), hfr_i256_sub_21 .x12, hfr_i256_sub_20 .x12 (by decide), hfr_i256_sub_19 .x12 (by decide), hfr_i256_sub_18 .x12 (by decide), hfr_i256_sub_17 .x12 (by decide), hfr_i256_sub_16 .x12 (by decide), hfr_i256_sub_15 .x12 (by decide), h_i256_sub_a2_14]
  rcases step_ld (Prog.f_315 s_i256_sub_22 hpc_i256_sub_22) hpc_i256_sub_22
    (by rw [h_i256_sub_a2_22, bv64_add_off _ 24 _ rfl]; exact hy.acc24.1)
    (by rw [h_i256_sub_a2_22, bv64_add_off _ 24 _ rfl]; exact hy.acc24.2 false)
    with ⟨s_i256_sub_23, hr_i256_sub_23, hpc_i256_sub_23, hm_i256_sub_23, hrd_i256_sub_23, hfr_i256_sub_23⟩
  have hval_i256_sub_23 : s_i256_sub_23.getReg .x6 = y3 := by rw [hrd_i256_sub_23 (by decide), h_i256_sub_a2_22, bv64_add_off _ 24 _ rfl, getMem_of_mem_eq hm_i256_sub_22, hmo_i256_sub_21 _ (by simpa using hne_limb 2 3 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_sub_20, getMem_of_mem_eq hm_i256_sub_19, getMem_of_mem_eq hm_i256_sub_18, getMem_of_mem_eq hm_i256_sub_17, getMem_of_mem_eq hm_i256_sub_16, getMem_of_mem_eq hm_i256_sub_15, getMem_of_mem_eq hm_i256_sub_14, hmo_i256_sub_13 _ (by simpa using hne_limb 1 3 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_sub_12, getMem_of_mem_eq hm_i256_sub_11, getMem_of_mem_eq hm_i256_sub_10, getMem_of_mem_eq hm_i256_sub_9, getMem_of_mem_eq hm_i256_sub_8, getMem_of_mem_eq hm_i256_sub_7, getMem_of_mem_eq hm_i256_sub_6, hmo_i256_sub_5 _ (by simpa using hne_limb 0 3 (by omega) (by omega) y hy_lt haly), getMem_of_mem_eq hm_i256_sub_4, getMem_of_mem_eq hm_i256_sub_3, getMem_of_mem_eq hm_i256_sub_2, getMem_of_mem_eq hm_i256_sub_1]
  have hrun_i256_sub_23 := RunsWithin.thenDo hrun_i256_sub_22 hr_i256_sub_23
  have hp_i256_sub_23 := hp_i256_sub_22.step hfr_i256_sub_23 (by decide)
  have h_i256_sub_t0_23 : s_i256_sub_23.getReg .x5 = x3 := by rw [hfr_i256_sub_23 .x5 (by decide), hval_i256_sub_22]
  rcases step_sub (regions := regions) (Prog.f_316 s_i256_sub_23 hpc_i256_sub_23) hpc_i256_sub_23 with ⟨s_i256_sub_24, hr_i256_sub_24, hpc_i256_sub_24, hm_i256_sub_24, hrd_i256_sub_24, hfr_i256_sub_24⟩
  let w_i256_sub_24 : Word := (x3 - y3)
  have hval_i256_sub_24 : s_i256_sub_24.getReg .x7 = w_i256_sub_24 := by rw [hrd_i256_sub_24 (by decide), h_i256_sub_t0_23, hval_i256_sub_23]
  have hrun_i256_sub_24 := RunsWithin.thenDo hrun_i256_sub_23 hr_i256_sub_24
  have hp_i256_sub_24 := hp_i256_sub_23.step hfr_i256_sub_24 (by decide)
  have h_i256_sub_t3_24 : s_i256_sub_24.getReg .x28 = w_i256_sub_20 := by rw [hfr_i256_sub_24 .x28 (by decide), hfr_i256_sub_23 .x28 (by decide), hfr_i256_sub_22 .x28 (by decide), hfr_i256_sub_21 .x28, hval_i256_sub_20]
  rcases step_sub (regions := regions) (Prog.f_317 s_i256_sub_24 hpc_i256_sub_24) hpc_i256_sub_24 with ⟨s_i256_sub_25, hr_i256_sub_25, hpc_i256_sub_25, hm_i256_sub_25, hrd_i256_sub_25, hfr_i256_sub_25⟩
  let w_i256_sub_25 : Word := (w_i256_sub_24 - w_i256_sub_20)
  have hval_i256_sub_25 : s_i256_sub_25.getReg .x7 = w_i256_sub_25 := by rw [hrd_i256_sub_25 (by decide), hval_i256_sub_24, h_i256_sub_t3_24]
  have hrun_i256_sub_25 := RunsWithin.thenDo hrun_i256_sub_24 hr_i256_sub_25
  have hp_i256_sub_25 := hp_i256_sub_24.step hfr_i256_sub_25 (by decide)
  have h_i256_sub_a0_25 : s_i256_sub_25.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_i256_sub_25 .x10 (by decide), hfr_i256_sub_24 .x10 (by decide), hfr_i256_sub_23 .x10 (by decide), hfr_i256_sub_22 .x10 (by decide), hfr_i256_sub_21 .x10, h_i256_sub_a0_20]
  rcases step_sd (Prog.f_318 s_i256_sub_25 hpc_i256_sub_25) hpc_i256_sub_25
    (by rw [h_i256_sub_a0_25, bv64_add_off _ 24 _ rfl]; exact hdst.acc24.1)
    (by rw [h_i256_sub_a0_25, bv64_add_off _ 24 _ rfl]; exact hdst.acc24.2 true)
    with ⟨s_i256_sub_26, hr_i256_sub_26, hpc_i256_sub_26, hms_i256_sub_26, hmo_i256_sub_26, hfr_i256_sub_26⟩
  have hrun_i256_sub_26 := RunsWithin.thenDo hrun_i256_sub_25 hr_i256_sub_26
  have hp_i256_sub_26 := hp_i256_sub_25.of_all hfr_i256_sub_26
  rw [h_i256_sub_a0_25, bv64_add_off _ 24 _ rfl, hval_i256_sub_25] at hms_i256_sub_26
  rw [h_i256_sub_a0_25, bv64_add_off _ 24 _ rfl] at hmo_i256_sub_26
  have h_i256_sub_ra_26 : s_i256_sub_26.getReg .x1 = pcOf retIdx := by rw [hfr_i256_sub_26 .x1, hfr_i256_sub_25 .x1 (by decide), hfr_i256_sub_24 .x1 (by decide), hfr_i256_sub_23 .x1 (by decide), hfr_i256_sub_22 .x1 (by decide), hfr_i256_sub_21 .x1, hfr_i256_sub_20 .x1 (by decide), hfr_i256_sub_19 .x1 (by decide), hfr_i256_sub_18 .x1 (by decide), hfr_i256_sub_17 .x1 (by decide), hfr_i256_sub_16 .x1 (by decide), hfr_i256_sub_15 .x1 (by decide), hfr_i256_sub_14 .x1 (by decide), hfr_i256_sub_13 .x1, hfr_i256_sub_12 .x1 (by decide), hfr_i256_sub_11 .x1 (by decide), hfr_i256_sub_10 .x1 (by decide), hfr_i256_sub_9 .x1 (by decide), hfr_i256_sub_8 .x1 (by decide), hfr_i256_sub_7 .x1 (by decide), hfr_i256_sub_6 .x1 (by decide), hfr_i256_sub_5 .x1, hfr_i256_sub_4 .x1 (by decide), hfr_i256_sub_3 .x1 (by decide), hfr_i256_sub_2 .x1 (by decide), hfr_i256_sub_1 .x1 (by decide), hra]
  rcases step_jalr_ret (regions := regions) (Prog.f_319 s_i256_sub_26 hpc_i256_sub_26) hpc_i256_sub_26 h_i256_sub_ra_26 hret with ⟨s_i256_sub_27, hr_i256_sub_27, hpc_i256_sub_27, hm_i256_sub_27, hfr_i256_sub_27⟩
  have hrun_i256_sub_27 := RunsWithin.thenDo hrun_i256_sub_26 hr_i256_sub_27
  have hp_i256_sub_27 := hp_i256_sub_26.of_all hfr_i256_sub_27
  have hm_out : MemEqOutside s s_i256_sub_27 dst (dst + 32) := (((((((((((((((((((((((((((memEqOutside_of_mem_eq hm_i256_sub_1).trans (memEqOutside_of_mem_eq hm_i256_sub_2)).trans (memEqOutside_of_mem_eq hm_i256_sub_3)).trans (memEqOutside_of_mem_eq hm_i256_sub_4)).trans (memEqOutside_of_store hmo_i256_sub_5 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_i256_sub_6)).trans (memEqOutside_of_mem_eq hm_i256_sub_7)).trans (memEqOutside_of_mem_eq hm_i256_sub_8)).trans (memEqOutside_of_mem_eq hm_i256_sub_9)).trans (memEqOutside_of_mem_eq hm_i256_sub_10)).trans (memEqOutside_of_mem_eq hm_i256_sub_11)).trans (memEqOutside_of_mem_eq hm_i256_sub_12)).trans (memEqOutside_of_store hmo_i256_sub_13 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_i256_sub_14)).trans (memEqOutside_of_mem_eq hm_i256_sub_15)).trans (memEqOutside_of_mem_eq hm_i256_sub_16)).trans (memEqOutside_of_mem_eq hm_i256_sub_17)).trans (memEqOutside_of_mem_eq hm_i256_sub_18)).trans (memEqOutside_of_mem_eq hm_i256_sub_19)).trans (memEqOutside_of_mem_eq hm_i256_sub_20)).trans (memEqOutside_of_store hmo_i256_sub_21 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_i256_sub_22)).trans (memEqOutside_of_mem_eq hm_i256_sub_23)).trans (memEqOutside_of_mem_eq hm_i256_sub_24)).trans (memEqOutside_of_mem_eq hm_i256_sub_25)).trans (memEqOutside_of_store hmo_i256_sub_26 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_i256_sub_27))
  have hl0 : s_i256_sub_27.getMem (BitVec.ofNat 64 dst) = w_i256_sub_3 := by rw [getMem_of_mem_eq hm_i256_sub_27, hmo_i256_sub_26 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_sub_25, getMem_of_mem_eq hm_i256_sub_24, getMem_of_mem_eq hm_i256_sub_23, getMem_of_mem_eq hm_i256_sub_22, hmo_i256_sub_21 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_sub_20, getMem_of_mem_eq hm_i256_sub_19, getMem_of_mem_eq hm_i256_sub_18, getMem_of_mem_eq hm_i256_sub_17, getMem_of_mem_eq hm_i256_sub_16, getMem_of_mem_eq hm_i256_sub_15, getMem_of_mem_eq hm_i256_sub_14, hmo_i256_sub_13 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_sub_12, getMem_of_mem_eq hm_i256_sub_11, getMem_of_mem_eq hm_i256_sub_10, getMem_of_mem_eq hm_i256_sub_9, getMem_of_mem_eq hm_i256_sub_8, getMem_of_mem_eq hm_i256_sub_7, getMem_of_mem_eq hm_i256_sub_6, hms_i256_sub_5]
  have hl1 : s_i256_sub_27.getMem (BitVec.ofNat 64 (dst + 8)) = w_i256_sub_11 := by rw [getMem_of_mem_eq hm_i256_sub_27, hmo_i256_sub_26 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_sub_25, getMem_of_mem_eq hm_i256_sub_24, getMem_of_mem_eq hm_i256_sub_23, getMem_of_mem_eq hm_i256_sub_22, hmo_i256_sub_21 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_sub_20, getMem_of_mem_eq hm_i256_sub_19, getMem_of_mem_eq hm_i256_sub_18, getMem_of_mem_eq hm_i256_sub_17, getMem_of_mem_eq hm_i256_sub_16, getMem_of_mem_eq hm_i256_sub_15, getMem_of_mem_eq hm_i256_sub_14, hms_i256_sub_13]
  have hl2 : s_i256_sub_27.getMem (BitVec.ofNat 64 (dst + 16)) = w_i256_sub_19 := by rw [getMem_of_mem_eq hm_i256_sub_27, hmo_i256_sub_26 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_i256_sub_25, getMem_of_mem_eq hm_i256_sub_24, getMem_of_mem_eq hm_i256_sub_23, getMem_of_mem_eq hm_i256_sub_22, hms_i256_sub_21]
  have hl3 : s_i256_sub_27.getMem (BitVec.ofNat 64 (dst + 24)) = w_i256_sub_25 := by rw [getMem_of_mem_eq hm_i256_sub_27, hms_i256_sub_26]
  have hb0_01 : w_i256_sub_4 = 0#64 ∨ w_i256_sub_4 = 1#64 := by dsimp [w_i256_sub_4]; split_ifs <;> simp
  have hb1_eq : w_i256_sub_12 = w_i256_sub_9 + w_i256_sub_10 := by
    have hnb := sub_borrow_not_both x1 y1 w_i256_sub_4 hb0_01
    exact bv_or_eq_add_of_carry (by dsimp [w_i256_sub_9]; split_ifs <;> simp) (by dsimp [w_i256_sub_10]; split_ifs <;> simp) hnb
  have hb1_01 : w_i256_sub_12 = 0#64 ∨ w_i256_sub_12 = 1#64 := by
    rw [hb1_eq]
    exact bv_add_01_of_not_both (by dsimp [w_i256_sub_9]; split_ifs <;> simp) (by dsimp [w_i256_sub_10]; split_ifs <;> simp) (sub_borrow_not_both x1 y1 w_i256_sub_4 hb0_01)
  have hb2_eq : w_i256_sub_20 = w_i256_sub_17 + w_i256_sub_18 := by
    have hnb := sub_borrow_not_both x2 y2 w_i256_sub_12 hb1_01
    exact bv_or_eq_add_of_carry (by dsimp [w_i256_sub_17]; split_ifs <;> simp) (by dsimp [w_i256_sub_18]; split_ifs <;> simp) hnb
  have hval : read256Bv s_i256_sub_27 dst = read256Bv s x - read256Bv s y := by
    rw [read256Bv_eq_pack4Bv, read256Bv_eq_pack4Bv, read256Bv_eq_pack4Bv, hl0, hl1, hl2, hl3]
    have hspec := limb4_sub_spec x0 x1 x2 x3 y0 y1 y2 y3
    dsimp only at hspec
    rw [show w_i256_sub_25 = (x3 - y3) - w_i256_sub_20 from rfl, hb2_eq]
    rw [show w_i256_sub_19 = (x2 - y2) - w_i256_sub_12 from rfl,
        show w_i256_sub_18 = (if BitVec.ult (x2 - y2) w_i256_sub_12 then 1#64 else 0#64) from rfl,
        hb1_eq]
    exact hspec
  exact ⟨s_i256_sub_27, RunsWithin.mono hrun_i256_sub_27 (by decide), hpc_i256_sub_27, hval, hm_out, hp_i256_sub_27⟩
/-! ## 4. `i256_lt`: Signed 256-Bit Comparison -/

private theorem pack4_signed_lt_iff (x0 x1 x2 x3 y0 y1 y2 y3 : Word) :
    (BitVec.ofNat 256 (pack4 x0 x1 x2 x3)).toInt < (BitVec.ofNat 256 (pack4 y0 y1 y2 y3)).toInt ↔
      (x3 ≠ y3 ∧ BitVec.slt x3 y3 = true) ∨
      (x3 = y3 ∧ x2 ≠ y2 ∧ BitVec.ult x2 y2 = true) ∨
      (x3 = y3 ∧ x2 = y2 ∧ x1 ≠ y1 ∧ BitVec.ult x1 y1 = true) ∨
      (x3 = y3 ∧ x2 = y2 ∧ x1 = y1 ∧ x0 ≠ y0 ∧ BitVec.ult x0 y0 = true) := by
  have hx := pack4_lt x0 x1 x2 x3; have hy := pack4_lt y0 y1 y2 y3
  have hx0 := x0.isLt; have hx1 := x1.isLt; have hx2 := x2.isLt; have hx3 := x3.isLt
  have hy0 := y0.isLt; have hy1 := y1.isLt; have hy2 := y2.isLt; have hy3 := y3.isLt
  have hti : ∀ w0 w1 w2 w3 : Word,
      (BitVec.ofNat 256 (pack4 w0 w1 w2 w3)).toInt =
      (w0.toNat : Int) + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toInt := fun w0 w1 w2 w3 => by
    have hp := pack4_lt w0 w1 w2 w3
    have hw0 := w0.isLt; have hw1 := w1.isLt; have hw2 := w2.isLt; have hw3 := w3.isLt
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    rw [BitVec.toInt_eq_toNat_cond]
    unfold pack4
    split_ifs <;> omega
  rw [hti x0 x1 x2 x3, hti y0 y1 y2 y3]
  have hslt : BitVec.slt x3 y3 = true ↔ x3.toInt < y3.toInt := by simp [BitVec.slt]
  have hult2 : BitVec.ult x2 y2 = true ↔ x2.toNat < y2.toNat := by simp [BitVec.ult]
  have hult1 : BitVec.ult x1 y1 = true ↔ x1.toNat < y1.toNat := by simp [BitVec.ult]
  have hult0 : BitVec.ult x0 y0 = true ↔ x0.toNat < y0.toNat := by simp [BitVec.ult]
  have hne3 : x3 ≠ y3 ↔ x3.toInt ≠ y3.toInt := ⟨fun h he => h (BitVec.eq_of_toInt_eq he), fun h he => h (by rw [he])⟩
  have hne2 : x2 ≠ y2 ↔ x2.toNat ≠ y2.toNat := ⟨fun h he => h (BitVec.eq_of_toNat_eq he), fun h he => h (by rw [he])⟩
  have hne1 : x1 ≠ y1 ↔ x1.toNat ≠ y1.toNat := ⟨fun h he => h (BitVec.eq_of_toNat_eq he), fun h he => h (by rw [he])⟩
  have hne0 : x0 ≠ y0 ↔ x0.toNat ≠ y0.toNat := ⟨fun h he => h (BitVec.eq_of_toNat_eq he), fun h he => h (by rw [he])⟩
  have heq3 : x3 = y3 ↔ x3.toInt = y3.toInt := ⟨fun h => by rw [h], BitVec.eq_of_toInt_eq⟩
  have heq2 : x2 = y2 ↔ x2.toNat = y2.toNat := ⟨fun h => by rw [h], BitVec.eq_of_toNat_eq⟩
  have heq1 : x1 = y1 ↔ x1.toNat = y1.toNat := ⟨fun h => by rw [h], BitVec.eq_of_toNat_eq⟩
  rw [hslt, hult2, hult1, hult0, hne3, hne2, hne1, hne0, heq3, heq2, heq1]
  omega

theorem spec_i256_lt (regions : MemoryRegions) (s : State) (x y retIdx : Nat)
    (hpc : s.pc = pcOf 320)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hx : ScratchSlot regions x) (hy : ScratchSlot regions y) :
    ∃ s', RunsWithin regions Prog.image s s' 30 ∧
      s'.pc = pcOf retIdx ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = (if read256Int s x < read256Int s y then 1#64 else 0#64) ∧
      PreservesCalleeSaved s s' := by
  let x0 := s.getMem (BitVec.ofNat 64 x)
  let x1 := s.getMem (BitVec.ofNat 64 (x + 8))
  let x2 := s.getMem (BitVec.ofNat 64 (x + 16))
  let x3 := s.getMem (BitVec.ofNat 64 (x + 24))
  let y0 := s.getMem (BitVec.ofNat 64 y)
  let y1 := s.getMem (BitVec.ofNat 64 (y + 8))
  let y2 := s.getMem (BitVec.ofNat 64 (y + 16))
  let y3 := s.getMem (BitVec.ofNat 64 (y + 24))
  have hiff := pack4_signed_lt_iff x0 x1 x2 x3 y0 y1 y2 y3
  have hlt_eq : (read256Int s x < read256Int s y) ↔ _ := hiff
  rcases step_ld (Prog.f_320 s hpc) hpc
    (by rw [ha0, bv64_add_off x 24 _ rfl]; exact hx.acc24.1)
    (by rw [ha0, bv64_add_off x 24 _ rfl]; exact hx.acc24.2 false) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hx3_r : s1.getReg .x5 = x3 := by rw [ha0, bv64_add_off x 24 _ rfl] at hrd1; exact hrd1 (by decide)
  have ha1_1 : s1.getReg .x11 = BitVec.ofNat 64 y := by rw [hfr1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_321 s1 hpc1) hpc1
    (by rw [ha1_1, bv64_add_off y 24 _ rfl]; exact hy.acc24.1)
    (by rw [ha1_1, bv64_add_off y 24 _ rfl]; exact hy.acc24.2 false) with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hm2' : s2.mem = s.mem := hm2.trans hm1
  have hx3_2 : s2.getReg .x5 = x3 := by rw [hfr2 .x5 (by decide), hx3_r]
  have hy3_2 : s2.getReg .x6 = y3 := by
    rw [ha1_1, bv64_add_off y 24 _ rfl] at hrd2; rw [hrd2 (by decide), getMem_of_mem_eq hm1]
  have hp2 : PreservesCalleeSaved s s2 :=
    ((PreservesCalleeSaved.refl s).step hfr1 (by decide)).step hfr2 (by decide)
  by_cases h3 : x3 = y3
  · rcases step_beq_true (regions := regions) (Prog.f_322 s2 hpc2) hpc2
      (by rw [hx3_2, hy3_2, h3]) (target := 325) (by decide) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
    rcases step_addi (regions := regions) (Prog.f_325 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    rcases step_addi (regions := regions) (Prog.f_326 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    rcases step_addi (regions := regions) (Prog.f_327 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    have hm6' : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2')))
    have hp6 : PreservesCalleeSaved s s6 :=
      ((((hp2.of_all hfr3).step hfr4 (by decide)).step hfr5 (by decide)).step hfr6 (by decide))
    have ha0_6 : s6.getReg .x10 = BitVec.ofNat 64 (x + 16) := by
      rw [hfr6 .x10 (by decide), hrd5 (by decide), hfr4 .x10 (by decide), hfr3 .x10, hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0]
      exact bv64_add_off x 16 _ rfl
    have ha1_6 : s6.getReg .x11 = BitVec.ofNat 64 (y + 16) := by
      rw [hrd6 (by decide), hfr5 .x11 (by decide), hfr4 .x11 (by decide), hfr3 .x11, hfr2 .x11 (by decide), ha1_1]
      exact bv64_add_off y 16 _ rfl
    have ht2_6 : s6.getReg .x7 = 3#64 := by
      rw [hfr6 .x7 (by decide), hfr5 .x7 (by decide), hrd4 (by decide), getReg_x0]; rfl
    have hrun6 : RunsWithin regions Prog.image s s6 6 :=
      (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6)
    -- Limb 2
    rcases step_ld (Prog.f_328 s6 hpc6) hpc6
      (by rw [ha0_6, bv64_add_zero]; exact hx.acc16.1)
      (by rw [ha0_6, bv64_add_zero]; exact hx.acc16.2 false) with ⟨a1, hra1, hpca1, hma1, hrda1, hfra1⟩
    have ha1_a1 : a1.getReg .x11 = BitVec.ofNat 64 (y + 16) := by rw [hfra1 .x11 (by decide), ha1_6]
    rcases step_ld (Prog.f_329 a1 hpca1) hpca1
      (by rw [ha1_a1, bv64_add_zero]; exact hy.acc16.1)
      (by rw [ha1_a1, bv64_add_zero]; exact hy.acc16.2 false) with ⟨a2, hra2, hpca2, hma2, hrda2, hfra2⟩
    have hma2' : a2.mem = s.mem := hma2.trans (hma1.trans hm6')
    have hpa2 : PreservesCalleeSaved s a2 := (hp6.step hfra1 (by decide)).step hfra2 (by decide)
    have hx2_a2 : a2.getReg .x5 = x2 := by
      rw [hfra2 .x5 (by decide)]; rw [ha0_6, bv64_add_zero] at hrda1; rw [hrda1 (by decide), getMem_of_mem_eq hm6']
    have hy2_a2 : a2.getReg .x6 = y2 := by
      rw [ha1_a1, bv64_add_zero] at hrda2; rw [hrda2 (by decide), getMem_of_mem_eq (hma1.trans hm6')]
    by_cases h2 : x2 = y2
    · rcases step_bne_false (regions := regions) (Prog.f_330 a2 hpca2) hpca2 (by rw [hx2_a2, hy2_a2, h2]) with ⟨a3, hra3, hpca3, hma3, hfra3⟩
      rcases step_addi (regions := regions) (Prog.f_331 a3 hpca3) hpca3 with ⟨a4, hra4, hpca4, hma4, hrda4, hfra4⟩
      rcases step_addi (regions := regions) (Prog.f_332 a4 hpca4) hpca4 with ⟨a5, hra5, hpca5, hma5, hrda5, hfra5⟩
      rcases step_addi (regions := regions) (Prog.f_333 a5 hpca5) hpca5 with ⟨a6, hra6, hpca6, hma6, hrda6, hfra6⟩
      have ht2_a6 : a6.getReg .x7 = 2#64 := by
        rw [hrda6 (by decide), hfra5 .x7 (by decide), hfra4 .x7 (by decide), hfra3 .x7, hfra2 .x7 (by decide), hfra1 .x7 (by decide), ht2_6]; rfl
      rcases step_bne_true (regions := regions) (Prog.f_334 a6 hpca6) hpca6
        (by rw [ht2_a6, getReg_x0]; decide) (target := 328) (by decide) with ⟨a7, hra7, hpca7, hma7, hfra7⟩
      have hma7' : a7.mem = s.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans hma2'))))
      have hpa7 : PreservesCalleeSaved s a7 :=
        ((((hpa2.of_all hfra3).step hfra4 (by decide)).step hfra5 (by decide)).step hfra6 (by decide)).of_all hfra7
      have ha0_a7 : a7.getReg .x10 = BitVec.ofNat 64 (x + 8) := by
        rw [hfra7 .x10, hfra6 .x10 (by decide), hfra5 .x10 (by decide), hrda4 (by decide), hfra3 .x10, hfra2 .x10 (by decide), hfra1 .x10 (by decide), ha0_6]
        exact bv64_add_neg8 (x + 8)
      have ha1_a7 : a7.getReg .x11 = BitVec.ofNat 64 (y + 8) := by
        rw [hfra7 .x11, hfra6 .x11 (by decide), hrda5 (by decide), hfra4 .x11 (by decide), hfra3 .x11, hfra2 .x11 (by decide), ha1_a1]
        exact bv64_add_neg8 (y + 8)
      have hrun_a7 : RunsWithin regions Prog.image s a7 13 :=
        (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun6 hra1) hra2) hra3) hra4) hra5) hra6) hra7)
      -- Limb 1
      rcases step_ld (Prog.f_328 a7 hpca7) hpca7
        (by rw [ha0_a7, bv64_add_zero]; exact hx.acc8.1)
        (by rw [ha0_a7, bv64_add_zero]; exact hx.acc8.2 false) with ⟨b1, hrb1, hpcb1, hmb1, hrdb1, hfrb1⟩
      have ha1_b1 : b1.getReg .x11 = BitVec.ofNat 64 (y + 8) := by rw [hfrb1 .x11 (by decide), ha1_a7]
      rcases step_ld (Prog.f_329 b1 hpcb1) hpcb1
        (by rw [ha1_b1, bv64_add_zero]; exact hy.acc8.1)
        (by rw [ha1_b1, bv64_add_zero]; exact hy.acc8.2 false) with ⟨b2, hrb2, hpcb2, hmb2, hrdb2, hfrb2⟩
      have hmb2' : b2.mem = s.mem := hmb2.trans (hmb1.trans hma7')
      have hpb2 : PreservesCalleeSaved s b2 := (hpa7.step hfrb1 (by decide)).step hfrb2 (by decide)
      have hx1_b2 : b2.getReg .x5 = x1 := by
        rw [hfrb2 .x5 (by decide)]; rw [ha0_a7, bv64_add_zero] at hrdb1; rw [hrdb1 (by decide), getMem_of_mem_eq hma7']
      have hy1_b2 : b2.getReg .x6 = y1 := by
        rw [ha1_b1, bv64_add_zero] at hrdb2; rw [hrdb2 (by decide), getMem_of_mem_eq (hmb1.trans hma7')]
      by_cases h1 : x1 = y1
      · rcases step_bne_false (regions := regions) (Prog.f_330 b2 hpcb2) hpcb2 (by rw [hx1_b2, hy1_b2, h1]) with ⟨b3, hrb3, hpcb3, hmb3, hfrb3⟩
        rcases step_addi (regions := regions) (Prog.f_331 b3 hpcb3) hpcb3 with ⟨b4, hrb4, hpcb4, hmb4, hrdb4, hfrb4⟩
        rcases step_addi (regions := regions) (Prog.f_332 b4 hpcb4) hpcb4 with ⟨b5, hrb5, hpcb5, hmb5, hrdb5, hfrb5⟩
        rcases step_addi (regions := regions) (Prog.f_333 b5 hpcb5) hpcb5 with ⟨b6, hrb6, hpcb6, hmb6, hrdb6, hfrb6⟩
        have ht2_b6 : b6.getReg .x7 = 1#64 := by
          rw [hrdb6 (by decide), hfrb5 .x7 (by decide), hfrb4 .x7 (by decide), hfrb3 .x7, hfrb2 .x7 (by decide), hfrb1 .x7 (by decide), hfra7 .x7, ht2_a6]; rfl
        rcases step_bne_true (regions := regions) (Prog.f_334 b6 hpcb6) hpcb6
          (by rw [ht2_b6, getReg_x0]; decide) (target := 328) (by decide) with ⟨b7, hrb7, hpcb7, hmb7, hfrb7⟩
        have hmb7' : b7.mem = s.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans hmb2'))))
        have hpb7 : PreservesCalleeSaved s b7 :=
          ((((hpb2.of_all hfrb3).step hfrb4 (by decide)).step hfrb5 (by decide)).step hfrb6 (by decide)).of_all hfrb7
        have ha0_b7 : b7.getReg .x10 = BitVec.ofNat 64 x := by
          rw [hfrb7 .x10, hfrb6 .x10 (by decide), hfrb5 .x10 (by decide), hrdb4 (by decide), hfrb3 .x10, hfrb2 .x10 (by decide), hfrb1 .x10 (by decide), ha0_a7]
          exact bv64_add_neg8 x
        have ha1_b7 : b7.getReg .x11 = BitVec.ofNat 64 y := by
          rw [hfrb7 .x11, hfrb6 .x11 (by decide), hrdb5 (by decide), hfrb4 .x11 (by decide), hfrb3 .x11, hfrb2 .x11 (by decide), ha1_b1]
          exact bv64_add_neg8 y
        have hrun_b7 : RunsWithin regions Prog.image s b7 20 :=
          (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_a7 hrb1) hrb2) hrb3) hrb4) hrb5) hrb6) hrb7)
        -- Limb 0
        rcases step_ld (Prog.f_328 b7 hpcb7) hpcb7
          (by rw [ha0_b7, bv64_add_zero]; exact hx.acc0.1)
          (by rw [ha0_b7, bv64_add_zero]; exact hx.acc0.2 false) with ⟨c1, hrc1, hpcc1, hmc1, hrdc1, hfrc1⟩
        have ha1_c1 : c1.getReg .x11 = BitVec.ofNat 64 y := by rw [hfrc1 .x11 (by decide), ha1_b7]
        rcases step_ld (Prog.f_329 c1 hpcc1) hpcc1
          (by rw [ha1_c1, bv64_add_zero]; exact hy.acc0.1)
          (by rw [ha1_c1, bv64_add_zero]; exact hy.acc0.2 false) with ⟨c2, hrc2, hpcc2, hmc2, hrdc2, hfrc2⟩
        have hmc2' : c2.mem = s.mem := hmc2.trans (hmc1.trans hmb7')
        have hpc2 : PreservesCalleeSaved s c2 := (hpb7.step hfrc1 (by decide)).step hfrc2 (by decide)
        have hx0_c2 : c2.getReg .x5 = x0 := by
          rw [hfrc2 .x5 (by decide)]; rw [ha0_b7, bv64_add_zero] at hrdc1; rw [hrdc1 (by decide), getMem_of_mem_eq hmb7']
        have hy0_c2 : c2.getReg .x6 = y0 := by
          rw [ha1_c1, bv64_add_zero] at hrdc2; rw [hrdc2 (by decide), getMem_of_mem_eq (hmc1.trans hmb7')]
        by_cases h0 : x0 = y0
        · rcases step_bne_false (regions := regions) (Prog.f_330 c2 hpcc2) hpcc2 (by rw [hx0_c2, hy0_c2, h0]) with ⟨c3, hrc3, hpcc3, hmc3, hfrc3⟩
          rcases step_addi (regions := regions) (Prog.f_331 c3 hpcc3) hpcc3 with ⟨c4, hrc4, hpcc4, hmc4, hrdc4, hfrc4⟩
          rcases step_addi (regions := regions) (Prog.f_332 c4 hpcc4) hpcc4 with ⟨c5, hrc5, hpcc5, hmc5, hrdc5, hfrc5⟩
          rcases step_addi (regions := regions) (Prog.f_333 c5 hpcc5) hpcc5 with ⟨c6, hrc6, hpcc6, hmc6, hrdc6, hfrc6⟩
          have ht2_c6 : c6.getReg .x7 = 0#64 := by
            rw [hrdc6 (by decide), hfrc5 .x7 (by decide), hfrc4 .x7 (by decide), hfrc3 .x7, hfrc2 .x7 (by decide), hfrc1 .x7 (by decide), hfrb7 .x7, ht2_b6]; rfl
          rcases step_bne_false (regions := regions) (Prog.f_334 c6 hpcc6) hpcc6 (by rw [ht2_c6, getReg_x0]) with ⟨c7, hrc7, hpcc7, hmc7, hfrc7⟩
          rcases step_addi (regions := regions) (Prog.f_335 c7 hpcc7) hpcc7 with ⟨c8, hrc8, hpcc8, hmc8, hrdc8, hfrc8⟩
          have hpc8 : PreservesCalleeSaved s c8 :=
            (((((hpc2.of_all hfrc3).step hfrc4 (by decide)).step hfrc5 (by decide)).step hfrc6 (by decide)).of_all hfrc7).step hfrc8 (by decide)
          rcases step_jalr_ret (regions := regions) (Prog.f_336 c8 hpcc8) hpcc8
            ((hpc8 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
          have hnot : ¬(read256Int s x < read256Int s y) := by rw [hlt_eq]; simp [h3, h2, h1, h0]
          exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_b7 hrc1) hrc2) hrc3) hrc4) hrc5) hrc6) hrc7) hrc8) hrf) (by omega),
            hpcf, hmf.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans hmc2')))))),
            by rw [hfrf .x10, hrdc8 (by decide), getReg_x0, if_neg hnot]; rfl, hpc8.of_all hfrf⟩
        · rcases step_bne_true (regions := regions) (Prog.f_330 c2 hpcc2) hpcc2
            (by rw [hx0_c2, hy0_c2]; exact h0) (target := 337) (by decide) with ⟨c3, hrc3, hpcc3, hmc3, hfrc3⟩
          rcases step_sltu (regions := regions) (Prog.f_337 c3 hpcc3) hpcc3 with ⟨c4, hrc4, hpcc4, hmc4, hrdc4, hfrc4⟩
          have hpc4 : PreservesCalleeSaved s c4 := (hpc2.of_all hfrc3).step hfrc4 (by decide)
          rcases step_jalr_ret (regions := regions) (Prog.f_338 c4 hpcc4) hpcc4
            ((hpc4 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
          have heq_cond : (read256Int s x < read256Int s y) ↔ (BitVec.ult x0 y0 = true) := by rw [hlt_eq]; simp [h3, h2, h1, h0]
          exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_b7 hrc1) hrc2) hrc3) hrc4) hrf) (by omega),
            hpcf, hmf.trans (hmc4.trans (hmc3.trans hmc2')),
            by rw [hfrf .x10, hrdc4 (by decide), hfrc3 .x5, hfrc3 .x6, hx0_c2, hy0_c2]; by_cases hlt : BitVec.ult x0 y0 = true <;> simp [heq_cond, hlt],
            hpc4.of_all hfrf⟩
      · rcases step_bne_true (regions := regions) (Prog.f_330 b2 hpcb2) hpcb2
          (by rw [hx1_b2, hy1_b2]; exact h1) (target := 337) (by decide) with ⟨b3, hrb3, hpcb3, hmb3, hfrb3⟩
        rcases step_sltu (regions := regions) (Prog.f_337 b3 hpcb3) hpcb3 with ⟨b4, hrb4, hpcb4, hmb4, hrdb4, hfrb4⟩
        have hpb4 : PreservesCalleeSaved s b4 := (hpb2.of_all hfrb3).step hfrb4 (by decide)
        rcases step_jalr_ret (regions := regions) (Prog.f_338 b4 hpcb4) hpcb4
          ((hpb4 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
        have heq_cond : (read256Int s x < read256Int s y) ↔ (BitVec.ult x1 y1 = true) := by rw [hlt_eq]; simp [h3, h2, h1]
        exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_a7 hrb1) hrb2) hrb3) hrb4) hrf) (by omega),
          hpcf, hmf.trans (hmb4.trans (hmb3.trans hmb2')),
          by rw [hfrf .x10, hrdb4 (by decide), hfrb3 .x5, hfrb3 .x6, hx1_b2, hy1_b2]; by_cases hlt : BitVec.ult x1 y1 = true <;> simp [heq_cond, hlt],
          hpb4.of_all hfrf⟩
    · rcases step_bne_true (regions := regions) (Prog.f_330 a2 hpca2) hpca2
        (by rw [hx2_a2, hy2_a2]; exact h2) (target := 337) (by decide) with ⟨a3, hra3, hpca3, hma3, hfra3⟩
      rcases step_sltu (regions := regions) (Prog.f_337 a3 hpca3) hpca3 with ⟨a4, hra4, hpca4, hma4, hrda4, hfra4⟩
      have hpa4 : PreservesCalleeSaved s a4 := (hpa2.of_all hfra3).step hfra4 (by decide)
      rcases step_jalr_ret (regions := regions) (Prog.f_338 a4 hpca4) hpca4
        ((hpa4 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
      have heq_cond : (read256Int s x < read256Int s y) ↔ (BitVec.ult x2 y2 = true) := by rw [hlt_eq]; simp [h3, h2]
      exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun6 hra1) hra2) hra3) hra4) hrf) (by omega),
        hpcf, hmf.trans (hma4.trans (hma3.trans hma2')),
        by rw [hfrf .x10, hrda4 (by decide), hfra3 .x5, hfra3 .x6, hx2_a2, hy2_a2]; by_cases hlt : BitVec.ult x2 y2 = true <;> simp [heq_cond, hlt],
        hpa4.of_all hfrf⟩
  · rcases step_beq_false (regions := regions) (Prog.f_322 s2 hpc2) hpc2 (by rw [hx3_2, hy3_2]; exact h3) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
    rcases step_slt (regions := regions) (Prog.f_323 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hp4 : PreservesCalleeSaved s s4 := (hp2.of_all hfr3).step hfr4 (by decide)
    rcases step_jalr_ret (regions := regions) (Prog.f_324 s4 hpc4) hpc4
      ((hp4 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
    have heq_cond : (read256Int s x < read256Int s y) ↔ (BitVec.slt x3 y3 = true) := by rw [hlt_eq]; simp [h3]
    exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hrf) (by omega),
      hpcf, hmf.trans (hm4.trans (hm3.trans hm2')),
      by rw [hfrf .x10, hrd4 (by decide), hfr3 .x5, hfr3 .x6, hx3_2, hy3_2]; by_cases hlt : BitVec.slt x3 y3 = true <;> simp [heq_cond, hlt],
      hp4.of_all hfrf⟩

/-! ## 5. `i256_mul`: Unrolled Register-Resident 256×256→256 Multiply (`74` cycles) -/

private theorem add_carry_nat_right (a b : Word) :
    (a + b).toNat + 2 ^ 64 * (if BitVec.ult (a + b) b then 1 else 0) = a.toNat + b.toNat := by
  have hcomm : a + b = b + a := BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, Nat.add_comm])
  rw [hcomm, Nat.add_comm a.toNat b.toNat]
  exact add_carry_nat b a

private theorem mulhu_le_max (a b : Word) : (rv64_mulhu a b).toNat ≤ 2 ^ 64 - 2 := by
  have h := mul_mulhu_nat a b
  have ha := a.isLt; have hb := b.isLt
  have hprod : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hbound : (2 ^ 64 - 1) * (2 ^ 64 - 1) < 2 ^ 64 * (2 ^ 64 - 1) := by decide
  omega

private theorem pack4Bv_mul_unrolled (x0 x1 x2 x3 y0 y1 y2 y3 : Word) :
    let c0 := x0 * y0
    let t4_0 := rv64_mulhu x0 y0
    let p01_lo := x0 * y1; let p01_hi := rv64_mulhu x0 y1
    let t4_1 := t4_0 + p01_lo
    let gp1 := if BitVec.ult t4_1 p01_lo then 1#64 else 0#64
    let t5_1 := (0#64 + p01_hi) + gp1
    let p10_lo := x1 * y0; let p10_hi := rv64_mulhu x1 y0
    let c1 := t4_1 + p10_lo
    let gp2 := if BitVec.ult c1 p10_lo then 1#64 else 0#64
    let t5_2 := t5_1 + p10_hi
    let tp1 := if BitVec.ult t5_2 p10_hi then 1#64 else 0#64
    let t5_3 := t5_2 + gp2
    let t4_2 := if BitVec.ult t5_3 gp2 then 1#64 else 0#64
    let t6_1 := tp1 + t4_2
    let p02_lo := x0 * y2; let p02_hi := rv64_mulhu x0 y2
    let t5_4 := t5_3 + p02_lo
    let gp3 := if BitVec.ult t5_4 p02_lo then 1#64 else 0#64
    let t6_2 := (t6_1 + p02_hi) + gp3
    let p11_lo := x1 * y1; let p11_hi := rv64_mulhu x1 y1
    let t5_5 := t5_4 + p11_lo
    let gp4 := if BitVec.ult t5_5 p11_lo then 1#64 else 0#64
    let t6_3 := (t6_2 + p11_hi) + gp4
    let p20_lo := x2 * y0; let p20_hi := rv64_mulhu x2 y0
    let c2 := t5_5 + p20_lo
    let gp5 := if BitVec.ult c2 p20_lo then 1#64 else 0#64
    let t6_4 := (t6_3 + p20_hi) + gp5
    let c3 := (((t6_4 + x0 * y3) + x1 * y2) + x2 * y1) + x3 * y0
    pack4Bv c0 c1 c2 c3 = pack4Bv x0 x1 x2 x3 * pack4Bv y0 y1 y2 y3 := by
  intro c0 t4_0 p01_lo p01_hi t4_1 gp1 t5_1 p10_lo p10_hi c1 gp2 t5_2 tp1 t5_3 t4_2 t6_1
        p02_lo p02_hi t5_4 gp3 t6_2 p11_lo p11_hi t5_5 gp4 t6_3 p20_lo p20_hi c2 gp5 t6_4 c3
  apply BitVec.eq_of_toNat_eq
  rw [pack4Bv_toNat, BitVec.toNat_mul, pack4Bv_toNat, pack4Bv_toNat]
  have hm00 := mul_mulhu_nat x0 y0
  have hm01 := mul_mulhu_nat x0 y1
  have hm10 := mul_mulhu_nat x1 y0
  have hm02 := mul_mulhu_nat x0 y2
  have hm11 := mul_mulhu_nat x1 y1
  have hm20 := mul_mulhu_nat x2 y0
  have ha1 := add_carry_nat_right t4_0 p01_lo
  have ha2 := add_carry_nat_right t4_1 p10_lo
  have ha3 := add_carry_nat_right t5_1 p10_hi
  have ha4 := add_carry_nat_right t5_2 gp2
  have ha5 := add_carry_nat_right t5_3 p02_lo
  have ha6 := add_carry_nat_right t5_4 p11_lo
  have ha7 := add_carry_nat_right t5_5 p20_lo
  have hgp1 : gp1.toNat = if BitVec.ult t4_1 p01_lo then 1 else 0 := by dsimp [gp1]; split_ifs <;> rfl
  have hgp2 : gp2.toNat = if BitVec.ult c1 p10_lo then 1 else 0 := by dsimp [gp2]; split_ifs <;> rfl
  have htp1 : tp1.toNat = if BitVec.ult t5_2 p10_hi then 1 else 0 := by dsimp [tp1]; split_ifs <;> rfl
  have ht42 : t4_2.toNat = if BitVec.ult t5_3 gp2 then 1 else 0 := by dsimp [t4_2]; split_ifs <;> rfl
  have hgp3 : gp3.toNat = if BitVec.ult t5_4 p02_lo then 1 else 0 := by dsimp [gp3]; split_ifs <;> rfl
  have hgp4 : gp4.toNat = if BitVec.ult t5_5 p11_lo then 1 else 0 := by dsimp [gp4]; split_ifs <;> rfl
  have hgp5 : gp5.toNat = if BitVec.ult c2 p20_lo then 1 else 0 := by dsimp [gp5]; split_ifs <;> rfl
  have ht51 : t5_1.toNat = p01_hi.toNat + gp1.toNat := by
    have hhi := mulhu_le_max x0 y1
    dsimp only [t5_1, p01_hi]; rw [BitVec.zero_add, BitVec.toNat_add, Nat.mod_eq_of_lt (by rw [hgp1]; split_ifs <;> omega)]
  have ht61 : t6_1.toNat = tp1.toNat + t4_2.toNat := by
    dsimp only [t6_1]; rw [BitVec.toNat_add, htp1, ht42]; split_ifs <;> decide
  -- Limb 3 mod 2^64 congruence:
  have hc3_mod : c3.toNat ≡
      (t6_1.toNat + p02_hi.toNat + gp3.toNat + p11_hi.toNat + gp4.toNat + p20_hi.toNat + gp5.toNat +
       x0.toNat * y3.toNat + x1.toNat * y2.toNat + x2.toNat * y1.toNat + x3.toNat * y0.toNat) [MOD 2 ^ 64] := by
    change c3.toNat % 2 ^ 64 = _ % 2 ^ 64
    dsimp only [c3, t6_4, t6_3, t6_2]
    simp only [BitVec.toNat_add, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.add_mod, Nat.mul_mod]
  -- Exact sum up to limb 3 + multiples of 2^256 (cast to Int for instant linear_combination!):
  set S3 := t6_1.toNat + p02_hi.toNat + gp3.toNat + p11_hi.toNat + gp4.toNat + p20_hi.toNat + gp5.toNat +
            x0.toNat * y3.toNat + x1.toNat * y2.toNat + x2.toNat * y1.toNat + x3.toNat * y0.toNat
  set Hi := x1.toNat * y3.toNat + x2.toNat * y2.toNat + x3.toNat * y1.toNat +
            2 ^ 64 * (x2.toNat * y3.toNat + x3.toNat * y2.toNat) + 2 ^ 128 * (x3.toNat * y3.toNat)
  have hmain : c0.toNat + 2 ^ 64 * c1.toNat + 2 ^ 128 * c2.toNat + 2 ^ 192 * S3 + 2 ^ 256 * Hi =
      pack4 x0 x1 x2 x3 * pack4 y0 y1 y2 y3 := by
    rw [← hgp1] at ha1; rw [← hgp2] at ha2; rw [← htp1] at ha3; rw [← ht42] at ha4
    rw [← hgp3] at ha5; rw [← hgp4] at ha6; rw [← hgp5] at ha7
    dsimp only [S3, Hi]; unfold pack4
    zify
    have hm00' : (c0.toNat : Int) + 2 ^ 64 * (t4_0.toNat : Int) = (x0.toNat : Int) * (y0.toNat : Int) := by exact_mod_cast hm00
    have hm01' : (p01_lo.toNat : Int) + 2 ^ 64 * (p01_hi.toNat : Int) = (x0.toNat : Int) * (y1.toNat : Int) := by exact_mod_cast hm01
    have hm10' : (p10_lo.toNat : Int) + 2 ^ 64 * (p10_hi.toNat : Int) = (x1.toNat : Int) * (y0.toNat : Int) := by exact_mod_cast hm10
    have hm02' : (p02_lo.toNat : Int) + 2 ^ 64 * (p02_hi.toNat : Int) = (x0.toNat : Int) * (y2.toNat : Int) := by exact_mod_cast hm02
    have hm11' : (p11_lo.toNat : Int) + 2 ^ 64 * (p11_hi.toNat : Int) = (x1.toNat : Int) * (y1.toNat : Int) := by exact_mod_cast hm11
    have hm20' : (p20_lo.toNat : Int) + 2 ^ 64 * (p20_hi.toNat : Int) = (x2.toNat : Int) * (y0.toNat : Int) := by exact_mod_cast hm20
    have ha1' : (t4_1.toNat : Int) + 2 ^ 64 * (gp1.toNat : Int) = (t4_0.toNat : Int) + (p01_lo.toNat : Int) := by exact_mod_cast ha1
    have ha2' : (c1.toNat : Int) + 2 ^ 64 * (gp2.toNat : Int) = (t4_1.toNat : Int) + (p10_lo.toNat : Int) := by exact_mod_cast ha2
    have ha3' : (t5_2.toNat : Int) + 2 ^ 64 * (tp1.toNat : Int) = (t5_1.toNat : Int) + (p10_hi.toNat : Int) := by exact_mod_cast ha3
    have ha4' : (t5_3.toNat : Int) + 2 ^ 64 * (t4_2.toNat : Int) = (t5_2.toNat : Int) + (gp2.toNat : Int) := by exact_mod_cast ha4
    have ha5' : (t5_4.toNat : Int) + 2 ^ 64 * (gp3.toNat : Int) = (t5_3.toNat : Int) + (p02_lo.toNat : Int) := by exact_mod_cast ha5
    have ha6' : (t5_5.toNat : Int) + 2 ^ 64 * (gp4.toNat : Int) = (t5_4.toNat : Int) + (p11_lo.toNat : Int) := by exact_mod_cast ha6
    have ha7' : (c2.toNat : Int) + 2 ^ 64 * (gp5.toNat : Int) = (t5_5.toNat : Int) + (p20_lo.toNat : Int) := by exact_mod_cast ha7
    have ht51' : (t5_1.toNat : Int) = (p01_hi.toNat : Int) + (gp1.toNat : Int) := by exact_mod_cast ht51
    have ht61' : (t6_1.toNat : Int) = (tp1.toNat : Int) + (t4_2.toNat : Int) := by exact_mod_cast ht61
    linear_combination hm00' + 2 ^ 64 * (hm01' + hm10' + ha1' + ha2') +
      2 ^ 128 * (hm02' + hm11' + hm20' + ha3' + ha4' + ha5' + ha6' + ha7' + ht51') +
      2 ^ 192 * ht61'
  have hmod256 : (pack4 c0 c1 c2 c3) % 2 ^ 256 = (pack4 x0 x1 x2 x3 * pack4 y0 y1 y2 y3) % 2 ^ 256 := by
    rw [← hmain, Nat.add_mul_mod_self_left]
    have hc3_lt : c3.toNat < 2 ^ 64 := c3.isLt
    have hS3_eq : c3.toNat = S3 % 2 ^ 64 := by
      have := hc3_mod; change c3.toNat % 2 ^ 64 = S3 % 2 ^ 64 at this
      rwa [Nat.mod_eq_of_lt hc3_lt] at this
    unfold pack4
    rw [hS3_eq]
    have h256 : (2 ^ 192 : Nat) * 2 ^ 64 = 2 ^ 256 := by decide
    have hS3_split : 2 ^ 192 * S3 = 2 ^ 192 * (S3 % 2 ^ 64) + 2 ^ 256 * (S3 / 2 ^ 64) := by
      calc 2 ^ 192 * S3 = 2 ^ 192 * (S3 % 2 ^ 64 + 2 ^ 64 * (S3 / 2 ^ 64)) := by rw [Nat.mod_add_div]
        _ = 2 ^ 192 * (S3 % 2 ^ 64) + 2 ^ 192 * 2 ^ 64 * (S3 / 2 ^ 64) := by rw [Nat.mul_add, Nat.mul_assoc]
        _ = 2 ^ 192 * (S3 % 2 ^ 64) + 2 ^ 256 * (S3 / 2 ^ 64) := by rw [h256]
    have hrew : c0.toNat + 2 ^ 64 * c1.toNat + 2 ^ 128 * c2.toNat + 2 ^ 192 * S3 =
        (c0.toNat + 2 ^ 64 * c1.toNat + 2 ^ 128 * c2.toNat + 2 ^ 192 * (S3 % 2 ^ 64)) +
        2 ^ 256 * (S3 / 2 ^ 64) := by rw [hS3_split]; omega
    rw [hrew, Nat.add_mul_mod_self_left]
  rwa [Nat.mod_eq_of_lt (pack4_lt c0 c1 c2 c3)] at hmod256

theorem spec_i256_mul (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 339)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (_hdisj_x : dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (_hdisj_y : dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 74 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s x * read256Bv s y ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  have hdst_lt := hdst.hlt
  let x0 := s.getMem (BitVec.ofNat 64 x)
  let x1 := s.getMem (BitVec.ofNat 64 (x + 8))
  let x2 := s.getMem (BitVec.ofNat 64 (x + 16))
  let x3 := s.getMem (BitVec.ofNat 64 (x + 24))
  let y0 := s.getMem (BitVec.ofNat 64 y)
  let y1 := s.getMem (BitVec.ofNat 64 (y + 8))
  let y2 := s.getMem (BitVec.ofNat 64 (y + 16))
  let y3 := s.getMem (BitVec.ofNat 64 (y + 24))
  rcases step_ld (Prog.f_339 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact hx.acc0.1)
    (by rw [ha1, bv64_add_zero]; exact hx.acc0.2 false)
    with ⟨s_mul_1, hr_mul_1, hpc_mul_1, hm_mul_1, hrd_mul_1, hfr_mul_1⟩
  have hval_mul_1 : s_mul_1.getReg .x5 = x0 := by rw [hrd_mul_1 (by decide), ha1, bv64_add_zero]
  have hp_mul_1 := (PreservesCalleeSaved.refl s).step hfr_mul_1 (by decide)
  have h_mul_a1_1 : s_mul_1.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_mul_1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_340 s_mul_1 hpc_mul_1) hpc_mul_1
    (by rw [h_mul_a1_1, bv64_add_off _ 8 _ rfl]; exact hx.acc8.1)
    (by rw [h_mul_a1_1, bv64_add_off _ 8 _ rfl]; exact hx.acc8.2 false)
    with ⟨s_mul_2, hr_mul_2, hpc_mul_2, hm_mul_2, hrd_mul_2, hfr_mul_2⟩
  have hval_mul_2 : s_mul_2.getReg .x6 = x1 := by rw [hrd_mul_2 (by decide), h_mul_a1_1, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq hm_mul_1]
  have hrun_mul_2 := RunsWithin.thenDo hr_mul_1 hr_mul_2
  have hmem_mul_2 : s_mul_2.mem = s.mem := hm_mul_2.trans hm_mul_1
  have hp_mul_2 := hp_mul_1.step hfr_mul_2 (by decide)
  have h_mul_a1_2 : s_mul_2.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_mul_2 .x11 (by decide), h_mul_a1_1]
  rcases step_ld (Prog.f_341 s_mul_2 hpc_mul_2) hpc_mul_2
    (by rw [h_mul_a1_2, bv64_add_off _ 16 _ rfl]; exact hx.acc16.1)
    (by rw [h_mul_a1_2, bv64_add_off _ 16 _ rfl]; exact hx.acc16.2 false)
    with ⟨s_mul_3, hr_mul_3, hpc_mul_3, hm_mul_3, hrd_mul_3, hfr_mul_3⟩
  have hval_mul_3 : s_mul_3.getReg .x7 = x2 := by rw [hrd_mul_3 (by decide), h_mul_a1_2, bv64_add_off _ 16 _ rfl, getMem_of_mem_eq hmem_mul_2]
  have hrun_mul_3 := RunsWithin.thenDo hrun_mul_2 hr_mul_3
  have hmem_mul_3 : s_mul_3.mem = s.mem := hm_mul_3.trans hmem_mul_2
  have hp_mul_3 := hp_mul_2.step hfr_mul_3 (by decide)
  have h_mul_a1_3 : s_mul_3.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_mul_3 .x11 (by decide), h_mul_a1_2]
  rcases step_ld (Prog.f_342 s_mul_3 hpc_mul_3) hpc_mul_3
    (by rw [h_mul_a1_3, bv64_add_off _ 24 _ rfl]; exact hx.acc24.1)
    (by rw [h_mul_a1_3, bv64_add_off _ 24 _ rfl]; exact hx.acc24.2 false)
    with ⟨s_mul_4, hr_mul_4, hpc_mul_4, hm_mul_4, hrd_mul_4, hfr_mul_4⟩
  have hval_mul_4 : s_mul_4.getReg .x28 = x3 := by rw [hrd_mul_4 (by decide), h_mul_a1_3, bv64_add_off _ 24 _ rfl, getMem_of_mem_eq hmem_mul_3]
  have hrun_mul_4 := RunsWithin.thenDo hrun_mul_3 hr_mul_4
  have hmem_mul_4 : s_mul_4.mem = s.mem := hm_mul_4.trans hmem_mul_3
  have hp_mul_4 := hp_mul_3.step hfr_mul_4 (by decide)
  have h_mul_a2_4 : s_mul_4.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_mul_4 .x12 (by decide), hfr_mul_3 .x12 (by decide), hfr_mul_2 .x12 (by decide), hfr_mul_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_343 s_mul_4 hpc_mul_4) hpc_mul_4
    (by rw [h_mul_a2_4, bv64_add_zero]; exact hy.acc0.1)
    (by rw [h_mul_a2_4, bv64_add_zero]; exact hy.acc0.2 false)
    with ⟨s_mul_5, hr_mul_5, hpc_mul_5, hm_mul_5, hrd_mul_5, hfr_mul_5⟩
  have hval_mul_5 : s_mul_5.getReg .x13 = y0 := by rw [hrd_mul_5 (by decide), h_mul_a2_4, bv64_add_zero, getMem_of_mem_eq hmem_mul_4]
  have hrun_mul_5 := RunsWithin.thenDo hrun_mul_4 hr_mul_5
  have hmem_mul_5 : s_mul_5.mem = s.mem := hm_mul_5.trans hmem_mul_4
  have hp_mul_5 := hp_mul_4.step hfr_mul_5 (by decide)
  have h_mul_a2_5 : s_mul_5.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_mul_5 .x12 (by decide), h_mul_a2_4]
  rcases step_ld (Prog.f_344 s_mul_5 hpc_mul_5) hpc_mul_5
    (by rw [h_mul_a2_5, bv64_add_off _ 8 _ rfl]; exact hy.acc8.1)
    (by rw [h_mul_a2_5, bv64_add_off _ 8 _ rfl]; exact hy.acc8.2 false)
    with ⟨s_mul_6, hr_mul_6, hpc_mul_6, hm_mul_6, hrd_mul_6, hfr_mul_6⟩
  have hval_mul_6 : s_mul_6.getReg .x14 = y1 := by rw [hrd_mul_6 (by decide), h_mul_a2_5, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq hmem_mul_5]
  have hrun_mul_6 := RunsWithin.thenDo hrun_mul_5 hr_mul_6
  have hmem_mul_6 : s_mul_6.mem = s.mem := hm_mul_6.trans hmem_mul_5
  have hp_mul_6 := hp_mul_5.step hfr_mul_6 (by decide)
  have h_mul_a2_6 : s_mul_6.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_mul_6 .x12 (by decide), h_mul_a2_5]
  rcases step_ld (Prog.f_345 s_mul_6 hpc_mul_6) hpc_mul_6
    (by rw [h_mul_a2_6, bv64_add_off _ 16 _ rfl]; exact hy.acc16.1)
    (by rw [h_mul_a2_6, bv64_add_off _ 16 _ rfl]; exact hy.acc16.2 false)
    with ⟨s_mul_7, hr_mul_7, hpc_mul_7, hm_mul_7, hrd_mul_7, hfr_mul_7⟩
  have hval_mul_7 : s_mul_7.getReg .x15 = y2 := by rw [hrd_mul_7 (by decide), h_mul_a2_6, bv64_add_off _ 16 _ rfl, getMem_of_mem_eq hmem_mul_6]
  have hrun_mul_7 := RunsWithin.thenDo hrun_mul_6 hr_mul_7
  have hmem_mul_7 : s_mul_7.mem = s.mem := hm_mul_7.trans hmem_mul_6
  have hp_mul_7 := hp_mul_6.step hfr_mul_7 (by decide)
  have h_mul_a2_7 : s_mul_7.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_mul_7 .x12 (by decide), h_mul_a2_6]
  rcases step_ld (Prog.f_346 s_mul_7 hpc_mul_7) hpc_mul_7
    (by rw [h_mul_a2_7, bv64_add_off _ 24 _ rfl]; exact hy.acc24.1)
    (by rw [h_mul_a2_7, bv64_add_off _ 24 _ rfl]; exact hy.acc24.2 false)
    with ⟨s_mul_8, hr_mul_8, hpc_mul_8, hm_mul_8, hrd_mul_8, hfr_mul_8⟩
  have hval_mul_8 : s_mul_8.getReg .x16 = y3 := by rw [hrd_mul_8 (by decide), h_mul_a2_7, bv64_add_off _ 24 _ rfl, getMem_of_mem_eq hmem_mul_7]
  have hrun_mul_8 := RunsWithin.thenDo hrun_mul_7 hr_mul_8
  have hmem_mul_8 : s_mul_8.mem = s.mem := hm_mul_8.trans hmem_mul_7
  have hp_mul_8 := hp_mul_7.step hfr_mul_8 (by decide)
  have h_mul_t0_8 : s_mul_8.getReg .x5 = x0 := by rw [hfr_mul_8 .x5 (by decide), hfr_mul_7 .x5 (by decide), hfr_mul_6 .x5 (by decide), hfr_mul_5 .x5 (by decide), hfr_mul_4 .x5 (by decide), hfr_mul_3 .x5 (by decide), hfr_mul_2 .x5 (by decide), hval_mul_1]
  have h_mul_a3_8 : s_mul_8.getReg .x13 = y0 := by rw [hfr_mul_8 .x13 (by decide), hfr_mul_7 .x13 (by decide), hfr_mul_6 .x13 (by decide), hval_mul_5]
  rcases step_mul (regions := regions) (Prog.f_347 s_mul_8 hpc_mul_8) hpc_mul_8 with ⟨s_mul_9, hr_mul_9, hpc_mul_9, hm_mul_9, hrd_mul_9, hfr_mul_9⟩
  let w_mul_9 : Word := (x0 * y0)
  have hval_mul_9 : s_mul_9.getReg .x17 = w_mul_9 := by rw [hrd_mul_9 (by decide), h_mul_t0_8, h_mul_a3_8]
  have hrun_mul_9 := RunsWithin.thenDo hrun_mul_8 hr_mul_9
  have hmem_mul_9 : s_mul_9.mem = s.mem := hm_mul_9.trans hmem_mul_8
  have hp_mul_9 := hp_mul_8.step hfr_mul_9 (by decide)
  have h_mul_a0_9 : s_mul_9.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_mul_9 .x10 (by decide), hfr_mul_8 .x10 (by decide), hfr_mul_7 .x10 (by decide), hfr_mul_6 .x10 (by decide), hfr_mul_5 .x10 (by decide), hfr_mul_4 .x10 (by decide), hfr_mul_3 .x10 (by decide), hfr_mul_2 .x10 (by decide), hfr_mul_1 .x10 (by decide), ha0]
  rcases step_sd (Prog.f_348 s_mul_9 hpc_mul_9) hpc_mul_9
    (by rw [h_mul_a0_9, bv64_add_zero]; exact hdst.acc0.1)
    (by rw [h_mul_a0_9, bv64_add_zero]; exact hdst.acc0.2 true)
    with ⟨s_mul_10, hr_mul_10, hpc_mul_10, hms_mul_10, hmo_mul_10, hfr_mul_10⟩
  have hrun_mul_10 := RunsWithin.thenDo hrun_mul_9 hr_mul_10
  have hp_mul_10 := hp_mul_9.of_all hfr_mul_10
  rw [h_mul_a0_9, bv64_add_zero, hval_mul_9] at hms_mul_10
  rw [h_mul_a0_9, bv64_add_zero] at hmo_mul_10
  have h_mul_t0_10 : s_mul_10.getReg .x5 = x0 := by rw [hfr_mul_10 .x5, hfr_mul_9 .x5 (by decide), h_mul_t0_8]
  have h_mul_a3_10 : s_mul_10.getReg .x13 = y0 := by rw [hfr_mul_10 .x13, hfr_mul_9 .x13 (by decide), h_mul_a3_8]
  rcases step_mulhu (regions := regions) (Prog.f_349 s_mul_10 hpc_mul_10) hpc_mul_10 with ⟨s_mul_11, hr_mul_11, hpc_mul_11, hm_mul_11, hrd_mul_11, hfr_mul_11⟩
  let w_mul_11 : Word := (rv64_mulhu x0 y0)
  have hval_mul_11 : s_mul_11.getReg .x29 = w_mul_11 := by rw [hrd_mul_11 (by decide), h_mul_t0_10, h_mul_a3_10]
  have hrun_mul_11 := RunsWithin.thenDo hrun_mul_10 hr_mul_11
  have hp_mul_11 := hp_mul_10.step hfr_mul_11 (by decide)
  rcases step_addi (regions := regions) (Prog.f_350 s_mul_11 hpc_mul_11) hpc_mul_11 with ⟨s_mul_12, hr_mul_12, hpc_mul_12, hm_mul_12, hrd_mul_12, hfr_mul_12⟩
  have hval_mul_12 : s_mul_12.getReg .x30 = 0#64 := by rw [hrd_mul_12 (by decide), getReg_x0]; rfl
  have hrun_mul_12 := RunsWithin.thenDo hrun_mul_11 hr_mul_12
  have hp_mul_12 := hp_mul_11.step hfr_mul_12 (by decide)
  rcases step_addi (regions := regions) (Prog.f_351 s_mul_12 hpc_mul_12) hpc_mul_12 with ⟨s_mul_13, hr_mul_13, hpc_mul_13, hm_mul_13, hrd_mul_13, hfr_mul_13⟩
  have hval_mul_13 : s_mul_13.getReg .x31 = 0#64 := by rw [hrd_mul_13 (by decide), getReg_x0]; rfl
  have hrun_mul_13 := RunsWithin.thenDo hrun_mul_12 hr_mul_13
  have hp_mul_13 := hp_mul_12.step hfr_mul_13 (by decide)
  have h_mul_t0_13 : s_mul_13.getReg .x5 = x0 := by rw [hfr_mul_13 .x5 (by decide), hfr_mul_12 .x5 (by decide), hfr_mul_11 .x5 (by decide), h_mul_t0_10]
  have h_mul_a4_13 : s_mul_13.getReg .x14 = y1 := by rw [hfr_mul_13 .x14 (by decide), hfr_mul_12 .x14 (by decide), hfr_mul_11 .x14 (by decide), hfr_mul_10 .x14, hfr_mul_9 .x14 (by decide), hfr_mul_8 .x14 (by decide), hfr_mul_7 .x14 (by decide), hval_mul_6]
  rcases step_mul (regions := regions) (Prog.f_352 s_mul_13 hpc_mul_13) hpc_mul_13 with ⟨s_mul_14, hr_mul_14, hpc_mul_14, hm_mul_14, hrd_mul_14, hfr_mul_14⟩
  let w_mul_14 : Word := (x0 * y1)
  have hval_mul_14 : s_mul_14.getReg .x11 = w_mul_14 := by rw [hrd_mul_14 (by decide), h_mul_t0_13, h_mul_a4_13]
  have hrun_mul_14 := RunsWithin.thenDo hrun_mul_13 hr_mul_14
  have hp_mul_14 := hp_mul_13.step hfr_mul_14 (by decide)
  have h_mul_t0_14 : s_mul_14.getReg .x5 = x0 := by rw [hfr_mul_14 .x5 (by decide), h_mul_t0_13]
  have h_mul_a4_14 : s_mul_14.getReg .x14 = y1 := by rw [hfr_mul_14 .x14 (by decide), h_mul_a4_13]
  rcases step_mulhu (regions := regions) (Prog.f_353 s_mul_14 hpc_mul_14) hpc_mul_14 with ⟨s_mul_15, hr_mul_15, hpc_mul_15, hm_mul_15, hrd_mul_15, hfr_mul_15⟩
  let w_mul_15 : Word := (rv64_mulhu x0 y1)
  have hval_mul_15 : s_mul_15.getReg .x12 = w_mul_15 := by rw [hrd_mul_15 (by decide), h_mul_t0_14, h_mul_a4_14]
  have hrun_mul_15 := RunsWithin.thenDo hrun_mul_14 hr_mul_15
  have hp_mul_15 := hp_mul_14.step hfr_mul_15 (by decide)
  have h_mul_t4_15 : s_mul_15.getReg .x29 = w_mul_11 := by rw [hfr_mul_15 .x29 (by decide), hfr_mul_14 .x29 (by decide), hfr_mul_13 .x29 (by decide), hfr_mul_12 .x29 (by decide), hval_mul_11]
  have h_mul_a1_15 : s_mul_15.getReg .x11 = w_mul_14 := by rw [hfr_mul_15 .x11 (by decide), hval_mul_14]
  rcases step_add (regions := regions) (Prog.f_354 s_mul_15 hpc_mul_15) hpc_mul_15 with ⟨s_mul_16, hr_mul_16, hpc_mul_16, hm_mul_16, hrd_mul_16, hfr_mul_16⟩
  let w_mul_16 : Word := (w_mul_11 + w_mul_14)
  have hval_mul_16 : s_mul_16.getReg .x29 = w_mul_16 := by rw [hrd_mul_16 (by decide), h_mul_t4_15, h_mul_a1_15]
  have hrun_mul_16 := RunsWithin.thenDo hrun_mul_15 hr_mul_16
  have hp_mul_16 := hp_mul_15.step hfr_mul_16 (by decide)
  have h_mul_a1_16 : s_mul_16.getReg .x11 = w_mul_14 := by rw [hfr_mul_16 .x11 (by decide), h_mul_a1_15]
  rcases step_sltu (regions := regions) (Prog.f_355 s_mul_16 hpc_mul_16) hpc_mul_16 with ⟨s_mul_17, hr_mul_17, hpc_mul_17, hm_mul_17, hrd_mul_17, hfr_mul_17⟩
  let w_mul_17 : Word := (if BitVec.ult w_mul_16 w_mul_14 then 1#64 else 0#64)
  have hval_mul_17 : s_mul_17.getReg .x3 = w_mul_17 := by rw [hrd_mul_17 (by decide), hval_mul_16, h_mul_a1_16]
  have hrun_mul_17 := RunsWithin.thenDo hrun_mul_16 hr_mul_17
  have hp_mul_17 := hp_mul_16.step hfr_mul_17 (by decide)
  have h_mul_t5_17 : s_mul_17.getReg .x30 = 0#64 := by rw [hfr_mul_17 .x30 (by decide), hfr_mul_16 .x30 (by decide), hfr_mul_15 .x30 (by decide), hfr_mul_14 .x30 (by decide), hfr_mul_13 .x30 (by decide), hval_mul_12]
  have h_mul_a2_17 : s_mul_17.getReg .x12 = w_mul_15 := by rw [hfr_mul_17 .x12 (by decide), hfr_mul_16 .x12 (by decide), hval_mul_15]
  rcases step_add (regions := regions) (Prog.f_356 s_mul_17 hpc_mul_17) hpc_mul_17 with ⟨s_mul_18, hr_mul_18, hpc_mul_18, hm_mul_18, hrd_mul_18, hfr_mul_18⟩
  let w_mul_18 : Word := (0#64 + w_mul_15)
  have hval_mul_18 : s_mul_18.getReg .x30 = w_mul_18 := by rw [hrd_mul_18 (by decide), h_mul_t5_17, h_mul_a2_17]
  have hrun_mul_18 := RunsWithin.thenDo hrun_mul_17 hr_mul_18
  have hp_mul_18 := hp_mul_17.step hfr_mul_18 (by decide)
  have h_mul_gp_18 : s_mul_18.getReg .x3 = w_mul_17 := by rw [hfr_mul_18 .x3 (by decide), hval_mul_17]
  rcases step_add (regions := regions) (Prog.f_357 s_mul_18 hpc_mul_18) hpc_mul_18 with ⟨s_mul_19, hr_mul_19, hpc_mul_19, hm_mul_19, hrd_mul_19, hfr_mul_19⟩
  let w_mul_19 : Word := (w_mul_18 + w_mul_17)
  have hval_mul_19 : s_mul_19.getReg .x30 = w_mul_19 := by rw [hrd_mul_19 (by decide), hval_mul_18, h_mul_gp_18]
  have hrun_mul_19 := RunsWithin.thenDo hrun_mul_18 hr_mul_19
  have hp_mul_19 := hp_mul_18.step hfr_mul_19 (by decide)
  have h_mul_t1_19 : s_mul_19.getReg .x6 = x1 := by rw [hfr_mul_19 .x6 (by decide), hfr_mul_18 .x6 (by decide), hfr_mul_17 .x6 (by decide), hfr_mul_16 .x6 (by decide), hfr_mul_15 .x6 (by decide), hfr_mul_14 .x6 (by decide), hfr_mul_13 .x6 (by decide), hfr_mul_12 .x6 (by decide), hfr_mul_11 .x6 (by decide), hfr_mul_10 .x6, hfr_mul_9 .x6 (by decide), hfr_mul_8 .x6 (by decide), hfr_mul_7 .x6 (by decide), hfr_mul_6 .x6 (by decide), hfr_mul_5 .x6 (by decide), hfr_mul_4 .x6 (by decide), hfr_mul_3 .x6 (by decide), hval_mul_2]
  have h_mul_a3_19 : s_mul_19.getReg .x13 = y0 := by rw [hfr_mul_19 .x13 (by decide), hfr_mul_18 .x13 (by decide), hfr_mul_17 .x13 (by decide), hfr_mul_16 .x13 (by decide), hfr_mul_15 .x13 (by decide), hfr_mul_14 .x13 (by decide), hfr_mul_13 .x13 (by decide), hfr_mul_12 .x13 (by decide), hfr_mul_11 .x13 (by decide), h_mul_a3_10]
  rcases step_mul (regions := regions) (Prog.f_358 s_mul_19 hpc_mul_19) hpc_mul_19 with ⟨s_mul_20, hr_mul_20, hpc_mul_20, hm_mul_20, hrd_mul_20, hfr_mul_20⟩
  let w_mul_20 : Word := (x1 * y0)
  have hval_mul_20 : s_mul_20.getReg .x11 = w_mul_20 := by rw [hrd_mul_20 (by decide), h_mul_t1_19, h_mul_a3_19]
  have hrun_mul_20 := RunsWithin.thenDo hrun_mul_19 hr_mul_20
  have hp_mul_20 := hp_mul_19.step hfr_mul_20 (by decide)
  have h_mul_t1_20 : s_mul_20.getReg .x6 = x1 := by rw [hfr_mul_20 .x6 (by decide), h_mul_t1_19]
  have h_mul_a3_20 : s_mul_20.getReg .x13 = y0 := by rw [hfr_mul_20 .x13 (by decide), h_mul_a3_19]
  rcases step_mulhu (regions := regions) (Prog.f_359 s_mul_20 hpc_mul_20) hpc_mul_20 with ⟨s_mul_21, hr_mul_21, hpc_mul_21, hm_mul_21, hrd_mul_21, hfr_mul_21⟩
  let w_mul_21 : Word := (rv64_mulhu x1 y0)
  have hval_mul_21 : s_mul_21.getReg .x12 = w_mul_21 := by rw [hrd_mul_21 (by decide), h_mul_t1_20, h_mul_a3_20]
  have hrun_mul_21 := RunsWithin.thenDo hrun_mul_20 hr_mul_21
  have hp_mul_21 := hp_mul_20.step hfr_mul_21 (by decide)
  have h_mul_t4_21 : s_mul_21.getReg .x29 = w_mul_16 := by rw [hfr_mul_21 .x29 (by decide), hfr_mul_20 .x29 (by decide), hfr_mul_19 .x29 (by decide), hfr_mul_18 .x29 (by decide), hfr_mul_17 .x29 (by decide), hval_mul_16]
  have h_mul_a1_21 : s_mul_21.getReg .x11 = w_mul_20 := by rw [hfr_mul_21 .x11 (by decide), hval_mul_20]
  rcases step_add (regions := regions) (Prog.f_360 s_mul_21 hpc_mul_21) hpc_mul_21 with ⟨s_mul_22, hr_mul_22, hpc_mul_22, hm_mul_22, hrd_mul_22, hfr_mul_22⟩
  let w_mul_22 : Word := (w_mul_16 + w_mul_20)
  have hval_mul_22 : s_mul_22.getReg .x29 = w_mul_22 := by rw [hrd_mul_22 (by decide), h_mul_t4_21, h_mul_a1_21]
  have hrun_mul_22 := RunsWithin.thenDo hrun_mul_21 hr_mul_22
  have hp_mul_22 := hp_mul_21.step hfr_mul_22 (by decide)
  have h_mul_a1_22 : s_mul_22.getReg .x11 = w_mul_20 := by rw [hfr_mul_22 .x11 (by decide), h_mul_a1_21]
  rcases step_sltu (regions := regions) (Prog.f_361 s_mul_22 hpc_mul_22) hpc_mul_22 with ⟨s_mul_23, hr_mul_23, hpc_mul_23, hm_mul_23, hrd_mul_23, hfr_mul_23⟩
  let w_mul_23 : Word := (if BitVec.ult w_mul_22 w_mul_20 then 1#64 else 0#64)
  have hval_mul_23 : s_mul_23.getReg .x3 = w_mul_23 := by rw [hrd_mul_23 (by decide), hval_mul_22, h_mul_a1_22]
  have hrun_mul_23 := RunsWithin.thenDo hrun_mul_22 hr_mul_23
  have hp_mul_23 := hp_mul_22.step hfr_mul_23 (by decide)
  have h_mul_t4_23 : s_mul_23.getReg .x29 = w_mul_22 := by rw [hfr_mul_23 .x29 (by decide), hval_mul_22]
  have h_mul_a0_23 : s_mul_23.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_mul_23 .x10 (by decide), hfr_mul_22 .x10 (by decide), hfr_mul_21 .x10 (by decide), hfr_mul_20 .x10 (by decide), hfr_mul_19 .x10 (by decide), hfr_mul_18 .x10 (by decide), hfr_mul_17 .x10 (by decide), hfr_mul_16 .x10 (by decide), hfr_mul_15 .x10 (by decide), hfr_mul_14 .x10 (by decide), hfr_mul_13 .x10 (by decide), hfr_mul_12 .x10 (by decide), hfr_mul_11 .x10 (by decide), hfr_mul_10 .x10, h_mul_a0_9]
  rcases step_sd (Prog.f_362 s_mul_23 hpc_mul_23) hpc_mul_23
    (by rw [h_mul_a0_23, bv64_add_off _ 8 _ rfl]; exact hdst.acc8.1)
    (by rw [h_mul_a0_23, bv64_add_off _ 8 _ rfl]; exact hdst.acc8.2 true)
    with ⟨s_mul_24, hr_mul_24, hpc_mul_24, hms_mul_24, hmo_mul_24, hfr_mul_24⟩
  have hrun_mul_24 := RunsWithin.thenDo hrun_mul_23 hr_mul_24
  have hp_mul_24 := hp_mul_23.of_all hfr_mul_24
  rw [h_mul_a0_23, bv64_add_off _ 8 _ rfl, h_mul_t4_23] at hms_mul_24
  rw [h_mul_a0_23, bv64_add_off _ 8 _ rfl] at hmo_mul_24
  have h_mul_t5_24 : s_mul_24.getReg .x30 = w_mul_19 := by rw [hfr_mul_24 .x30, hfr_mul_23 .x30 (by decide), hfr_mul_22 .x30 (by decide), hfr_mul_21 .x30 (by decide), hfr_mul_20 .x30 (by decide), hval_mul_19]
  have h_mul_a2_24 : s_mul_24.getReg .x12 = w_mul_21 := by rw [hfr_mul_24 .x12, hfr_mul_23 .x12 (by decide), hfr_mul_22 .x12 (by decide), hval_mul_21]
  rcases step_add (regions := regions) (Prog.f_363 s_mul_24 hpc_mul_24) hpc_mul_24 with ⟨s_mul_25, hr_mul_25, hpc_mul_25, hm_mul_25, hrd_mul_25, hfr_mul_25⟩
  let w_mul_25 : Word := (w_mul_19 + w_mul_21)
  have hval_mul_25 : s_mul_25.getReg .x30 = w_mul_25 := by rw [hrd_mul_25 (by decide), h_mul_t5_24, h_mul_a2_24]
  have hrun_mul_25 := RunsWithin.thenDo hrun_mul_24 hr_mul_25
  have hp_mul_25 := hp_mul_24.step hfr_mul_25 (by decide)
  have h_mul_a2_25 : s_mul_25.getReg .x12 = w_mul_21 := by rw [hfr_mul_25 .x12 (by decide), h_mul_a2_24]
  rcases step_sltu (regions := regions) (Prog.f_364 s_mul_25 hpc_mul_25) hpc_mul_25 with ⟨s_mul_26, hr_mul_26, hpc_mul_26, hm_mul_26, hrd_mul_26, hfr_mul_26⟩
  let w_mul_26 : Word := (if BitVec.ult w_mul_25 w_mul_21 then 1#64 else 0#64)
  have hval_mul_26 : s_mul_26.getReg .x4 = w_mul_26 := by rw [hrd_mul_26 (by decide), hval_mul_25, h_mul_a2_25]
  have hrun_mul_26 := RunsWithin.thenDo hrun_mul_25 hr_mul_26
  have hp_mul_26 := hp_mul_25.step hfr_mul_26 (by decide)
  have h_mul_t5_26 : s_mul_26.getReg .x30 = w_mul_25 := by rw [hfr_mul_26 .x30 (by decide), hval_mul_25]
  have h_mul_gp_26 : s_mul_26.getReg .x3 = w_mul_23 := by rw [hfr_mul_26 .x3 (by decide), hfr_mul_25 .x3 (by decide), hfr_mul_24 .x3, hval_mul_23]
  rcases step_add (regions := regions) (Prog.f_365 s_mul_26 hpc_mul_26) hpc_mul_26 with ⟨s_mul_27, hr_mul_27, hpc_mul_27, hm_mul_27, hrd_mul_27, hfr_mul_27⟩
  let w_mul_27 : Word := (w_mul_25 + w_mul_23)
  have hval_mul_27 : s_mul_27.getReg .x30 = w_mul_27 := by rw [hrd_mul_27 (by decide), h_mul_t5_26, h_mul_gp_26]
  have hrun_mul_27 := RunsWithin.thenDo hrun_mul_26 hr_mul_27
  have hp_mul_27 := hp_mul_26.step hfr_mul_27 (by decide)
  have h_mul_gp_27 : s_mul_27.getReg .x3 = w_mul_23 := by rw [hfr_mul_27 .x3 (by decide), h_mul_gp_26]
  rcases step_sltu (regions := regions) (Prog.f_366 s_mul_27 hpc_mul_27) hpc_mul_27 with ⟨s_mul_28, hr_mul_28, hpc_mul_28, hm_mul_28, hrd_mul_28, hfr_mul_28⟩
  let w_mul_28 : Word := (if BitVec.ult w_mul_27 w_mul_23 then 1#64 else 0#64)
  have hval_mul_28 : s_mul_28.getReg .x29 = w_mul_28 := by rw [hrd_mul_28 (by decide), hval_mul_27, h_mul_gp_27]
  have hrun_mul_28 := RunsWithin.thenDo hrun_mul_27 hr_mul_28
  have hp_mul_28 := hp_mul_27.step hfr_mul_28 (by decide)
  have h_mul_tp_28 : s_mul_28.getReg .x4 = w_mul_26 := by rw [hfr_mul_28 .x4 (by decide), hfr_mul_27 .x4 (by decide), hval_mul_26]
  rcases step_add (regions := regions) (Prog.f_367 s_mul_28 hpc_mul_28) hpc_mul_28 with ⟨s_mul_29, hr_mul_29, hpc_mul_29, hm_mul_29, hrd_mul_29, hfr_mul_29⟩
  let w_mul_29 : Word := (w_mul_26 + w_mul_28)
  have hval_mul_29 : s_mul_29.getReg .x31 = w_mul_29 := by rw [hrd_mul_29 (by decide), h_mul_tp_28, hval_mul_28]
  have hrun_mul_29 := RunsWithin.thenDo hrun_mul_28 hr_mul_29
  have hp_mul_29 := hp_mul_28.step hfr_mul_29 (by decide)
  have h_mul_t0_29 : s_mul_29.getReg .x5 = x0 := by rw [hfr_mul_29 .x5 (by decide), hfr_mul_28 .x5 (by decide), hfr_mul_27 .x5 (by decide), hfr_mul_26 .x5 (by decide), hfr_mul_25 .x5 (by decide), hfr_mul_24 .x5, hfr_mul_23 .x5 (by decide), hfr_mul_22 .x5 (by decide), hfr_mul_21 .x5 (by decide), hfr_mul_20 .x5 (by decide), hfr_mul_19 .x5 (by decide), hfr_mul_18 .x5 (by decide), hfr_mul_17 .x5 (by decide), hfr_mul_16 .x5 (by decide), hfr_mul_15 .x5 (by decide), h_mul_t0_14]
  have h_mul_a5_29 : s_mul_29.getReg .x15 = y2 := by rw [hfr_mul_29 .x15 (by decide), hfr_mul_28 .x15 (by decide), hfr_mul_27 .x15 (by decide), hfr_mul_26 .x15 (by decide), hfr_mul_25 .x15 (by decide), hfr_mul_24 .x15, hfr_mul_23 .x15 (by decide), hfr_mul_22 .x15 (by decide), hfr_mul_21 .x15 (by decide), hfr_mul_20 .x15 (by decide), hfr_mul_19 .x15 (by decide), hfr_mul_18 .x15 (by decide), hfr_mul_17 .x15 (by decide), hfr_mul_16 .x15 (by decide), hfr_mul_15 .x15 (by decide), hfr_mul_14 .x15 (by decide), hfr_mul_13 .x15 (by decide), hfr_mul_12 .x15 (by decide), hfr_mul_11 .x15 (by decide), hfr_mul_10 .x15, hfr_mul_9 .x15 (by decide), hfr_mul_8 .x15 (by decide), hval_mul_7]
  rcases step_mul (regions := regions) (Prog.f_368 s_mul_29 hpc_mul_29) hpc_mul_29 with ⟨s_mul_30, hr_mul_30, hpc_mul_30, hm_mul_30, hrd_mul_30, hfr_mul_30⟩
  let w_mul_30 : Word := (x0 * y2)
  have hval_mul_30 : s_mul_30.getReg .x11 = w_mul_30 := by rw [hrd_mul_30 (by decide), h_mul_t0_29, h_mul_a5_29]
  have hrun_mul_30 := RunsWithin.thenDo hrun_mul_29 hr_mul_30
  have hp_mul_30 := hp_mul_29.step hfr_mul_30 (by decide)
  have h_mul_t0_30 : s_mul_30.getReg .x5 = x0 := by rw [hfr_mul_30 .x5 (by decide), h_mul_t0_29]
  have h_mul_a5_30 : s_mul_30.getReg .x15 = y2 := by rw [hfr_mul_30 .x15 (by decide), h_mul_a5_29]
  rcases step_mulhu (regions := regions) (Prog.f_369 s_mul_30 hpc_mul_30) hpc_mul_30 with ⟨s_mul_31, hr_mul_31, hpc_mul_31, hm_mul_31, hrd_mul_31, hfr_mul_31⟩
  let w_mul_31 : Word := (rv64_mulhu x0 y2)
  have hval_mul_31 : s_mul_31.getReg .x12 = w_mul_31 := by rw [hrd_mul_31 (by decide), h_mul_t0_30, h_mul_a5_30]
  have hrun_mul_31 := RunsWithin.thenDo hrun_mul_30 hr_mul_31
  have hp_mul_31 := hp_mul_30.step hfr_mul_31 (by decide)
  have h_mul_t5_31 : s_mul_31.getReg .x30 = w_mul_27 := by rw [hfr_mul_31 .x30 (by decide), hfr_mul_30 .x30 (by decide), hfr_mul_29 .x30 (by decide), hfr_mul_28 .x30 (by decide), hval_mul_27]
  have h_mul_a1_31 : s_mul_31.getReg .x11 = w_mul_30 := by rw [hfr_mul_31 .x11 (by decide), hval_mul_30]
  rcases step_add (regions := regions) (Prog.f_370 s_mul_31 hpc_mul_31) hpc_mul_31 with ⟨s_mul_32, hr_mul_32, hpc_mul_32, hm_mul_32, hrd_mul_32, hfr_mul_32⟩
  let w_mul_32 : Word := (w_mul_27 + w_mul_30)
  have hval_mul_32 : s_mul_32.getReg .x30 = w_mul_32 := by rw [hrd_mul_32 (by decide), h_mul_t5_31, h_mul_a1_31]
  have hrun_mul_32 := RunsWithin.thenDo hrun_mul_31 hr_mul_32
  have hp_mul_32 := hp_mul_31.step hfr_mul_32 (by decide)
  have h_mul_a1_32 : s_mul_32.getReg .x11 = w_mul_30 := by rw [hfr_mul_32 .x11 (by decide), h_mul_a1_31]
  rcases step_sltu (regions := regions) (Prog.f_371 s_mul_32 hpc_mul_32) hpc_mul_32 with ⟨s_mul_33, hr_mul_33, hpc_mul_33, hm_mul_33, hrd_mul_33, hfr_mul_33⟩
  let w_mul_33 : Word := (if BitVec.ult w_mul_32 w_mul_30 then 1#64 else 0#64)
  have hval_mul_33 : s_mul_33.getReg .x3 = w_mul_33 := by rw [hrd_mul_33 (by decide), hval_mul_32, h_mul_a1_32]
  have hrun_mul_33 := RunsWithin.thenDo hrun_mul_32 hr_mul_33
  have hp_mul_33 := hp_mul_32.step hfr_mul_33 (by decide)
  have h_mul_t6_33 : s_mul_33.getReg .x31 = w_mul_29 := by rw [hfr_mul_33 .x31 (by decide), hfr_mul_32 .x31 (by decide), hfr_mul_31 .x31 (by decide), hfr_mul_30 .x31 (by decide), hval_mul_29]
  have h_mul_a2_33 : s_mul_33.getReg .x12 = w_mul_31 := by rw [hfr_mul_33 .x12 (by decide), hfr_mul_32 .x12 (by decide), hval_mul_31]
  rcases step_add (regions := regions) (Prog.f_372 s_mul_33 hpc_mul_33) hpc_mul_33 with ⟨s_mul_34, hr_mul_34, hpc_mul_34, hm_mul_34, hrd_mul_34, hfr_mul_34⟩
  let w_mul_34 : Word := (w_mul_29 + w_mul_31)
  have hval_mul_34 : s_mul_34.getReg .x31 = w_mul_34 := by rw [hrd_mul_34 (by decide), h_mul_t6_33, h_mul_a2_33]
  have hrun_mul_34 := RunsWithin.thenDo hrun_mul_33 hr_mul_34
  have hp_mul_34 := hp_mul_33.step hfr_mul_34 (by decide)
  have h_mul_gp_34 : s_mul_34.getReg .x3 = w_mul_33 := by rw [hfr_mul_34 .x3 (by decide), hval_mul_33]
  rcases step_add (regions := regions) (Prog.f_373 s_mul_34 hpc_mul_34) hpc_mul_34 with ⟨s_mul_35, hr_mul_35, hpc_mul_35, hm_mul_35, hrd_mul_35, hfr_mul_35⟩
  let w_mul_35 : Word := (w_mul_34 + w_mul_33)
  have hval_mul_35 : s_mul_35.getReg .x31 = w_mul_35 := by rw [hrd_mul_35 (by decide), hval_mul_34, h_mul_gp_34]
  have hrun_mul_35 := RunsWithin.thenDo hrun_mul_34 hr_mul_35
  have hp_mul_35 := hp_mul_34.step hfr_mul_35 (by decide)
  have h_mul_t1_35 : s_mul_35.getReg .x6 = x1 := by rw [hfr_mul_35 .x6 (by decide), hfr_mul_34 .x6 (by decide), hfr_mul_33 .x6 (by decide), hfr_mul_32 .x6 (by decide), hfr_mul_31 .x6 (by decide), hfr_mul_30 .x6 (by decide), hfr_mul_29 .x6 (by decide), hfr_mul_28 .x6 (by decide), hfr_mul_27 .x6 (by decide), hfr_mul_26 .x6 (by decide), hfr_mul_25 .x6 (by decide), hfr_mul_24 .x6, hfr_mul_23 .x6 (by decide), hfr_mul_22 .x6 (by decide), hfr_mul_21 .x6 (by decide), h_mul_t1_20]
  have h_mul_a4_35 : s_mul_35.getReg .x14 = y1 := by rw [hfr_mul_35 .x14 (by decide), hfr_mul_34 .x14 (by decide), hfr_mul_33 .x14 (by decide), hfr_mul_32 .x14 (by decide), hfr_mul_31 .x14 (by decide), hfr_mul_30 .x14 (by decide), hfr_mul_29 .x14 (by decide), hfr_mul_28 .x14 (by decide), hfr_mul_27 .x14 (by decide), hfr_mul_26 .x14 (by decide), hfr_mul_25 .x14 (by decide), hfr_mul_24 .x14, hfr_mul_23 .x14 (by decide), hfr_mul_22 .x14 (by decide), hfr_mul_21 .x14 (by decide), hfr_mul_20 .x14 (by decide), hfr_mul_19 .x14 (by decide), hfr_mul_18 .x14 (by decide), hfr_mul_17 .x14 (by decide), hfr_mul_16 .x14 (by decide), hfr_mul_15 .x14 (by decide), h_mul_a4_14]
  rcases step_mul (regions := regions) (Prog.f_374 s_mul_35 hpc_mul_35) hpc_mul_35 with ⟨s_mul_36, hr_mul_36, hpc_mul_36, hm_mul_36, hrd_mul_36, hfr_mul_36⟩
  let w_mul_36 : Word := (x1 * y1)
  have hval_mul_36 : s_mul_36.getReg .x11 = w_mul_36 := by rw [hrd_mul_36 (by decide), h_mul_t1_35, h_mul_a4_35]
  have hrun_mul_36 := RunsWithin.thenDo hrun_mul_35 hr_mul_36
  have hp_mul_36 := hp_mul_35.step hfr_mul_36 (by decide)
  have h_mul_t1_36 : s_mul_36.getReg .x6 = x1 := by rw [hfr_mul_36 .x6 (by decide), h_mul_t1_35]
  have h_mul_a4_36 : s_mul_36.getReg .x14 = y1 := by rw [hfr_mul_36 .x14 (by decide), h_mul_a4_35]
  rcases step_mulhu (regions := regions) (Prog.f_375 s_mul_36 hpc_mul_36) hpc_mul_36 with ⟨s_mul_37, hr_mul_37, hpc_mul_37, hm_mul_37, hrd_mul_37, hfr_mul_37⟩
  let w_mul_37 : Word := (rv64_mulhu x1 y1)
  have hval_mul_37 : s_mul_37.getReg .x12 = w_mul_37 := by rw [hrd_mul_37 (by decide), h_mul_t1_36, h_mul_a4_36]
  have hrun_mul_37 := RunsWithin.thenDo hrun_mul_36 hr_mul_37
  have hp_mul_37 := hp_mul_36.step hfr_mul_37 (by decide)
  have h_mul_t5_37 : s_mul_37.getReg .x30 = w_mul_32 := by rw [hfr_mul_37 .x30 (by decide), hfr_mul_36 .x30 (by decide), hfr_mul_35 .x30 (by decide), hfr_mul_34 .x30 (by decide), hfr_mul_33 .x30 (by decide), hval_mul_32]
  have h_mul_a1_37 : s_mul_37.getReg .x11 = w_mul_36 := by rw [hfr_mul_37 .x11 (by decide), hval_mul_36]
  rcases step_add (regions := regions) (Prog.f_376 s_mul_37 hpc_mul_37) hpc_mul_37 with ⟨s_mul_38, hr_mul_38, hpc_mul_38, hm_mul_38, hrd_mul_38, hfr_mul_38⟩
  let w_mul_38 : Word := (w_mul_32 + w_mul_36)
  have hval_mul_38 : s_mul_38.getReg .x30 = w_mul_38 := by rw [hrd_mul_38 (by decide), h_mul_t5_37, h_mul_a1_37]
  have hrun_mul_38 := RunsWithin.thenDo hrun_mul_37 hr_mul_38
  have hp_mul_38 := hp_mul_37.step hfr_mul_38 (by decide)
  have h_mul_a1_38 : s_mul_38.getReg .x11 = w_mul_36 := by rw [hfr_mul_38 .x11 (by decide), h_mul_a1_37]
  rcases step_sltu (regions := regions) (Prog.f_377 s_mul_38 hpc_mul_38) hpc_mul_38 with ⟨s_mul_39, hr_mul_39, hpc_mul_39, hm_mul_39, hrd_mul_39, hfr_mul_39⟩
  let w_mul_39 : Word := (if BitVec.ult w_mul_38 w_mul_36 then 1#64 else 0#64)
  have hval_mul_39 : s_mul_39.getReg .x3 = w_mul_39 := by rw [hrd_mul_39 (by decide), hval_mul_38, h_mul_a1_38]
  have hrun_mul_39 := RunsWithin.thenDo hrun_mul_38 hr_mul_39
  have hp_mul_39 := hp_mul_38.step hfr_mul_39 (by decide)
  have h_mul_t6_39 : s_mul_39.getReg .x31 = w_mul_35 := by rw [hfr_mul_39 .x31 (by decide), hfr_mul_38 .x31 (by decide), hfr_mul_37 .x31 (by decide), hfr_mul_36 .x31 (by decide), hval_mul_35]
  have h_mul_a2_39 : s_mul_39.getReg .x12 = w_mul_37 := by rw [hfr_mul_39 .x12 (by decide), hfr_mul_38 .x12 (by decide), hval_mul_37]
  rcases step_add (regions := regions) (Prog.f_378 s_mul_39 hpc_mul_39) hpc_mul_39 with ⟨s_mul_40, hr_mul_40, hpc_mul_40, hm_mul_40, hrd_mul_40, hfr_mul_40⟩
  let w_mul_40 : Word := (w_mul_35 + w_mul_37)
  have hval_mul_40 : s_mul_40.getReg .x31 = w_mul_40 := by rw [hrd_mul_40 (by decide), h_mul_t6_39, h_mul_a2_39]
  have hrun_mul_40 := RunsWithin.thenDo hrun_mul_39 hr_mul_40
  have hp_mul_40 := hp_mul_39.step hfr_mul_40 (by decide)
  have h_mul_gp_40 : s_mul_40.getReg .x3 = w_mul_39 := by rw [hfr_mul_40 .x3 (by decide), hval_mul_39]
  rcases step_add (regions := regions) (Prog.f_379 s_mul_40 hpc_mul_40) hpc_mul_40 with ⟨s_mul_41, hr_mul_41, hpc_mul_41, hm_mul_41, hrd_mul_41, hfr_mul_41⟩
  let w_mul_41 : Word := (w_mul_40 + w_mul_39)
  have hval_mul_41 : s_mul_41.getReg .x31 = w_mul_41 := by rw [hrd_mul_41 (by decide), hval_mul_40, h_mul_gp_40]
  have hrun_mul_41 := RunsWithin.thenDo hrun_mul_40 hr_mul_41
  have hp_mul_41 := hp_mul_40.step hfr_mul_41 (by decide)
  have h_mul_t2_41 : s_mul_41.getReg .x7 = x2 := by rw [hfr_mul_41 .x7 (by decide), hfr_mul_40 .x7 (by decide), hfr_mul_39 .x7 (by decide), hfr_mul_38 .x7 (by decide), hfr_mul_37 .x7 (by decide), hfr_mul_36 .x7 (by decide), hfr_mul_35 .x7 (by decide), hfr_mul_34 .x7 (by decide), hfr_mul_33 .x7 (by decide), hfr_mul_32 .x7 (by decide), hfr_mul_31 .x7 (by decide), hfr_mul_30 .x7 (by decide), hfr_mul_29 .x7 (by decide), hfr_mul_28 .x7 (by decide), hfr_mul_27 .x7 (by decide), hfr_mul_26 .x7 (by decide), hfr_mul_25 .x7 (by decide), hfr_mul_24 .x7, hfr_mul_23 .x7 (by decide), hfr_mul_22 .x7 (by decide), hfr_mul_21 .x7 (by decide), hfr_mul_20 .x7 (by decide), hfr_mul_19 .x7 (by decide), hfr_mul_18 .x7 (by decide), hfr_mul_17 .x7 (by decide), hfr_mul_16 .x7 (by decide), hfr_mul_15 .x7 (by decide), hfr_mul_14 .x7 (by decide), hfr_mul_13 .x7 (by decide), hfr_mul_12 .x7 (by decide), hfr_mul_11 .x7 (by decide), hfr_mul_10 .x7, hfr_mul_9 .x7 (by decide), hfr_mul_8 .x7 (by decide), hfr_mul_7 .x7 (by decide), hfr_mul_6 .x7 (by decide), hfr_mul_5 .x7 (by decide), hfr_mul_4 .x7 (by decide), hval_mul_3]
  have h_mul_a3_41 : s_mul_41.getReg .x13 = y0 := by rw [hfr_mul_41 .x13 (by decide), hfr_mul_40 .x13 (by decide), hfr_mul_39 .x13 (by decide), hfr_mul_38 .x13 (by decide), hfr_mul_37 .x13 (by decide), hfr_mul_36 .x13 (by decide), hfr_mul_35 .x13 (by decide), hfr_mul_34 .x13 (by decide), hfr_mul_33 .x13 (by decide), hfr_mul_32 .x13 (by decide), hfr_mul_31 .x13 (by decide), hfr_mul_30 .x13 (by decide), hfr_mul_29 .x13 (by decide), hfr_mul_28 .x13 (by decide), hfr_mul_27 .x13 (by decide), hfr_mul_26 .x13 (by decide), hfr_mul_25 .x13 (by decide), hfr_mul_24 .x13, hfr_mul_23 .x13 (by decide), hfr_mul_22 .x13 (by decide), hfr_mul_21 .x13 (by decide), h_mul_a3_20]
  rcases step_mul (regions := regions) (Prog.f_380 s_mul_41 hpc_mul_41) hpc_mul_41 with ⟨s_mul_42, hr_mul_42, hpc_mul_42, hm_mul_42, hrd_mul_42, hfr_mul_42⟩
  let w_mul_42 : Word := (x2 * y0)
  have hval_mul_42 : s_mul_42.getReg .x11 = w_mul_42 := by rw [hrd_mul_42 (by decide), h_mul_t2_41, h_mul_a3_41]
  have hrun_mul_42 := RunsWithin.thenDo hrun_mul_41 hr_mul_42
  have hp_mul_42 := hp_mul_41.step hfr_mul_42 (by decide)
  have h_mul_t2_42 : s_mul_42.getReg .x7 = x2 := by rw [hfr_mul_42 .x7 (by decide), h_mul_t2_41]
  have h_mul_a3_42 : s_mul_42.getReg .x13 = y0 := by rw [hfr_mul_42 .x13 (by decide), h_mul_a3_41]
  rcases step_mulhu (regions := regions) (Prog.f_381 s_mul_42 hpc_mul_42) hpc_mul_42 with ⟨s_mul_43, hr_mul_43, hpc_mul_43, hm_mul_43, hrd_mul_43, hfr_mul_43⟩
  let w_mul_43 : Word := (rv64_mulhu x2 y0)
  have hval_mul_43 : s_mul_43.getReg .x12 = w_mul_43 := by rw [hrd_mul_43 (by decide), h_mul_t2_42, h_mul_a3_42]
  have hrun_mul_43 := RunsWithin.thenDo hrun_mul_42 hr_mul_43
  have hp_mul_43 := hp_mul_42.step hfr_mul_43 (by decide)
  have h_mul_t5_43 : s_mul_43.getReg .x30 = w_mul_38 := by rw [hfr_mul_43 .x30 (by decide), hfr_mul_42 .x30 (by decide), hfr_mul_41 .x30 (by decide), hfr_mul_40 .x30 (by decide), hfr_mul_39 .x30 (by decide), hval_mul_38]
  have h_mul_a1_43 : s_mul_43.getReg .x11 = w_mul_42 := by rw [hfr_mul_43 .x11 (by decide), hval_mul_42]
  rcases step_add (regions := regions) (Prog.f_382 s_mul_43 hpc_mul_43) hpc_mul_43 with ⟨s_mul_44, hr_mul_44, hpc_mul_44, hm_mul_44, hrd_mul_44, hfr_mul_44⟩
  let w_mul_44 : Word := (w_mul_38 + w_mul_42)
  have hval_mul_44 : s_mul_44.getReg .x30 = w_mul_44 := by rw [hrd_mul_44 (by decide), h_mul_t5_43, h_mul_a1_43]
  have hrun_mul_44 := RunsWithin.thenDo hrun_mul_43 hr_mul_44
  have hp_mul_44 := hp_mul_43.step hfr_mul_44 (by decide)
  have h_mul_a1_44 : s_mul_44.getReg .x11 = w_mul_42 := by rw [hfr_mul_44 .x11 (by decide), h_mul_a1_43]
  rcases step_sltu (regions := regions) (Prog.f_383 s_mul_44 hpc_mul_44) hpc_mul_44 with ⟨s_mul_45, hr_mul_45, hpc_mul_45, hm_mul_45, hrd_mul_45, hfr_mul_45⟩
  let w_mul_45 : Word := (if BitVec.ult w_mul_44 w_mul_42 then 1#64 else 0#64)
  have hval_mul_45 : s_mul_45.getReg .x3 = w_mul_45 := by rw [hrd_mul_45 (by decide), hval_mul_44, h_mul_a1_44]
  have hrun_mul_45 := RunsWithin.thenDo hrun_mul_44 hr_mul_45
  have hp_mul_45 := hp_mul_44.step hfr_mul_45 (by decide)
  have h_mul_t6_45 : s_mul_45.getReg .x31 = w_mul_41 := by rw [hfr_mul_45 .x31 (by decide), hfr_mul_44 .x31 (by decide), hfr_mul_43 .x31 (by decide), hfr_mul_42 .x31 (by decide), hval_mul_41]
  have h_mul_a2_45 : s_mul_45.getReg .x12 = w_mul_43 := by rw [hfr_mul_45 .x12 (by decide), hfr_mul_44 .x12 (by decide), hval_mul_43]
  rcases step_add (regions := regions) (Prog.f_384 s_mul_45 hpc_mul_45) hpc_mul_45 with ⟨s_mul_46, hr_mul_46, hpc_mul_46, hm_mul_46, hrd_mul_46, hfr_mul_46⟩
  let w_mul_46 : Word := (w_mul_41 + w_mul_43)
  have hval_mul_46 : s_mul_46.getReg .x31 = w_mul_46 := by rw [hrd_mul_46 (by decide), h_mul_t6_45, h_mul_a2_45]
  have hrun_mul_46 := RunsWithin.thenDo hrun_mul_45 hr_mul_46
  have hp_mul_46 := hp_mul_45.step hfr_mul_46 (by decide)
  have h_mul_gp_46 : s_mul_46.getReg .x3 = w_mul_45 := by rw [hfr_mul_46 .x3 (by decide), hval_mul_45]
  rcases step_add (regions := regions) (Prog.f_385 s_mul_46 hpc_mul_46) hpc_mul_46 with ⟨s_mul_47, hr_mul_47, hpc_mul_47, hm_mul_47, hrd_mul_47, hfr_mul_47⟩
  let w_mul_47 : Word := (w_mul_46 + w_mul_45)
  have hval_mul_47 : s_mul_47.getReg .x31 = w_mul_47 := by rw [hrd_mul_47 (by decide), hval_mul_46, h_mul_gp_46]
  have hrun_mul_47 := RunsWithin.thenDo hrun_mul_46 hr_mul_47
  have hp_mul_47 := hp_mul_46.step hfr_mul_47 (by decide)
  have h_mul_t5_47 : s_mul_47.getReg .x30 = w_mul_44 := by rw [hfr_mul_47 .x30 (by decide), hfr_mul_46 .x30 (by decide), hfr_mul_45 .x30 (by decide), hval_mul_44]
  have h_mul_a0_47 : s_mul_47.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_mul_47 .x10 (by decide), hfr_mul_46 .x10 (by decide), hfr_mul_45 .x10 (by decide), hfr_mul_44 .x10 (by decide), hfr_mul_43 .x10 (by decide), hfr_mul_42 .x10 (by decide), hfr_mul_41 .x10 (by decide), hfr_mul_40 .x10 (by decide), hfr_mul_39 .x10 (by decide), hfr_mul_38 .x10 (by decide), hfr_mul_37 .x10 (by decide), hfr_mul_36 .x10 (by decide), hfr_mul_35 .x10 (by decide), hfr_mul_34 .x10 (by decide), hfr_mul_33 .x10 (by decide), hfr_mul_32 .x10 (by decide), hfr_mul_31 .x10 (by decide), hfr_mul_30 .x10 (by decide), hfr_mul_29 .x10 (by decide), hfr_mul_28 .x10 (by decide), hfr_mul_27 .x10 (by decide), hfr_mul_26 .x10 (by decide), hfr_mul_25 .x10 (by decide), hfr_mul_24 .x10, h_mul_a0_23]
  rcases step_sd (Prog.f_386 s_mul_47 hpc_mul_47) hpc_mul_47
    (by rw [h_mul_a0_47, bv64_add_off _ 16 _ rfl]; exact hdst.acc16.1)
    (by rw [h_mul_a0_47, bv64_add_off _ 16 _ rfl]; exact hdst.acc16.2 true)
    with ⟨s_mul_48, hr_mul_48, hpc_mul_48, hms_mul_48, hmo_mul_48, hfr_mul_48⟩
  have hrun_mul_48 := RunsWithin.thenDo hrun_mul_47 hr_mul_48
  have hp_mul_48 := hp_mul_47.of_all hfr_mul_48
  rw [h_mul_a0_47, bv64_add_off _ 16 _ rfl, h_mul_t5_47] at hms_mul_48
  rw [h_mul_a0_47, bv64_add_off _ 16 _ rfl] at hmo_mul_48
  have h_mul_t0_48 : s_mul_48.getReg .x5 = x0 := by rw [hfr_mul_48 .x5, hfr_mul_47 .x5 (by decide), hfr_mul_46 .x5 (by decide), hfr_mul_45 .x5 (by decide), hfr_mul_44 .x5 (by decide), hfr_mul_43 .x5 (by decide), hfr_mul_42 .x5 (by decide), hfr_mul_41 .x5 (by decide), hfr_mul_40 .x5 (by decide), hfr_mul_39 .x5 (by decide), hfr_mul_38 .x5 (by decide), hfr_mul_37 .x5 (by decide), hfr_mul_36 .x5 (by decide), hfr_mul_35 .x5 (by decide), hfr_mul_34 .x5 (by decide), hfr_mul_33 .x5 (by decide), hfr_mul_32 .x5 (by decide), hfr_mul_31 .x5 (by decide), h_mul_t0_30]
  have h_mul_a6_48 : s_mul_48.getReg .x16 = y3 := by rw [hfr_mul_48 .x16, hfr_mul_47 .x16 (by decide), hfr_mul_46 .x16 (by decide), hfr_mul_45 .x16 (by decide), hfr_mul_44 .x16 (by decide), hfr_mul_43 .x16 (by decide), hfr_mul_42 .x16 (by decide), hfr_mul_41 .x16 (by decide), hfr_mul_40 .x16 (by decide), hfr_mul_39 .x16 (by decide), hfr_mul_38 .x16 (by decide), hfr_mul_37 .x16 (by decide), hfr_mul_36 .x16 (by decide), hfr_mul_35 .x16 (by decide), hfr_mul_34 .x16 (by decide), hfr_mul_33 .x16 (by decide), hfr_mul_32 .x16 (by decide), hfr_mul_31 .x16 (by decide), hfr_mul_30 .x16 (by decide), hfr_mul_29 .x16 (by decide), hfr_mul_28 .x16 (by decide), hfr_mul_27 .x16 (by decide), hfr_mul_26 .x16 (by decide), hfr_mul_25 .x16 (by decide), hfr_mul_24 .x16, hfr_mul_23 .x16 (by decide), hfr_mul_22 .x16 (by decide), hfr_mul_21 .x16 (by decide), hfr_mul_20 .x16 (by decide), hfr_mul_19 .x16 (by decide), hfr_mul_18 .x16 (by decide), hfr_mul_17 .x16 (by decide), hfr_mul_16 .x16 (by decide), hfr_mul_15 .x16 (by decide), hfr_mul_14 .x16 (by decide), hfr_mul_13 .x16 (by decide), hfr_mul_12 .x16 (by decide), hfr_mul_11 .x16 (by decide), hfr_mul_10 .x16, hfr_mul_9 .x16 (by decide), hval_mul_8]
  rcases step_mul (regions := regions) (Prog.f_387 s_mul_48 hpc_mul_48) hpc_mul_48 with ⟨s_mul_49, hr_mul_49, hpc_mul_49, hm_mul_49, hrd_mul_49, hfr_mul_49⟩
  let w_mul_49 : Word := (x0 * y3)
  have hval_mul_49 : s_mul_49.getReg .x11 = w_mul_49 := by rw [hrd_mul_49 (by decide), h_mul_t0_48, h_mul_a6_48]
  have hrun_mul_49 := RunsWithin.thenDo hrun_mul_48 hr_mul_49
  have hp_mul_49 := hp_mul_48.step hfr_mul_49 (by decide)
  have h_mul_t6_49 : s_mul_49.getReg .x31 = w_mul_47 := by rw [hfr_mul_49 .x31 (by decide), hfr_mul_48 .x31, hval_mul_47]
  rcases step_add (regions := regions) (Prog.f_388 s_mul_49 hpc_mul_49) hpc_mul_49 with ⟨s_mul_50, hr_mul_50, hpc_mul_50, hm_mul_50, hrd_mul_50, hfr_mul_50⟩
  let w_mul_50 : Word := (w_mul_47 + w_mul_49)
  have hval_mul_50 : s_mul_50.getReg .x31 = w_mul_50 := by rw [hrd_mul_50 (by decide), h_mul_t6_49, hval_mul_49]
  have hrun_mul_50 := RunsWithin.thenDo hrun_mul_49 hr_mul_50
  have hp_mul_50 := hp_mul_49.step hfr_mul_50 (by decide)
  have h_mul_t1_50 : s_mul_50.getReg .x6 = x1 := by rw [hfr_mul_50 .x6 (by decide), hfr_mul_49 .x6 (by decide), hfr_mul_48 .x6, hfr_mul_47 .x6 (by decide), hfr_mul_46 .x6 (by decide), hfr_mul_45 .x6 (by decide), hfr_mul_44 .x6 (by decide), hfr_mul_43 .x6 (by decide), hfr_mul_42 .x6 (by decide), hfr_mul_41 .x6 (by decide), hfr_mul_40 .x6 (by decide), hfr_mul_39 .x6 (by decide), hfr_mul_38 .x6 (by decide), hfr_mul_37 .x6 (by decide), h_mul_t1_36]
  have h_mul_a5_50 : s_mul_50.getReg .x15 = y2 := by rw [hfr_mul_50 .x15 (by decide), hfr_mul_49 .x15 (by decide), hfr_mul_48 .x15, hfr_mul_47 .x15 (by decide), hfr_mul_46 .x15 (by decide), hfr_mul_45 .x15 (by decide), hfr_mul_44 .x15 (by decide), hfr_mul_43 .x15 (by decide), hfr_mul_42 .x15 (by decide), hfr_mul_41 .x15 (by decide), hfr_mul_40 .x15 (by decide), hfr_mul_39 .x15 (by decide), hfr_mul_38 .x15 (by decide), hfr_mul_37 .x15 (by decide), hfr_mul_36 .x15 (by decide), hfr_mul_35 .x15 (by decide), hfr_mul_34 .x15 (by decide), hfr_mul_33 .x15 (by decide), hfr_mul_32 .x15 (by decide), hfr_mul_31 .x15 (by decide), h_mul_a5_30]
  rcases step_mul (regions := regions) (Prog.f_389 s_mul_50 hpc_mul_50) hpc_mul_50 with ⟨s_mul_51, hr_mul_51, hpc_mul_51, hm_mul_51, hrd_mul_51, hfr_mul_51⟩
  let w_mul_51 : Word := (x1 * y2)
  have hval_mul_51 : s_mul_51.getReg .x11 = w_mul_51 := by rw [hrd_mul_51 (by decide), h_mul_t1_50, h_mul_a5_50]
  have hrun_mul_51 := RunsWithin.thenDo hrun_mul_50 hr_mul_51
  have hp_mul_51 := hp_mul_50.step hfr_mul_51 (by decide)
  have h_mul_t6_51 : s_mul_51.getReg .x31 = w_mul_50 := by rw [hfr_mul_51 .x31 (by decide), hval_mul_50]
  rcases step_add (regions := regions) (Prog.f_390 s_mul_51 hpc_mul_51) hpc_mul_51 with ⟨s_mul_52, hr_mul_52, hpc_mul_52, hm_mul_52, hrd_mul_52, hfr_mul_52⟩
  let w_mul_52 : Word := (w_mul_50 + w_mul_51)
  have hval_mul_52 : s_mul_52.getReg .x31 = w_mul_52 := by rw [hrd_mul_52 (by decide), h_mul_t6_51, hval_mul_51]
  have hrun_mul_52 := RunsWithin.thenDo hrun_mul_51 hr_mul_52
  have hp_mul_52 := hp_mul_51.step hfr_mul_52 (by decide)
  have h_mul_t2_52 : s_mul_52.getReg .x7 = x2 := by rw [hfr_mul_52 .x7 (by decide), hfr_mul_51 .x7 (by decide), hfr_mul_50 .x7 (by decide), hfr_mul_49 .x7 (by decide), hfr_mul_48 .x7, hfr_mul_47 .x7 (by decide), hfr_mul_46 .x7 (by decide), hfr_mul_45 .x7 (by decide), hfr_mul_44 .x7 (by decide), hfr_mul_43 .x7 (by decide), h_mul_t2_42]
  have h_mul_a4_52 : s_mul_52.getReg .x14 = y1 := by rw [hfr_mul_52 .x14 (by decide), hfr_mul_51 .x14 (by decide), hfr_mul_50 .x14 (by decide), hfr_mul_49 .x14 (by decide), hfr_mul_48 .x14, hfr_mul_47 .x14 (by decide), hfr_mul_46 .x14 (by decide), hfr_mul_45 .x14 (by decide), hfr_mul_44 .x14 (by decide), hfr_mul_43 .x14 (by decide), hfr_mul_42 .x14 (by decide), hfr_mul_41 .x14 (by decide), hfr_mul_40 .x14 (by decide), hfr_mul_39 .x14 (by decide), hfr_mul_38 .x14 (by decide), hfr_mul_37 .x14 (by decide), h_mul_a4_36]
  rcases step_mul (regions := regions) (Prog.f_391 s_mul_52 hpc_mul_52) hpc_mul_52 with ⟨s_mul_53, hr_mul_53, hpc_mul_53, hm_mul_53, hrd_mul_53, hfr_mul_53⟩
  let w_mul_53 : Word := (x2 * y1)
  have hval_mul_53 : s_mul_53.getReg .x11 = w_mul_53 := by rw [hrd_mul_53 (by decide), h_mul_t2_52, h_mul_a4_52]
  have hrun_mul_53 := RunsWithin.thenDo hrun_mul_52 hr_mul_53
  have hp_mul_53 := hp_mul_52.step hfr_mul_53 (by decide)
  have h_mul_t6_53 : s_mul_53.getReg .x31 = w_mul_52 := by rw [hfr_mul_53 .x31 (by decide), hval_mul_52]
  rcases step_add (regions := regions) (Prog.f_392 s_mul_53 hpc_mul_53) hpc_mul_53 with ⟨s_mul_54, hr_mul_54, hpc_mul_54, hm_mul_54, hrd_mul_54, hfr_mul_54⟩
  let w_mul_54 : Word := (w_mul_52 + w_mul_53)
  have hval_mul_54 : s_mul_54.getReg .x31 = w_mul_54 := by rw [hrd_mul_54 (by decide), h_mul_t6_53, hval_mul_53]
  have hrun_mul_54 := RunsWithin.thenDo hrun_mul_53 hr_mul_54
  have hp_mul_54 := hp_mul_53.step hfr_mul_54 (by decide)
  have h_mul_t3_54 : s_mul_54.getReg .x28 = x3 := by rw [hfr_mul_54 .x28 (by decide), hfr_mul_53 .x28 (by decide), hfr_mul_52 .x28 (by decide), hfr_mul_51 .x28 (by decide), hfr_mul_50 .x28 (by decide), hfr_mul_49 .x28 (by decide), hfr_mul_48 .x28, hfr_mul_47 .x28 (by decide), hfr_mul_46 .x28 (by decide), hfr_mul_45 .x28 (by decide), hfr_mul_44 .x28 (by decide), hfr_mul_43 .x28 (by decide), hfr_mul_42 .x28 (by decide), hfr_mul_41 .x28 (by decide), hfr_mul_40 .x28 (by decide), hfr_mul_39 .x28 (by decide), hfr_mul_38 .x28 (by decide), hfr_mul_37 .x28 (by decide), hfr_mul_36 .x28 (by decide), hfr_mul_35 .x28 (by decide), hfr_mul_34 .x28 (by decide), hfr_mul_33 .x28 (by decide), hfr_mul_32 .x28 (by decide), hfr_mul_31 .x28 (by decide), hfr_mul_30 .x28 (by decide), hfr_mul_29 .x28 (by decide), hfr_mul_28 .x28 (by decide), hfr_mul_27 .x28 (by decide), hfr_mul_26 .x28 (by decide), hfr_mul_25 .x28 (by decide), hfr_mul_24 .x28, hfr_mul_23 .x28 (by decide), hfr_mul_22 .x28 (by decide), hfr_mul_21 .x28 (by decide), hfr_mul_20 .x28 (by decide), hfr_mul_19 .x28 (by decide), hfr_mul_18 .x28 (by decide), hfr_mul_17 .x28 (by decide), hfr_mul_16 .x28 (by decide), hfr_mul_15 .x28 (by decide), hfr_mul_14 .x28 (by decide), hfr_mul_13 .x28 (by decide), hfr_mul_12 .x28 (by decide), hfr_mul_11 .x28 (by decide), hfr_mul_10 .x28, hfr_mul_9 .x28 (by decide), hfr_mul_8 .x28 (by decide), hfr_mul_7 .x28 (by decide), hfr_mul_6 .x28 (by decide), hfr_mul_5 .x28 (by decide), hval_mul_4]
  have h_mul_a3_54 : s_mul_54.getReg .x13 = y0 := by rw [hfr_mul_54 .x13 (by decide), hfr_mul_53 .x13 (by decide), hfr_mul_52 .x13 (by decide), hfr_mul_51 .x13 (by decide), hfr_mul_50 .x13 (by decide), hfr_mul_49 .x13 (by decide), hfr_mul_48 .x13, hfr_mul_47 .x13 (by decide), hfr_mul_46 .x13 (by decide), hfr_mul_45 .x13 (by decide), hfr_mul_44 .x13 (by decide), hfr_mul_43 .x13 (by decide), h_mul_a3_42]
  rcases step_mul (regions := regions) (Prog.f_393 s_mul_54 hpc_mul_54) hpc_mul_54 with ⟨s_mul_55, hr_mul_55, hpc_mul_55, hm_mul_55, hrd_mul_55, hfr_mul_55⟩
  let w_mul_55 : Word := (x3 * y0)
  have hval_mul_55 : s_mul_55.getReg .x11 = w_mul_55 := by rw [hrd_mul_55 (by decide), h_mul_t3_54, h_mul_a3_54]
  have hrun_mul_55 := RunsWithin.thenDo hrun_mul_54 hr_mul_55
  have hp_mul_55 := hp_mul_54.step hfr_mul_55 (by decide)
  have h_mul_t6_55 : s_mul_55.getReg .x31 = w_mul_54 := by rw [hfr_mul_55 .x31 (by decide), hval_mul_54]
  rcases step_add (regions := regions) (Prog.f_394 s_mul_55 hpc_mul_55) hpc_mul_55 with ⟨s_mul_56, hr_mul_56, hpc_mul_56, hm_mul_56, hrd_mul_56, hfr_mul_56⟩
  let w_mul_56 : Word := (w_mul_54 + w_mul_55)
  have hval_mul_56 : s_mul_56.getReg .x31 = w_mul_56 := by rw [hrd_mul_56 (by decide), h_mul_t6_55, hval_mul_55]
  have hrun_mul_56 := RunsWithin.thenDo hrun_mul_55 hr_mul_56
  have hp_mul_56 := hp_mul_55.step hfr_mul_56 (by decide)
  have h_mul_a0_56 : s_mul_56.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_mul_56 .x10 (by decide), hfr_mul_55 .x10 (by decide), hfr_mul_54 .x10 (by decide), hfr_mul_53 .x10 (by decide), hfr_mul_52 .x10 (by decide), hfr_mul_51 .x10 (by decide), hfr_mul_50 .x10 (by decide), hfr_mul_49 .x10 (by decide), hfr_mul_48 .x10, h_mul_a0_47]
  rcases step_sd (Prog.f_395 s_mul_56 hpc_mul_56) hpc_mul_56
    (by rw [h_mul_a0_56, bv64_add_off _ 24 _ rfl]; exact hdst.acc24.1)
    (by rw [h_mul_a0_56, bv64_add_off _ 24 _ rfl]; exact hdst.acc24.2 true)
    with ⟨s_mul_57, hr_mul_57, hpc_mul_57, hms_mul_57, hmo_mul_57, hfr_mul_57⟩
  have hrun_mul_57 := RunsWithin.thenDo hrun_mul_56 hr_mul_57
  have hp_mul_57 := hp_mul_56.of_all hfr_mul_57
  rw [h_mul_a0_56, bv64_add_off _ 24 _ rfl, hval_mul_56] at hms_mul_57
  rw [h_mul_a0_56, bv64_add_off _ 24 _ rfl] at hmo_mul_57
  have h_mul_ra_57 : s_mul_57.getReg .x1 = pcOf retIdx := by rw [hfr_mul_57 .x1, hfr_mul_56 .x1 (by decide), hfr_mul_55 .x1 (by decide), hfr_mul_54 .x1 (by decide), hfr_mul_53 .x1 (by decide), hfr_mul_52 .x1 (by decide), hfr_mul_51 .x1 (by decide), hfr_mul_50 .x1 (by decide), hfr_mul_49 .x1 (by decide), hfr_mul_48 .x1, hfr_mul_47 .x1 (by decide), hfr_mul_46 .x1 (by decide), hfr_mul_45 .x1 (by decide), hfr_mul_44 .x1 (by decide), hfr_mul_43 .x1 (by decide), hfr_mul_42 .x1 (by decide), hfr_mul_41 .x1 (by decide), hfr_mul_40 .x1 (by decide), hfr_mul_39 .x1 (by decide), hfr_mul_38 .x1 (by decide), hfr_mul_37 .x1 (by decide), hfr_mul_36 .x1 (by decide), hfr_mul_35 .x1 (by decide), hfr_mul_34 .x1 (by decide), hfr_mul_33 .x1 (by decide), hfr_mul_32 .x1 (by decide), hfr_mul_31 .x1 (by decide), hfr_mul_30 .x1 (by decide), hfr_mul_29 .x1 (by decide), hfr_mul_28 .x1 (by decide), hfr_mul_27 .x1 (by decide), hfr_mul_26 .x1 (by decide), hfr_mul_25 .x1 (by decide), hfr_mul_24 .x1, hfr_mul_23 .x1 (by decide), hfr_mul_22 .x1 (by decide), hfr_mul_21 .x1 (by decide), hfr_mul_20 .x1 (by decide), hfr_mul_19 .x1 (by decide), hfr_mul_18 .x1 (by decide), hfr_mul_17 .x1 (by decide), hfr_mul_16 .x1 (by decide), hfr_mul_15 .x1 (by decide), hfr_mul_14 .x1 (by decide), hfr_mul_13 .x1 (by decide), hfr_mul_12 .x1 (by decide), hfr_mul_11 .x1 (by decide), hfr_mul_10 .x1, hfr_mul_9 .x1 (by decide), hfr_mul_8 .x1 (by decide), hfr_mul_7 .x1 (by decide), hfr_mul_6 .x1 (by decide), hfr_mul_5 .x1 (by decide), hfr_mul_4 .x1 (by decide), hfr_mul_3 .x1 (by decide), hfr_mul_2 .x1 (by decide), hfr_mul_1 .x1 (by decide), hra]
  rcases step_jalr_ret (regions := regions) (Prog.f_396 s_mul_57 hpc_mul_57) hpc_mul_57 h_mul_ra_57 hret with ⟨s_mul_58, hr_mul_58, hpc_mul_58, hm_mul_58, hfr_mul_58⟩
  have hrun_mul_58 := RunsWithin.thenDo hrun_mul_57 hr_mul_58
  have hp_mul_58 := hp_mul_57.of_all hfr_mul_58
  have hm_out : MemEqOutside s s_mul_58 dst (dst + 32) := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((memEqOutside_of_mem_eq hm_mul_1).trans (memEqOutside_of_mem_eq hm_mul_2)).trans (memEqOutside_of_mem_eq hm_mul_3)).trans (memEqOutside_of_mem_eq hm_mul_4)).trans (memEqOutside_of_mem_eq hm_mul_5)).trans (memEqOutside_of_mem_eq hm_mul_6)).trans (memEqOutside_of_mem_eq hm_mul_7)).trans (memEqOutside_of_mem_eq hm_mul_8)).trans (memEqOutside_of_mem_eq hm_mul_9)).trans (memEqOutside_of_store hmo_mul_10 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_mul_11)).trans (memEqOutside_of_mem_eq hm_mul_12)).trans (memEqOutside_of_mem_eq hm_mul_13)).trans (memEqOutside_of_mem_eq hm_mul_14)).trans (memEqOutside_of_mem_eq hm_mul_15)).trans (memEqOutside_of_mem_eq hm_mul_16)).trans (memEqOutside_of_mem_eq hm_mul_17)).trans (memEqOutside_of_mem_eq hm_mul_18)).trans (memEqOutside_of_mem_eq hm_mul_19)).trans (memEqOutside_of_mem_eq hm_mul_20)).trans (memEqOutside_of_mem_eq hm_mul_21)).trans (memEqOutside_of_mem_eq hm_mul_22)).trans (memEqOutside_of_mem_eq hm_mul_23)).trans (memEqOutside_of_store hmo_mul_24 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_mul_25)).trans (memEqOutside_of_mem_eq hm_mul_26)).trans (memEqOutside_of_mem_eq hm_mul_27)).trans (memEqOutside_of_mem_eq hm_mul_28)).trans (memEqOutside_of_mem_eq hm_mul_29)).trans (memEqOutside_of_mem_eq hm_mul_30)).trans (memEqOutside_of_mem_eq hm_mul_31)).trans (memEqOutside_of_mem_eq hm_mul_32)).trans (memEqOutside_of_mem_eq hm_mul_33)).trans (memEqOutside_of_mem_eq hm_mul_34)).trans (memEqOutside_of_mem_eq hm_mul_35)).trans (memEqOutside_of_mem_eq hm_mul_36)).trans (memEqOutside_of_mem_eq hm_mul_37)).trans (memEqOutside_of_mem_eq hm_mul_38)).trans (memEqOutside_of_mem_eq hm_mul_39)).trans (memEqOutside_of_mem_eq hm_mul_40)).trans (memEqOutside_of_mem_eq hm_mul_41)).trans (memEqOutside_of_mem_eq hm_mul_42)).trans (memEqOutside_of_mem_eq hm_mul_43)).trans (memEqOutside_of_mem_eq hm_mul_44)).trans (memEqOutside_of_mem_eq hm_mul_45)).trans (memEqOutside_of_mem_eq hm_mul_46)).trans (memEqOutside_of_mem_eq hm_mul_47)).trans (memEqOutside_of_store hmo_mul_48 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_mul_49)).trans (memEqOutside_of_mem_eq hm_mul_50)).trans (memEqOutside_of_mem_eq hm_mul_51)).trans (memEqOutside_of_mem_eq hm_mul_52)).trans (memEqOutside_of_mem_eq hm_mul_53)).trans (memEqOutside_of_mem_eq hm_mul_54)).trans (memEqOutside_of_mem_eq hm_mul_55)).trans (memEqOutside_of_mem_eq hm_mul_56)).trans (memEqOutside_of_store hmo_mul_57 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)).trans (memEqOutside_of_mem_eq hm_mul_58))
  have hl0 : s_mul_58.getMem (BitVec.ofNat 64 dst) = w_mul_9 := by rw [getMem_of_mem_eq hm_mul_58, hmo_mul_57 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_mul_56, getMem_of_mem_eq hm_mul_55, getMem_of_mem_eq hm_mul_54, getMem_of_mem_eq hm_mul_53, getMem_of_mem_eq hm_mul_52, getMem_of_mem_eq hm_mul_51, getMem_of_mem_eq hm_mul_50, getMem_of_mem_eq hm_mul_49, hmo_mul_48 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_mul_47, getMem_of_mem_eq hm_mul_46, getMem_of_mem_eq hm_mul_45, getMem_of_mem_eq hm_mul_44, getMem_of_mem_eq hm_mul_43, getMem_of_mem_eq hm_mul_42, getMem_of_mem_eq hm_mul_41, getMem_of_mem_eq hm_mul_40, getMem_of_mem_eq hm_mul_39, getMem_of_mem_eq hm_mul_38, getMem_of_mem_eq hm_mul_37, getMem_of_mem_eq hm_mul_36, getMem_of_mem_eq hm_mul_35, getMem_of_mem_eq hm_mul_34, getMem_of_mem_eq hm_mul_33, getMem_of_mem_eq hm_mul_32, getMem_of_mem_eq hm_mul_31, getMem_of_mem_eq hm_mul_30, getMem_of_mem_eq hm_mul_29, getMem_of_mem_eq hm_mul_28, getMem_of_mem_eq hm_mul_27, getMem_of_mem_eq hm_mul_26, getMem_of_mem_eq hm_mul_25, hmo_mul_24 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_mul_23, getMem_of_mem_eq hm_mul_22, getMem_of_mem_eq hm_mul_21, getMem_of_mem_eq hm_mul_20, getMem_of_mem_eq hm_mul_19, getMem_of_mem_eq hm_mul_18, getMem_of_mem_eq hm_mul_17, getMem_of_mem_eq hm_mul_16, getMem_of_mem_eq hm_mul_15, getMem_of_mem_eq hm_mul_14, getMem_of_mem_eq hm_mul_13, getMem_of_mem_eq hm_mul_12, getMem_of_mem_eq hm_mul_11, hms_mul_10]
  have hl1 : s_mul_58.getMem (BitVec.ofNat 64 (dst + 8)) = w_mul_22 := by rw [getMem_of_mem_eq hm_mul_58, hmo_mul_57 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_mul_56, getMem_of_mem_eq hm_mul_55, getMem_of_mem_eq hm_mul_54, getMem_of_mem_eq hm_mul_53, getMem_of_mem_eq hm_mul_52, getMem_of_mem_eq hm_mul_51, getMem_of_mem_eq hm_mul_50, getMem_of_mem_eq hm_mul_49, hmo_mul_48 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_mul_47, getMem_of_mem_eq hm_mul_46, getMem_of_mem_eq hm_mul_45, getMem_of_mem_eq hm_mul_44, getMem_of_mem_eq hm_mul_43, getMem_of_mem_eq hm_mul_42, getMem_of_mem_eq hm_mul_41, getMem_of_mem_eq hm_mul_40, getMem_of_mem_eq hm_mul_39, getMem_of_mem_eq hm_mul_38, getMem_of_mem_eq hm_mul_37, getMem_of_mem_eq hm_mul_36, getMem_of_mem_eq hm_mul_35, getMem_of_mem_eq hm_mul_34, getMem_of_mem_eq hm_mul_33, getMem_of_mem_eq hm_mul_32, getMem_of_mem_eq hm_mul_31, getMem_of_mem_eq hm_mul_30, getMem_of_mem_eq hm_mul_29, getMem_of_mem_eq hm_mul_28, getMem_of_mem_eq hm_mul_27, getMem_of_mem_eq hm_mul_26, getMem_of_mem_eq hm_mul_25, hms_mul_24]
  have hl2 : s_mul_58.getMem (BitVec.ofNat 64 (dst + 16)) = w_mul_44 := by rw [getMem_of_mem_eq hm_mul_58, hmo_mul_57 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm_mul_56, getMem_of_mem_eq hm_mul_55, getMem_of_mem_eq hm_mul_54, getMem_of_mem_eq hm_mul_53, getMem_of_mem_eq hm_mul_52, getMem_of_mem_eq hm_mul_51, getMem_of_mem_eq hm_mul_50, getMem_of_mem_eq hm_mul_49, hms_mul_48]
  have hl3 : s_mul_58.getMem (BitVec.ofNat 64 (dst + 24)) = w_mul_56 := by rw [getMem_of_mem_eq hm_mul_58, hms_mul_57]
  have hval : read256Bv s_mul_58 dst = read256Bv s x * read256Bv s y := by
    rw [read256Bv_eq_pack4Bv, read256Bv_eq_pack4Bv, read256Bv_eq_pack4Bv, hl0, hl1, hl2, hl3]
    exact pack4Bv_mul_unrolled x0 x1 x2 x3 y0 y1 y2 y3
  exact ⟨s_mul_58, RunsWithin.mono hrun_mul_58 (by decide), hpc_mul_58, hval, hm_out, hp_mul_58⟩
/-! ## 6. `udiv248_r31`: Radix-`2^31` Hardware-`DIVU` 248-bit / 128-bit Division -/

def UdKeepRegs : List Reg :=
  [.x1, .x3, .x4, .x8, .x9, .x10, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

def PreservesUdKeep (s s' : State) : Prop :=
  ∀ r ∈ UdKeepRegs, s'.getReg r = s.getReg r

theorem PreservesUdKeep.refl (s : State) : PreservesUdKeep s s := fun _ _ => rfl
theorem PreservesUdKeep.trans {s1 s2 s3 : State} (h1 : PreservesUdKeep s1 s2) (h2 : PreservesUdKeep s2 s3) :
    PreservesUdKeep s1 s3 := fun r hr => (h2 r hr).trans (h1 r hr)
theorem PreservesUdKeep.step {s0 s1 s2 : State} {rd : Reg}
    (h1 : PreservesUdKeep s0 s1) (h2 : RegsEqExcept s1 s2 [rd]) (hrd : rd ∉ UdKeepRegs) :
    PreservesUdKeep s0 s2 := fun r hr => by
  have hne : r ≠ rd := fun heq => hrd (heq ▸ hr)
  rw [h2 r (by simpa using hne), h1 r hr]
theorem PreservesUdKeep.of_all {s0 s1 s2 : State}
    (h1 : PreservesUdKeep s0 s1) (h2 : ∀ r, s2.getReg r = s1.getReg r) :
    PreservesUdKeep s0 s2 := fun r hr => (h2 r).trans (h1 r hr)
theorem PreservesUdKeep.cs {s s' : State} (h : PreservesUdKeep s s') : PreservesCalleeSaved s s' :=
  fun r hr => h r (by simp only [CalleeSavedRegs, UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)

private theorem step_ud_norm_bit (regions : MemoryRegions) (s : State)
    (idx sh test_sh sh_cur D : Nat)
    (hf0 : fetch Prog.image s = some (.base (.SRLI .x5 .x17 (BitVec.ofNat 6 test_sh))))
    (hf1 : ∀ s1, s1.pc = pcOf (idx + 1) → fetch Prog.image s1 = some (.base (.BEQ .x5 .x0 12#13)))
    (hf2 : ∀ s2, s2.pc = pcOf (idx + 2) → fetch Prog.image s2 = some (.base (.SRLI .x17 .x17 (BitVec.ofNat 6 sh))))
    (hf3 : ∀ s3, s3.pc = pcOf (idx + 3) → fetch Prog.image s3 = some (.base (.ADDI .x16 .x16 (BitVec.ofNat 12 sh))))
    (hpc : s.pc = pcOf idx)
    (hidx_tgt : pcOf (idx + 1) + signExtend13 12#13 = pcOf (idx + 4))
    (hse_sh : signExtend12 (BitVec.ofNat 12 sh) = BitVec.ofNat 64 sh)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 sh_cur)
    (ha7 : (s.getReg .x17).toNat = D / 2 ^ sh_cur)
    (hsh_lt : sh < 32) (htest_lt : test_sh < 64) (hsh_cur_lt : sh_cur < 128)
    (hhi : D / 2 ^ sh_cur < 2 ^ (test_sh + sh))
    (hge31 : 31 ≤ test_sh - sh)
    (hlo : sh_cur > 0 → 2 ^ 31 ≤ D / 2 ^ sh_cur)
    (hD_lt : D < 2 ^ 128) :
    ∃ (s' : State) (sh_next : Nat), RunsWithin regions Prog.image s s' 4 ∧
      s'.pc = pcOf (idx + 4) ∧ s'.mem = s.mem ∧
      s'.getReg .x16 = BitVec.ofNat 64 sh_next ∧
      (s'.getReg .x17).toNat = D / 2 ^ sh_next ∧
      D / 2 ^ sh_next < 2 ^ test_sh ∧
      (sh_next > 0 → 2 ^ 31 ≤ D / 2 ^ sh_next) ∧
      sh_next < 128 ∧
      RegsEqExcept s s' [.x5, .x16, .x17] := by
  rcases step_srli (regions := regions) hf0 hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : (s1.getReg .x5).toNat = (D / 2 ^ sh_cur) / 2 ^ test_sh := by
    rw [hrd1 (by decide), srli_toNat, ha7, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hz : s1.getReg .x5 = 0#64
  · rcases step_beq_true (regions := regions) (hf1 s1 hpc1) hpc1 (by rw [hz, getReg_x0]) hidx_tgt with ⟨s2, hr2, hpc2, hm2, hfr2⟩
    have hdiv0 : (D / 2 ^ sh_cur) / 2 ^ test_sh = 0 := by rw [← ht0_1, hz]; rfl
    have hlt' : D / 2 ^ sh_cur < 2 ^ test_sh := by
      by_contra hge
      have := Nat.div_pos (Nat.le_of_not_lt hge) (Nat.two_pow_pos test_sh); omega
    refine ⟨s2, sh_cur, RunsWithin.mono (RunsWithin.thenDo hr1 hr2) (by omega), hpc2, hm2.trans hm1,
      by rw [hfr2 .x16, hfr1 .x16 (by decide), ha6],
      by rw [hfr2 .x17, hfr1 .x17 (by decide), ha7], hlt', hlo, hsh_cur_lt, ?_⟩
    intro r hr; rw [hfr2 r, hfr1 r (by intro h; simp at h; subst h; apply hr; simp)]
  · rcases step_beq_false (regions := regions) (hf1 s1 hpc1) hpc1 (by rw [getReg_x0]; exact hz) with ⟨s2, hr2, hpc2, hm2, hfr2⟩
    rcases step_srli (regions := regions) (hf2 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_addi (regions := regions) (hf3 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hdiv_pos : 0 < (D / 2 ^ sh_cur) / 2 ^ test_sh := by
      rw [← ht0_1]; by_contra h; exact hz (BitVec.eq_of_toNat_eq (by simp; omega))
    have hge_test : 2 ^ test_sh ≤ D / 2 ^ sh_cur := by
      by_contra hlt; rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)] at hdiv_pos; omega
    have hpow_add : 2 ^ (sh_cur + sh) = 2 ^ sh_cur * 2 ^ sh := Nat.pow_add 2 sh_cur sh
    have ha7_4 : (s4.getReg .x17).toNat = D / 2 ^ (sh_cur + sh) := by
      rw [hfr4 .x17 (by decide), hrd3 (by decide), srli_toNat, hfr2 .x17, hfr1 .x17 (by decide), ha7,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.div_div_eq_div_mul, ← hpow_add]
    have ha6_4 : s4.getReg .x16 = BitVec.ofNat 64 (sh_cur + sh) := by
      rw [hrd4 (by decide), hfr3 .x16 (by decide), hfr2 .x16, hfr1 .x16 (by decide), ha6, hse_sh, ← BitVec.ofNat_add]
    have hlt_new : D / 2 ^ (sh_cur + sh) < 2 ^ test_sh := by
      rw [hpow_add, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mpr (by rw [← Nat.pow_add]; exact hhi)
    have hge_new : 2 ^ 31 ≤ D / 2 ^ (sh_cur + sh) := by
      rw [hpow_add, ← Nat.div_div_eq_div_mul]
      have h1 : 2 ^ (test_sh - sh) ≤ (D / 2 ^ sh_cur) / 2 ^ sh :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh)).mpr (by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]; exact hge_test)
      exact le_trans (Nat.pow_le_pow_right (by decide) hge31) h1
    have hsh_bound : sh_cur + sh < 128 := by
      by_contra hbig
      have h1 : 2 ^ 128 ≤ 2 ^ (sh_cur + sh) := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hbig)
      have h2 : D / 2 ^ (sh_cur + sh) = 0 := Nat.div_eq_of_lt (by omega)
      omega
    refine ⟨s4, sh_cur + sh, (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4), hpc4, hm4.trans (hm3.trans (hm2.trans hm1)),
      ha6_4, ha7_4, hlt_new, fun _ => hge_new, hsh_bound, ?_⟩
    intro r hr
    have hne5 : r ≠ .x5 := fun h => hr (by simp [h])
    have hne16 : r ≠ .x16 := fun h => hr (by simp [h])
    have hne17 : r ≠ .x17 := fun h => hr (by simp [h])
    rw [hfr4 r (by simp [hne16]), hfr3 r (by simp [hne17]), hfr2 r, hfr1 r (by simp [hne5])]

private theorem spec_ud_norm (regions : MemoryRegions) (s : State) (d0 d1 : Word)
    (hpc : s.pc = pcOf 450)
    (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hD1 : 1 ≤ pack2 d0 d1) :
    ∃ (s' : State) (sh : Nat), RunsWithin regions Prog.image s s' 32 ∧
      s'.pc = pcOf 487 ∧ s'.mem = s.mem ∧
      s'.getReg .x16 = BitVec.ofNat 64 sh ∧
      (s'.getReg .x17).toNat = pack2 d0 d1 / 2 ^ sh ∧
      sh ≤ 96 ∧
      ((sh = 0 ∧ pack2 d0 d1 < 2 ^ 32) ∨ (2 ^ 31 ≤ pack2 d0 d1 / 2 ^ sh ∧ pack2 d0 d1 / 2 ^ sh < 2 ^ 32)) ∧
      RegsEqExcept s s' [.x5, .x6, .x16, .x17] := by
  let D := pack2 d0 d1
  have hD_lt : D < 2 ^ 128 := pack2_lt d0 d1
  have hnorm_chain : ∀ (sn : State) (sh0 : Nat),
      sn.pc = pcOf 463 →
      sn.getReg .x16 = BitVec.ofNat 64 sh0 →
      (sn.getReg .x17).toNat = D / 2 ^ sh0 →
      sh0 < 128 → D / 2 ^ sh0 < 2 ^ 64 → (sh0 > 0 → 2 ^ 31 ≤ D / 2 ^ sh0) →
      ∃ (sf : State) (sh : Nat), RunsWithin regions Prog.image sn sf 24 ∧
        sf.pc = pcOf 487 ∧ sf.mem = sn.mem ∧
        sf.getReg .x16 = BitVec.ofNat 64 sh ∧
        (sf.getReg .x17).toNat = D / 2 ^ sh ∧
        sh ≤ 96 ∧
        ((sh = 0 ∧ D < 2 ^ 32) ∨ (2 ^ 31 ≤ D / 2 ^ sh ∧ D / 2 ^ sh < 2 ^ 32)) ∧
        RegsEqExcept sn sf [.x5, .x16, .x17] := by
    intro sn sh0 hpc0 ha6_0 ha7_0 hsh0 hhi0 hlo0
    rcases step_ud_norm_bit regions sn 463 16 48 sh0 D (Prog.f_463 sn hpc0) Prog.f_464 Prog.f_465 Prog.f_466 hpc0 (by decide) (by decide) ha6_0 ha7_0 (by omega) (by omega) hsh0 hhi0 (by omega) hlo0 hD_lt with ⟨s1, sh1, hr1, hpc1, hm1, ha6_1, ha7_1, hhi1, hlo1, hsh1, hfr1⟩
    rcases step_ud_norm_bit regions s1 467 8 40 sh1 D (Prog.f_467 s1 hpc1) Prog.f_468 Prog.f_469 Prog.f_470 hpc1 (by decide) (by decide) ha6_1 ha7_1 (by omega) (by omega) hsh1 hhi1 (by omega) hlo1 hD_lt with ⟨s2, sh2, hr2, hpc2, hm2, ha6_2, ha7_2, hhi2, hlo2, hsh2, hfr2⟩
    rcases step_ud_norm_bit regions s2 471 4 36 sh2 D (Prog.f_471 s2 hpc2) Prog.f_472 Prog.f_473 Prog.f_474 hpc2 (by decide) (by decide) ha6_2 ha7_2 (by omega) (by omega) hsh2 hhi2 (by omega) hlo2 hD_lt with ⟨s3, sh3, hr3, hpc3, hm3, ha6_3, ha7_3, hhi3, hlo3, hsh3, hfr3⟩
    rcases step_ud_norm_bit regions s3 475 2 34 sh3 D (Prog.f_475 s3 hpc3) Prog.f_476 Prog.f_477 Prog.f_478 hpc3 (by decide) (by decide) ha6_3 ha7_3 (by omega) (by omega) hsh3 hhi3 (by omega) hlo3 hD_lt with ⟨s4, sh4, hr4, hpc4, hm4, ha6_4, ha7_4, hhi4, hlo4, hsh4, hfr4⟩
    rcases step_ud_norm_bit regions s4 479 1 33 sh4 D (Prog.f_479 s4 hpc4) Prog.f_480 Prog.f_481 Prog.f_482 hpc4 (by decide) (by decide) ha6_4 ha7_4 (by omega) (by omega) hsh4 hhi4 (by omega) hlo4 hD_lt with ⟨s5, sh5, hr5, hpc5, hm5, ha6_5, ha7_5, hhi5, hlo5, hsh5, hfr5⟩
    rcases step_ud_norm_bit regions s5 483 1 32 sh5 D (Prog.f_483 s5 hpc5) Prog.f_484 Prog.f_485 Prog.f_486 hpc5 (by decide) (by decide) ha6_5 ha7_5 (by omega) (by omega) hsh5 hhi5 (by omega) hlo5 hD_lt with ⟨s6, sh6, hr6, hpc6, hm6, ha6_6, ha7_6, hhi6, hlo6, hsh6, hfr6⟩
    have hsh6_96 : sh6 ≤ 96 := by
      by_cases h0 : sh6 = 0
      · omega
      · have hge := hlo6 (by omega)
        have hmul : 2 ^ 31 * 2 ^ sh6 ≤ D := (Nat.le_div_iff_mul_le (Nat.two_pow_pos sh6)).mp hge
        have hpow : 2 ^ (31 + sh6) < 2 ^ 128 := by rw [Nat.pow_add]; omega
        by_contra hgt
        have h128 : 128 ≤ 31 + sh6 := by omega
        have := Nat.pow_le_pow_right (n := 2) (by decide) h128; omega
    have hdisj : (sh6 = 0 ∧ D < 2 ^ 32) ∨ (2 ^ 31 ≤ D / 2 ^ sh6 ∧ D / 2 ^ sh6 < 2 ^ 32) := by
      by_cases h0 : sh6 = 0
      · left; refine ⟨h0, ?_⟩; subst h0; simpa using hhi6
      · right; exact ⟨hlo6 (by omega), hhi6⟩
    refine ⟨s6, sh6, (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6), hpc6,
      hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), ha6_6, ha7_6, hsh6_96, hdisj, ?_⟩
    intro r hr; rw [hfr6 r hr, hfr5 r hr, hfr4 r hr, hfr3 r hr, hfr2 r hr, hfr1 r hr]
  rcases step_srli (regions := regions) (Prog.f_450 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : (s1.getReg .x5).toNat = d1.toNat / 2 ^ 32 := by rw [hrd1 (by decide), srli_toNat, htp]; rfl
  by_cases h64 : s1.getReg .x5 ≠ 0#64
  · rcases step_bne_true (regions := regions) (Prog.f_451 s1 hpc1) hpc1 (by rw [getReg_x0]; exact h64) (target := 461) (by decide) with ⟨s2, hr2, hpc2, hm2, hfr2⟩
    rcases step_addi (regions := regions) (Prog.f_461 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_addi (regions := regions) (Prog.f_462 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have ha6_4 : s4.getReg .x16 = BitVec.ofNat 64 64 := by rw [hfr4 .x16 (by decide), hrd3 (by decide), getReg_x0]; rfl
    have ha7_4 : (s4.getReg .x17).toNat = D / 2 ^ 64 := by
      rw [hrd4 (by decide), hfr3 .x4 (by decide), hfr2 .x4, hfr1 .x4 (by decide), htp,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      dsimp [D, pack2]; have hd0 := d0.isLt; omega
    have hd1_ge : 2 ^ 32 ≤ d1.toNat := by
      by_contra hlt
      exact h64 (BitVec.eq_of_toNat_eq (by rw [ht0_1, Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)]; rfl))
    have hhi0 : D / 2 ^ 64 < 2 ^ 64 := by rw [← ha7_4]; exact (s4.getReg .x17).isLt
    have hlo0 : 64 > 0 → 2 ^ 31 ≤ D / 2 ^ 64 := fun _ => by
      dsimp [D, pack2]; have hd0 := d0.isLt; omega
    rcases hnorm_chain s4 64 hpc4 ha6_4 ha7_4 (by omega) hhi0 hlo0 with ⟨sf, sh, hrn, hpcf, hmf, ha6_f, ha7_f, hsh96, hdisj, hfrn⟩
    refine ⟨sf, sh, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hrn) (by omega),
      hpcf, hmf.trans (hm4.trans (hm3.trans (hm2.trans hm1))), ha6_f, ha7_f, hsh96, hdisj, ?_⟩
    intro r hr
    have hne5 : r ≠ .x5 := fun h => hr (by simp [h])
    have hne16 : r ≠ .x16 := fun h => hr (by simp [h])
    have hne17 : r ≠ .x17 := fun h => hr (by simp [h])
    rw [hfrn r (by simp [hne5, hne16, hne17]), hfr4 r (by simp [hne17]), hfr3 r (by simp [hne16]), hfr2 r, hfr1 r (by simp [hne5])]
  · have h64z : s1.getReg .x5 = 0#64 := Classical.not_not.mp h64
    have hd1_lt32 : d1.toNat < 2 ^ 32 := by
      have h0 : d1.toNat / 2 ^ 32 = 0 := by rw [← ht0_1, h64z]; rfl
      by_contra hge; have := Nat.div_pos (Nat.le_of_not_lt hge) (by decide : 0 < 2 ^ 32); omega
    rcases step_bne_false (regions := regions) (Prog.f_451 s1 hpc1) hpc1 (by rw [h64z, getReg_x0]) with ⟨s2, hr2, hpc2, hm2, hfr2⟩
    have htp_2 : s2.getReg .x4 = d1 := by rw [hfr2 .x4, hfr1 .x4 (by decide), htp]
    by_cases h32 : d1 ≠ 0#64
    · rcases step_bne_true (regions := regions) (Prog.f_452 s2 hpc2) hpc2 (by rw [htp_2, getReg_x0]; exact h32) (target := 456) (by decide) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
      rcases step_addi (regions := regions) (Prog.f_456 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
      rcases step_slli (regions := regions) (Prog.f_457 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
      rcases step_srli (regions := regions) (Prog.f_458 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
      rcases step_or (regions := regions) (Prog.f_459 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
      rcases step_jal (regions := regions) (Prog.f_460 s7 hpc7) hpc7 (target := 463) (by decide) with ⟨s8, hr8, hpc8, hm8, _, hfr8⟩
      have ha6_8 : s8.getReg .x16 = BitVec.ofNat 64 32 := by
        rw [hfr8 .x16 (by decide), hfr7 .x16 (by decide), hfr6 .x16 (by decide), hfr5 .x16 (by decide), hrd4 (by decide), getReg_x0]; rfl
      have ha7_8 : (s8.getReg .x17).toNat = D / 2 ^ 32 := by
        rw [hfr8 .x17 (by decide), hrd7 (by decide), hfr6 .x5 (by decide), hrd5 (by decide), hfr4 .x4 (by decide), hfr3 .x4, htp_2,
            hrd6 (by decide), hfr5 .x3 (by decide), hfr4 .x3 (by decide), hfr3 .x3, hfr2 .x3, hfr1 .x3 (by decide), hgp]
        have h32' : (32#6 : BitVec 6).toNat = 32 := rfl
        rw [h32', BitVec.or_comm]
        have hpair := pair_shr_toNat d0 d1 32 (by omega) (by omega)
        rw [show 64 - 32 = 32 by rfl] at hpair
        rw [hpair, Nat.mod_eq_of_lt]
        dsimp [D, pack2]; have hd0 := d0.isLt; omega
      have hd1_pos : 1 ≤ d1.toNat := by
        by_contra h0; exact h32 (BitVec.eq_of_toNat_eq (by simp; omega))
      have hlo0 : 32 > 0 → 2 ^ 31 ≤ D / 2 ^ 32 := fun _ => by
        dsimp [D, pack2]
        have h1 : 2 ^ 64 ≤ d0.toNat + 2 ^ 64 * d1.toNat := by omega
        have h2 := Nat.div_le_div_right (c := 2 ^ 32) h1
        omega
      rcases hnorm_chain s8 32 hpc8 ha6_8 ha7_8 (by omega) (by rw [← ha7_8]; exact (s8.getReg .x17).isLt) hlo0
        with ⟨sf, sh, hrn, hpcf, hmf, ha6_f, ha7_f, hsh96, hdisj, hfrn⟩
      refine ⟨sf, sh, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) hrn) (by omega),
        hpcf, hmf.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))),
        ha6_f, ha7_f, hsh96, hdisj, ?_⟩
      intro r hr
      by_cases hr0 : r = .x0
      · subst hr0; rfl
      · have hne5 : r ≠ .x5 := fun h => hr (by simp [h])
        have hne6 : r ≠ .x6 := fun h => hr (by simp [h])
        have hne16 : r ≠ .x16 := fun h => hr (by simp [h])
        have hne17 : r ≠ .x17 := fun h => hr (by simp [h])
        rw [hfrn r (by simp [hne5, hne16, hne17]), hfr8 r (by simp [hr0]), hfr7 r (by simp [hne17]),
            hfr6 r (by simp [hne6]), hfr5 r (by simp [hne5]), hfr4 r (by simp [hne16]), hfr3 r, hfr2 r, hfr1 r (by simp [hne5])]
    · have h32z : d1 = 0#64 := Classical.not_not.mp h32
      rcases step_bne_false (regions := regions) (Prog.f_452 s2 hpc2) hpc2 (by rw [htp_2, h32z, getReg_x0]) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
      rcases step_addi (regions := regions) (Prog.f_453 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
      rcases step_addi (regions := regions) (Prog.f_454 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
      rcases step_jal (regions := regions) (Prog.f_455 s5 hpc5) hpc5 (target := 463) (by decide) with ⟨s6, hr6, hpc6, hm6, _, hfr6⟩
      have ha6_6 : s6.getReg .x16 = BitVec.ofNat 64 0 := by
        rw [hfr6 .x16 (by decide), hfr5 .x16 (by decide), hrd4 (by decide), getReg_x0]; rfl
      have ha7_6 : (s6.getReg .x17).toNat = D / 2 ^ 0 := by
        rw [hfr6 .x17 (by decide), hrd5 (by decide), hfr4 .x3 (by decide), hfr3 .x3, hfr2 .x3, hfr1 .x3 (by decide), hgp,
            show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        dsimp [D, pack2]; rw [h32z]; simp
      rcases hnorm_chain s6 0 hpc6 ha6_6 ha7_6 (by omega) (by rw [← ha7_6]; exact (s6.getReg .x17).isLt) (by omega)
        with ⟨sf, sh, hrn, hpcf, hmf, ha6_f, ha7_f, hsh96, hdisj, hfrn⟩
      refine ⟨sf, sh, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hrn) (by omega),
        hpcf, hmf.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))),
        ha6_f, ha7_f, hsh96, hdisj, ?_⟩
      intro r hr
      by_cases hr0 : r = .x0
      · subst hr0; rfl
      · have hne5 : r ≠ .x5 := fun h => hr (by simp [h])
        have hne16 : r ≠ .x16 := fun h => hr (by simp [h])
        have hne17 : r ≠ .x17 := fun h => hr (by simp [h])
        rw [hfrn r (by simp [hne5, hne16, hne17]), hfr6 r (by simp [hr0]), hfr5 r (by simp [hne17]),
            hfr4 r (by simp [hne16]), hfr3 r, hfr2 r, hfr1 r (by simp [hne5])]

private theorem bv_or_eq_zero_iff (a b : Word) : (a ||| b = 0#64) ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h; constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i; have := congrArg (fun v => v.getLsbD i) h; simp at this ⊢; tauto)
  · rintro ⟨rfl, rfl⟩; rfl

private theorem pack4_lt_pow_iff (n0 n1 n2 n3 : Word) :
    (((n3 ||| n2) ||| (n1 >>> 29) = 0#64) ↔ pack4 n0 n1 n2 n3 < 2 ^ 93) ∧
    (((n3 ||| n2) ||| (n1 >>> 60) = 0#64) ↔ pack4 n0 n1 n2 n3 < 2 ^ 124) ∧
    (((n3 >>> 25) = 0#64) ↔ pack4 n0 n1 n2 n3 < 2 ^ 217) := by
  have hn0 := n0.isLt; have hn1 := n1.isLt; have hn2 := n2.isLt; have hn3 := n3.isLt
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hz
      have ⟨h32, h1s⟩ := (bv_or_eq_zero_iff _ _).mp hz
      have ⟨h3w, h2w⟩ := (bv_or_eq_zero_iff _ _).mp h32
      have h3 : n3.toNat = 0 := by rw [h3w]; rfl
      have h2 : n2.toNat = 0 := by rw [h2w]; rfl
      have h1d : n1.toNat / 2 ^ 29 = 0 := by have := congrArg BitVec.toNat h1s; rwa [srli_toNat] at this
      have h1 : n1.toNat < 2 ^ 29 := by by_contra h; have := Nat.div_pos (Nat.le_of_not_lt h) (by decide : 0 < 2 ^ 29); omega
      unfold pack4; omega
    · intro hlt; unfold pack4 at hlt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_or, srli_toNat, show n3.toNat = 0 by omega, show n2.toNat = 0 by omega, Nat.div_eq_of_lt (by omega : n1.toNat < 2 ^ 29)]; rfl
  · constructor
    · intro hz
      have ⟨h32, h1s⟩ := (bv_or_eq_zero_iff _ _).mp hz
      have ⟨h3w, h2w⟩ := (bv_or_eq_zero_iff _ _).mp h32
      have h3 : n3.toNat = 0 := by rw [h3w]; rfl
      have h2 : n2.toNat = 0 := by rw [h2w]; rfl
      have h1d : n1.toNat / 2 ^ 60 = 0 := by have := congrArg BitVec.toNat h1s; rwa [srli_toNat] at this
      have h1 : n1.toNat < 2 ^ 60 := by by_contra h; have := Nat.div_pos (Nat.le_of_not_lt h) (by decide : 0 < 2 ^ 60); omega
      unfold pack4; omega
    · intro hlt; unfold pack4 at hlt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_or, srli_toNat, show n3.toNat = 0 by omega, show n2.toNat = 0 by omega, Nat.div_eq_of_lt (by omega : n1.toNat < 2 ^ 60)]; rfl
  · constructor
    · intro hz
      have h3d : n3.toNat / 2 ^ 25 = 0 := by have := congrArg BitVec.toNat hz; rwa [srli_toNat] at this
      have h3 : n3.toNat < 2 ^ 25 := by by_contra h; have := Nat.div_pos (Nat.le_of_not_lt h) (by decide : 0 < 2 ^ 25); omega
      unfold pack4; omega
    · intro hlt; unfold pack4 at hlt
      apply BitVec.eq_of_toNat_eq
      simp only [srli_toNat, Nat.div_eq_of_lt (by omega : n3.toNat < 2 ^ 25)]; rfl

private theorem pack4_shl_hi2 (n0 n1 : Word) (sh : Nat) (h1 : 1 ≤ sh) (h2 : sh < 64)
    (hn1 : n1.toNat < 2 ^ (64 - sh)) :
    pack4 0#64 0#64 (n0 <<< sh) ((n1 <<< sh) ||| (n0 >>> (64 - sh))) =
      (n0.toNat + 2 ^ 64 * n1.toNat) * 2 ^ (128 + sh) := by
  have hn0 := n0.isLt
  have h5 : (n0 <<< sh).toNat = (n0.toNat * 2 ^ sh) % 2 ^ 64 := by
    simpa using shl_or_toNat n0 0#64 sh (by omega) (Nat.two_pow_pos sh)
  have h1w : ((n1 <<< sh) ||| (n0 >>> (64 - sh))).toNat = n1.toNat * 2 ^ sh + n0.toNat / 2 ^ (64 - sh) := by
    have hlt_shr : (n0 >>> (64 - sh)).toNat < 2 ^ sh := by
      rw [srli_toNat]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]; exact hn0)
    have hor := shl_or_toNat n1 (n0 >>> (64 - sh)) sh (by omega) hlt_shr
    have hmul_lt : n1.toNat * 2 ^ sh < 2 ^ 64 := by
      calc n1.toNat * 2 ^ sh < 2 ^ (64 - sh) * 2 ^ sh := Nat.mul_lt_mul_of_pos_right hn1 (Nat.two_pow_pos sh)
        _ = 2 ^ 64 := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    rw [hor, srli_toNat, Nat.mod_eq_of_lt hmul_lt]
  have hdecomp : (n0.toNat * 2 ^ sh) % 2 ^ 64 + 2 ^ 64 * (n0.toNat / 2 ^ (64 - sh)) = n0.toNat * 2 ^ sh := by
    have hdiv : (n0.toNat * 2 ^ sh) / 2 ^ 64 = n0.toNat / 2 ^ (64 - sh) := by
      rw [show (2 ^ 64 : Nat) = 2 ^ (64 - sh) * 2 ^ sh by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)],
          Nat.mul_div_mul_right _ _ (Nat.two_pow_pos sh)]
    rw [← hdiv, Nat.mod_add_div]
  unfold pack4
  rw [h5, h1w, show (0#64 : Word).toNat = 0 from rfl]
  have hp1 : 2 ^ (128 + sh) = 2 ^ 128 * 2 ^ sh := Nat.pow_add 2 128 sh
  have hp2 : (2 ^ 192 : Nat) = 2 ^ 128 * 2 ^ 64 := by decide
  rw [hp1, hp2]
  have h128 : 2 ^ 128 * ((n0.toNat * 2 ^ sh) % 2 ^ 64) + 2 ^ 128 * 2 ^ 64 * (n1.toNat * 2 ^ sh + n0.toNat / 2 ^ (64 - sh)) =
      2 ^ 128 * ((n0.toNat * 2 ^ sh) % 2 ^ 64 + 2 ^ 64 * (n0.toNat / 2 ^ (64 - sh))) + 2 ^ 128 * 2 ^ 64 * (n1.toNat * 2 ^ sh) := by ring
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  rw [h128, hdecomp]; ring

private def alignDigits (N : Nat) : Nat :=
  if N < 2 ^ 93 then 3 else if N < 2 ^ 124 then 4 else if N < 2 ^ 217 then 7 else 8

private def alignCyc (N : Nat) : Nat :=
  if N < 2 ^ 93 then 15 else if N < 2 ^ 124 then 19 else if N < 2 ^ 217 then 25 else 24

private theorem spec_ud_align (regions : MemoryRegions) (s : State) (n0 n1 n2 n3 : Word)
    (hpc : s.pc = pcOf 487)
    (ha3 : s.getReg .x13 = n0) (ha4 : s.getReg .x14 = n1)
    (ha5 : s.getReg .x15 = n2) (ha1 : s.getReg .x11 = n3)
    (hN_lt : pack4 n0 n1 n2 n3 < 2 ^ 248) :
    ∃ (s' : State) (m : Nat), RunsWithin regions Prog.image s s' (alignCyc (pack4 n0 n1 n2 n3)) ∧
      s'.pc = pcOf 539 ∧ s'.mem = s.mem ∧
      m = alignDigits (pack4 n0 n1 n2 n3) ∧
      s'.getReg .x2 = BitVec.ofNat 64 m ∧
      s'.getReg .x5 = 0#64 ∧ s'.getReg .x6 = 0#64 ∧ s'.getReg .x7 = 0#64 ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        pack4 n0 n1 n2 n3 * 2 ^ (256 - 31 * m) ∧
      RegsEqExcept s s' [.x2, .x5, .x6, .x7, .x11, .x13, .x14, .x15] := by
  have hiff := pack4_lt_pow_iff n0 n1 n2 n3
  -- Shared ud_init_r tail (536..539)
  have htail : ∀ (st : State), st.pc = pcOf 536 →
      ∃ sf, RunsWithin regions Prog.image st sf 3 ∧ sf.pc = pcOf 539 ∧ sf.mem = st.mem ∧
        sf.getReg .x5 = 0#64 ∧ sf.getReg .x6 = 0#64 ∧ sf.getReg .x7 = 0#64 ∧
        RegsEqExcept st sf [.x5, .x6, .x7] := by
    intro st hpct
    rcases step_addi (regions := regions) (Prog.f_536 st hpct) hpct with ⟨t1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases step_addi (regions := regions) (Prog.f_537 t1 hpc1) hpc1 with ⟨t2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_addi (regions := regions) (Prog.f_538 t2 hpc2) hpc2 with ⟨t3, hr3, hpc3, hm3, hrd3, hfr3⟩
    refine ⟨t3, RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3, hpc3, hm3.trans (hm2.trans hm1),
      by rw [hfr3 .x5 (by decide), hfr2 .x5 (by decide), hrd1 (by decide), getReg_x0]; rfl,
      by rw [hfr3 .x6 (by decide), hrd2 (by decide), getReg_x0]; rfl,
      by rw [hrd3 (by decide), getReg_x0]; rfl, ?_⟩
    intro r hr; rw [hfr3 r (by intro h; simp at h; subst h; exact hr (by simp)),
                    hfr2 r (by intro h; simp at h; subst h; exact hr (by simp)),
                    hfr1 r (by intro h; simp at h; subst h; exact hr (by simp))]
  -- Check 3-digit (N < 2^93)
  rcases step_or (regions := regions) (Prog.f_487 s hpc) hpc with ⟨a1, hra1, hpca1, hma1, hrda1, hfra1⟩
  rcases step_srli (regions := regions) (Prog.f_488 a1 hpca1) hpca1 with ⟨a2, hra2, hpca2, hma2, hrda2, hfra2⟩
  rcases step_or (regions := regions) (Prog.f_489 a2 hpca2) hpca2 with ⟨a3, hra3, hpca3, hma3, hrda3, hfra3⟩
  have ht0_a3 : a3.getReg .x5 = (n3 ||| n2) ||| (n1 >>> 29) := by
    rw [hrda3 (by decide), hfra2 .x5 (by decide), hrda1 (by decide), ha1, ha5, hrda2 (by decide), hfra1 .x14 (by decide), ha4]; rfl
  have hma3_0 : a3.mem = s.mem := hma3.trans (hma2.trans hma1)
  have hfra3_0 : RegsEqExcept s a3 [.x5, .x6] := fun r hr => by
    rw [hfra3 r (by intro h; simp at h; subst h; exact hr (by simp)),
        hfra2 r (by intro h; simp at h; subst h; exact hr (by simp)),
        hfra1 r (by intro h; simp at h; subst h; exact hr (by simp))]
  by_cases h93 : pack4 n0 n1 n2 n3 < 2 ^ 93
  · rcases step_bne_false (regions := regions) (Prog.f_490 a3 hpca3) hpca3
      (by rw [ht0_a3, hiff.1.mpr h93, getReg_x0]) with ⟨b0, hrb0, hpcb0, hmb0, hfrb0⟩
    rcases step_slli (regions := regions) (Prog.f_491 b0 hpcb0) hpcb0 with ⟨s_al3_1, hr_al3_1, hpc_al3_1, hm_al3_1, hrd_al3_1, hfr_al3_1⟩
    have hval_al3_1 : s_al3_1.getReg .x11 = (n1 <<< 35) := by rw [hrd_al3_1 (by decide), (hfrb0 .x14).trans ((hfra3_0 .x14 (by decide)).trans ha4)]; rfl
    have h_al3_a3_1 : s_al3_1.getReg .x13 = n0 := by rw [hfr_al3_1 .x13 (by decide), (hfrb0 .x13).trans ((hfra3_0 .x13 (by decide)).trans ha3)]
    rcases step_srli (regions := regions) (Prog.f_492 s_al3_1 hpc_al3_1) hpc_al3_1 with ⟨s_al3_2, hr_al3_2, hpc_al3_2, hm_al3_2, hrd_al3_2, hfr_al3_2⟩
    have hval_al3_2 : s_al3_2.getReg .x5 = (n0 >>> 29) := by rw [hrd_al3_2 (by decide), h_al3_a3_1]; rfl
    have hrun_al3_2 := RunsWithin.thenDo hr_al3_1 hr_al3_2
    have hmem_al3_2 : s_al3_2.mem = b0.mem := hm_al3_2.trans hm_al3_1
    have h_al3_a1_2 : s_al3_2.getReg .x11 = (n1 <<< 35) := by rw [hfr_al3_2 .x11 (by decide), hval_al3_1]
    rcases step_or (regions := regions) (Prog.f_493 s_al3_2 hpc_al3_2) hpc_al3_2 with ⟨s_al3_3, hr_al3_3, hpc_al3_3, hm_al3_3, hrd_al3_3, hfr_al3_3⟩
    have hval_al3_3 : s_al3_3.getReg .x11 = ((n1 <<< 35) ||| (n0 >>> 29)) := by rw [hrd_al3_3 (by decide), h_al3_a1_2, hval_al3_2]
    have hrun_al3_3 := RunsWithin.thenDo hrun_al3_2 hr_al3_3
    have hmem_al3_3 : s_al3_3.mem = b0.mem := hm_al3_3.trans hmem_al3_2
    have h_al3_a3_3 : s_al3_3.getReg .x13 = n0 := by rw [hfr_al3_3 .x13 (by decide), hfr_al3_2 .x13 (by decide), h_al3_a3_1]
    rcases step_slli (regions := regions) (Prog.f_494 s_al3_3 hpc_al3_3) hpc_al3_3 with ⟨s_al3_4, hr_al3_4, hpc_al3_4, hm_al3_4, hrd_al3_4, hfr_al3_4⟩
    have hval_al3_4 : s_al3_4.getReg .x15 = (n0 <<< 35) := by rw [hrd_al3_4 (by decide), h_al3_a3_3]; rfl
    have hrun_al3_4 := RunsWithin.thenDo hrun_al3_3 hr_al3_4
    have hmem_al3_4 : s_al3_4.mem = b0.mem := hm_al3_4.trans hmem_al3_3
    rcases step_addi (regions := regions) (Prog.f_495 s_al3_4 hpc_al3_4) hpc_al3_4 with ⟨s_al3_5, hr_al3_5, hpc_al3_5, hm_al3_5, hrd_al3_5, hfr_al3_5⟩
    have hval_al3_5 : s_al3_5.getReg .x14 = 0#64 := by rw [hrd_al3_5 (by decide), getReg_x0]; rfl
    have hrun_al3_5 := RunsWithin.thenDo hrun_al3_4 hr_al3_5
    have hmem_al3_5 : s_al3_5.mem = b0.mem := hm_al3_5.trans hmem_al3_4
    rcases step_addi (regions := regions) (Prog.f_496 s_al3_5 hpc_al3_5) hpc_al3_5 with ⟨s_al3_6, hr_al3_6, hpc_al3_6, hm_al3_6, hrd_al3_6, hfr_al3_6⟩
    have hval_al3_6 : s_al3_6.getReg .x13 = 0#64 := by rw [hrd_al3_6 (by decide), getReg_x0]; rfl
    have hrun_al3_6 := RunsWithin.thenDo hrun_al3_5 hr_al3_6
    have hmem_al3_6 : s_al3_6.mem = b0.mem := hm_al3_6.trans hmem_al3_5
    rcases step_addi (regions := regions) (Prog.f_497 s_al3_6 hpc_al3_6) hpc_al3_6 with ⟨s_al3_7, hr_al3_7, hpc_al3_7, hm_al3_7, hrd_al3_7, hfr_al3_7⟩
    have hval_al3_7 : s_al3_7.getReg .x2 = (3#64) := by rw [hrd_al3_7 (by decide), getReg_x0]; rfl
    have hrun_al3_7 := RunsWithin.thenDo hrun_al3_6 hr_al3_7
    have hmem_al3_7 : s_al3_7.mem = b0.mem := hm_al3_7.trans hmem_al3_6
    have h_al3_a3_7 : s_al3_7.getReg .x13 = 0#64 := by rw [hfr_al3_7 .x13 (by decide), hval_al3_6]
    have h_al3_a4_7 : s_al3_7.getReg .x14 = 0#64 := by rw [hfr_al3_7 .x14 (by decide), hfr_al3_6 .x14 (by decide), hval_al3_5]
    have h_al3_a5_7 : s_al3_7.getReg .x15 = (n0 <<< 35) := by rw [hfr_al3_7 .x15 (by decide), hfr_al3_6 .x15 (by decide), hfr_al3_5 .x15 (by decide), hval_al3_4]
    have h_al3_a1_7 : s_al3_7.getReg .x11 = ((n1 <<< 35) ||| (n0 >>> 29)) := by rw [hfr_al3_7 .x11 (by decide), hfr_al3_6 .x11 (by decide), hfr_al3_5 .x11 (by decide), hfr_al3_4 .x11 (by decide), hval_al3_3]
    rcases step_jal (regions := regions) (Prog.f_498 s_al3_7 hpc_al3_7) hpc_al3_7 (target := 536) (by decide) with ⟨b1, hrb1, hpcb1, hmb1, _, hfrb1⟩
    rcases htail b1 hpcb1 with ⟨sf, hrf, hpcf, hmf, ht0f, ht1f, ht2f, hfrf⟩
    have hpack : pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) = pack4 n0 n1 n2 n3 * 2 ^ (256 - 31 * 3) := by
      rw [hfrf .x13 (by decide), hfrb1 .x13 (by decide), h_al3_a3_7, hfrf .x14 (by decide), hfrb1 .x14 (by decide), h_al3_a4_7,
          hfrf .x15 (by decide), hfrb1 .x15 (by decide), h_al3_a5_7, hfrf .x11 (by decide), hfrb1 .x11 (by decide), h_al3_a1_7]
      have h93' := h93; unfold pack4 at h93'
      have hp := pack4_shl_hi2 n0 n1 35 (by decide) (by decide) (by omega)
      rw [show 64 - 35 = 29 by rfl] at hp; rw [hp]; unfold pack4; rw [show n2.toNat = 0 by omega, show n3.toNat = 0 by omega]; simp
    refine ⟨sf, 3, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hra1 hra2) hra3) hrb0) hrun_al3_7) hrb1) hrf) (by simp only [alignCyc, h93, ↓reduceIte]; omega),
      hpcf, hmf.trans (hmb1.trans (hmem_al3_7.trans (hmb0.trans hma3_0))),
      by simp only [alignDigits, h93, ↓reduceIte],
      by rw [hfrf .x2 (by decide), hfrb1 .x2 (by decide), hval_al3_7], ht0f, ht1f, ht2f, hpack, ?_⟩
    intro r hr; by_cases hr0 : r = .x0; · subst hr0; rfl
    have h2 : r ≠ .x2 := fun h => hr (by simp [h]); have h5 : r ≠ .x5 := fun h => hr (by simp [h])
    have h6 : r ≠ .x6 := fun h => hr (by simp [h]); have h7 : r ≠ .x7 := fun h => hr (by simp [h])
    have h11 : r ≠ .x11 := fun h => hr (by simp [h]); have h13 : r ≠ .x13 := fun h => hr (by simp [h])
    have h14 : r ≠ .x14 := fun h => hr (by simp [h]); have h15 : r ≠ .x15 := fun h => hr (by simp [h])
    rw [hfrf r (by simp [h5, h6, h7]), hfrb1 r (by simp [hr0]), hfr_al3_7 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al3_6 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al3_5 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al3_4 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al3_3 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al3_2 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al3_1 r (by simp [h2, h5, h11, h13, h14, h15]), hfrb0 r, hfra3_0 r (by simp [h5, h6])]
  · -- Not < 2^93: jump to ud_chk4
    rcases step_bne_true (regions := regions) (Prog.f_490 a3 hpca3) hpca3
      (by rw [ht0_a3, getReg_x0]; intro hz; exact h93 (hiff.1.mp hz)) (target := 499) (by decide) with ⟨c0, hrc0, hpcc0, hmc0, hfrc0⟩
    rcases step_or (regions := regions) (Prog.f_499 c0 hpcc0) hpcc0 with ⟨c1, hrc1, hpcc1, hmc1, hrdc1, hfrc1⟩
    rcases step_srli (regions := regions) (Prog.f_500 c1 hpcc1) hpcc1 with ⟨c2, hrc2, hpcc2, hmc2, hrdc2, hfrc2⟩
    rcases step_or (regions := regions) (Prog.f_501 c2 hpcc2) hpcc2 with ⟨c3, hrc3, hpcc3, hmc3, hrdc3, hfrc3⟩
    have hmc3_0 : c3.mem = s.mem := hmc3.trans (hmc2.trans (hmc1.trans (hmc0.trans hma3_0)))
    have hfrc3_0 : RegsEqExcept s c3 [.x5, .x6] := fun r hr => by
      have h5 : r ≠ .x5 := fun h => hr (by simp [h]); have h6 : r ≠ .x6 := fun h => hr (by simp [h])
      rw [hfrc3 r (by simp [h5]), hfrc2 r (by simp [h6]), hfrc1 r (by simp [h5]), hfrc0 r, hfra3_0 r (by simp [h5, h6])]
    have ht0_c3 : c3.getReg .x5 = (n3 ||| n2) ||| (n1 >>> 60) := by
      rw [hrdc3 (by decide), hfrc2 .x5 (by decide), hrdc1 (by decide), hfrc0 .x11, hfra3_0 .x11 (by decide), ha1,
          hfrc0 .x15, hfra3_0 .x15 (by decide), ha5, hrdc2 (by decide), hfrc1 .x14 (by decide), hfrc0 .x14, hfra3_0 .x14 (by decide), ha4]; rfl
    have hrc3_all := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hra1 hra2) hra3) hrc0) hrc1) hrc2) hrc3
    by_cases h124 : pack4 n0 n1 n2 n3 < 2 ^ 124
    · rcases step_bne_false (regions := regions) (Prog.f_502 c3 hpcc3) hpcc3
        (by rw [ht0_c3, hiff.2.1.mpr h124, getReg_x0]) with ⟨d0, hrd0, hpcd0, hmd0, hfrd0⟩
      rcases step_slli (regions := regions) (Prog.f_503 d0 hpcd0) hpcd0 with ⟨s_al4_1, hr_al4_1, hpc_al4_1, hm_al4_1, hrd_al4_1, hfr_al4_1⟩
      have hval_al4_1 : s_al4_1.getReg .x11 = (n1 <<< 4) := by rw [hrd_al4_1 (by decide), (hfrd0 .x14).trans ((hfrc3_0 .x14 (by decide)).trans ha4)]; rfl
      have h_al4_a3_1 : s_al4_1.getReg .x13 = n0 := by rw [hfr_al4_1 .x13 (by decide), (hfrd0 .x13).trans ((hfrc3_0 .x13 (by decide)).trans ha3)]
      rcases step_srli (regions := regions) (Prog.f_504 s_al4_1 hpc_al4_1) hpc_al4_1 with ⟨s_al4_2, hr_al4_2, hpc_al4_2, hm_al4_2, hrd_al4_2, hfr_al4_2⟩
      have hval_al4_2 : s_al4_2.getReg .x5 = (n0 >>> 60) := by rw [hrd_al4_2 (by decide), h_al4_a3_1]; rfl
      have hrun_al4_2 := RunsWithin.thenDo hr_al4_1 hr_al4_2
      have hmem_al4_2 : s_al4_2.mem = d0.mem := hm_al4_2.trans hm_al4_1
      have h_al4_a1_2 : s_al4_2.getReg .x11 = (n1 <<< 4) := by rw [hfr_al4_2 .x11 (by decide), hval_al4_1]
      rcases step_or (regions := regions) (Prog.f_505 s_al4_2 hpc_al4_2) hpc_al4_2 with ⟨s_al4_3, hr_al4_3, hpc_al4_3, hm_al4_3, hrd_al4_3, hfr_al4_3⟩
      have hval_al4_3 : s_al4_3.getReg .x11 = ((n1 <<< 4) ||| (n0 >>> 60)) := by rw [hrd_al4_3 (by decide), h_al4_a1_2, hval_al4_2]
      have hrun_al4_3 := RunsWithin.thenDo hrun_al4_2 hr_al4_3
      have hmem_al4_3 : s_al4_3.mem = d0.mem := hm_al4_3.trans hmem_al4_2
      have h_al4_a3_3 : s_al4_3.getReg .x13 = n0 := by rw [hfr_al4_3 .x13 (by decide), hfr_al4_2 .x13 (by decide), h_al4_a3_1]
      rcases step_slli (regions := regions) (Prog.f_506 s_al4_3 hpc_al4_3) hpc_al4_3 with ⟨s_al4_4, hr_al4_4, hpc_al4_4, hm_al4_4, hrd_al4_4, hfr_al4_4⟩
      have hval_al4_4 : s_al4_4.getReg .x15 = (n0 <<< 4) := by rw [hrd_al4_4 (by decide), h_al4_a3_3]; rfl
      have hrun_al4_4 := RunsWithin.thenDo hrun_al4_3 hr_al4_4
      have hmem_al4_4 : s_al4_4.mem = d0.mem := hm_al4_4.trans hmem_al4_3
      rcases step_addi (regions := regions) (Prog.f_507 s_al4_4 hpc_al4_4) hpc_al4_4 with ⟨s_al4_5, hr_al4_5, hpc_al4_5, hm_al4_5, hrd_al4_5, hfr_al4_5⟩
      have hval_al4_5 : s_al4_5.getReg .x14 = 0#64 := by rw [hrd_al4_5 (by decide), getReg_x0]; rfl
      have hrun_al4_5 := RunsWithin.thenDo hrun_al4_4 hr_al4_5
      have hmem_al4_5 : s_al4_5.mem = d0.mem := hm_al4_5.trans hmem_al4_4
      rcases step_addi (regions := regions) (Prog.f_508 s_al4_5 hpc_al4_5) hpc_al4_5 with ⟨s_al4_6, hr_al4_6, hpc_al4_6, hm_al4_6, hrd_al4_6, hfr_al4_6⟩
      have hval_al4_6 : s_al4_6.getReg .x13 = 0#64 := by rw [hrd_al4_6 (by decide), getReg_x0]; rfl
      have hrun_al4_6 := RunsWithin.thenDo hrun_al4_5 hr_al4_6
      have hmem_al4_6 : s_al4_6.mem = d0.mem := hm_al4_6.trans hmem_al4_5
      rcases step_addi (regions := regions) (Prog.f_509 s_al4_6 hpc_al4_6) hpc_al4_6 with ⟨s_al4_7, hr_al4_7, hpc_al4_7, hm_al4_7, hrd_al4_7, hfr_al4_7⟩
      have hval_al4_7 : s_al4_7.getReg .x2 = (4#64) := by rw [hrd_al4_7 (by decide), getReg_x0]; rfl
      have hrun_al4_7 := RunsWithin.thenDo hrun_al4_6 hr_al4_7
      have hmem_al4_7 : s_al4_7.mem = d0.mem := hm_al4_7.trans hmem_al4_6
      have h_al4_a3_7 : s_al4_7.getReg .x13 = 0#64 := by rw [hfr_al4_7 .x13 (by decide), hval_al4_6]
      have h_al4_a4_7 : s_al4_7.getReg .x14 = 0#64 := by rw [hfr_al4_7 .x14 (by decide), hfr_al4_6 .x14 (by decide), hval_al4_5]
      have h_al4_a5_7 : s_al4_7.getReg .x15 = (n0 <<< 4) := by rw [hfr_al4_7 .x15 (by decide), hfr_al4_6 .x15 (by decide), hfr_al4_5 .x15 (by decide), hval_al4_4]
      have h_al4_a1_7 : s_al4_7.getReg .x11 = ((n1 <<< 4) ||| (n0 >>> 60)) := by rw [hfr_al4_7 .x11 (by decide), hfr_al4_6 .x11 (by decide), hfr_al4_5 .x11 (by decide), hfr_al4_4 .x11 (by decide), hval_al4_3]
      rcases step_jal (regions := regions) (Prog.f_510 s_al4_7 hpc_al4_7) hpc_al4_7 (target := 536) (by decide) with ⟨d1, hrd1, hpcd1, hmd1, _, hfrd1⟩
      rcases htail d1 hpcd1 with ⟨sf, hrf, hpcf, hmf, ht0f, ht1f, ht2f, hfrf⟩
      have hpack : pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) = pack4 n0 n1 n2 n3 * 2 ^ (256 - 31 * 4) := by
        rw [hfrf .x13 (by decide), hfrd1 .x13 (by decide), h_al4_a3_7, hfrf .x14 (by decide), hfrd1 .x14 (by decide), h_al4_a4_7,
            hfrf .x15 (by decide), hfrd1 .x15 (by decide), h_al4_a5_7, hfrf .x11 (by decide), hfrd1 .x11 (by decide), h_al4_a1_7]
        have h124' := h124; unfold pack4 at h124'
        have hp := pack4_shl_hi2 n0 n1 4 (by decide) (by decide) (by omega)
        rw [show 64 - 4 = 60 by rfl] at hp; rw [hp]; unfold pack4; rw [show n2.toNat = 0 by omega, show n3.toNat = 0 by omega]; simp
      refine ⟨sf, 4, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrc3_all hrd0) hrun_al4_7) hrd1) hrf) (by simp only [alignCyc, h93, h124, ↓reduceIte]; omega),
        hpcf, hmf.trans (hmd1.trans (hmem_al4_7.trans (hmd0.trans hmc3_0))),
        by simp only [alignDigits, h93, h124, ↓reduceIte],
        by rw [hfrf .x2 (by decide), hfrd1 .x2 (by decide), hval_al4_7], ht0f, ht1f, ht2f, hpack, ?_⟩
      intro r hr; by_cases hr0 : r = .x0; · subst hr0; rfl
      have h2 : r ≠ .x2 := fun h => hr (by simp [h]); have h5 : r ≠ .x5 := fun h => hr (by simp [h])
      have h6 : r ≠ .x6 := fun h => hr (by simp [h]); have h7 : r ≠ .x7 := fun h => hr (by simp [h])
      have h11 : r ≠ .x11 := fun h => hr (by simp [h]); have h13 : r ≠ .x13 := fun h => hr (by simp [h])
      have h14 : r ≠ .x14 := fun h => hr (by simp [h]); have h15 : r ≠ .x15 := fun h => hr (by simp [h])
      rw [hfrf r (by simp [h5, h6, h7]), hfrd1 r (by simp [hr0]), hfr_al4_7 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al4_6 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al4_5 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al4_4 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al4_3 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al4_2 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al4_1 r (by simp [h2, h5, h11, h13, h14, h15]), hfrd0 r, hfrc3_0 r (by simp [h5, h6])]
    · -- Not < 2^124: jump to ud_chk7
      rcases step_bne_true (regions := regions) (Prog.f_502 c3 hpcc3) hpcc3
        (by rw [ht0_c3, getReg_x0]; intro hz; exact h124 (hiff.2.1.mp hz)) (target := 511) (by decide) with ⟨e0, hre0, hpce0, hme0, hfre0⟩
      rcases step_srli (regions := regions) (Prog.f_511 e0 hpce0) hpce0 with ⟨e1, hre1, hpce1, hme1, hrde1, hfre1⟩
      have hme1_0 : e1.mem = s.mem := hme1.trans (hme0.trans hmc3_0)
      have hfre1_0 : RegsEqExcept s e1 [.x5, .x6] := fun r hr => by
        have h5 : r ≠ .x5 := fun h => hr (by simp [h]); have h6 : r ≠ .x6 := fun h => hr (by simp [h])
        rw [hfre1 r (by simp [h5]), hfre0 r, hfrc3_0 r (by simp [h5, h6])]
      have ht0_e1 : e1.getReg .x5 = n3 >>> 25 := by rw [hrde1 (by decide), hfre0 .x11, hfrc3_0 .x11 (by decide), ha1]; rfl
      have hre1_all := RunsWithin.thenDo (RunsWithin.thenDo hrc3_all hre0) hre1
      by_cases h217 : pack4 n0 n1 n2 n3 < 2 ^ 217
      · rcases step_bne_false (regions := regions) (Prog.f_512 e1 hpce1) hpce1
          (by rw [ht0_e1, hiff.2.2.mpr h217, getReg_x0]) with ⟨f0, hrf0, hpcf0, hmf0, hfrf0⟩
        rcases step_slli (regions := regions) (Prog.f_513 f0 hpcf0) hpcf0 with ⟨s_al7_1, hr_al7_1, hpc_al7_1, hm_al7_1, hrd_al7_1, hfr_al7_1⟩
        have hval_al7_1 : s_al7_1.getReg .x11 = (n3 <<< 39) := by rw [hrd_al7_1 (by decide), (hfrf0 .x11).trans ((hfre1_0 .x11 (by decide)).trans ha1)]; rfl
        have h_al7_a5_1 : s_al7_1.getReg .x15 = n2 := by rw [hfr_al7_1 .x15 (by decide), (hfrf0 .x15).trans ((hfre1_0 .x15 (by decide)).trans ha5)]
        rcases step_srli (regions := regions) (Prog.f_514 s_al7_1 hpc_al7_1) hpc_al7_1 with ⟨s_al7_2, hr_al7_2, hpc_al7_2, hm_al7_2, hrd_al7_2, hfr_al7_2⟩
        have hval_al7_2 : s_al7_2.getReg .x5 = (n2 >>> 25) := by rw [hrd_al7_2 (by decide), h_al7_a5_1]; rfl
        have hrun_al7_2 := RunsWithin.thenDo hr_al7_1 hr_al7_2
        have hmem_al7_2 : s_al7_2.mem = f0.mem := hm_al7_2.trans hm_al7_1
        have h_al7_a1_2 : s_al7_2.getReg .x11 = (n3 <<< 39) := by rw [hfr_al7_2 .x11 (by decide), hval_al7_1]
        rcases step_or (regions := regions) (Prog.f_515 s_al7_2 hpc_al7_2) hpc_al7_2 with ⟨s_al7_3, hr_al7_3, hpc_al7_3, hm_al7_3, hrd_al7_3, hfr_al7_3⟩
        have hval_al7_3 : s_al7_3.getReg .x11 = ((n3 <<< 39) ||| (n2 >>> 25)) := by rw [hrd_al7_3 (by decide), h_al7_a1_2, hval_al7_2]
        have hrun_al7_3 := RunsWithin.thenDo hrun_al7_2 hr_al7_3
        have hmem_al7_3 : s_al7_3.mem = f0.mem := hm_al7_3.trans hmem_al7_2
        have h_al7_a5_3 : s_al7_3.getReg .x15 = n2 := by rw [hfr_al7_3 .x15 (by decide), hfr_al7_2 .x15 (by decide), h_al7_a5_1]
        rcases step_slli (regions := regions) (Prog.f_516 s_al7_3 hpc_al7_3) hpc_al7_3 with ⟨s_al7_4, hr_al7_4, hpc_al7_4, hm_al7_4, hrd_al7_4, hfr_al7_4⟩
        have hval_al7_4 : s_al7_4.getReg .x15 = (n2 <<< 39) := by rw [hrd_al7_4 (by decide), h_al7_a5_3]; rfl
        have hrun_al7_4 := RunsWithin.thenDo hrun_al7_3 hr_al7_4
        have hmem_al7_4 : s_al7_4.mem = f0.mem := hm_al7_4.trans hmem_al7_3
        have h_al7_a4_4 : s_al7_4.getReg .x14 = n1 := by rw [hfr_al7_4 .x14 (by decide), hfr_al7_3 .x14 (by decide), hfr_al7_2 .x14 (by decide), hfr_al7_1 .x14 (by decide), (hfrf0 .x14).trans ((hfre1_0 .x14 (by decide)).trans ha4)]
        rcases step_srli (regions := regions) (Prog.f_517 s_al7_4 hpc_al7_4) hpc_al7_4 with ⟨s_al7_5, hr_al7_5, hpc_al7_5, hm_al7_5, hrd_al7_5, hfr_al7_5⟩
        have hval_al7_5 : s_al7_5.getReg .x5 = (n1 >>> 25) := by rw [hrd_al7_5 (by decide), h_al7_a4_4]; rfl
        have hrun_al7_5 := RunsWithin.thenDo hrun_al7_4 hr_al7_5
        have hmem_al7_5 : s_al7_5.mem = f0.mem := hm_al7_5.trans hmem_al7_4
        have h_al7_a5_5 : s_al7_5.getReg .x15 = (n2 <<< 39) := by rw [hfr_al7_5 .x15 (by decide), hval_al7_4]
        rcases step_or (regions := regions) (Prog.f_518 s_al7_5 hpc_al7_5) hpc_al7_5 with ⟨s_al7_6, hr_al7_6, hpc_al7_6, hm_al7_6, hrd_al7_6, hfr_al7_6⟩
        have hval_al7_6 : s_al7_6.getReg .x15 = ((n2 <<< 39) ||| (n1 >>> 25)) := by rw [hrd_al7_6 (by decide), h_al7_a5_5, hval_al7_5]
        have hrun_al7_6 := RunsWithin.thenDo hrun_al7_5 hr_al7_6
        have hmem_al7_6 : s_al7_6.mem = f0.mem := hm_al7_6.trans hmem_al7_5
        have h_al7_a4_6 : s_al7_6.getReg .x14 = n1 := by rw [hfr_al7_6 .x14 (by decide), hfr_al7_5 .x14 (by decide), h_al7_a4_4]
        rcases step_slli (regions := regions) (Prog.f_519 s_al7_6 hpc_al7_6) hpc_al7_6 with ⟨s_al7_7, hr_al7_7, hpc_al7_7, hm_al7_7, hrd_al7_7, hfr_al7_7⟩
        have hval_al7_7 : s_al7_7.getReg .x14 = (n1 <<< 39) := by rw [hrd_al7_7 (by decide), h_al7_a4_6]; rfl
        have hrun_al7_7 := RunsWithin.thenDo hrun_al7_6 hr_al7_7
        have hmem_al7_7 : s_al7_7.mem = f0.mem := hm_al7_7.trans hmem_al7_6
        have h_al7_a3_7 : s_al7_7.getReg .x13 = n0 := by rw [hfr_al7_7 .x13 (by decide), hfr_al7_6 .x13 (by decide), hfr_al7_5 .x13 (by decide), hfr_al7_4 .x13 (by decide), hfr_al7_3 .x13 (by decide), hfr_al7_2 .x13 (by decide), hfr_al7_1 .x13 (by decide), (hfrf0 .x13).trans ((hfre1_0 .x13 (by decide)).trans ha3)]
        rcases step_srli (regions := regions) (Prog.f_520 s_al7_7 hpc_al7_7) hpc_al7_7 with ⟨s_al7_8, hr_al7_8, hpc_al7_8, hm_al7_8, hrd_al7_8, hfr_al7_8⟩
        have hval_al7_8 : s_al7_8.getReg .x5 = (n0 >>> 25) := by rw [hrd_al7_8 (by decide), h_al7_a3_7]; rfl
        have hrun_al7_8 := RunsWithin.thenDo hrun_al7_7 hr_al7_8
        have hmem_al7_8 : s_al7_8.mem = f0.mem := hm_al7_8.trans hmem_al7_7
        have h_al7_a4_8 : s_al7_8.getReg .x14 = (n1 <<< 39) := by rw [hfr_al7_8 .x14 (by decide), hval_al7_7]
        rcases step_or (regions := regions) (Prog.f_521 s_al7_8 hpc_al7_8) hpc_al7_8 with ⟨s_al7_9, hr_al7_9, hpc_al7_9, hm_al7_9, hrd_al7_9, hfr_al7_9⟩
        have hval_al7_9 : s_al7_9.getReg .x14 = ((n1 <<< 39) ||| (n0 >>> 25)) := by rw [hrd_al7_9 (by decide), h_al7_a4_8, hval_al7_8]
        have hrun_al7_9 := RunsWithin.thenDo hrun_al7_8 hr_al7_9
        have hmem_al7_9 : s_al7_9.mem = f0.mem := hm_al7_9.trans hmem_al7_8
        have h_al7_a3_9 : s_al7_9.getReg .x13 = n0 := by rw [hfr_al7_9 .x13 (by decide), hfr_al7_8 .x13 (by decide), h_al7_a3_7]
        rcases step_slli (regions := regions) (Prog.f_522 s_al7_9 hpc_al7_9) hpc_al7_9 with ⟨s_al7_10, hr_al7_10, hpc_al7_10, hm_al7_10, hrd_al7_10, hfr_al7_10⟩
        have hval_al7_10 : s_al7_10.getReg .x13 = (n0 <<< 39) := by rw [hrd_al7_10 (by decide), h_al7_a3_9]; rfl
        have hrun_al7_10 := RunsWithin.thenDo hrun_al7_9 hr_al7_10
        have hmem_al7_10 : s_al7_10.mem = f0.mem := hm_al7_10.trans hmem_al7_9
        rcases step_addi (regions := regions) (Prog.f_523 s_al7_10 hpc_al7_10) hpc_al7_10 with ⟨s_al7_11, hr_al7_11, hpc_al7_11, hm_al7_11, hrd_al7_11, hfr_al7_11⟩
        have hval_al7_11 : s_al7_11.getReg .x2 = (7#64) := by rw [hrd_al7_11 (by decide), getReg_x0]; rfl
        have hrun_al7_11 := RunsWithin.thenDo hrun_al7_10 hr_al7_11
        have hmem_al7_11 : s_al7_11.mem = f0.mem := hm_al7_11.trans hmem_al7_10
        have h_al7_a3_11 : s_al7_11.getReg .x13 = (n0 <<< 39) := by rw [hfr_al7_11 .x13 (by decide), hval_al7_10]
        have h_al7_a4_11 : s_al7_11.getReg .x14 = ((n1 <<< 39) ||| (n0 >>> 25)) := by rw [hfr_al7_11 .x14 (by decide), hfr_al7_10 .x14 (by decide), hval_al7_9]
        have h_al7_a5_11 : s_al7_11.getReg .x15 = ((n2 <<< 39) ||| (n1 >>> 25)) := by rw [hfr_al7_11 .x15 (by decide), hfr_al7_10 .x15 (by decide), hfr_al7_9 .x15 (by decide), hfr_al7_8 .x15 (by decide), hfr_al7_7 .x15 (by decide), hval_al7_6]
        have h_al7_a1_11 : s_al7_11.getReg .x11 = ((n3 <<< 39) ||| (n2 >>> 25)) := by rw [hfr_al7_11 .x11 (by decide), hfr_al7_10 .x11 (by decide), hfr_al7_9 .x11 (by decide), hfr_al7_8 .x11 (by decide), hfr_al7_7 .x11 (by decide), hfr_al7_6 .x11 (by decide), hfr_al7_5 .x11 (by decide), hfr_al7_4 .x11 (by decide), hval_al7_3]
        rcases step_jal (regions := regions) (Prog.f_524 s_al7_11 hpc_al7_11) hpc_al7_11 (target := 536) (by decide) with ⟨f1, hrf1, hpcf1, hmf1, _, hfrf1⟩
        rcases htail f1 hpcf1 with ⟨sf, hrf, hpcf, hmf, ht0f, ht1f, ht2f, hfrf⟩
        have hpack : pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) = pack4 n0 n1 n2 n3 * 2 ^ (256 - 31 * 7) := by
          rw [hfrf .x13 (by decide), hfrf1 .x13 (by decide), h_al7_a3_11, hfrf .x14 (by decide), hfrf1 .x14 (by decide), h_al7_a4_11,
              hfrf .x15 (by decide), hfrf1 .x15 (by decide), h_al7_a5_11, hfrf .x11 (by decide), hfrf1 .x11 (by decide), h_al7_a1_11]
          have hsh := pack4_shl_k n0 n1 n2 n3 0#64 39 (by omega) (by omega) (by decide)
          dsimp only at hsh; rw [show 64 - 39 = 25 by rfl, BitVec.or_zero] at hsh
          rw [hsh, show (0#64 : Word).toNat = 0 by rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega), mul_comm]
        refine ⟨sf, 7, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hre1_all hrf0) hrun_al7_11) hrf1) hrf) (by simp only [alignCyc, h93, h124, h217, ↓reduceIte]; omega),
          hpcf, hmf.trans (hmf1.trans (hmem_al7_11.trans (hmf0.trans hme1_0))),
          by simp only [alignDigits, h93, h124, h217, ↓reduceIte],
          by rw [hfrf .x2 (by decide), hfrf1 .x2 (by decide), hval_al7_11], ht0f, ht1f, ht2f, hpack, ?_⟩
        intro r hr; by_cases hr0 : r = .x0; · subst hr0; rfl
        have h2 : r ≠ .x2 := fun h => hr (by simp [h]); have h5 : r ≠ .x5 := fun h => hr (by simp [h])
        have h6 : r ≠ .x6 := fun h => hr (by simp [h]); have h7 : r ≠ .x7 := fun h => hr (by simp [h])
        have h11 : r ≠ .x11 := fun h => hr (by simp [h]); have h13 : r ≠ .x13 := fun h => hr (by simp [h])
        have h14 : r ≠ .x14 := fun h => hr (by simp [h]); have h15 : r ≠ .x15 := fun h => hr (by simp [h])
        rw [hfrf r (by simp [h5, h6, h7]), hfrf1 r (by simp [hr0]), hfr_al7_11 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_10 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_9 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_8 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_7 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_6 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_5 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_4 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_3 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_2 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al7_1 r (by simp [h2, h5, h11, h13, h14, h15]), hfrf0 r, hfre1_0 r (by simp [h5, h6])]
      · -- 8 digits
        rcases step_bne_true (regions := regions) (Prog.f_512 e1 hpce1) hpce1
          (by rw [ht0_e1, getReg_x0]; intro hz; exact h217 (hiff.2.2.mp hz)) (target := 525) (by decide) with ⟨g0, hrg0, hpcg0, hmg0, hfrg0⟩
        rcases step_slli (regions := regions) (Prog.f_525 g0 hpcg0) hpcg0 with ⟨s_al8_1, hr_al8_1, hpc_al8_1, hm_al8_1, hrd_al8_1, hfr_al8_1⟩
        have hval_al8_1 : s_al8_1.getReg .x11 = (n3 <<< 8) := by rw [hrd_al8_1 (by decide), (hfrg0 .x11).trans ((hfre1_0 .x11 (by decide)).trans ha1)]; rfl
        have h_al8_a5_1 : s_al8_1.getReg .x15 = n2 := by rw [hfr_al8_1 .x15 (by decide), (hfrg0 .x15).trans ((hfre1_0 .x15 (by decide)).trans ha5)]
        rcases step_srli (regions := regions) (Prog.f_526 s_al8_1 hpc_al8_1) hpc_al8_1 with ⟨s_al8_2, hr_al8_2, hpc_al8_2, hm_al8_2, hrd_al8_2, hfr_al8_2⟩
        have hval_al8_2 : s_al8_2.getReg .x5 = (n2 >>> 56) := by rw [hrd_al8_2 (by decide), h_al8_a5_1]; rfl
        have hrun_al8_2 := RunsWithin.thenDo hr_al8_1 hr_al8_2
        have hmem_al8_2 : s_al8_2.mem = g0.mem := hm_al8_2.trans hm_al8_1
        have h_al8_a1_2 : s_al8_2.getReg .x11 = (n3 <<< 8) := by rw [hfr_al8_2 .x11 (by decide), hval_al8_1]
        rcases step_or (regions := regions) (Prog.f_527 s_al8_2 hpc_al8_2) hpc_al8_2 with ⟨s_al8_3, hr_al8_3, hpc_al8_3, hm_al8_3, hrd_al8_3, hfr_al8_3⟩
        have hval_al8_3 : s_al8_3.getReg .x11 = ((n3 <<< 8) ||| (n2 >>> 56)) := by rw [hrd_al8_3 (by decide), h_al8_a1_2, hval_al8_2]
        have hrun_al8_3 := RunsWithin.thenDo hrun_al8_2 hr_al8_3
        have hmem_al8_3 : s_al8_3.mem = g0.mem := hm_al8_3.trans hmem_al8_2
        have h_al8_a5_3 : s_al8_3.getReg .x15 = n2 := by rw [hfr_al8_3 .x15 (by decide), hfr_al8_2 .x15 (by decide), h_al8_a5_1]
        rcases step_slli (regions := regions) (Prog.f_528 s_al8_3 hpc_al8_3) hpc_al8_3 with ⟨s_al8_4, hr_al8_4, hpc_al8_4, hm_al8_4, hrd_al8_4, hfr_al8_4⟩
        have hval_al8_4 : s_al8_4.getReg .x15 = (n2 <<< 8) := by rw [hrd_al8_4 (by decide), h_al8_a5_3]; rfl
        have hrun_al8_4 := RunsWithin.thenDo hrun_al8_3 hr_al8_4
        have hmem_al8_4 : s_al8_4.mem = g0.mem := hm_al8_4.trans hmem_al8_3
        have h_al8_a4_4 : s_al8_4.getReg .x14 = n1 := by rw [hfr_al8_4 .x14 (by decide), hfr_al8_3 .x14 (by decide), hfr_al8_2 .x14 (by decide), hfr_al8_1 .x14 (by decide), (hfrg0 .x14).trans ((hfre1_0 .x14 (by decide)).trans ha4)]
        rcases step_srli (regions := regions) (Prog.f_529 s_al8_4 hpc_al8_4) hpc_al8_4 with ⟨s_al8_5, hr_al8_5, hpc_al8_5, hm_al8_5, hrd_al8_5, hfr_al8_5⟩
        have hval_al8_5 : s_al8_5.getReg .x5 = (n1 >>> 56) := by rw [hrd_al8_5 (by decide), h_al8_a4_4]; rfl
        have hrun_al8_5 := RunsWithin.thenDo hrun_al8_4 hr_al8_5
        have hmem_al8_5 : s_al8_5.mem = g0.mem := hm_al8_5.trans hmem_al8_4
        have h_al8_a5_5 : s_al8_5.getReg .x15 = (n2 <<< 8) := by rw [hfr_al8_5 .x15 (by decide), hval_al8_4]
        rcases step_or (regions := regions) (Prog.f_530 s_al8_5 hpc_al8_5) hpc_al8_5 with ⟨s_al8_6, hr_al8_6, hpc_al8_6, hm_al8_6, hrd_al8_6, hfr_al8_6⟩
        have hval_al8_6 : s_al8_6.getReg .x15 = ((n2 <<< 8) ||| (n1 >>> 56)) := by rw [hrd_al8_6 (by decide), h_al8_a5_5, hval_al8_5]
        have hrun_al8_6 := RunsWithin.thenDo hrun_al8_5 hr_al8_6
        have hmem_al8_6 : s_al8_6.mem = g0.mem := hm_al8_6.trans hmem_al8_5
        have h_al8_a4_6 : s_al8_6.getReg .x14 = n1 := by rw [hfr_al8_6 .x14 (by decide), hfr_al8_5 .x14 (by decide), h_al8_a4_4]
        rcases step_slli (regions := regions) (Prog.f_531 s_al8_6 hpc_al8_6) hpc_al8_6 with ⟨s_al8_7, hr_al8_7, hpc_al8_7, hm_al8_7, hrd_al8_7, hfr_al8_7⟩
        have hval_al8_7 : s_al8_7.getReg .x14 = (n1 <<< 8) := by rw [hrd_al8_7 (by decide), h_al8_a4_6]; rfl
        have hrun_al8_7 := RunsWithin.thenDo hrun_al8_6 hr_al8_7
        have hmem_al8_7 : s_al8_7.mem = g0.mem := hm_al8_7.trans hmem_al8_6
        have h_al8_a3_7 : s_al8_7.getReg .x13 = n0 := by rw [hfr_al8_7 .x13 (by decide), hfr_al8_6 .x13 (by decide), hfr_al8_5 .x13 (by decide), hfr_al8_4 .x13 (by decide), hfr_al8_3 .x13 (by decide), hfr_al8_2 .x13 (by decide), hfr_al8_1 .x13 (by decide), (hfrg0 .x13).trans ((hfre1_0 .x13 (by decide)).trans ha3)]
        rcases step_srli (regions := regions) (Prog.f_532 s_al8_7 hpc_al8_7) hpc_al8_7 with ⟨s_al8_8, hr_al8_8, hpc_al8_8, hm_al8_8, hrd_al8_8, hfr_al8_8⟩
        have hval_al8_8 : s_al8_8.getReg .x5 = (n0 >>> 56) := by rw [hrd_al8_8 (by decide), h_al8_a3_7]; rfl
        have hrun_al8_8 := RunsWithin.thenDo hrun_al8_7 hr_al8_8
        have hmem_al8_8 : s_al8_8.mem = g0.mem := hm_al8_8.trans hmem_al8_7
        have h_al8_a4_8 : s_al8_8.getReg .x14 = (n1 <<< 8) := by rw [hfr_al8_8 .x14 (by decide), hval_al8_7]
        rcases step_or (regions := regions) (Prog.f_533 s_al8_8 hpc_al8_8) hpc_al8_8 with ⟨s_al8_9, hr_al8_9, hpc_al8_9, hm_al8_9, hrd_al8_9, hfr_al8_9⟩
        have hval_al8_9 : s_al8_9.getReg .x14 = ((n1 <<< 8) ||| (n0 >>> 56)) := by rw [hrd_al8_9 (by decide), h_al8_a4_8, hval_al8_8]
        have hrun_al8_9 := RunsWithin.thenDo hrun_al8_8 hr_al8_9
        have hmem_al8_9 : s_al8_9.mem = g0.mem := hm_al8_9.trans hmem_al8_8
        have h_al8_a3_9 : s_al8_9.getReg .x13 = n0 := by rw [hfr_al8_9 .x13 (by decide), hfr_al8_8 .x13 (by decide), h_al8_a3_7]
        rcases step_slli (regions := regions) (Prog.f_534 s_al8_9 hpc_al8_9) hpc_al8_9 with ⟨s_al8_10, hr_al8_10, hpc_al8_10, hm_al8_10, hrd_al8_10, hfr_al8_10⟩
        have hval_al8_10 : s_al8_10.getReg .x13 = (n0 <<< 8) := by rw [hrd_al8_10 (by decide), h_al8_a3_9]; rfl
        have hrun_al8_10 := RunsWithin.thenDo hrun_al8_9 hr_al8_10
        have hmem_al8_10 : s_al8_10.mem = g0.mem := hm_al8_10.trans hmem_al8_9
        rcases step_addi (regions := regions) (Prog.f_535 s_al8_10 hpc_al8_10) hpc_al8_10 with ⟨s_al8_11, hr_al8_11, hpc_al8_11, hm_al8_11, hrd_al8_11, hfr_al8_11⟩
        have hval_al8_11 : s_al8_11.getReg .x2 = (8#64) := by rw [hrd_al8_11 (by decide), getReg_x0]; rfl
        have hrun_al8_11 := RunsWithin.thenDo hrun_al8_10 hr_al8_11
        have hmem_al8_11 : s_al8_11.mem = g0.mem := hm_al8_11.trans hmem_al8_10
        have h_al8_a3_11 : s_al8_11.getReg .x13 = (n0 <<< 8) := by rw [hfr_al8_11 .x13 (by decide), hval_al8_10]
        have h_al8_a4_11 : s_al8_11.getReg .x14 = ((n1 <<< 8) ||| (n0 >>> 56)) := by rw [hfr_al8_11 .x14 (by decide), hfr_al8_10 .x14 (by decide), hval_al8_9]
        have h_al8_a5_11 : s_al8_11.getReg .x15 = ((n2 <<< 8) ||| (n1 >>> 56)) := by rw [hfr_al8_11 .x15 (by decide), hfr_al8_10 .x15 (by decide), hfr_al8_9 .x15 (by decide), hfr_al8_8 .x15 (by decide), hfr_al8_7 .x15 (by decide), hval_al8_6]
        have h_al8_a1_11 : s_al8_11.getReg .x11 = ((n3 <<< 8) ||| (n2 >>> 56)) := by rw [hfr_al8_11 .x11 (by decide), hfr_al8_10 .x11 (by decide), hfr_al8_9 .x11 (by decide), hfr_al8_8 .x11 (by decide), hfr_al8_7 .x11 (by decide), hfr_al8_6 .x11 (by decide), hfr_al8_5 .x11 (by decide), hfr_al8_4 .x11 (by decide), hval_al8_3]
        rcases htail s_al8_11 hpc_al8_11 with ⟨sf, hrf, hpcf, hmf, ht0f, ht1f, ht2f, hfrf⟩
        have hpack : pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) = pack4 n0 n1 n2 n3 * 2 ^ (256 - 31 * 8) := by
          rw [hfrf .x13 (by decide), h_al8_a3_11, hfrf .x14 (by decide), h_al8_a4_11,
              hfrf .x15 (by decide), h_al8_a5_11, hfrf .x11 (by decide), h_al8_a1_11]
          have hsh := pack4_shl_k n0 n1 n2 n3 0#64 8 (by omega) (by omega) (by decide)
          dsimp only at hsh; rw [show 64 - 8 = 56 by rfl, BitVec.or_zero] at hsh
          rw [hsh, show (0#64 : Word).toNat = 0 by rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega), mul_comm]
        refine ⟨sf, 8, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hre1_all hrg0) hrun_al8_11) hrf) (by simp only [alignCyc, h93, h124, h217, ↓reduceIte]; omega),
          hpcf, hmf.trans (hmem_al8_11.trans (hmg0.trans hme1_0)),
          by simp only [alignDigits, h93, h124, h217, ↓reduceIte],
          by rw [hfrf .x2 (by decide), hval_al8_11], ht0f, ht1f, ht2f, hpack, ?_⟩
        intro r hr
        have h2 : r ≠ .x2 := fun h => hr (by simp [h]); have h5 : r ≠ .x5 := fun h => hr (by simp [h])
        have h6 : r ≠ .x6 := fun h => hr (by simp [h]); have h7 : r ≠ .x7 := fun h => hr (by simp [h])
        have h11 : r ≠ .x11 := fun h => hr (by simp [h]); have h13 : r ≠ .x13 := fun h => hr (by simp [h])
        have h14 : r ≠ .x14 := fun h => hr (by simp [h]); have h15 : r ≠ .x15 := fun h => hr (by simp [h])
        rw [hfrf r (by simp [h5, h6, h7]), hfr_al8_11 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_10 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_9 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_8 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_7 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_6 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_5 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_4 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_3 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_2 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_al8_1 r (by simp [h2, h5, h11, h13, h14, h15]), hfrg0 r, hfre1_0 r (by simp [h5, h6])]

private theorem step_ud_shift (regions : MemoryRegions) (s : State)
    (r0 r1 r2 q0 q1 q2 q3 : Word) (R Q_acc N_rem rem m : Nat)
    (hpc : s.pc = pcOf 539)
    (ht0 : s.getReg .x5 = r0) (ht1 : s.getReg .x6 = r1) (ht2 : s.getReg .x7 = r2)
    (ha3 : s.getReg .x13 = q0) (ha4 : s.getReg .x14 = q1)
    (ha5 : s.getReg .x15 = q2) (ha1 : s.getReg .x11 = q3)
    (hR : pack3 r0 r1 r2 = R) (hR_lt : R < 2 ^ 128)
    (hrem : 1 ≤ rem) (hm : m ≤ 8) (hrem_m : rem ≤ m)
    (hQ_lt : Q_acc < 2 ^ (31 * (m - rem)))
    (hN_lt : N_rem < 2 ^ (31 * rem))
    (hpack_in : pack4 q0 q1 q2 q3 = Q_acc + N_rem * 2 ^ (256 - 31 * rem)) :
    let c := N_rem / 2 ^ (31 * (rem - 1))
    let N_rem' := N_rem % 2 ^ (31 * (rem - 1))
    ∃ s', RunsWithin regions Prog.image s s' 19 ∧
      s'.pc = pcOf 558 ∧ s'.mem = s.mem ∧
      pack3 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) = 2 ^ 31 * R + c ∧
      c < 2 ^ 31 ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        2 ^ 31 * Q_acc + N_rem' * 2 ^ (256 - 31 * (rem - 1)) ∧
      s'.getReg .x13 = q0 <<< 31 ∧
      RegsEqExcept s s' [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x28] := by
  intro c N_rem'
  rcases step_slli (regions := regions) (Prog.f_539 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (r2 <<< 31)
  have hval_1 : s_1.getReg .x7 = w_1 := by rw [hrd_1 (by decide), ht2]; rfl
  have h_t1_1 : s_1.getReg .x6 = r1 := by rw [hfr_1 .x6 (by decide), ht1]
  rcases step_srli (regions := regions) (Prog.f_540 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (r1 >>> 33)
  have hval_2 : s_2.getReg .x28 = w_2 := by rw [hrd_2 (by decide), h_t1_1]; rfl
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_t2_2 : s_2.getReg .x7 = w_1 := by rw [hfr_2 .x7 (by decide), hval_1]
  rcases step_or (regions := regions) (Prog.f_541 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w_1 ||| w_2)
  have hval_3 : s_3.getReg .x7 = w_3 := by rw [hrd_3 (by decide), h_t2_2, hval_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_t1_3 : s_3.getReg .x6 = r1 := by rw [hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), h_t1_1]
  rcases step_slli (regions := regions) (Prog.f_542 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (r1 <<< 31)
  have hval_4 : s_4.getReg .x6 = w_4 := by rw [hrd_4 (by decide), h_t1_3]; rfl
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_t0_4 : s_4.getReg .x5 = r0 := by rw [hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0]
  rcases step_srli (regions := regions) (Prog.f_543 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (r0 >>> 33)
  have hval_5 : s_5.getReg .x28 = w_5 := by rw [hrd_5 (by decide), h_t0_4]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have h_t1_5 : s_5.getReg .x6 = w_4 := by rw [hfr_5 .x6 (by decide), hval_4]
  rcases step_or (regions := regions) (Prog.f_544 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (w_4 ||| w_5)
  have hval_6 : s_6.getReg .x6 = w_6 := by rw [hrd_6 (by decide), h_t1_5, hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_t0_6 : s_6.getReg .x5 = r0 := by rw [hfr_6 .x5 (by decide), hfr_5 .x5 (by decide), h_t0_4]
  rcases step_slli (regions := regions) (Prog.f_545 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (r0 <<< 31)
  have hval_7 : s_7.getReg .x5 = w_7 := by rw [hrd_7 (by decide), h_t0_6]; rfl
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_a1_7 : s_7.getReg .x11 = q3 := by rw [hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_srli (regions := regions) (Prog.f_546 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (q3 >>> 33)
  have hval_8 : s_8.getReg .x28 = w_8 := by rw [hrd_8 (by decide), h_a1_7]; rfl
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_t0_8 : s_8.getReg .x5 = w_7 := by rw [hfr_8 .x5 (by decide), hval_7]
  rcases step_or (regions := regions) (Prog.f_547 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_7 ||| w_8)
  have hval_9 : s_9.getReg .x5 = w_9 := by rw [hrd_9 (by decide), h_t0_8, hval_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_a1_9 : s_9.getReg .x11 = q3 := by rw [hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), h_a1_7]
  rcases step_slli (regions := regions) (Prog.f_548 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (q3 <<< 31)
  have hval_10 : s_10.getReg .x11 = w_10 := by rw [hrd_10 (by decide), h_a1_9]; rfl
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_a5_10 : s_10.getReg .x15 = q2 := by rw [hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_srli (regions := regions) (Prog.f_549 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (q2 >>> 33)
  have hval_11 : s_11.getReg .x28 = w_11 := by rw [hrd_11 (by decide), h_a5_10]; rfl
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_a1_11 : s_11.getReg .x11 = w_10 := by rw [hfr_11 .x11 (by decide), hval_10]
  rcases step_or (regions := regions) (Prog.f_550 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_10 ||| w_11)
  have hval_12 : s_12.getReg .x11 = w_12 := by rw [hrd_12 (by decide), h_a1_11, hval_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have h_a5_12 : s_12.getReg .x15 = q2 := by rw [hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), h_a5_10]
  rcases step_slli (regions := regions) (Prog.f_551 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (q2 <<< 31)
  have hval_13 : s_13.getReg .x15 = w_13 := by rw [hrd_13 (by decide), h_a5_12]; rfl
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have h_a4_13 : s_13.getReg .x14 = q1 := by rw [hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), ha4]
  rcases step_srli (regions := regions) (Prog.f_552 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (q1 >>> 33)
  have hval_14 : s_14.getReg .x28 = w_14 := by rw [hrd_14 (by decide), h_a4_13]; rfl
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have h_a5_14 : s_14.getReg .x15 = w_13 := by rw [hfr_14 .x15 (by decide), hval_13]
  rcases step_or (regions := regions) (Prog.f_553 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_13 ||| w_14)
  have hval_15 : s_15.getReg .x15 = w_15 := by rw [hrd_15 (by decide), h_a5_14, hval_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have h_a4_15 : s_15.getReg .x14 = q1 := by rw [hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), h_a4_13]
  rcases step_slli (regions := regions) (Prog.f_554 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (q1 <<< 31)
  have hval_16 : s_16.getReg .x14 = w_16 := by rw [hrd_16 (by decide), h_a4_15]; rfl
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have h_a3_16 : s_16.getReg .x13 = q0 := by rw [hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  rcases step_srli (regions := regions) (Prog.f_555 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (q0 >>> 33)
  have hval_17 : s_17.getReg .x28 = w_17 := by rw [hrd_17 (by decide), h_a3_16]; rfl
  have hrun_17 := RunsWithin.thenDo hrun_16 hr_17
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have h_a4_17 : s_17.getReg .x14 = w_16 := by rw [hfr_17 .x14 (by decide), hval_16]
  rcases step_or (regions := regions) (Prog.f_556 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_16 ||| w_17)
  have hval_18 : s_18.getReg .x14 = w_18 := by rw [hrd_18 (by decide), h_a4_17, hval_17]
  have hrun_18 := RunsWithin.thenDo hrun_17 hr_18
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have h_a3_18 : s_18.getReg .x13 = q0 := by rw [hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), h_a3_16]
  rcases step_slli (regions := regions) (Prog.f_557 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  let w_19 : Word := (q0 <<< 31)
  have hval_19 : s_19.getReg .x13 = w_19 := by rw [hrd_19 (by decide), h_a3_18]; rfl
  have hrun_19 := RunsWithin.thenDo hrun_18 hr_19
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have h_t0_19 : s_19.getReg .x5 = w_9 := by rw [hfr_19 .x5 (by decide), hfr_18 .x5 (by decide), hfr_17 .x5 (by decide), hfr_16 .x5 (by decide), hfr_15 .x5 (by decide), hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hval_9]
  have h_t1_19 : s_19.getReg .x6 = w_6 := by rw [hfr_19 .x6 (by decide), hfr_18 .x6 (by decide), hfr_17 .x6 (by decide), hfr_16 .x6 (by decide), hfr_15 .x6 (by decide), hfr_14 .x6 (by decide), hfr_13 .x6 (by decide), hfr_12 .x6 (by decide), hfr_11 .x6 (by decide), hfr_10 .x6 (by decide), hfr_9 .x6 (by decide), hfr_8 .x6 (by decide), hfr_7 .x6 (by decide), hval_6]
  have h_t2_19 : s_19.getReg .x7 = w_3 := by rw [hfr_19 .x7 (by decide), hfr_18 .x7 (by decide), hfr_17 .x7 (by decide), hfr_16 .x7 (by decide), hfr_15 .x7 (by decide), hfr_14 .x7 (by decide), hfr_13 .x7 (by decide), hfr_12 .x7 (by decide), hfr_11 .x7 (by decide), hfr_10 .x7 (by decide), hfr_9 .x7 (by decide), hfr_8 .x7 (by decide), hfr_7 .x7 (by decide), hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hfr_4 .x7 (by decide), hval_3]
  have h_a4_19 : s_19.getReg .x14 = w_18 := by rw [hfr_19 .x14 (by decide), hval_18]
  have h_a5_19 : s_19.getReg .x15 = w_15 := by rw [hfr_19 .x15 (by decide), hfr_18 .x15 (by decide), hfr_17 .x15 (by decide), hfr_16 .x15 (by decide), hval_15]
  have h_a1_19 : s_19.getReg .x11 = w_12 := by rw [hfr_19 .x11 (by decide), hfr_18 .x11 (by decide), hfr_17 .x11 (by decide), hfr_16 .x11 (by decide), hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hval_12]
  have hc_lt : c < 2 ^ 31 := by
    dsimp [c]
    have hpow : 2 ^ 31 * 2 ^ (31 * (rem - 1)) = 2 ^ (31 * rem) := by
      rw [← Nat.pow_add]; congr 1; omega
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by change N_rem < 2 ^ 31 * 2 ^ (31 * (rem - 1)); rw [hpow]; exact hN_lt)
  have hQ_small : Q_acc < 2 ^ (256 - 31 * rem) := by
    have hle : 31 * (m - rem) ≤ 256 - 31 * rem := by omega
    exact lt_of_lt_of_le hQ_lt (Nat.pow_le_pow_right (by decide) hle)
  have htop_c : (q3 >>> 33).toNat = c := by
    rw [srli_toNat]
    have h225 : pack4 q0 q1 q2 q3 / 2 ^ 225 = q3.toNat / 2 ^ 33 := by
      unfold pack4
      have hq0 := q0.isLt; have hq1 := q1.isLt; have hq2 := q2.isLt
      have hlt : q0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat < 2 ^ 192 := by omega
      have h1 : (q0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat + 2 ^ 192 * q3.toNat) / 2 ^ 192 = q3.toNat := by
        rw [mul_comm (2 ^ 192), Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [show (2 ^ 225 : Nat) = 2 ^ 192 * 2 ^ 33 by decide, ← Nat.div_div_eq_div_mul, h1]
    rw [← h225, hpack_in]
    have hpow : 2 ^ 225 = 2 ^ (256 - 31 * rem) * 2 ^ (31 * (rem - 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hQ_small, Nat.zero_add]
  have hR' : pack3 (s_19.getReg .x5) (s_19.getReg .x6) (s_19.getReg .x7) = 2 ^ 31 * R + c := by
    rw [h_t0_19, h_t1_19, h_t2_19]
    have hsh := pack3_shl31 r0 r1 r2 (q3 >>> 33) (by rw [htop_c]; exact hc_lt)
    dsimp only at hsh
    change pack3 ((r0 <<< 31) ||| (q3 >>> 33)) ((r1 <<< 31) ||| (r0 >>> 33)) ((r2 <<< 31) ||| (r1 >>> 33)) = _
    rw [hsh, hR, htop_c, Nat.mod_eq_of_lt (by omega)]
  have hQ' : pack4 (s_19.getReg .x13) (s_19.getReg .x14) (s_19.getReg .x15) (s_19.getReg .x11) =
      2 ^ 31 * Q_acc + N_rem' * 2 ^ (256 - 31 * (rem - 1)) := by
    rw [hval_19, h_a4_19, h_a5_19, h_a1_19]
    have hsh := pack4_shl_k q0 q1 q2 q3 0#64 31 (by omega) (by omega) (by decide)
    dsimp only at hsh
    rw [show 64 - 31 = 33 by rfl] at hsh
    change pack4 (q0 <<< 31) ((q1 <<< 31) ||| (q0 >>> 33)) ((q2 <<< 31) ||| (q1 >>> 33)) ((q3 <<< 31) ||| (q2 >>> 33)) = _
    rw [show (q0 <<< 31) = (q0 <<< 31) ||| 0#64 from BitVec.or_zero.symm, hsh, show (0#64 : Word).toNat = 0 by rfl, Nat.add_zero, hpack_in]
    have hdivmod : N_rem = c * 2 ^ (31 * (rem - 1)) + N_rem' := by
      dsimp [c, N_rem']; rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
    have hpow256 : 2 ^ 31 * (2 ^ (31 * (rem - 1)) * 2 ^ (256 - 31 * rem)) = 2 ^ 256 := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hpow_rem : 2 ^ 31 * 2 ^ (256 - 31 * rem) = 2 ^ (256 - 31 * (rem - 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hlt_rhs : 2 ^ 31 * Q_acc + N_rem' * 2 ^ (256 - 31 * (rem - 1)) < 2 ^ 256 := by
      have hQ1 : 2 ^ 31 * Q_acc < 2 ^ (256 - 31 * (rem - 1)) := by
        rw [← hpow_rem]; exact Nat.mul_lt_mul_of_pos_left hQ_small (by decide)
      have hN' : N_rem' < 2 ^ (31 * (rem - 1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hN1 : (N_rem' + 1) * 2 ^ (256 - 31 * (rem - 1)) ≤ 2 ^ 256 := by
        calc (N_rem' + 1) * 2 ^ (256 - 31 * (rem - 1))
            ≤ 2 ^ (31 * (rem - 1)) * 2 ^ (256 - 31 * (rem - 1)) := Nat.mul_le_mul_right _ hN'
          _ = 2 ^ 256 := by rw [← Nat.pow_add]; congr 1; omega
      linarith
    have heq : 2 ^ 31 * (Q_acc + N_rem * 2 ^ (256 - 31 * rem)) =
        (2 ^ 31 * Q_acc + N_rem' * 2 ^ (256 - 31 * (rem - 1))) + 2 ^ 256 * c := by
      rw [hdivmod]
      have h1 : 2 ^ 31 * (c * 2 ^ (31 * (rem - 1)) * 2 ^ (256 - 31 * rem)) = 2 ^ 256 * c := by
        calc 2 ^ 31 * (c * 2 ^ (31 * (rem - 1)) * 2 ^ (256 - 31 * rem))
            = c * (2 ^ 31 * (2 ^ (31 * (rem - 1)) * 2 ^ (256 - 31 * rem))) := by ring
          _ = c * 2 ^ 256 := by rw [hpow256]
          _ = 2 ^ 256 * c := by ring
      have h2 : 2 ^ 31 * (N_rem' * 2 ^ (256 - 31 * rem)) = N_rem' * 2 ^ (256 - 31 * (rem - 1)) := by
        calc 2 ^ 31 * (N_rem' * 2 ^ (256 - 31 * rem))
            = N_rem' * (2 ^ 31 * 2 ^ (256 - 31 * rem)) := by ring
          _ = N_rem' * 2 ^ (256 - 31 * (rem - 1)) := by rw [hpow_rem]
      linarith
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_rhs]
  refine ⟨s_19, hrun_19, hpc_19, hmem_19, hR', hc_lt, hQ', hval_19, ?_⟩
  intro reg hreg
  have hne5 : reg ≠ .x5 := fun h => hreg (by simp [h])
  have hne6 : reg ≠ .x6 := fun h => hreg (by simp [h])
  have hne7 : reg ≠ .x7 := fun h => hreg (by simp [h])
  have hne11 : reg ≠ .x11 := fun h => hreg (by simp [h])
  have hne13 : reg ≠ .x13 := fun h => hreg (by simp [h])
  have hne14 : reg ≠ .x14 := fun h => hreg (by simp [h])
  have hne15 : reg ≠ .x15 := fun h => hreg (by simp [h])
  have hne28 : reg ≠ .x28 := fun h => hreg (by simp [h])
  rw [hfr_19 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_18 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_17 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_16 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_15 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_14 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_13 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_12 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_11 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_10 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_9 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_8 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_7 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_6 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_5 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_4 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_3 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_2 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28]), hfr_1 reg (by simp [hne5, hne6, hne7, hne11, hne13, hne14, hne15, hne28])]

private theorem step_ud_rhi_qhat (regions : MemoryRegions) (s : State)
    (r0 r1 r2 : Word) (sh D : Nat)
    (hpc : s.pc = pcOf 558)
    (ht0 : s.getReg .x5 = r0) (ht1 : s.getReg .x6 = r1) (ht2 : s.getReg .x7 = r2)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 sh)
    (ha7 : (s.getReg .x17).toNat = D / 2 ^ sh)
    (hD1 : 1 ≤ D) (hR_lt : pack3 r0 r1 r2 < 2 ^ 31 * D) (hsh96 : sh ≤ 96)
    (hs : (sh = 0 ∧ D < 2 ^ 32) ∨ (2 ^ 31 ≤ D / 2 ^ sh ∧ D / 2 ^ sh < 2 ^ 32)) :
    ∃ s', RunsWithin regions Prog.image s s' 22 ∧
      s'.pc = pcOf 577 ∧ s'.mem = s.mem ∧
      (s'.getReg .x28).toNat = min (2 ^ 31 - 1) ((pack3 r0 r1 r2 / 2 ^ sh) / (D / 2 ^ sh)) ∧
      RegsEqExcept s s' [.x12, .x28, .x29, .x30] := by
  let R := pack3 r0 r1 r2
  have hrad := radix31_div_step (R := R) (D := D) (s := sh) hD1 hR_lt hs
  have hdhi_pos : 0 < D / 2 ^ sh := hrad.1
  have hrhi_lt64 : R / 2 ^ sh < 2 ^ 64 := hrad.2.1
  have hsh_int : (BitVec.ofNat 64 sh).toInt = (sh : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hphaseA : ∃ sq, RunsWithin regions Prog.image s sq 13 ∧
      sq.pc = pcOf 571 ∧ sq.mem = s.mem ∧
      (sq.getReg .x28).toNat = R / 2 ^ sh ∧
      RegsEqExcept s sq [.x12, .x28, .x29, .x30] := by
    rcases step_addi (regions := regions) (Prog.f_558 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases step_addi (regions := regions) (Prog.f_559 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_addi (regions := regions) (Prog.f_560 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_addi (regions := regions) (Prog.f_561 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have ha6_4 : s4.getReg .x16 = BitVec.ofNat 64 sh := by rw [hfr4 .x16 (by decide), hfr3 .x16 (by decide), hfr2 .x16 (by decide), hfr1 .x16 (by decide), ha6]
    have ha2_4 : s4.getReg .x12 = 64#64 := by rw [hrd4 (by decide), getReg_x0]; rfl
    have ht3_4 : s4.getReg .x28 = r0 := by rw [hfr4 .x28 (by decide), hfr3 .x28 (by decide), hfr2 .x28 (by decide), hrd1 (by decide), ht0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have ht5_4 : s4.getReg .x30 = r1 := by rw [hfr4 .x30 (by decide), hfr3 .x30 (by decide), hrd2 (by decide), hfr1 .x6 (by decide), ht1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have ht4_4 : s4.getReg .x29 = BitVec.ofNat 64 sh := by rw [hfr4 .x29 (by decide), hrd3 (by decide), hfr2 .x16 (by decide), hfr1 .x16 (by decide), ha6, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hrun4 : RunsWithin regions Prog.image s s4 4 := (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4)
    have hm4' : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hfr_s4 : RegsEqExcept s s4 [.x12, .x28, .x29, .x30] := by
      intro r hr
      have h12 : r ≠ .x12 := fun h => hr (by simp [h])
      have h28 : r ≠ .x28 := fun h => hr (by simp [h])
      have h29 : r ≠ .x29 := fun h => hr (by simp [h])
      have h30 : r ≠ .x30 := fun h => hr (by simp [h])
      rw [hfr4 r (by simp [h12]), hfr3 r (by simp [h29]), hfr2 r (by simp [h30]), hfr1 r (by simp [h28])]
    have hsh_step : ∀ (sa : State) (lo hi : Word) (sh' : Nat),
        sa.pc = pcOf 566 →
        sa.getReg .x28 = lo → sa.getReg .x30 = hi →
        sa.getReg .x29 = BitVec.ofNat 64 sh' → sa.getReg .x12 = 64#64 →
        sh' < 64 → pack2 lo hi / 2 ^ sh' = R / 2 ^ sh →
        ∃ sb, RunsWithin regions Prog.image sa sb 5 ∧
          sb.pc = pcOf 571 ∧ sb.mem = sa.mem ∧
          (sb.getReg .x28).toNat = R / 2 ^ sh ∧
          RegsEqExcept sa sb [.x12, .x28, .x30] := by
      intro sa lo hi sh' hpca ht3a ht5a ht4a ha2a hsh' hdiv
      by_cases h0 : sh' = 0
      · rcases step_beq_true (regions := regions) (Prog.f_566 sa hpca) hpca
          (by rw [ht4a, h0, getReg_x0]) (target := 571) (by decide) with ⟨sb, hrb, hpcb, hmb, hfrb⟩
        have hlo_eq : lo.toNat = R / 2 ^ sh := by
          unfold pack2 at hdiv; simp only [h0, pow_zero, Nat.div_one] at hdiv
          have hlo_lt := lo.isLt; omega
        exact ⟨sb, RunsWithin.mono hrb (by omega), hpcb, hmb, by rw [hfrb .x28, ht3a, hlo_eq], fun r _ => hfrb r⟩
      · rcases step_beq_false (regions := regions) (Prog.f_566 sa hpca) hpca
          (by rw [ht4a, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) h0) with ⟨sb1, hrb1, hpcb1, hmb1, hfrb1⟩
        rcases step_srl (regions := regions) (Prog.f_567 sb1 hpcb1) hpcb1 with ⟨sb2, hrb2, hpcb2, hmb2, hrdb2, hfrb2⟩
        rcases step_sub (regions := regions) (Prog.f_568 sb2 hpcb2) hpcb2 with ⟨sb3, hrb3, hpcb3, hmb3, hrdb3, hfrb3⟩
        rcases step_sll (regions := regions) (Prog.f_569 sb3 hpcb3) hpcb3 with ⟨sb4, hrb4, hpcb4, hmb4, hrdb4, hfrb4⟩
        rcases step_or (regions := regions) (Prog.f_570 sb4 hpcb4) hpcb4 with ⟨sb5, hrb5, hpcb5, hmb5, hrdb5, hfrb5⟩
        have hsh_mod : (BitVec.ofNat 64 sh').toNat % 64 = sh' := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh' < 2 ^ 64)]; exact Nat.mod_eq_of_lt hsh'
        have h64sub : ((64#64 : Word) - BitVec.ofNat 64 sh').toNat % 64 = 64 - sh' := by
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : sh' < 2 ^ 64),
              show (64#64 : Word).toNat = 64 from rfl]
          have hsub_val : (2 ^ 64 - sh' + 64) % 2 ^ 64 = 64 - sh' := by omega
          rw [hsub_val]; omega
        have ht3_5 : (sb5.getReg .x28).toNat = R / 2 ^ sh := by
          rw [hrdb5 (by decide), hfrb4 .x28 (by decide), hfrb3 .x28 (by decide), hrdb2 (by decide), hfrb1 .x28, hfrb1 .x29, ht3a, ht4a, hsh_mod,
              hrdb4 (by decide), hfrb3 .x30 (by decide), hfrb2 .x30 (by decide), hfrb1 .x30, ht5a,
              hrdb3 (by decide), hfrb2 .x12 (by decide), hfrb1 .x12, ha2a, hfrb2 .x29 (by decide), hfrb1 .x29, ht4a, h64sub]
          rw [pair_shr_toNat lo hi sh' (by omega) hsh', hdiv, Nat.mod_eq_of_lt hrhi_lt64]
        refine ⟨sb5, (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrb1 hrb2) hrb3) hrb4) hrb5), hpcb5, hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))), ht3_5, ?_⟩
        intro r hr
        have h12 : r ≠ .x12 := fun h => hr (by simp [h])
        have h28 : r ≠ .x28 := fun h => hr (by simp [h])
        have h30 : r ≠ .x30 := fun h => hr (by simp [h])
        rw [hfrb5 r (by simp [h28]), hfrb4 r (by simp [h30]), hfrb3 r (by simp [h12]), hfrb2 r (by simp [h28]), hfrb1 r]
    by_cases hlt64 : sh < 64
    · have hslt : BitVec.slt (s4.getReg .x16) (s4.getReg .x12) = true := by
        rw [ha6_4, ha2_4]; simp only [BitVec.slt, decide_eq_true_eq]
        rw [hsh_int, show (64#64 : Word).toInt = 64 from rfl]; omega
      rcases step_blt_true (regions := regions) (Prog.f_562 s4 hpc4) hpc4 hslt (target := 566) (by decide) with ⟨s5, hr5, hpc5, hm5, hfr5⟩
      have hr2z : r2.toNat = 0 := by
        have hDlt : D < 2 ^ 95 := by
          rcases hs with ⟨rfl, hD⟩ | ⟨_, hhi⟩
          · omega
          · have h1 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos sh)).mp hhi
            have h2 : 2 ^ sh ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
            have h3 : 2 ^ 32 * 2 ^ sh ≤ 2 ^ 95 := by
              calc 2 ^ 32 * 2 ^ sh ≤ 2 ^ 32 * 2 ^ 63 := Nat.mul_le_mul_left _ h2
                _ = 2 ^ 95 := by decide
            omega
        have hR128 : R < 2 ^ 128 := by omega
        dsimp [R, pack3] at hR128; omega
      have hdiv_eq : pack2 r0 r1 / 2 ^ sh = R / 2 ^ sh := by
        dsimp [R, pack3, pack2]; rw [hr2z]; simp
      rcases hsh_step s5 r0 r1 sh hpc5 ((hfr5 .x28).trans ht3_4) ((hfr5 .x30).trans ht5_4) ((hfr5 .x29).trans ht4_4) ((hfr5 .x12).trans ha2_4) hlt64 hdiv_eq
        with ⟨sb, hrb, hpcb, hmb, ht3b, hfrb⟩
      refine ⟨sb, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun4 hr5) hrb) (by omega), hpcb, hmb.trans (hm5.trans hm4'), ht3b, ?_⟩
      intro r hr
      have h12 : r ≠ .x12 := fun h => hr (by simp [h])
      have h28 : r ≠ .x28 := fun h => hr (by simp [h])
      have h30 : r ≠ .x30 := fun h => hr (by simp [h])
      rw [hfrb r (by simp [h12, h28, h30]), hfr5 r, hfr_s4 r hr]
    · have hslt : BitVec.slt (s4.getReg .x16) (s4.getReg .x12) = false := by
        rw [ha6_4, ha2_4]; simp only [BitVec.slt, decide_eq_false_iff_not]
        rw [hsh_int, show (64#64 : Word).toInt = 64 from rfl]; omega
      rcases step_blt_false (regions := regions) (Prog.f_562 s4 hpc4) hpc4 hslt with ⟨s5, hr5, hpc5, hm5, hfr5⟩
      rcases step_addi (regions := regions) (Prog.f_563 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
      rcases step_addi (regions := regions) (Prog.f_564 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
      rcases step_sub (regions := regions) (Prog.f_565 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
      have ht3_8 : s8.getReg .x28 = r1 := by
        rw [hfr8 .x28 (by decide), hfr7 .x28 (by decide), hrd6 (by decide), hfr5 .x6, hfr_s4 .x6 (by decide), ht1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have ht5_8 : s8.getReg .x30 = r2 := by
        rw [hfr8 .x30 (by decide), hrd7 (by decide), hfr6 .x7 (by decide), hfr5 .x7, hfr_s4 .x7 (by decide), ht2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have ht4_8 : s8.getReg .x29 = BitVec.ofNat 64 (sh - 64) := by
        rw [hrd8 (by decide), hfr7 .x16 (by decide), hfr6 .x16 (by decide), hfr5 .x16, ha6_4,
            hfr7 .x12 (by decide), hfr6 .x12 (by decide), hfr5 .x12, ha2_4]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, show (64#64 : Word).toNat = 64 from rfl,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sh - 64 < 2 ^ 64)]
        omega
      have ha2_8 : s8.getReg .x12 = 64#64 := by rw [hfr8 .x12 (by decide), hfr7 .x12 (by decide), hfr6 .x12 (by decide), hfr5 .x12, ha2_4]
      have hdiv_eq : pack2 r1 r2 / 2 ^ (sh - 64) = R / 2 ^ sh := by
        have hpow : 2 ^ sh = 2 ^ 64 * 2 ^ (sh - 64) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        congr 1; dsimp [R, pack3, pack2]; have hr0 := r0.isLt; omega
      rcases hsh_step s8 r1 r2 (sh - 64) hpc8 ht3_8 ht5_8 ht4_8 ha2_8 (by omega) hdiv_eq
        with ⟨sb, hrb, hpcb, hmb, ht3b, hfrb⟩
      refine ⟨sb, (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun4 hr5) hr6) hr7) hr8) hrb), hpcb,
        hmb.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4')))), ht3b, ?_⟩
      intro r hr
      have h12 : r ≠ .x12 := fun h => hr (by simp [h])
      have h28 : r ≠ .x28 := fun h => hr (by simp [h])
      have h29 : r ≠ .x29 := fun h => hr (by simp [h])
      have h30 : r ≠ .x30 := fun h => hr (by simp [h])
      rw [hfrb r (by simp [h12, h28, h30]), hfr8 r (by simp [h29]), hfr7 r (by simp [h30]),
          hfr6 r (by simp [h28]), hfr5 r, hfr_s4 r hr]
  rcases hphaseA with ⟨sq, hrq, hpcq, hmq, ht3q, hfrq⟩
  rcases step_divu (regions := regions) (Prog.f_571 sq hpcq) hpcq with ⟨d1, hrd1, hpcd1, hmd1, hrdd1, hfrd1⟩
  have ha7_q : (sq.getReg .x17).toNat = D / 2 ^ sh := by rw [hfrq .x17 (by decide), ha7]
  have hq0_nat : (d1.getReg .x28).toNat = (R / 2 ^ sh) / (D / 2 ^ sh) := by
    rw [hrdd1 (by decide), rv64_divu_toNat _ _ (by omega), ht3q, ha7_q]
  rcases step_srli (regions := regions) (Prog.f_572 d1 hpcd1) hpcd1 with ⟨d2, hrd2, hpcd2, hmd2, hrdd2, hfrd2⟩
  have ht4_d2 : (d2.getReg .x29).toNat = ((R / 2 ^ sh) / (D / 2 ^ sh)) / 2 ^ 31 := by
    rw [hrdd2 (by decide), srli_toNat, hq0_nat]; rfl
  by_cases hfit : (R / 2 ^ sh) / (D / 2 ^ sh) < 2 ^ 31
  · have ht4z : d2.getReg .x29 = 0#64 := BitVec.eq_of_toNat_eq (by rw [ht4_d2, Nat.div_eq_of_lt hfit]; rfl)
    rcases step_beq_true (regions := regions) (Prog.f_573 d2 hpcd2) hpcd2 (by rw [ht4z, getReg_x0])
      (target := 577) (by decide) with ⟨d3, hrd3, hpcd3, hmd3, hfrd3⟩
    refine ⟨d3, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrq hrd1) hrd2) hrd3) (by omega), hpcd3, hmd3.trans (hmd2.trans (hmd1.trans hmq)),
      by rw [hfrd3 .x28, hfrd2 .x28 (by decide), hq0_nat]; dsimp [R] at hfit ⊢; omega, ?_⟩
    intro r hr
    have h28 : r ≠ .x28 := fun h => hr (by simp [h])
    have h29 : r ≠ .x29 := fun h => hr (by simp [h])
    rw [hfrd3 r, hfrd2 r (by simp [h29]), hfrd1 r (by simp [h28]), hfrq r hr]
  · have ht4nz : d2.getReg .x29 ≠ 0#64 := by
      intro hz; have h0 : ((R / 2 ^ sh) / (D / 2 ^ sh)) / 2 ^ 31 = 0 := by rw [← ht4_d2, hz]; rfl
      have := Nat.div_pos (show 2 ^ 31 ≤ (R / 2 ^ sh) / (D / 2 ^ sh) by omega) (by decide : 0 < 2 ^ 31); omega
    rcases step_beq_false (regions := regions) (Prog.f_573 d2 hpcd2) hpcd2 (by rw [getReg_x0]; exact ht4nz) with ⟨d3, hrd3, hpcd3, hmd3, hfrd3⟩
    rcases step_addi (regions := regions) (Prog.f_574 d3 hpcd3) hpcd3 with ⟨d4, hrd4, hpcd4, hmd4, hrdd4, hfrd4⟩
    rcases step_slli (regions := regions) (Prog.f_575 d4 hpcd4) hpcd4 with ⟨d5, hrd5, hpcd5, hmd5, hrdd5, hfrd5⟩
    rcases step_addi (regions := regions) (Prog.f_576 d5 hpcd5) hpcd5 with ⟨d6, hrd6, hpcd6, hmd6, hrdd6, hfrd6⟩
    have hq_clamp : (d6.getReg .x28).toNat = 2 ^ 31 - 1 := by
      rw [hrdd6 (by decide), hrdd5 (by decide), hrdd4 (by decide), getReg_x0]; decide
    refine ⟨d6, (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrq hrd1) hrd2) hrd3) hrd4) hrd5) hrd6), hpcd6,
      hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmq))))), by rw [hq_clamp]; dsimp [R] at hfit ⊢; omega, ?_⟩
    intro r hr
    have h28 : r ≠ .x28 := fun h => hr (by simp [h])
    have h29 : r ≠ .x29 := fun h => hr (by simp [h])
    rw [hfrd6 r (by simp [h28]), hfrd5 r (by simp [h28]), hfrd4 r (by simp [h28]), hfrd3 r, hfrd2 r (by simp [h29]), hfrd1 r (by simp [h28]), hfrq r hr]

private theorem step_ud_sub_fix (regions : MemoryRegions) (s : State)
    (r0 r1 r2 qhat d0 d1 : Word) (sh : Nat)
    (hpc : s.pc = pcOf 577)
    (ht0 : s.getReg .x5 = r0) (ht1 : s.getReg .x6 = r1) (ht2 : s.getReg .x7 = r2)
    (ht3 : s.getReg .x28 = qhat) (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hD1 : 1 ≤ pack2 d0 d1) (hR_lt : pack3 r0 r1 r2 < 2 ^ 31 * pack2 d0 d1)
    (hs : (sh = 0 ∧ pack2 d0 d1 < 2 ^ 32) ∨ (2 ^ 31 ≤ pack2 d0 d1 / 2 ^ sh ∧ pack2 d0 d1 / 2 ^ sh < 2 ^ 32))
    (hqhat : qhat.toNat = min (2 ^ 31 - 1) ((pack3 r0 r1 r2 / 2 ^ sh) / (pack2 d0 d1 / 2 ^ sh))) :
    ∃ s', RunsWithin regions Prog.image s s' 34 ∧
      s'.pc = pcOf 607 ∧ s'.mem = s.mem ∧
      (s'.getReg .x28).toNat = pack3 r0 r1 r2 / pack2 d0 d1 ∧
      pack3 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) = pack3 r0 r1 r2 % pack2 d0 d1 ∧
      RegsEqExcept s s' [.x5, .x6, .x7, .x12, .x28, .x29, .x30, .x31] := by
  let R := pack3 r0 r1 r2
  let D := pack2 d0 d1
  have hD_lt : D < 2 ^ 128 := pack2_lt d0 d1
  have hrad := radix31_div_step (R := R) (D := D) (s := sh) hD1 hR_lt hs
  have hqhat_lt : qhat.toNat < 2 ^ 31 := by rw [hqhat]; omega
  rcases step_mul (regions := regions) (Prog.f_577 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (qhat * d0)
  have hval_1 : s_1.getReg .x29 = w_1 := by rw [hrd_1 (by decide), ht3, hgp]
  have h_t3_1 : s_1.getReg .x28 = qhat := by rw [hfr_1 .x28 (by decide), ht3]
  have h_gp_1 : s_1.getReg .x3 = d0 := by rw [hfr_1 .x3 (by decide), hgp]
  rcases step_mulhu (regions := regions) (Prog.f_578 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (rv64_mulhu qhat d0)
  have hval_2 : s_2.getReg .x30 = w_2 := by rw [hrd_2 (by decide), h_t3_1, h_gp_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_t3_2 : s_2.getReg .x28 = qhat := by rw [hfr_2 .x28 (by decide), h_t3_1]
  have h_tp_2 : s_2.getReg .x4 = d1 := by rw [hfr_2 .x4 (by decide), hfr_1 .x4 (by decide), htp]
  rcases step_mul (regions := regions) (Prog.f_579 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (qhat * d1)
  have hval_3 : s_3.getReg .x12 = w_3 := by rw [hrd_3 (by decide), h_t3_2, h_tp_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_t3_3 : s_3.getReg .x28 = qhat := by rw [hfr_3 .x28 (by decide), h_t3_2]
  have h_tp_3 : s_3.getReg .x4 = d1 := by rw [hfr_3 .x4 (by decide), h_tp_2]
  rcases step_mulhu (regions := regions) (Prog.f_580 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (rv64_mulhu qhat d1)
  have hval_4 : s_4.getReg .x31 = w_4 := by rw [hrd_4 (by decide), h_t3_3, h_tp_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_t5_4 : s_4.getReg .x30 = w_2 := by rw [hfr_4 .x30 (by decide), hfr_3 .x30 (by decide), hval_2]
  have h_a2_4 : s_4.getReg .x12 = w_3 := by rw [hfr_4 .x12 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_581 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (w_2 + w_3)
  have hval_5 : s_5.getReg .x30 = w_5 := by rw [hrd_5 (by decide), h_t5_4, h_a2_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have h_a2_5 : s_5.getReg .x12 = w_3 := by rw [hfr_5 .x12 (by decide), h_a2_4]
  rcases step_sltu (regions := regions) (Prog.f_582 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (if BitVec.ult w_5 w_3 then 1#64 else 0#64)
  have hval_6 : s_6.getReg .x12 = w_6 := by rw [hrd_6 (by decide), hval_5, h_a2_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_t6_6 : s_6.getReg .x31 = w_4 := by rw [hfr_6 .x31 (by decide), hfr_5 .x31 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_583 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_4 + w_6)
  have hval_7 : s_7.getReg .x31 = w_7 := by rw [hrd_7 (by decide), h_t6_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_t0_7 : s_7.getReg .x5 = r0 := by rw [hfr_7 .x5 (by decide), hfr_6 .x5 (by decide), hfr_5 .x5 (by decide), hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0]
  have h_t4_7 : s_7.getReg .x29 = w_1 := by rw [hfr_7 .x29 (by decide), hfr_6 .x29 (by decide), hfr_5 .x29 (by decide), hfr_4 .x29 (by decide), hfr_3 .x29 (by decide), hfr_2 .x29 (by decide), hval_1]
  rcases step_sltu (regions := regions) (Prog.f_584 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult r0 w_1 then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x12 = w_8 := by rw [hrd_8 (by decide), h_t0_7, h_t4_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_t0_8 : s_8.getReg .x5 = r0 := by rw [hfr_8 .x5 (by decide), h_t0_7]
  have h_t4_8 : s_8.getReg .x29 = w_1 := by rw [hfr_8 .x29 (by decide), h_t4_7]
  rcases step_sub (regions := regions) (Prog.f_585 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (r0 - w_1)
  have hval_9 : s_9.getReg .x5 = w_9 := by rw [hrd_9 (by decide), h_t0_8, h_t4_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_t1_9 : s_9.getReg .x6 = r1 := by rw [hfr_9 .x6 (by decide), hfr_8 .x6 (by decide), hfr_7 .x6 (by decide), hfr_6 .x6 (by decide), hfr_5 .x6 (by decide), hfr_4 .x6 (by decide), hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), hfr_1 .x6 (by decide), ht1]
  have h_t5_9 : s_9.getReg .x30 = w_5 := by rw [hfr_9 .x30 (by decide), hfr_8 .x30 (by decide), hfr_7 .x30 (by decide), hfr_6 .x30 (by decide), hval_5]
  rcases step_sub (regions := regions) (Prog.f_586 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (r1 - w_5)
  have hval_10 : s_10.getReg .x29 = w_10 := by rw [hrd_10 (by decide), h_t1_9, h_t5_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_t1_10 : s_10.getReg .x6 = r1 := by rw [hfr_10 .x6 (by decide), h_t1_9]
  have h_t5_10 : s_10.getReg .x30 = w_5 := by rw [hfr_10 .x30 (by decide), h_t5_9]
  rcases step_sltu (regions := regions) (Prog.f_587 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (if BitVec.ult r1 w_5 then 1#64 else 0#64)
  have hval_11 : s_11.getReg .x30 = w_11 := by rw [hrd_11 (by decide), h_t1_10, h_t5_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_t4_11 : s_11.getReg .x29 = w_10 := by rw [hfr_11 .x29 (by decide), hval_10]
  have h_a2_11 : s_11.getReg .x12 = w_8 := by rw [hfr_11 .x12 (by decide), hfr_10 .x12 (by decide), hfr_9 .x12 (by decide), hval_8]
  rcases step_sub (regions := regions) (Prog.f_588 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_10 - w_8)
  have hval_12 : s_12.getReg .x6 = w_12 := by rw [hrd_12 (by decide), h_t4_11, h_a2_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have h_t4_12 : s_12.getReg .x29 = w_10 := by rw [hfr_12 .x29 (by decide), h_t4_11]
  have h_a2_12 : s_12.getReg .x12 = w_8 := by rw [hfr_12 .x12 (by decide), h_a2_11]
  rcases step_sltu (regions := regions) (Prog.f_589 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (if BitVec.ult w_10 w_8 then 1#64 else 0#64)
  have hval_13 : s_13.getReg .x12 = w_13 := by rw [hrd_13 (by decide), h_t4_12, h_a2_12]
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have h_t5_13 : s_13.getReg .x30 = w_11 := by rw [hfr_13 .x30 (by decide), hfr_12 .x30 (by decide), hval_11]
  rcases step_or (regions := regions) (Prog.f_590 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (w_11 ||| w_13)
  have hval_14 : s_14.getReg .x12 = w_14 := by rw [hrd_14 (by decide), h_t5_13, hval_13]
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have h_t2_14 : s_14.getReg .x7 = r2 := by rw [hfr_14 .x7 (by decide), hfr_13 .x7 (by decide), hfr_12 .x7 (by decide), hfr_11 .x7 (by decide), hfr_10 .x7 (by decide), hfr_9 .x7 (by decide), hfr_8 .x7 (by decide), hfr_7 .x7 (by decide), hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hfr_4 .x7 (by decide), hfr_3 .x7 (by decide), hfr_2 .x7 (by decide), hfr_1 .x7 (by decide), ht2]
  have h_t6_14 : s_14.getReg .x31 = w_7 := by rw [hfr_14 .x31 (by decide), hfr_13 .x31 (by decide), hfr_12 .x31 (by decide), hfr_11 .x31 (by decide), hfr_10 .x31 (by decide), hfr_9 .x31 (by decide), hfr_8 .x31 (by decide), hval_7]
  rcases step_sub (regions := regions) (Prog.f_591 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (r2 - w_7)
  have hval_15 : s_15.getReg .x29 = w_15 := by rw [hrd_15 (by decide), h_t2_14, h_t6_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have h_t2_15 : s_15.getReg .x7 = r2 := by rw [hfr_15 .x7 (by decide), h_t2_14]
  have h_t6_15 : s_15.getReg .x31 = w_7 := by rw [hfr_15 .x31 (by decide), h_t6_14]
  rcases step_sltu (regions := regions) (Prog.f_592 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (if BitVec.ult r2 w_7 then 1#64 else 0#64)
  have hval_16 : s_16.getReg .x30 = w_16 := by rw [hrd_16 (by decide), h_t2_15, h_t6_15]
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have h_t4_16 : s_16.getReg .x29 = w_15 := by rw [hfr_16 .x29 (by decide), hval_15]
  have h_a2_16 : s_16.getReg .x12 = w_14 := by rw [hfr_16 .x12 (by decide), hfr_15 .x12 (by decide), hval_14]
  rcases step_sub (regions := regions) (Prog.f_593 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (w_15 - w_14)
  have hval_17 : s_17.getReg .x7 = w_17 := by rw [hrd_17 (by decide), h_t4_16, h_a2_16]
  have hrun_17 := RunsWithin.thenDo hrun_16 hr_17
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have h_t4_17 : s_17.getReg .x29 = w_15 := by rw [hfr_17 .x29 (by decide), h_t4_16]
  have h_a2_17 : s_17.getReg .x12 = w_14 := by rw [hfr_17 .x12 (by decide), h_a2_16]
  rcases step_sltu (regions := regions) (Prog.f_594 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (if BitVec.ult w_15 w_14 then 1#64 else 0#64)
  have hval_18 : s_18.getReg .x12 = w_18 := by rw [hrd_18 (by decide), h_t4_17, h_a2_17]
  have hrun_18 := RunsWithin.thenDo hrun_17 hr_18
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have h_t5_18 : s_18.getReg .x30 = w_16 := by rw [hfr_18 .x30 (by decide), hfr_17 .x30 (by decide), hval_16]
  rcases step_or (regions := regions) (Prog.f_595 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  let w_19 : Word := (w_16 ||| w_18)
  have hval_19 : s_19.getReg .x12 = w_19 := by rw [hrd_19 (by decide), h_t5_18, hval_18]
  have hrun_19 := RunsWithin.thenDo hrun_18 hr_19
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have h_t0_19 : s_19.getReg .x5 = w_9 := by rw [hfr_19 .x5 (by decide), hfr_18 .x5 (by decide), hfr_17 .x5 (by decide), hfr_16 .x5 (by decide), hfr_15 .x5 (by decide), hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hval_9]
  have h_t1_19 : s_19.getReg .x6 = w_12 := by rw [hfr_19 .x6 (by decide), hfr_18 .x6 (by decide), hfr_17 .x6 (by decide), hfr_16 .x6 (by decide), hfr_15 .x6 (by decide), hfr_14 .x6 (by decide), hfr_13 .x6 (by decide), hval_12]
  have h_t2_19 : s_19.getReg .x7 = w_17 := by rw [hfr_19 .x7 (by decide), hfr_18 .x7 (by decide), hval_17]
  have h_t3_19 : s_19.getReg .x28 = qhat := by rw [hfr_19 .x28 (by decide), hfr_18 .x28 (by decide), hfr_17 .x28 (by decide), hfr_16 .x28 (by decide), hfr_15 .x28 (by decide), hfr_14 .x28 (by decide), hfr_13 .x28 (by decide), hfr_12 .x28 (by decide), hfr_11 .x28 (by decide), hfr_10 .x28 (by decide), hfr_9 .x28 (by decide), hfr_8 .x28 (by decide), hfr_7 .x28 (by decide), hfr_6 .x28 (by decide), hfr_5 .x28 (by decide), hfr_4 .x28 (by decide), h_t3_3]
  have h_gp_19 : s_19.getReg .x3 = d0 := by rw [hfr_19 .x3 (by decide), hfr_18 .x3 (by decide), hfr_17 .x3 (by decide), hfr_16 .x3 (by decide), hfr_15 .x3 (by decide), hfr_14 .x3 (by decide), hfr_13 .x3 (by decide), hfr_12 .x3 (by decide), hfr_11 .x3 (by decide), hfr_10 .x3 (by decide), hfr_9 .x3 (by decide), hfr_8 .x3 (by decide), hfr_7 .x3 (by decide), hfr_6 .x3 (by decide), hfr_5 .x3 (by decide), hfr_4 .x3 (by decide), hfr_3 .x3 (by decide), hfr_2 .x3 (by decide), h_gp_1]
  have h_tp_19 : s_19.getReg .x4 = d1 := by rw [hfr_19 .x4 (by decide), hfr_18 .x4 (by decide), hfr_17 .x4 (by decide), hfr_16 .x4 (by decide), hfr_15 .x4 (by decide), hfr_14 .x4 (by decide), hfr_13 .x4 (by decide), hfr_12 .x4 (by decide), hfr_11 .x4 (by decide), hfr_10 .x4 (by decide), hfr_9 .x4 (by decide), hfr_8 .x4 (by decide), hfr_7 .x4 (by decide), hfr_6 .x4 (by decide), hfr_5 .x4 (by decide), hfr_4 .x4 (by decide), h_tp_3]
  have hP : pack3 w_1 w_5 w_7 = qhat.toNat * D := pack3_mul_qhat qhat d0 d1
  have hsub := pack3_sub_exact r0 r1 r2 w_1 w_5 w_7
  have hsub_le : w_19.toNat ≤ 1 := hsub.1
  have hsub_eq : pack3 w_9 w_12 w_17 + qhat.toNat * D = R + 2 ^ 192 * w_19.toNat := by
    rw [← hP]; exact hsub.2
  have hP_lt192 : qhat.toNat * D < 2 ^ 192 := by
    calc qhat.toNat * D < 2 ^ 31 * 2 ^ 128 := Nat.mul_lt_mul_of_lt_of_lt hqhat_lt hD_lt
      _ < 2 ^ 192 := by decide
  have hR_lt192 : R < 2 ^ 192 := pack3_lt r0 r1 r2
  have hfr_mp : RegsEqExcept s s_19 [.x5, .x6, .x7, .x12, .x28, .x29, .x30, .x31] := by
    intro reg hreg
    have h5 : reg ≠ .x5 := fun h => hreg (by simp [h])
    have h6 : reg ≠ .x6 := fun h => hreg (by simp [h])
    have h7 : reg ≠ .x7 := fun h => hreg (by simp [h])
    have h12 : reg ≠ .x12 := fun h => hreg (by simp [h])
    have h28 : reg ≠ .x28 := fun h => hreg (by simp [h])
    have h29 : reg ≠ .x29 := fun h => hreg (by simp [h])
    have h30 : reg ≠ .x30 := fun h => hreg (by simp [h])
    have h31 : reg ≠ .x31 := fun h => hreg (by simp [h])
    rw [hfr_19 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_18 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_17 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_16 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_15 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_14 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_13 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_12 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_11 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_10 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_9 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_8 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_7 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_6 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_5 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_4 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_3 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_2 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_1 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31])]
  by_cases hbout : w_19 = 0#64
  · rcases step_beq_true (regions := regions) (Prog.f_596 s_19 hpc_19) hpc_19
      (by rw [hval_19, hbout, getReg_x0]) (target := 607) (by decide) with ⟨sb, hrb, hpcb, hmb, hfrb⟩
    have hbz : w_19.toNat = 0 := by rw [hbout]; rfl
    have hnotlt : ¬(R < qhat.toNat * D) := by rw [hbz] at hsub_eq; omega
    have hq_eq : qhat.toNat = R / D := by
      have h1 := hrad.2.2.1; rw [← hqhat, if_neg hnotlt] at h1; exact h1
    have hr_eq : pack3 w_9 w_12 w_17 = R % D := by
      have h2 := hrad.2.2.2; rw [← hqhat, if_neg hnotlt] at h2; rw [hbz] at hsub_eq; omega
    exact ⟨sb, RunsWithin.mono (RunsWithin.thenDo hrun_19 hrb) (by omega), hpcb, hmb.trans hmem_19,
      by rw [hfrb .x28, h_t3_19, hq_eq], by rw [hfrb .x5, hfrb .x6, hfrb .x7, h_t0_19, h_t1_19, h_t2_19, hr_eq],
      fun reg hreg => (hfrb reg).trans (hfr_mp reg hreg)⟩
  · rcases step_beq_false (regions := regions) (Prog.f_596 s_19 hpc_19) hpc_19
      (by rw [hval_19, getReg_x0]; exact hbout) with ⟨sf0, hrsf0, hpcsf0, hmsf0, hfrsf0⟩
    have hb1 : w_19.toNat = 1 := by
      have hne0 : w_19.toNat ≠ 0 := fun h => hbout (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    have hlt_RP : R < qhat.toNat * D := by
      have hlt_sub := pack3_lt w_9 w_12 w_17
      rw [hb1] at hsub_eq; omega
    have hq_pos : 1 ≤ qhat.toNat := by
      by_contra h0; have : qhat.toNat = 0 := by omega
      rw [this] at hlt_RP; simp at hlt_RP
    have ht0_sf0 : sf0.getReg .x5 = w_9 := (hfrsf0 .x5).trans h_t0_19
    have ht1_sf0 : sf0.getReg .x6 = w_12 := (hfrsf0 .x6).trans h_t1_19
    have ht2_sf0 : sf0.getReg .x7 = w_17 := (hfrsf0 .x7).trans h_t2_19
    have ht3_sf0 : sf0.getReg .x28 = qhat := (hfrsf0 .x28).trans h_t3_19
    have hgp_sf0 : sf0.getReg .x3 = d0 := (hfrsf0 .x3).trans h_gp_19
    have htp_sf0 : sf0.getReg .x4 = d1 := (hfrsf0 .x4).trans h_tp_19
    rcases step_addi (regions := regions) (Prog.f_597 sf0 hpcsf0) hpcsf0 with ⟨s_fx_1, hr_fx_1, hpc_fx_1, hm_fx_1, hrd_fx_1, hfr_fx_1⟩
    let w_fx_1 : Word := (qhat + signExtend12 4095#12)
    have hval_fx_1 : s_fx_1.getReg .x28 = w_fx_1 := by rw [hrd_fx_1 (by decide), ht3_sf0]
    have h_fx_t0_1 : s_fx_1.getReg .x5 = w_9 := by rw [hfr_fx_1 .x5 (by decide), ht0_sf0]
    have h_fx_gp_1 : s_fx_1.getReg .x3 = d0 := by rw [hfr_fx_1 .x3 (by decide), hgp_sf0]
    rcases step_add (regions := regions) (Prog.f_598 s_fx_1 hpc_fx_1) hpc_fx_1 with ⟨s_fx_2, hr_fx_2, hpc_fx_2, hm_fx_2, hrd_fx_2, hfr_fx_2⟩
    let w_fx_2 : Word := (w_9 + d0)
    have hval_fx_2 : s_fx_2.getReg .x29 = w_fx_2 := by rw [hrd_fx_2 (by decide), h_fx_t0_1, h_fx_gp_1]
    have hrun_fx_2 := RunsWithin.thenDo hr_fx_1 hr_fx_2
    have hmem_fx_2 : s_fx_2.mem = sf0.mem := hm_fx_2.trans hm_fx_1
    have h_fx_t0_2 : s_fx_2.getReg .x5 = w_9 := by rw [hfr_fx_2 .x5 (by decide), h_fx_t0_1]
    rcases step_sltu (regions := regions) (Prog.f_599 s_fx_2 hpc_fx_2) hpc_fx_2 with ⟨s_fx_3, hr_fx_3, hpc_fx_3, hm_fx_3, hrd_fx_3, hfr_fx_3⟩
    let w_fx_3 : Word := (if BitVec.ult w_fx_2 w_9 then 1#64 else 0#64)
    have hval_fx_3 : s_fx_3.getReg .x12 = w_fx_3 := by rw [hrd_fx_3 (by decide), hval_fx_2, h_fx_t0_2]
    have hrun_fx_3 := RunsWithin.thenDo hrun_fx_2 hr_fx_3
    have hmem_fx_3 : s_fx_3.mem = sf0.mem := hm_fx_3.trans hmem_fx_2
    have h_fx_t4_3 : s_fx_3.getReg .x29 = w_fx_2 := by rw [hfr_fx_3 .x29 (by decide), hval_fx_2]
    rcases step_addi (regions := regions) (Prog.f_600 s_fx_3 hpc_fx_3) hpc_fx_3 with ⟨s_fx_4, hr_fx_4, hpc_fx_4, hm_fx_4, hrd_fx_4, hfr_fx_4⟩
    have hval_fx_4 : s_fx_4.getReg .x5 = w_fx_2 := by rw [hrd_fx_4 (by decide), h_fx_t4_3, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hrun_fx_4 := RunsWithin.thenDo hrun_fx_3 hr_fx_4
    have hmem_fx_4 : s_fx_4.mem = sf0.mem := hm_fx_4.trans hmem_fx_3
    have h_fx_t1_4 : s_fx_4.getReg .x6 = w_12 := by rw [hfr_fx_4 .x6 (by decide), hfr_fx_3 .x6 (by decide), hfr_fx_2 .x6 (by decide), hfr_fx_1 .x6 (by decide), ht1_sf0]
    have h_fx_tp_4 : s_fx_4.getReg .x4 = d1 := by rw [hfr_fx_4 .x4 (by decide), hfr_fx_3 .x4 (by decide), hfr_fx_2 .x4 (by decide), hfr_fx_1 .x4 (by decide), htp_sf0]
    rcases step_add (regions := regions) (Prog.f_601 s_fx_4 hpc_fx_4) hpc_fx_4 with ⟨s_fx_5, hr_fx_5, hpc_fx_5, hm_fx_5, hrd_fx_5, hfr_fx_5⟩
    let w_fx_5 : Word := (w_12 + d1)
    have hval_fx_5 : s_fx_5.getReg .x29 = w_fx_5 := by rw [hrd_fx_5 (by decide), h_fx_t1_4, h_fx_tp_4]
    have hrun_fx_5 := RunsWithin.thenDo hrun_fx_4 hr_fx_5
    have hmem_fx_5 : s_fx_5.mem = sf0.mem := hm_fx_5.trans hmem_fx_4
    have h_fx_t1_5 : s_fx_5.getReg .x6 = w_12 := by rw [hfr_fx_5 .x6 (by decide), h_fx_t1_4]
    rcases step_sltu (regions := regions) (Prog.f_602 s_fx_5 hpc_fx_5) hpc_fx_5 with ⟨s_fx_6, hr_fx_6, hpc_fx_6, hm_fx_6, hrd_fx_6, hfr_fx_6⟩
    let w_fx_6 : Word := (if BitVec.ult w_fx_5 w_12 then 1#64 else 0#64)
    have hval_fx_6 : s_fx_6.getReg .x30 = w_fx_6 := by rw [hrd_fx_6 (by decide), hval_fx_5, h_fx_t1_5]
    have hrun_fx_6 := RunsWithin.thenDo hrun_fx_5 hr_fx_6
    have hmem_fx_6 : s_fx_6.mem = sf0.mem := hm_fx_6.trans hmem_fx_5
    have h_fx_t4_6 : s_fx_6.getReg .x29 = w_fx_5 := by rw [hfr_fx_6 .x29 (by decide), hval_fx_5]
    have h_fx_a2_6 : s_fx_6.getReg .x12 = w_fx_3 := by rw [hfr_fx_6 .x12 (by decide), hfr_fx_5 .x12 (by decide), hfr_fx_4 .x12 (by decide), hval_fx_3]
    rcases step_add (regions := regions) (Prog.f_603 s_fx_6 hpc_fx_6) hpc_fx_6 with ⟨s_fx_7, hr_fx_7, hpc_fx_7, hm_fx_7, hrd_fx_7, hfr_fx_7⟩
    let w_fx_7 : Word := (w_fx_5 + w_fx_3)
    have hval_fx_7 : s_fx_7.getReg .x6 = w_fx_7 := by rw [hrd_fx_7 (by decide), h_fx_t4_6, h_fx_a2_6]
    have hrun_fx_7 := RunsWithin.thenDo hrun_fx_6 hr_fx_7
    have hmem_fx_7 : s_fx_7.mem = sf0.mem := hm_fx_7.trans hmem_fx_6
    have h_fx_t4_7 : s_fx_7.getReg .x29 = w_fx_5 := by rw [hfr_fx_7 .x29 (by decide), h_fx_t4_6]
    rcases step_sltu (regions := regions) (Prog.f_604 s_fx_7 hpc_fx_7) hpc_fx_7 with ⟨s_fx_8, hr_fx_8, hpc_fx_8, hm_fx_8, hrd_fx_8, hfr_fx_8⟩
    let w_fx_8 : Word := (if BitVec.ult w_fx_7 w_fx_5 then 1#64 else 0#64)
    have hval_fx_8 : s_fx_8.getReg .x12 = w_fx_8 := by rw [hrd_fx_8 (by decide), hval_fx_7, h_fx_t4_7]
    have hrun_fx_8 := RunsWithin.thenDo hrun_fx_7 hr_fx_8
    have hmem_fx_8 : s_fx_8.mem = sf0.mem := hm_fx_8.trans hmem_fx_7
    have h_fx_t2_8 : s_fx_8.getReg .x7 = w_17 := by rw [hfr_fx_8 .x7 (by decide), hfr_fx_7 .x7 (by decide), hfr_fx_6 .x7 (by decide), hfr_fx_5 .x7 (by decide), hfr_fx_4 .x7 (by decide), hfr_fx_3 .x7 (by decide), hfr_fx_2 .x7 (by decide), hfr_fx_1 .x7 (by decide), ht2_sf0]
    have h_fx_t5_8 : s_fx_8.getReg .x30 = w_fx_6 := by rw [hfr_fx_8 .x30 (by decide), hfr_fx_7 .x30 (by decide), hval_fx_6]
    rcases step_add (regions := regions) (Prog.f_605 s_fx_8 hpc_fx_8) hpc_fx_8 with ⟨s_fx_9, hr_fx_9, hpc_fx_9, hm_fx_9, hrd_fx_9, hfr_fx_9⟩
    let w_fx_9 : Word := (w_17 + w_fx_6)
    have hval_fx_9 : s_fx_9.getReg .x7 = w_fx_9 := by rw [hrd_fx_9 (by decide), h_fx_t2_8, h_fx_t5_8]
    have hrun_fx_9 := RunsWithin.thenDo hrun_fx_8 hr_fx_9
    have hmem_fx_9 : s_fx_9.mem = sf0.mem := hm_fx_9.trans hmem_fx_8
    have h_fx_a2_9 : s_fx_9.getReg .x12 = w_fx_8 := by rw [hfr_fx_9 .x12 (by decide), hval_fx_8]
    rcases step_add (regions := regions) (Prog.f_606 s_fx_9 hpc_fx_9) hpc_fx_9 with ⟨s_fx_10, hr_fx_10, hpc_fx_10, hm_fx_10, hrd_fx_10, hfr_fx_10⟩
    let w_fx_10 : Word := (w_fx_9 + w_fx_8)
    have hval_fx_10 : s_fx_10.getReg .x7 = w_fx_10 := by rw [hrd_fx_10 (by decide), hval_fx_9, h_fx_a2_9]
    have hrun_fx_10 := RunsWithin.thenDo hrun_fx_9 hr_fx_10
    have hmem_fx_10 : s_fx_10.mem = sf0.mem := hm_fx_10.trans hmem_fx_9
    have h_fx_t0_10 : s_fx_10.getReg .x5 = w_fx_2 := by rw [hfr_fx_10 .x5 (by decide), hfr_fx_9 .x5 (by decide), hfr_fx_8 .x5 (by decide), hfr_fx_7 .x5 (by decide), hfr_fx_6 .x5 (by decide), hfr_fx_5 .x5 (by decide), hval_fx_4]
    have h_fx_t1_10 : s_fx_10.getReg .x6 = w_fx_7 := by rw [hfr_fx_10 .x6 (by decide), hfr_fx_9 .x6 (by decide), hfr_fx_8 .x6 (by decide), hval_fx_7]
    have h_fx_t3_10 : s_fx_10.getReg .x28 = w_fx_1 := by rw [hfr_fx_10 .x28 (by decide), hfr_fx_9 .x28 (by decide), hfr_fx_8 .x28 (by decide), hfr_fx_7 .x28 (by decide), hfr_fx_6 .x28 (by decide), hfr_fx_5 .x28 (by decide), hfr_fx_4 .x28 (by decide), hfr_fx_3 .x28 (by decide), hfr_fx_2 .x28 (by decide), hval_fx_1]
    have hq_dec : (s_fx_10.getReg .x28).toNat = R / D := by
      rw [h_fx_t3_10]
      have h1 := hrad.2.2.1; rw [← hqhat, if_pos hlt_RP] at h1
      have hse : signExtend12 4095#12 = -1#64 := rfl
      change (qhat + signExtend12 4095#12).toNat = R / D
      rw [hse, BitVec.toNat_add, show (-1#64 : Word).toNat = 2 ^ 64 - 1 by decide]
      have hqlt64 := qhat.isLt; omega
    have hadd_r := pack3_add2_exact w_9 w_12 w_17 d0 d1
    have hr_fix : pack3 (s_fx_10.getReg .x5) (s_fx_10.getReg .x6) (s_fx_10.getReg .x7) = R % D := by
      rw [h_fx_t0_10, h_fx_t1_10, hval_fx_10]
      have h1 := hrad.2.2.1; rw [← hqhat, if_pos hlt_RP] at h1
      have h2 := hrad.2.2.2; rw [← hqhat, if_pos hlt_RP] at h2
      have hq_succ : qhat.toNat = R / D + 1 := by omega
      have hdm := Nat.div_add_mod R D
      have hqD_eq : qhat.toNat * D = D * (R / D) + D := by rw [hq_succ]; ring
      have hrem_lt : R % D < 2 ^ 192 := lt_trans (Nat.mod_lt R (by omega)) (by omega)
      have hsum_eq : pack3 w_9 w_12 w_17 + D = R % D + 2 ^ 192 := by
        rw [hb1] at hsub_eq; omega
      have hpack_eq : pack3 w_fx_2 w_fx_7 w_fx_10 = (pack3 w_9 w_12 w_17 + D) % 2 ^ 192 := hadd_r
      rw [hpack_eq, hsum_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hrem_lt]
    refine ⟨s_fx_10, (RunsWithin.thenDo (RunsWithin.thenDo hrun_19 hrsf0) hrun_fx_10), hpc_fx_10,
      hmem_fx_10.trans (hmsf0.trans hmem_19), hq_dec, hr_fix, ?_⟩
    intro reg hreg
    have h5 : reg ≠ .x5 := fun h => hreg (by simp [h])
    have h6 : reg ≠ .x6 := fun h => hreg (by simp [h])
    have h7 : reg ≠ .x7 := fun h => hreg (by simp [h])
    have h12 : reg ≠ .x12 := fun h => hreg (by simp [h])
    have h28 : reg ≠ .x28 := fun h => hreg (by simp [h])
    have h29 : reg ≠ .x29 := fun h => hreg (by simp [h])
    have h30 : reg ≠ .x30 := fun h => hreg (by simp [h])
    have h31 : reg ≠ .x31 := fun h => hreg (by simp [h])
    rw [hfr_fx_10 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_9 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_8 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_7 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_6 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_5 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_4 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_3 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_2 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfr_fx_1 reg (by simp [h5, h6, h7, h12, h28, h29, h30, h31]), hfrsf0 reg, hfr_mp reg hreg]

private theorem spec_ud_loop (regions : MemoryRegions) (d0 d1 : Word) (sh m : Nat)
    (hD1 : 1 ≤ pack2 d0 d1) (hsh96 : sh ≤ 96) (hm : m ≤ 8)
    (hs : (sh = 0 ∧ pack2 d0 d1 < 2 ^ 32) ∨ (2 ^ 31 ≤ pack2 d0 d1 / 2 ^ sh ∧ pack2 d0 d1 / 2 ^ sh < 2 ^ 32)) :
    ∀ (rem : Nat) (s : State) (R Q_acc N_rem : Nat),
      1 ≤ rem → rem ≤ m →
      s.pc = pcOf 539 →
      s.getReg .x2 = BitVec.ofNat 64 rem →
      s.getReg .x3 = d0 → s.getReg .x4 = d1 →
      s.getReg .x16 = BitVec.ofNat 64 sh →
      (s.getReg .x17).toNat = pack2 d0 d1 / 2 ^ sh →
      pack3 (s.getReg .x5) (s.getReg .x6) (s.getReg .x7) = R →
      R < pack2 d0 d1 →
      Q_acc < 2 ^ (31 * (m - rem)) →
      N_rem < 2 ^ (31 * rem) →
      pack4 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x11) =
        Q_acc + N_rem * 2 ^ (256 - 31 * rem) →
      ∃ sf, RunsWithin regions Prog.image s sf (rem * 79) ∧
        sf.pc = pcOf 610 ∧ sf.mem = s.mem ∧
        pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) =
          Q_acc * 2 ^ (31 * rem) + (R * 2 ^ (31 * rem) + N_rem) / pack2 d0 d1 ∧
        pack3 (sf.getReg .x5) (sf.getReg .x6) (sf.getReg .x7) =
          (R * 2 ^ (31 * rem) + N_rem) % pack2 d0 d1 ∧
        PreservesUdKeep s sf := by
  intro rem
  induction rem with
  | zero => intro s R Q N h1; omega
  | succ rem' ih =>
    intro s R Q_acc N_rem _ hrem_m hpc hsp hgp htp ha6 ha7 hR hR_ltD hQ_lt hN_lt hpack_in
    let D := pack2 d0 d1
    have hD_lt : D < 2 ^ 128 := pack2_lt d0 d1
    have hR_lt128 : R < 2 ^ 128 := lt_trans hR_ltD hD_lt
    rcases step_ud_shift regions s (s.getReg .x5) (s.getReg .x6) (s.getReg .x7)
      (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x11) R Q_acc N_rem (rem' + 1) m
      hpc rfl rfl rfl rfl rfl rfl rfl hR hR_lt128 (by omega) hm hrem_m hQ_lt hN_lt hpack_in
      with ⟨s1, hr1, hpc1, hm1, hR1, hc_lt, hQ1, ha3_sh, hfr1⟩
    simp only [Nat.add_sub_cancel] at hR1 hc_lt hQ1
    let c := N_rem / 2 ^ (31 * rem')
    let N_rem' := N_rem % 2 ^ (31 * rem')
    have hR1_lt : 2 ^ 31 * R + c < 2 ^ 31 * D := by omega
    rcases step_ud_rhi_qhat regions s1 (s1.getReg .x5) (s1.getReg .x6) (s1.getReg .x7) sh D
      hpc1 rfl rfl rfl ((hfr1 .x16 (by decide)).trans ha6) (by rw [hfr1 .x17 (by decide)]; exact ha7)
      hD1 (by rw [hR1]; exact hR1_lt) hsh96 hs
      with ⟨s2, hr2, hpc2, hm2, hqhat2, hfr2⟩
    rcases step_ud_sub_fix regions s2 (s2.getReg .x5) (s2.getReg .x6) (s2.getReg .x7) (s2.getReg .x28) d0 d1 sh
      hpc2 rfl rfl rfl rfl ((hfr2 .x3 (by decide)).trans ((hfr1 .x3 (by decide)).trans hgp))
      ((hfr2 .x4 (by decide)).trans ((hfr1 .x4 (by decide)).trans htp))
      hD1 (by rw [hfr2 .x5 (by decide), hfr2 .x6 (by decide), hfr2 .x7 (by decide), hR1]; exact hR1_lt) hs
      (by rw [hfr2 .x5 (by decide), hfr2 .x6 (by decide), hfr2 .x7 (by decide)]; exact hqhat2)
      with ⟨s3, hr3, hpc3, hm3, hq_dig, hR3, hfr3⟩
    have hR2_eq : pack3 (s2.getReg .x5) (s2.getReg .x6) (s2.getReg .x7) = 2 ^ 31 * R + c := by
      rw [hfr2 .x5 (by decide), hfr2 .x6 (by decide), hfr2 .x7 (by decide)]; exact hR1
    rw [hR2_eq] at hq_dig hR3
    rcases step_or (regions := regions) (Prog.f_607 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    rcases step_addi (regions := regions) (Prog.f_608 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have hsp_5 : s5.getReg .x2 = BitVec.ofNat 64 rem' := by
      rw [hrd5 (by decide), hfr4 .x2 (by decide), hfr3 .x2 (by decide), hfr2 .x2 (by decide), hfr1 .x2 (by decide), hsp]
      exact bv64_add_neg1 rem'
    have hq_dig_lt : (s3.getReg .x28).toNat < 2 ^ 31 := by
      rw [hq_dig]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp [D] at hR1_lt; linarith)
    have ha3_s3 : s3.getReg .x13 = s1.getReg .x13 := (hfr3 .x13 (by decide)).trans (hfr2 .x13 (by decide))
    have ha4_s5 : s5.getReg .x14 = s1.getReg .x14 := by rw [hfr5 .x14 (by decide), hfr4 .x14 (by decide), hfr3 .x14 (by decide), hfr2 .x14 (by decide)]
    have ha5_s5 : s5.getReg .x15 = s1.getReg .x15 := by rw [hfr5 .x15 (by decide), hfr4 .x15 (by decide), hfr3 .x15 (by decide), hfr2 .x15 (by decide)]
    have ha1_s5 : s5.getReg .x11 = s1.getReg .x11 := by rw [hfr5 .x11 (by decide), hfr4 .x11 (by decide), hfr3 .x11 (by decide), hfr2 .x11 (by decide)]
    have ha3_or_nat : (s5.getReg .x13).toNat = (s1.getReg .x13).toNat + (s3.getReg .x28).toNat := by
      rw [hfr5 .x13 (by decide), hrd4 (by decide), ha3_s3, ha3_sh]
      rw [shl_or_toNat (s.getReg .x13) (s3.getReg .x28) 31 (by decide) hq_dig_lt]
      have h0 : ((s.getReg .x13) <<< 31).toNat = ((s.getReg .x13).toNat * 2 ^ 31) % 2 ^ 64 := by
        simpa using shl_or_toNat (s.getReg .x13) 0#64 31 (by decide) (by decide)
      rw [h0]
    have hpack5 : pack4 (s5.getReg .x13) (s5.getReg .x14) (s5.getReg .x15) (s5.getReg .x11) =
        (2 ^ 31 * Q_acc + (2 ^ 31 * R + c) / D) + N_rem' * 2 ^ (256 - 31 * rem') := by
      unfold pack4 at hQ1 ⊢; rw [ha3_or_nat, ha4_s5, ha5_s5, ha1_s5, hq_dig]
      dsimp only [c, N_rem', D] at hQ1 hq_dig ⊢; linarith
    have hR5 : pack3 (s5.getReg .x5) (s5.getReg .x6) (s5.getReg .x7) = (2 ^ 31 * R + c) % D := by
      rw [hfr5 .x5 (by decide), hfr4 .x5 (by decide), hfr5 .x6 (by decide), hfr4 .x6 (by decide),
          hfr5 .x7 (by decide), hfr4 .x7 (by decide)]; exact hR3
    have hpres5 : PreservesUdKeep s s5 := by
      intro r hr
      have h1 : r ∉ ([.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x28] : List Reg) := by
        simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h2 : r ∉ ([.x12, .x28, .x29, .x30] : List Reg) := by
        simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h3 : r ∉ ([.x5, .x6, .x7, .x12, .x28, .x29, .x30, .x31] : List Reg) := by
        simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h4 : r ≠ .x13 := by
        simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h5 : r ≠ .x2 := by
        simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hfr5 r (by simp [h5]), hfr4 r (by simp [h4]), hfr3 r h3, hfr2 r h2, hfr1 r h1]
    have hrun5 : RunsWithin regions Prog.image s s5 78 :=
      RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) (by omega)
    have hm5' : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    cases rem' with
    | zero =>
      rcases step_bne_false (regions := regions) (Prog.f_609 s5 hpc5) hpc5
        (by rw [hsp_5, getReg_x0]) with ⟨sf, hrf, hpcf, hmf, hfrf⟩
      have hN0 : N_rem' = 0 := Nat.mod_one _
      have hc0 : c = N_rem := Nat.div_one _
      rw [hN0, hc0] at hpack5
      rw [hc0] at hR5
      have hpack_f : pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) =
          Q_acc * 2 ^ (31 * 1) + (R * 2 ^ (31 * 1) + N_rem) / D := by
        rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11, hpack5]; ring_nf
      have hR_f : pack3 (sf.getReg .x5) (sf.getReg .x6) (sf.getReg .x7) = (R * 2 ^ (31 * 1) + N_rem) % D := by
        rw [hfrf .x5, hfrf .x6, hfrf .x7, hR5]; ring_nf
      exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo hrun5 hrf) (by omega), hpcf, hmf.trans hm5', hpack_f, hR_f, hpres5.of_all hfrf⟩
    | succ rem'' =>
      rcases step_bne_true (regions := regions) (Prog.f_609 s5 hpc5) hpc5
        (by rw [hsp_5, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) (by omega))
        (target := 539) (by decide) with ⟨s6, hr6, hpc6, hm6, hfr6⟩
      have hQ_next_lt : 2 ^ 31 * Q_acc + (2 ^ 31 * R + c) / D < 2 ^ (31 * (m - (rem'' + 1))) := by
        have h1 : (2 ^ 31 * R + c) / D < 2 ^ 31 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
        have hpow : 2 ^ (31 * (m - (rem'' + 1))) = 2 ^ 31 * 2 ^ (31 * (m - (rem'' + 2))) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow]; nlinarith
      have hN_next_lt : N_rem' < 2 ^ (31 * (rem'' + 1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hR_next_lt : (2 ^ 31 * R + c) % D < D := Nat.mod_lt _ (by omega)
      rcases ih s6 ((2 ^ 31 * R + c) % D) (2 ^ 31 * Q_acc + (2 ^ 31 * R + c) / D) N_rem'
        (by omega) (by omega) hpc6 ((hfr6 .x2).trans hsp_5)
        ((hfr6 .x3).trans ((hpres5 .x3 (by decide)).trans hgp))
        ((hfr6 .x4).trans ((hpres5 .x4 (by decide)).trans htp))
        ((hfr6 .x16).trans ((hfr5 .x16 (by decide)).trans ((hfr4 .x16 (by decide)).trans ((hfr3 .x16 (by decide)).trans ((hfr2 .x16 (by decide)).trans ((hfr1 .x16 (by decide)).trans ha6))))))
        (by rw [hfr6 .x17, hfr5 .x17 (by decide), hfr4 .x17 (by decide), hfr3 .x17 (by decide), hfr2 .x17 (by decide), hfr1 .x17 (by decide)]; exact ha7)
        (by rw [hfr6 .x5, hfr6 .x6, hfr6 .x7]; exact hR5) hR_next_lt hQ_next_lt hN_next_lt
        (by rw [hfr6 .x13, hfr6 .x14, hfr6 .x15, hfr6 .x11]; exact hpack5)
        with ⟨sf, hrf, hpcf, hmf, hpack_f, hR_f, hpres_f⟩
      let B := 2 ^ (31 * (rem'' + 1))
      have hpow_step : 2 ^ (31 * (rem'' + 2)) = 2 ^ 31 * B := by
        change 2 ^ (31 * (rem'' + 2)) = 2 ^ 31 * 2 ^ (31 * (rem'' + 1))
        rw [← Nat.pow_add]; congr 1; omega
      have hN_decomp : N_rem = c * B + N_rem' := by
        dsimp [c, N_rem', B]; rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
      have htot_eq : R * 2 ^ (31 * (rem'' + 2)) + N_rem =
          D * ((2 ^ 31 * R + c) / D * B) + ((2 ^ 31 * R + c) % D * B + N_rem') := by
        have hdm := Nat.div_add_mod (2 ^ 31 * R + c) D
        rw [hpow_step, hN_decomp]
        have : (2 ^ 31 * R + c) * B = (D * ((2 ^ 31 * R + c) / D) + (2 ^ 31 * R + c) % D) * B := by rw [hdm]
        linarith
      have hdiv_comb : (R * 2 ^ (31 * (rem'' + 2)) + N_rem) / D =
          ((2 ^ 31 * R + c) / D) * B + ((2 ^ 31 * R + c) % D * B + N_rem') / D := by
        rw [htot_eq, Nat.mul_add_div (by omega : 0 < D)]
      have hmod_comb : (R * 2 ^ (31 * (rem'' + 2)) + N_rem) % D =
          ((2 ^ 31 * R + c) % D * B + N_rem') % D := by
        rw [htot_eq, Nat.mul_add_mod]
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun5 hr6) hrf) (by omega), hpcf, hmf.trans (hm6.trans hm5'), ?_, ?_, (hpres5.of_all hfr6).trans hpres_f⟩
      · rw [hpack_f, hdiv_comb, hpow_step]; ring
      · rw [hR_f, hmod_comb]


def udivBound (N D : Nat) : Nat :=
  if N < 2 ^ 64 ∧ D < 2 ^ 64 then 9
  else if D < 2 ^ 38 ∧ N < 2 ^ 104 then 115
  else if D < 2 ^ 38 ∧ N < 2 ^ 156 then 162
  else if N < 2 ^ 93 then 295
  else if N < 2 ^ 124 then 378
  else if N < 2 ^ 217 then 621
  else 699

private theorem step_r26_body (regions : MemoryRegions) (s : State) (r0 d0 q0 q1 q2 q3 : Word)
    (R Q_acc N_rem rem m : Nat)
    (hpc : s.pc = pcOf 430)
    (ht0 : s.getReg .x5 = r0) (hgp : s.getReg .x3 = d0) (hsp : s.getReg .x2 = BitVec.ofNat 64 rem)
    (ha3 : s.getReg .x13 = q0) (ha4 : s.getReg .x14 = q1) (ha5 : s.getReg .x15 = q2) (ha1 : s.getReg .x11 = q3)
    (hD1 : 1 ≤ d0.toNat) (hD38 : d0.toNat < 2 ^ 38)
    (hR : r0.toNat = R) (hR_lt : R < d0.toNat)
    (hrem1 : 1 ≤ rem) (hm : m ≤ 6) (hrem_m : rem ≤ m)
    (hQ_lt : Q_acc < 2 ^ (26 * (m - rem))) (hN_lt : N_rem < 2 ^ (26 * rem))
    (hpack : pack4 q0 q1 q2 q3 = Q_acc + N_rem * 2 ^ (256 - 26 * rem)) :
    let c := N_rem / 2 ^ (26 * (rem - 1))
    let N_rem' := N_rem % 2 ^ (26 * (rem - 1))
    let R_big := R * 2 ^ 26 + c
    ∃ s', RunsWithin regions Prog.image s s' 22 ∧
      s'.pc = pcOf 448 ∧ s'.mem = s.mem ∧
      s'.getReg .x2 = BitVec.ofNat 64 (rem - 1) ∧
      (s'.getReg .x5).toNat = R_big % d0.toNat ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        (Q_acc * 2 ^ 26 + R_big / d0.toNat) + N_rem' * 2 ^ (256 - 26 * (rem - 1)) ∧
      RegsEqExcept s s' [.x2, .x5, .x6, .x7, .x11, .x13, .x14, .x15, .x28] := by
  intro c N_rem' R_big
  rcases step_slli (regions := regions) (Prog.f_430 s hpc) hpc with ⟨s_r26_1, hr_r26_1, hpc_r26_1, hm_r26_1, hrd_r26_1, hfr_r26_1⟩
  let w_r26_1 : Word := (r0 <<< 26)
  have hval_r26_1 : s_r26_1.getReg .x5 = w_r26_1 := by rw [hrd_r26_1 (by decide), ht0]; rfl
  have h_r26_a1_1 : s_r26_1.getReg .x11 = q3 := by rw [hfr_r26_1 .x11 (by decide), ha1]
  rcases step_srli (regions := regions) (Prog.f_431 s_r26_1 hpc_r26_1) hpc_r26_1 with ⟨s_r26_2, hr_r26_2, hpc_r26_2, hm_r26_2, hrd_r26_2, hfr_r26_2⟩
  let w_r26_2 : Word := (q3 >>> 38)
  have hval_r26_2 : s_r26_2.getReg .x6 = w_r26_2 := by rw [hrd_r26_2 (by decide), h_r26_a1_1]; rfl
  have hrun_r26_2 := RunsWithin.thenDo hr_r26_1 hr_r26_2
  have hmem_r26_2 : s_r26_2.mem = s.mem := hm_r26_2.trans hm_r26_1
  have h_r26_t0_2 : s_r26_2.getReg .x5 = w_r26_1 := by rw [hfr_r26_2 .x5 (by decide), hval_r26_1]
  rcases step_or (regions := regions) (Prog.f_432 s_r26_2 hpc_r26_2) hpc_r26_2 with ⟨s_r26_3, hr_r26_3, hpc_r26_3, hm_r26_3, hrd_r26_3, hfr_r26_3⟩
  let w_r26_3 : Word := (w_r26_1 ||| w_r26_2)
  have hval_r26_3 : s_r26_3.getReg .x5 = w_r26_3 := by rw [hrd_r26_3 (by decide), h_r26_t0_2, hval_r26_2]
  have hrun_r26_3 := RunsWithin.thenDo hrun_r26_2 hr_r26_3
  have hmem_r26_3 : s_r26_3.mem = s.mem := hm_r26_3.trans hmem_r26_2
  have h_r26_a1_3 : s_r26_3.getReg .x11 = q3 := by rw [hfr_r26_3 .x11 (by decide), hfr_r26_2 .x11 (by decide), h_r26_a1_1]
  rcases step_slli (regions := regions) (Prog.f_433 s_r26_3 hpc_r26_3) hpc_r26_3 with ⟨s_r26_4, hr_r26_4, hpc_r26_4, hm_r26_4, hrd_r26_4, hfr_r26_4⟩
  let w_r26_4 : Word := (q3 <<< 26)
  have hval_r26_4 : s_r26_4.getReg .x11 = w_r26_4 := by rw [hrd_r26_4 (by decide), h_r26_a1_3]; rfl
  have hrun_r26_4 := RunsWithin.thenDo hrun_r26_3 hr_r26_4
  have hmem_r26_4 : s_r26_4.mem = s.mem := hm_r26_4.trans hmem_r26_3
  have h_r26_a5_4 : s_r26_4.getReg .x15 = q2 := by rw [hfr_r26_4 .x15 (by decide), hfr_r26_3 .x15 (by decide), hfr_r26_2 .x15 (by decide), hfr_r26_1 .x15 (by decide), ha5]
  rcases step_srli (regions := regions) (Prog.f_434 s_r26_4 hpc_r26_4) hpc_r26_4 with ⟨s_r26_5, hr_r26_5, hpc_r26_5, hm_r26_5, hrd_r26_5, hfr_r26_5⟩
  let w_r26_5 : Word := (q2 >>> 38)
  have hval_r26_5 : s_r26_5.getReg .x6 = w_r26_5 := by rw [hrd_r26_5 (by decide), h_r26_a5_4]; rfl
  have hrun_r26_5 := RunsWithin.thenDo hrun_r26_4 hr_r26_5
  have hmem_r26_5 : s_r26_5.mem = s.mem := hm_r26_5.trans hmem_r26_4
  have h_r26_a1_5 : s_r26_5.getReg .x11 = w_r26_4 := by rw [hfr_r26_5 .x11 (by decide), hval_r26_4]
  rcases step_or (regions := regions) (Prog.f_435 s_r26_5 hpc_r26_5) hpc_r26_5 with ⟨s_r26_6, hr_r26_6, hpc_r26_6, hm_r26_6, hrd_r26_6, hfr_r26_6⟩
  let w_r26_6 : Word := (w_r26_4 ||| w_r26_5)
  have hval_r26_6 : s_r26_6.getReg .x11 = w_r26_6 := by rw [hrd_r26_6 (by decide), h_r26_a1_5, hval_r26_5]
  have hrun_r26_6 := RunsWithin.thenDo hrun_r26_5 hr_r26_6
  have hmem_r26_6 : s_r26_6.mem = s.mem := hm_r26_6.trans hmem_r26_5
  have h_r26_a5_6 : s_r26_6.getReg .x15 = q2 := by rw [hfr_r26_6 .x15 (by decide), hfr_r26_5 .x15 (by decide), h_r26_a5_4]
  rcases step_slli (regions := regions) (Prog.f_436 s_r26_6 hpc_r26_6) hpc_r26_6 with ⟨s_r26_7, hr_r26_7, hpc_r26_7, hm_r26_7, hrd_r26_7, hfr_r26_7⟩
  let w_r26_7 : Word := (q2 <<< 26)
  have hval_r26_7 : s_r26_7.getReg .x15 = w_r26_7 := by rw [hrd_r26_7 (by decide), h_r26_a5_6]; rfl
  have hrun_r26_7 := RunsWithin.thenDo hrun_r26_6 hr_r26_7
  have hmem_r26_7 : s_r26_7.mem = s.mem := hm_r26_7.trans hmem_r26_6
  have h_r26_a4_7 : s_r26_7.getReg .x14 = q1 := by rw [hfr_r26_7 .x14 (by decide), hfr_r26_6 .x14 (by decide), hfr_r26_5 .x14 (by decide), hfr_r26_4 .x14 (by decide), hfr_r26_3 .x14 (by decide), hfr_r26_2 .x14 (by decide), hfr_r26_1 .x14 (by decide), ha4]
  rcases step_srli (regions := regions) (Prog.f_437 s_r26_7 hpc_r26_7) hpc_r26_7 with ⟨s_r26_8, hr_r26_8, hpc_r26_8, hm_r26_8, hrd_r26_8, hfr_r26_8⟩
  let w_r26_8 : Word := (q1 >>> 38)
  have hval_r26_8 : s_r26_8.getReg .x6 = w_r26_8 := by rw [hrd_r26_8 (by decide), h_r26_a4_7]; rfl
  have hrun_r26_8 := RunsWithin.thenDo hrun_r26_7 hr_r26_8
  have hmem_r26_8 : s_r26_8.mem = s.mem := hm_r26_8.trans hmem_r26_7
  have h_r26_a5_8 : s_r26_8.getReg .x15 = w_r26_7 := by rw [hfr_r26_8 .x15 (by decide), hval_r26_7]
  rcases step_or (regions := regions) (Prog.f_438 s_r26_8 hpc_r26_8) hpc_r26_8 with ⟨s_r26_9, hr_r26_9, hpc_r26_9, hm_r26_9, hrd_r26_9, hfr_r26_9⟩
  let w_r26_9 : Word := (w_r26_7 ||| w_r26_8)
  have hval_r26_9 : s_r26_9.getReg .x15 = w_r26_9 := by rw [hrd_r26_9 (by decide), h_r26_a5_8, hval_r26_8]
  have hrun_r26_9 := RunsWithin.thenDo hrun_r26_8 hr_r26_9
  have hmem_r26_9 : s_r26_9.mem = s.mem := hm_r26_9.trans hmem_r26_8
  have h_r26_a4_9 : s_r26_9.getReg .x14 = q1 := by rw [hfr_r26_9 .x14 (by decide), hfr_r26_8 .x14 (by decide), h_r26_a4_7]
  rcases step_slli (regions := regions) (Prog.f_439 s_r26_9 hpc_r26_9) hpc_r26_9 with ⟨s_r26_10, hr_r26_10, hpc_r26_10, hm_r26_10, hrd_r26_10, hfr_r26_10⟩
  let w_r26_10 : Word := (q1 <<< 26)
  have hval_r26_10 : s_r26_10.getReg .x14 = w_r26_10 := by rw [hrd_r26_10 (by decide), h_r26_a4_9]; rfl
  have hrun_r26_10 := RunsWithin.thenDo hrun_r26_9 hr_r26_10
  have hmem_r26_10 : s_r26_10.mem = s.mem := hm_r26_10.trans hmem_r26_9
  have h_r26_a3_10 : s_r26_10.getReg .x13 = q0 := by rw [hfr_r26_10 .x13 (by decide), hfr_r26_9 .x13 (by decide), hfr_r26_8 .x13 (by decide), hfr_r26_7 .x13 (by decide), hfr_r26_6 .x13 (by decide), hfr_r26_5 .x13 (by decide), hfr_r26_4 .x13 (by decide), hfr_r26_3 .x13 (by decide), hfr_r26_2 .x13 (by decide), hfr_r26_1 .x13 (by decide), ha3]
  rcases step_srli (regions := regions) (Prog.f_440 s_r26_10 hpc_r26_10) hpc_r26_10 with ⟨s_r26_11, hr_r26_11, hpc_r26_11, hm_r26_11, hrd_r26_11, hfr_r26_11⟩
  let w_r26_11 : Word := (q0 >>> 38)
  have hval_r26_11 : s_r26_11.getReg .x6 = w_r26_11 := by rw [hrd_r26_11 (by decide), h_r26_a3_10]; rfl
  have hrun_r26_11 := RunsWithin.thenDo hrun_r26_10 hr_r26_11
  have hmem_r26_11 : s_r26_11.mem = s.mem := hm_r26_11.trans hmem_r26_10
  have h_r26_a4_11 : s_r26_11.getReg .x14 = w_r26_10 := by rw [hfr_r26_11 .x14 (by decide), hval_r26_10]
  rcases step_or (regions := regions) (Prog.f_441 s_r26_11 hpc_r26_11) hpc_r26_11 with ⟨s_r26_12, hr_r26_12, hpc_r26_12, hm_r26_12, hrd_r26_12, hfr_r26_12⟩
  let w_r26_12 : Word := (w_r26_10 ||| w_r26_11)
  have hval_r26_12 : s_r26_12.getReg .x14 = w_r26_12 := by rw [hrd_r26_12 (by decide), h_r26_a4_11, hval_r26_11]
  have hrun_r26_12 := RunsWithin.thenDo hrun_r26_11 hr_r26_12
  have hmem_r26_12 : s_r26_12.mem = s.mem := hm_r26_12.trans hmem_r26_11
  have h_r26_a3_12 : s_r26_12.getReg .x13 = q0 := by rw [hfr_r26_12 .x13 (by decide), hfr_r26_11 .x13 (by decide), h_r26_a3_10]
  rcases step_slli (regions := regions) (Prog.f_442 s_r26_12 hpc_r26_12) hpc_r26_12 with ⟨s_r26_13, hr_r26_13, hpc_r26_13, hm_r26_13, hrd_r26_13, hfr_r26_13⟩
  let w_r26_13 : Word := (q0 <<< 26)
  have hval_r26_13 : s_r26_13.getReg .x13 = w_r26_13 := by rw [hrd_r26_13 (by decide), h_r26_a3_12]; rfl
  have hrun_r26_13 := RunsWithin.thenDo hrun_r26_12 hr_r26_13
  have hmem_r26_13 : s_r26_13.mem = s.mem := hm_r26_13.trans hmem_r26_12
  have h_r26_t0_13 : s_r26_13.getReg .x5 = w_r26_3 := by rw [hfr_r26_13 .x5 (by decide), hfr_r26_12 .x5 (by decide), hfr_r26_11 .x5 (by decide), hfr_r26_10 .x5 (by decide), hfr_r26_9 .x5 (by decide), hfr_r26_8 .x5 (by decide), hfr_r26_7 .x5 (by decide), hfr_r26_6 .x5 (by decide), hfr_r26_5 .x5 (by decide), hfr_r26_4 .x5 (by decide), hval_r26_3]
  have h_r26_gp_13 : s_r26_13.getReg .x3 = d0 := by rw [hfr_r26_13 .x3 (by decide), hfr_r26_12 .x3 (by decide), hfr_r26_11 .x3 (by decide), hfr_r26_10 .x3 (by decide), hfr_r26_9 .x3 (by decide), hfr_r26_8 .x3 (by decide), hfr_r26_7 .x3 (by decide), hfr_r26_6 .x3 (by decide), hfr_r26_5 .x3 (by decide), hfr_r26_4 .x3 (by decide), hfr_r26_3 .x3 (by decide), hfr_r26_2 .x3 (by decide), hfr_r26_1 .x3 (by decide), hgp]
  rcases step_divu (regions := regions) (Prog.f_443 s_r26_13 hpc_r26_13) hpc_r26_13 with ⟨s_r26_14, hr_r26_14, hpc_r26_14, hm_r26_14, hrd_r26_14, hfr_r26_14⟩
  let w_r26_14 : Word := (rv64_divu w_r26_3 d0)
  have hval_r26_14 : s_r26_14.getReg .x7 = w_r26_14 := by rw [hrd_r26_14 (by decide), h_r26_t0_13, h_r26_gp_13]
  have hrun_r26_14 := RunsWithin.thenDo hrun_r26_13 hr_r26_14
  have hmem_r26_14 : s_r26_14.mem = s.mem := hm_r26_14.trans hmem_r26_13
  have h_r26_gp_14 : s_r26_14.getReg .x3 = d0 := by rw [hfr_r26_14 .x3 (by decide), h_r26_gp_13]
  rcases step_mul (regions := regions) (Prog.f_444 s_r26_14 hpc_r26_14) hpc_r26_14 with ⟨s_r26_15, hr_r26_15, hpc_r26_15, hm_r26_15, hrd_r26_15, hfr_r26_15⟩
  let w_r26_15 : Word := (w_r26_14 * d0)
  have hval_r26_15 : s_r26_15.getReg .x28 = w_r26_15 := by rw [hrd_r26_15 (by decide), hval_r26_14, h_r26_gp_14]
  have hrun_r26_15 := RunsWithin.thenDo hrun_r26_14 hr_r26_15
  have hmem_r26_15 : s_r26_15.mem = s.mem := hm_r26_15.trans hmem_r26_14
  have h_r26_t0_15 : s_r26_15.getReg .x5 = w_r26_3 := by rw [hfr_r26_15 .x5 (by decide), hfr_r26_14 .x5 (by decide), h_r26_t0_13]
  rcases step_sub (regions := regions) (Prog.f_445 s_r26_15 hpc_r26_15) hpc_r26_15 with ⟨s_r26_16, hr_r26_16, hpc_r26_16, hm_r26_16, hrd_r26_16, hfr_r26_16⟩
  let w_r26_16 : Word := (w_r26_3 - w_r26_15)
  have hval_r26_16 : s_r26_16.getReg .x5 = w_r26_16 := by rw [hrd_r26_16 (by decide), h_r26_t0_15, hval_r26_15]
  have hrun_r26_16 := RunsWithin.thenDo hrun_r26_15 hr_r26_16
  have hmem_r26_16 : s_r26_16.mem = s.mem := hm_r26_16.trans hmem_r26_15
  have h_r26_a3_16 : s_r26_16.getReg .x13 = w_r26_13 := by rw [hfr_r26_16 .x13 (by decide), hfr_r26_15 .x13 (by decide), hfr_r26_14 .x13 (by decide), hval_r26_13]
  have h_r26_t2_16 : s_r26_16.getReg .x7 = w_r26_14 := by rw [hfr_r26_16 .x7 (by decide), hfr_r26_15 .x7 (by decide), hval_r26_14]
  rcases step_or (regions := regions) (Prog.f_446 s_r26_16 hpc_r26_16) hpc_r26_16 with ⟨s_r26_17, hr_r26_17, hpc_r26_17, hm_r26_17, hrd_r26_17, hfr_r26_17⟩
  let w_r26_17 : Word := (w_r26_13 ||| w_r26_14)
  have hval_r26_17 : s_r26_17.getReg .x13 = w_r26_17 := by rw [hrd_r26_17 (by decide), h_r26_a3_16, h_r26_t2_16]
  have hrun_r26_17 := RunsWithin.thenDo hrun_r26_16 hr_r26_17
  have hmem_r26_17 : s_r26_17.mem = s.mem := hm_r26_17.trans hmem_r26_16
  have h_r26_sp_17 : s_r26_17.getReg .x2 = BitVec.ofNat 64 rem := by rw [hfr_r26_17 .x2 (by decide), hfr_r26_16 .x2 (by decide), hfr_r26_15 .x2 (by decide), hfr_r26_14 .x2 (by decide), hfr_r26_13 .x2 (by decide), hfr_r26_12 .x2 (by decide), hfr_r26_11 .x2 (by decide), hfr_r26_10 .x2 (by decide), hfr_r26_9 .x2 (by decide), hfr_r26_8 .x2 (by decide), hfr_r26_7 .x2 (by decide), hfr_r26_6 .x2 (by decide), hfr_r26_5 .x2 (by decide), hfr_r26_4 .x2 (by decide), hfr_r26_3 .x2 (by decide), hfr_r26_2 .x2 (by decide), hfr_r26_1 .x2 (by decide), hsp]
  rcases step_addi (regions := regions) (Prog.f_447 s_r26_17 hpc_r26_17) hpc_r26_17 with ⟨s_r26_18, hr_r26_18, hpc_r26_18, hm_r26_18, hrd_r26_18, hfr_r26_18⟩
  let w_r26_18 : Word := (BitVec.ofNat 64 rem + signExtend12 4095#12)
  have hval_r26_18 : s_r26_18.getReg .x2 = w_r26_18 := by rw [hrd_r26_18 (by decide), h_r26_sp_17]
  have hrun_r26_18 := RunsWithin.thenDo hrun_r26_17 hr_r26_18
  have hmem_r26_18 : s_r26_18.mem = s.mem := hm_r26_18.trans hmem_r26_17
  have h_r26_t0_18 : s_r26_18.getReg .x5 = w_r26_16 := by rw [hfr_r26_18 .x5 (by decide), hfr_r26_17 .x5 (by decide), hval_r26_16]
  have h_r26_a3_18 : s_r26_18.getReg .x13 = w_r26_17 := by rw [hfr_r26_18 .x13 (by decide), hval_r26_17]
  have h_r26_a4_18 : s_r26_18.getReg .x14 = w_r26_12 := by rw [hfr_r26_18 .x14 (by decide), hfr_r26_17 .x14 (by decide), hfr_r26_16 .x14 (by decide), hfr_r26_15 .x14 (by decide), hfr_r26_14 .x14 (by decide), hfr_r26_13 .x14 (by decide), hval_r26_12]
  have h_r26_a5_18 : s_r26_18.getReg .x15 = w_r26_9 := by rw [hfr_r26_18 .x15 (by decide), hfr_r26_17 .x15 (by decide), hfr_r26_16 .x15 (by decide), hfr_r26_15 .x15 (by decide), hfr_r26_14 .x15 (by decide), hfr_r26_13 .x15 (by decide), hfr_r26_12 .x15 (by decide), hfr_r26_11 .x15 (by decide), hfr_r26_10 .x15 (by decide), hval_r26_9]
  have h_r26_a1_18 : s_r26_18.getReg .x11 = w_r26_6 := by rw [hfr_r26_18 .x11 (by decide), hfr_r26_17 .x11 (by decide), hfr_r26_16 .x11 (by decide), hfr_r26_15 .x11 (by decide), hfr_r26_14 .x11 (by decide), hfr_r26_13 .x11 (by decide), hfr_r26_12 .x11 (by decide), hfr_r26_11 .x11 (by decide), hfr_r26_10 .x11 (by decide), hfr_r26_9 .x11 (by decide), hfr_r26_8 .x11 (by decide), hfr_r26_7 .x11 (by decide), hval_r26_6]
  -- Extract chunk c = (q3 >>> 38).toNat!
  have hpow_tot : 2 ^ (26 * (rem - 1)) * 2 ^ (256 - 26 * rem) = 2 ^ 230 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hQ_small : Q_acc < 2 ^ (256 - 26 * rem) := lt_of_lt_of_le hQ_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hQ_230 : Q_acc < 2 ^ 230 := lt_of_lt_of_le hQ_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hc_lt : c < 2 ^ 26 := by
    have : 2 ^ 26 * 2 ^ (26 * (rem - 1)) = 2 ^ (26 * rem) := by rw [← Nat.pow_add]; congr 1; omega
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [this]; exact hN_lt)
  have hN_split : N_rem = c * 2 ^ (26 * (rem - 1)) + N_rem' := by
    have := Nat.div_add_mod N_rem (2 ^ (26 * (rem - 1))); rw [mul_comm] at this; exact this.symm
  have hpack_230 : pack4 q0 q1 q2 q3 = c * 2 ^ 230 + (Q_acc + N_rem' * 2 ^ (256 - 26 * rem)) := by
    rw [hpack, hN_split, Nat.add_mul, mul_assoc, hpow_tot]; omega
  have hrem_lt230 : Q_acc + N_rem' * 2 ^ (256 - 26 * rem) < 2 ^ 230 := by
    have hmod_lt : N_rem' < 2 ^ (26 * (rem - 1)) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hmul : (N_rem' + 1) * 2 ^ (256 - 26 * rem) ≤ 2 ^ 230 := by
      calc (N_rem' + 1) * 2 ^ (256 - 26 * rem) ≤ 2 ^ (26 * (rem - 1)) * 2 ^ (256 - 26 * rem) :=
            Nat.mul_le_mul_right _ hmod_lt
        _ = 2 ^ 230 := hpow_tot
    have : N_rem' * 2 ^ (256 - 26 * rem) + 2 ^ (256 - 26 * rem) ≤ 2 ^ 230 := by linarith
    omega
  have hc_eq : (q3 >>> 38).toNat = c := by
    rw [srli_toNat]
    have hq3 : q3.toNat = pack4 q0 q1 q2 q3 / 2 ^ 192 := by
      unfold pack4; have := q0.isLt; have := q1.isLt; have := q2.isLt
      have hlo : q0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat < 2 ^ 192 := by omega
      have hrew : q0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat + 2 ^ 192 * q3.toNat =
          (q0.toNat + 2 ^ 64 * q1.toNat + 2 ^ 128 * q2.toNat) + q3.toNat * 2 ^ 192 := by ring
      rw [hrew, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 192), Nat.div_eq_of_lt hlo, Nat.zero_add]
    rw [hq3, Nat.div_div_eq_div_mul, show (2 ^ 192 : Nat) * 2 ^ 38 = 2 ^ 230 by decide, hpack_230,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 230), Nat.div_eq_of_lt hrem_lt230, Nat.zero_add]
  have hRbig_lt64 : R_big < 2 ^ 64 := by dsimp only [R_big]; omega
  have hw3_val : w_r26_3.toNat = R_big := by
    have hor := shl_or_toNat r0 (q3 >>> 38) 26 (by decide) (by rw [hc_eq]; exact hc_lt)
    have hmul_lt : r0.toNat * 2 ^ 26 < 2 ^ 64 := lt_of_le_of_lt (by rw [hR]; exact Nat.le_add_right _ _) hRbig_lt64
    dsimp only [w_r26_3, w_r26_1, w_r26_2]; rw [hor, Nat.mod_eq_of_lt hmul_lt, hR, hc_eq]
  have hw14_val : w_r26_14.toNat = R_big / d0.toNat := by
    dsimp only [w_r26_14]; rw [rv64_divu_toNat _ _ (by omega), hw3_val]
  have hqdig_lt : R_big / d0.toNat < 2 ^ 26 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp only [R_big]; nlinarith)
  have hw16_val : w_r26_16.toNat = R_big % d0.toNat := by
    have hmul_le : (R_big / d0.toNat) * d0.toNat ≤ R_big := Nat.div_mul_le_self R_big d0.toNat
    have hw15 : w_r26_15.toNat = (R_big / d0.toNat) * d0.toNat := by
      have : w_r26_15.toNat = (w_r26_14 * d0).toNat := rfl
      rw [this, BitVec.toNat_mul, hw14_val, Nat.mod_eq_of_lt (by omega)]
    have hw16_eq : w_r26_16.toNat = (w_r26_3 - w_r26_15).toNat := rfl
    rw [hw16_eq, BitVec.toNat_sub, hw3_val, hw15]
    have hdiv := Nat.div_add_mod R_big d0.toNat
    rw [mul_comm] at hdiv
    have h64 : 2 ^ 64 - (R_big / d0.toNat) * d0.toNat + R_big = (R_big % d0.toNat) + 2 ^ 64 := by omega
    have hmod_lt : R_big % d0.toNat < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by omega)) (by omega)
    rw [h64, Nat.add_mod_right, Nat.mod_eq_of_lt hmod_lt]
  have hpack_sh : pack4 w_r26_17 w_r26_12 w_r26_9 w_r26_6 =
      (Q_acc * 2 ^ 26 + R_big / d0.toNat) + N_rem' * 2 ^ (256 - 26 * (rem - 1)) := by
    have hsh := pack4_shl_k q0 q1 q2 q3 w_r26_14 26 (by decide) (by decide) (by rw [hw14_val]; exact hqdig_lt)
    dsimp only at hsh; rw [show 64 - 26 = 38 by rfl] at hsh
    have hrew_w : pack4 w_r26_17 w_r26_12 w_r26_9 w_r26_6 =
        pack4 ((q0 <<< 26) ||| w_r26_14) ((q1 <<< 26) ||| (q0 >>> 38)) ((q2 <<< 26) ||| (q1 >>> 38)) ((q3 <<< 26) ||| (q2 >>> 38)) := rfl
    rw [hrew_w, hsh, hw14_val, hpack_230]
    have hpow2 : 2 ^ 26 * (N_rem' * 2 ^ (256 - 26 * rem)) = N_rem' * 2 ^ (256 - 26 * (rem - 1)) := by
      rw [show 2 ^ 26 * (N_rem' * 2 ^ (256 - 26 * rem)) = N_rem' * (2 ^ 26 * 2 ^ (256 - 26 * rem)) by ring, ← Nat.pow_add]
      congr 2; omega
    have hrew2 : 2 ^ 26 * (c * 2 ^ 230 + (Q_acc + N_rem' * 2 ^ (256 - 26 * rem))) + R_big / d0.toNat =
        ((Q_acc * 2 ^ 26 + R_big / d0.toNat) + N_rem' * 2 ^ (256 - 26 * (rem - 1))) + c * 2 ^ 256 := by
      rw [Nat.mul_add, Nat.mul_add, hpow2]; ring
    have hlt256 : (Q_acc * 2 ^ 26 + R_big / d0.toNat) + N_rem' * 2 ^ (256 - 26 * (rem - 1)) < 2 ^ 256 := by
      have h1 : 2 ^ 26 * (Q_acc + N_rem' * 2 ^ (256 - 26 * rem)) + 2 ^ 26 ≤ 2 ^ 26 * 2 ^ 230 := by
        rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left (2 ^ 26) hrem_lt230
      rw [Nat.mul_add, hpow2, ← Nat.pow_add] at h1
      have h2 : (Q_acc * 2 ^ 26 + R_big / d0.toNat) + N_rem' * 2 ^ (256 - 26 * (rem - 1)) <
          2 ^ 26 * Q_acc + N_rem' * 2 ^ (256 - 26 * (rem - 1)) + 2 ^ 26 := by
        calc (Q_acc * 2 ^ 26 + R_big / d0.toNat) + N_rem' * 2 ^ (256 - 26 * (rem - 1))
            = 2 ^ 26 * Q_acc + N_rem' * 2 ^ (256 - 26 * (rem - 1)) + R_big / d0.toNat := by ring
          _ < 2 ^ 26 * Q_acc + N_rem' * 2 ^ (256 - 26 * (rem - 1)) + 2 ^ 26 := Nat.add_lt_add_left hqdig_lt _
      exact lt_of_lt_of_le h2 h1
    rw [hrew2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt256]
  have hsp_dec : s_r26_18.getReg .x2 = BitVec.ofNat 64 (rem - 1) := by
    rw [hval_r26_18]
    have h18_eq : w_r26_18 = BitVec.ofNat 64 rem + signExtend12 4095#12 := rfl
    have hse : (signExtend12 4095#12).toNat = 18446744073709551615 := rfl
    have hrem_le6 : rem ≤ 6 := le_trans hrem_m hm
    rw [h18_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hse,
        Nat.mod_eq_of_lt (lt_of_le_of_lt hrem_le6 (by decide)),
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le rem 1) (lt_of_le_of_lt hrem_le6 (by decide)))]
    have hadd : rem + 18446744073709551615 = (rem - 1) + 2 ^ 64 := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le rem 1) (lt_of_le_of_lt hrem_le6 (by decide)))]
  refine ⟨s_r26_18, RunsWithin.mono hrun_r26_18 (by decide), hpc_r26_18, hmem_r26_18,
    hsp_dec, by rw [h_r26_t0_18]; exact hw16_val, by rw [h_r26_a3_18, h_r26_a4_18, h_r26_a5_18, h_r26_a1_18]; exact hpack_sh, ?_⟩
  intro r hr
  have h2 : r ≠ .x2 := fun h => hr (by simp [h]); have h5 : r ≠ .x5 := fun h => hr (by simp [h])
  have h6 : r ≠ .x6 := fun h => hr (by simp [h]); have h7 : r ≠ .x7 := fun h => hr (by simp [h])
  have h11 : r ≠ .x11 := fun h => hr (by simp [h]); have h13 : r ≠ .x13 := fun h => hr (by simp [h])
  have h14 : r ≠ .x14 := fun h => hr (by simp [h]); have h15 : r ≠ .x15 := fun h => hr (by simp [h])
  have h28 : r ≠ .x28 := fun h => hr (by simp [h])
  rw [hfr_r26_18 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_17 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_16 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_15 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_14 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_13 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_12 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_11 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_10 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_9 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_8 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_7 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_6 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_5 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_4 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_3 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_2 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28]), hfr_r26_1 r (by simp [h2, h5, h6, h7, h11, h13, h14, h15, h28])]

private theorem spec_r26_loop (regions : MemoryRegions) (d0 : Word) (m : Nat)
    (hD1 : 1 ≤ d0.toNat) (hD38 : d0.toNat < 2 ^ 38) (hm : m ≤ 6) :
    ∀ (rem : Nat) (s : State) (R Q_acc N_rem : Nat),
      1 ≤ rem → rem ≤ m →
      s.pc = pcOf 430 →
      s.getReg .x2 = BitVec.ofNat 64 rem →
      s.getReg .x3 = d0 →
      (s.getReg .x5).toNat = R → R < d0.toNat →
      Q_acc < 2 ^ (26 * (m - rem)) → N_rem < 2 ^ (26 * rem) →
      pack4 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x11) =
        Q_acc + N_rem * 2 ^ (256 - 26 * rem) →
      ∃ sf, RunsWithin regions Prog.image s sf (rem * 23) ∧
        sf.pc = pcOf 449 ∧ sf.mem = s.mem ∧
        pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) =
          Q_acc * 2 ^ (26 * rem) + (R * 2 ^ (26 * rem) + N_rem) / d0.toNat ∧
        PreservesUdKeep s sf := by
  intro rem; induction rem with
  | zero => intro s R Q N h1; omega
  | succ rem' ih =>
    intro s R Q_acc N_rem _ hrem_m hpc hsp hgp hR hR_lt hQ_lt hN_lt hpack_in
    rcases step_r26_body regions s (s.getReg .x5) d0 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x11)
      R Q_acc N_rem (rem' + 1) m hpc rfl hgp hsp rfl rfl rfl rfl hD1 hD38 hR hR_lt (by omega) hm hrem_m hQ_lt hN_lt hpack_in
      with ⟨s1, hr1, hpc1, hm1, hsp1, hR1, hpack1, hfr1⟩
    simp only [Nat.add_sub_cancel] at hsp1 hR1 hpack1
    have hpres1 : PreservesUdKeep s s1 := fun r hr => by
      have : r ∉ ([.x2, .x5, .x6, .x7, .x11, .x13, .x14, .x15, .x28] : List Reg) := by
        simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hfr1 r this
    cases rem' with
    | zero =>
      rcases step_bne_false (regions := regions) (Prog.f_448 s1 hpc1) hpc1 (by rw [hsp1, getReg_x0])
        with ⟨sf, hrf, hpcf, hmf, hfrf⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo hr1 hrf) (by omega), hpcf, hmf.trans hm1, ?_, hpres1.of_all hfrf⟩
      rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11, hpack1]; simp [Nat.mod_one]
    | succ r'' =>
      have hne0 : s1.getReg .x2 ≠ s1.getReg .x0 := by
        rw [hsp1, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) (by omega)
      rcases step_bne_true (regions := regions) (Prog.f_448 s1 hpc1) hpc1 hne0 (target := 430) (by decide)
        with ⟨s2, hr2, hpc2, hm2, hfr2⟩
      set c := N_rem / 2 ^ (26 * (r'' + 1))
      set N_rem' := N_rem % 2 ^ (26 * (r'' + 1))
      set R_big := R * 2 ^ 26 + c
      have hqdig_lt : R_big / d0.toNat < 2 ^ 26 := by
        have hpow_c : 2 ^ 26 * 2 ^ (26 * (r'' + 1)) = 2 ^ (26 * (r'' + 1 + 1)) := by rw [← Nat.pow_add]; congr 1; omega
        have hc_lt : c < 2 ^ 26 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rw [hpow_c]; exact hN_lt)
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp only [R_big]; nlinarith)
      have hQ_next : Q_acc * 2 ^ 26 + R_big / d0.toNat < 2 ^ (26 * (m - (r'' + 1))) := by
        have h1 : Q_acc * 2 ^ 26 + 2 ^ 26 ≤ 2 ^ (26 * (m - (r'' + 1 + 1))) * 2 ^ 26 := by
          have : Q_acc + 1 ≤ 2 ^ (26 * (m - (r'' + 1 + 1))) := hQ_lt
          nlinarith
        have h2 : 2 ^ (26 * (m - (r'' + 1 + 1))) * 2 ^ 26 = 2 ^ (26 * (m - (r'' + 1))) := by
          rw [← Nat.pow_add]; congr 1; omega
        omega
      rcases ih s2 (R_big % d0.toNat) (Q_acc * 2 ^ 26 + R_big / d0.toNat) N_rem' (by omega) (by omega)
        hpc2 (by rw [hfr2 .x2, hsp1]) (by rw [hfr2 .x3, hpres1 .x3 (by decide), hgp])
        (by rw [hfr2 .x5, hR1]) (Nat.mod_lt _ (by omega)) hQ_next (Nat.mod_lt _ (Nat.two_pow_pos _))
        (by rw [hfr2 .x13, hfr2 .x14, hfr2 .x15, hfr2 .x11]; exact hpack1)
        with ⟨sf, hrf, hpcf, hmf, hpack_f, hpres_f⟩
      have hpow_step : 2 ^ (26 * (r'' + 1 + 1)) = 2 ^ 26 * 2 ^ (26 * (r'' + 1)) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hdiv_comb : (R_big / d0.toNat) * 2 ^ (26 * (r'' + 1)) +
          ((R_big % d0.toNat) * 2 ^ (26 * (r'' + 1)) + N_rem') / d0.toNat =
          (R * 2 ^ (26 * (r'' + 1 + 1)) + N_rem) / d0.toNat := by
        have h1 := Nat.div_add_mod R_big d0.toNat
        have h2 := Nat.div_add_mod N_rem (2 ^ (26 * (r'' + 1)))
        have heq : (R_big / d0.toNat) * 2 ^ (26 * (r'' + 1)) * d0.toNat +
            ((R_big % d0.toNat) * 2 ^ (26 * (r'' + 1)) + N_rem') =
            R * 2 ^ (26 * (r'' + 1 + 1)) + N_rem := by
          rw [hpow_step]; dsimp only [R_big, c, N_rem'] at h1 h2 ⊢; nlinarith
        rw [← heq, Nat.add_comm ((R_big / d0.toNat) * _ * _), Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hrf) (by omega),
        hpcf, hmf.trans (hm2.trans hm1), ?_, (hpres1.of_all hfr2).trans hpres_f⟩
      rw [hpack_f, Nat.add_mul, mul_assoc, ← hpow_step, Nat.add_assoc, hdiv_comb]

private theorem pack4_shl_hi3 (n0 n1 n2 : Word) (hn2 : n2.toNat < 2 ^ 28) :
    pack4 0#64 (n0 <<< 36) ((n1 <<< 36) ||| (n0 >>> 28)) ((n2 <<< 36) ||| (n1 >>> 28)) =
      (n0.toNat + 2 ^ 64 * n1.toNat + 2 ^ 128 * n2.toNat) * 2 ^ 100 := by
  have hn0 := n0.isLt; have hn1 := n1.isLt
  have hsh := pack4_shl_k 0#64 n0 n1 n2 0#64 36 (by decide) (by decide) (by decide)
  dsimp only at hsh; rw [show 64 - 36 = 28 by rfl] at hsh
  have h0s : ((0#64 : Word) <<< 36) ||| 0#64 = 0#64 := rfl
  have h0r : (n0 <<< 36) ||| ((0#64 : Word) >>> 28) = n0 <<< 36 := by
    rw [show ((0#64 : Word) >>> 28) = 0#64 from rfl, BitVec.or_zero]
  rw [h0s, h0r] at hsh
  rw [hsh, show (0#64 : Word).toNat = 0 from rfl, Nat.add_zero]
  unfold pack4
  rw [show (0#64 : Word).toNat = 0 from rfl]
  have hlt : 2 ^ 36 * (0 + 2 ^ 64 * n0.toNat + 2 ^ 128 * n1.toNat + 2 ^ 192 * n2.toNat) < 2 ^ 256 := by omega
  rw [Nat.mod_eq_of_lt hlt]; ring

theorem spec_udiv248_r31 (regions : MemoryRegions) (s : State) (n0 n1 n2 n3 d0 d1 : Word) (retIdx : Nat)
    (hpc : s.pc = pcOf 397)
    (ha3 : s.getReg .x13 = n0) (ha4 : s.getReg .x14 = n1)
    (ha5 : s.getReg .x15 = n2) (ha1 : s.getReg .x11 = n3)
    (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hN_lt : pack4 n0 n1 n2 n3 < 2 ^ 248)
    (hD1 : 1 ≤ pack2 d0 d1) :
    ∃ s', RunsWithin regions Prog.image s s' (udivBound (pack4 n0 n1 n2 n3) (pack2 d0 d1)) ∧
      s'.pc = pcOf retIdx ∧ s'.mem = s.mem ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        pack4 n0 n1 n2 n3 / pack2 d0 d1 ∧
      PreservesUdKeep s s' := by
  let N := pack4 n0 n1 n2 n3
  let D := pack2 d0 d1
  have hn0 := n0.isLt; have hn1 := n1.isLt; have hn2 := n2.isLt; have hn3 := n3.isLt
  have hd0 := d0.isLt; have hd1 := d1.isLt
  -- Shared Tier 3 solver from pcOf 450
  have htier3 : ∀ (st : State), st.pc = pcOf 450 →
      st.getReg .x13 = n0 → st.getReg .x14 = n1 → st.getReg .x15 = n2 → st.getReg .x11 = n3 →
      st.getReg .x3 = d0 → st.getReg .x4 = d1 → st.getReg .x1 = pcOf retIdx →
      ∃ sf, RunsWithin regions Prog.image st sf (32 + alignCyc N + alignDigits N * 79 + 1) ∧
        sf.pc = pcOf retIdx ∧ sf.mem = st.mem ∧
        pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) = N / D ∧
        PreservesUdKeep st sf := by
    intro st hpct ha3t ha4t ha5t ha1t hgpt htpt hrat
    rcases spec_ud_norm regions st d0 d1 hpct hgpt htpt hD1 with ⟨s1, sh, hr1, hpc1, hm1, ha6_1, ha7_1, hsh96, hs, hfr1⟩
    rcases spec_ud_align regions s1 n0 n1 n2 n3 hpc1
      ((hfr1 .x13 (by decide)).trans ha3t) ((hfr1 .x14 (by decide)).trans ha4t)
      ((hfr1 .x15 (by decide)).trans ha5t) ((hfr1 .x11 (by decide)).trans ha1t) hN_lt
      with ⟨s2, m, hr2, hpc2, hm2, hm_eq, hsp2, ht0_2, ht1_2, ht2_2, hpack2, hfr2⟩
    have hm_bounds : 1 ≤ m ∧ m ≤ 8 := by rw [hm_eq]; unfold alignDigits; split_ifs <;> omega
    have hN_m : N < 2 ^ (31 * m) := by rw [hm_eq]; unfold alignDigits; split_ifs <;> omega
    rcases spec_ud_loop regions d0 d1 sh m hD1 hsh96 hm_bounds.2 hs m s2 0 0 N
      hm_bounds.1 le_rfl hpc2 hsp2
      ((hfr2 .x3 (by decide)).trans ((hfr1 .x3 (by decide)).trans hgpt))
      ((hfr2 .x4 (by decide)).trans ((hfr1 .x4 (by decide)).trans htpt))
      ((hfr2 .x16 (by decide)).trans ha6_1) (by rw [hfr2 .x17 (by decide)]; exact ha7_1)
      (by rw [ht0_2, ht1_2, ht2_2]; rfl) (by omega) (by simp) hN_m (by simpa using hpack2)
      with ⟨s3, hr3, hpc3, hm3, hpack3, _, hpres3⟩
    have hpres12 : PreservesUdKeep st s2 := fun r hr => by
      have h1 : r ∉ ([.x5, .x6, .x16, .x17] : List Reg) := by
        simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h2 : r ∉ ([.x2, .x5, .x6, .x7, .x11, .x13, .x14, .x15] : List Reg) := by
        simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hfr2 r h2, hfr1 r h1]
    have hpres_all := hpres12.trans hpres3
    rcases step_jalr_ret (regions := regions) (Prog.f_610 s3 hpc3) hpc3
      ((hpres_all .x1 (by decide)).trans hrat) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
    refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hrf) (by rw [hm_eq]),
      hpcf, hmf.trans (hm3.trans (hm2.trans hm1)),
      by rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11, hpack3]; simp; rfl, hpres_all.of_all hfrf⟩
  -- Tier 1 check (397..400)
  rcases step_or (regions := regions) (Prog.f_397 s hpc) hpc with ⟨t1, hrt1, hpct1, hmt1, hrdt1, hfrt1⟩
  rcases step_or (regions := regions) (Prog.f_398 t1 hpct1) hpct1 with ⟨t2, hrt2, hpct2, hmt2, hrdt2, hfrt2⟩
  rcases step_or (regions := regions) (Prog.f_399 t2 hpct2) hpct2 with ⟨t3, hrt3, hpct3, hmt3, hrdt3, hfrt3⟩
  have hmt3_0 : t3.mem = s.mem := hmt3.trans (hmt2.trans hmt1)
  have hfrt3_0 : RegsEqExcept s t3 [.x5] := fun r hr => by
    have h5 : r ≠ .x5 := fun h => hr (by simp [h])
    rw [hfrt3 r (by simp [h5]), hfrt2 r (by simp [h5]), hfrt1 r (by simp [h5])]
  have ht0_t3 : t3.getReg .x5 = ((n1 ||| n2) ||| n3) ||| d1 := by
    rw [hrdt3 (by decide), hrdt2 (by decide), hrdt1 (by decide), ha4, ha5,
        hfrt1 .x11 (by decide), ha1, hfrt2 .x4 (by decide), hfrt1 .x4 (by decide), htp]
  have hiff64 : ((((n1 ||| n2) ||| n3) ||| d1) = 0#64) ↔ (N < 2 ^ 64 ∧ D < 2 ^ 64) := by
    constructor
    · intro hz
      have ⟨h123, hd1z⟩ := (bv_or_eq_zero_iff _ _).mp hz
      have ⟨h12, hn3z⟩ := (bv_or_eq_zero_iff _ _).mp h123
      have ⟨hn1z, hn2z⟩ := (bv_or_eq_zero_iff _ _).mp h12
      dsimp only [N, D]; unfold pack4 pack2; rw [hn1z, hn2z, hn3z, hd1z]; simp; omega
    · rintro ⟨hN64, hD64⟩
      dsimp only [N, D] at hN64 hD64; unfold pack4 at hN64; unfold pack2 at hD64
      have h1 : n1 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
      have h2 : n2 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
      have h3 : n3 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
      have h4 : d1 = 0#64 := BitVec.eq_of_toNat_eq (by simp; omega)
      rw [h1, h2, h3, h4]; rfl
  by_cases h64 : N < 2 ^ 64 ∧ D < 2 ^ 64
  · rcases step_bne_false (regions := regions) (Prog.f_400 t3 hpct3) hpct3
      (by rw [ht0_t3, hiff64.mpr h64, getReg_x0]) with ⟨t4, hrt4, hpct4, hmt4, hfrt4⟩
    rcases step_divu (regions := regions) (Prog.f_401 t4 hpct4) hpct4 with ⟨t5, hrt5, hpct5, hmt5, hrdt5, hfrt5⟩
    rcases step_jalr_ret (regions := regions) (Prog.f_402 t5 hpct5) hpct5
      (by rw [hfrt5 .x1 (by decide), hfrt4 .x1, hfrt3_0 .x1 (by decide), hra]) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
    have hn1z : n1.toNat = 0 := by unfold N pack4 at h64; omega
    have hn2z : n2.toNat = 0 := by unfold N pack4 at h64; omega
    have hn3z : n3.toNat = 0 := by unfold N pack4 at h64; omega
    have hd1z : d1.toNat = 0 := by unfold D pack2 at h64; omega
    have hpack_sf : pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) = N / D := by
      rw [hfrf .x13, hrdt5 (by decide), hfrt4 .x13, hfrt3_0 .x13 (by decide), ha3,
          hfrt4 .x3, hfrt3_0 .x3 (by decide), hgp,
          hfrf .x14, hfrt5 .x14 (by decide), hfrt4 .x14, hfrt3_0 .x14 (by decide), ha4,
          hfrf .x15, hfrt5 .x15 (by decide), hfrt4 .x15, hfrt3_0 .x15 (by decide), ha5,
          hfrf .x11, hfrt5 .x11 (by decide), hfrt4 .x11, hfrt3_0 .x11 (by decide), ha1]
      dsimp only [N, D]; unfold pack4 pack2
      rw [hn1z, hn2z, hn3z, hd1z, rv64_divu_toNat n0 d0 (by unfold pack2 at hD1; omega)]; simp
    refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrt1 hrt2) hrt3) hrt4) hrt5) hrf)
      (by dsimp only [N, D] at h64; unfold udivBound; rw [if_pos h64]), hpcf, hmf.trans (hmt5.trans (hmt4.trans hmt3_0)), hpack_sf, ?_⟩
    intro r hr; rw [hfrf r, hfrt5 r (by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide),
      hfrt4 r, hfrt3_0 r (by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
  · -- Fall through to ud_tier2!
    rcases step_bne_true (regions := regions) (Prog.f_400 t3 hpct3) hpct3
      (by rw [ht0_t3, getReg_x0]; intro hz; exact h64 (hiff64.mp hz)) (target := 403) (by decide) with ⟨u0, hru0, hpcu0, hmu0, hfru0⟩
    rcases step_srli (regions := regions) (Prog.f_403 u0 hpcu0) hpcu0 with ⟨u1, hru1, hpcu1, hmu1, hrdu1, hfru1⟩
    rcases step_or (regions := regions) (Prog.f_404 u1 hpcu1) hpcu1 with ⟨u2, hru2, hpcu2, hmu2, hrdu2, hfru2⟩
    have hmu2_0 : u2.mem = s.mem := hmu2.trans (hmu1.trans (hmu0.trans hmt3_0))
    have hfru2_0 : RegsEqExcept s u2 [.x5] := fun r hr => by
      have h5 : r ≠ .x5 := fun h => hr (by simp [h])
      rw [hfru2 r (by simp [h5]), hfru1 r (by simp [h5]), hfru0 r, hfrt3_0 r (by simp [h5])]
    have ht0_u2 : u2.getReg .x5 = (d0 >>> 38) ||| d1 := by
      rw [hrdu2 (by decide), hrdu1 (by decide), hfru0 .x3, hfrt3_0 .x3 (by decide), hgp,
          hfru1 .x4 (by decide), hfru0 .x4, hfrt3_0 .x4 (by decide), htp]; rfl
    have hiffD38 : ((d0 >>> 38) ||| d1 = 0#64) ↔ D < 2 ^ 38 := by
      constructor
      · intro hz; have ⟨h0s, h1z⟩ := (bv_or_eq_zero_iff _ _).mp hz
        have h1 : d1.toNat = 0 := by rw [h1z]; rfl
        have h0d : d0.toNat / 2 ^ 38 = 0 := by have := congrArg BitVec.toNat h0s; rwa [srli_toNat] at this
        have h0 : d0.toNat < 2 ^ 38 := by by_contra h; have := Nat.div_pos (Nat.le_of_not_lt h) (by decide : 0 < 2 ^ 38); omega
        dsimp only [D]; unfold pack2; omega
      · intro hlt; dsimp only [D] at hlt; unfold pack2 at hlt
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_or, srli_toNat, show d1.toNat = 0 by omega, Nat.div_eq_of_lt (by omega : d0.toNat < 2 ^ 38)]; rfl
    have hru2_all := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrt1 hrt2) hrt3) hru0) hru1) hru2
    by_cases hD38 : D < 2 ^ 38
    · rcases step_bne_false (regions := regions) (Prog.f_405 u2 hpcu2) hpcu2
        (by rw [ht0_u2, hiffD38.mpr hD38, getReg_x0]) with ⟨v0, hrv0, hpcv0, hmv0, hfrv0⟩
      rcases step_srli (regions := regions) (Prog.f_406 v0 hpcv0) hpcv0 with ⟨v1, hrv1, hpcv1, hmv1, hrdv1, hfrv1⟩
      rcases step_or (regions := regions) (Prog.f_407 v1 hpcv1) hpcv1 with ⟨v2, hrv2, hpcv2, hmv2, hrdv2, hfrv2⟩
      have hmv2_0 : v2.mem = s.mem := hmv2.trans (hmv1.trans (hmv0.trans hmu2_0))
      have hfrv2_0 : RegsEqExcept s v2 [.x5] := fun r hr => by
        have h5 : r ≠ .x5 := fun h => hr (by simp [h])
        rw [hfrv2 r (by simp [h5]), hfrv1 r (by simp [h5]), hfrv0 r, hfru2_0 r (by simp [h5])]
      have ht0_v2 : v2.getReg .x5 = (n2 >>> 28) ||| n3 := by
        rw [hrdv2 (by decide), hrdv1 (by decide), hfrv0 .x15, hfru2_0 .x15 (by decide), ha5,
            hfrv1 .x11 (by decide), hfrv0 .x11, hfru2_0 .x11 (by decide), ha1]; rfl
      have hiff156 : ((n2 >>> 28) ||| n3 = 0#64) ↔ N < 2 ^ 156 := by
        constructor
        · intro hz; have ⟨h2s, h3z⟩ := (bv_or_eq_zero_iff _ _).mp hz
          have h3 : n3.toNat = 0 := by rw [h3z]; rfl
          have h2d : n2.toNat / 2 ^ 28 = 0 := by have := congrArg BitVec.toNat h2s; rwa [srli_toNat] at this
          have h2 : n2.toNat < 2 ^ 28 := by by_contra h; have := Nat.div_pos (Nat.le_of_not_lt h) (by decide : 0 < 2 ^ 28); omega
          dsimp only [N]; unfold pack4; omega
        · intro hlt; dsimp only [N] at hlt; unfold pack4 at hlt
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_or, srli_toNat, show n3.toNat = 0 by omega, Nat.div_eq_of_lt (by omega : n2.toNat < 2 ^ 28)]; rfl
      have hrv2_all := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hru2_all hrv0) hrv1) hrv2
      by_cases h156 : N < 2 ^ 156
      · rcases step_bne_false (regions := regions) (Prog.f_408 v2 hpcv2) hpcv2
          (by rw [ht0_v2, hiff156.mpr h156, getReg_x0]) with ⟨w0, hrw0, hpcw0, hmw0, hfrw0⟩
        rcases step_srli (regions := regions) (Prog.f_409 w0 hpcw0) hpcw0 with ⟨w1, hrw1, hpcw1, hmw1, hrdw1, hfrw1⟩
        rcases step_or (regions := regions) (Prog.f_410 w1 hpcw1) hpcw1 with ⟨w2, hrw2, hpcw2, hmw2, hrdw2, hfrw2⟩
        have hmw2_0 : w2.mem = s.mem := hmw2.trans (hmw1.trans (hmw0.trans hmv2_0))
        have hfrt2c : RegsEqExcept s w2 [.x5] := fun r hr => by
          have h5 : r ≠ .x5 := fun h => hr (by simp [h])
          rw [hfrw2 r (by simp [h5]), hfrw1 r (by simp [h5]), hfrw0 r, hfrv2_0 r (by simp [h5])]
        have ht0_w2 : w2.getReg .x5 = (n1 >>> 40) ||| n2 := by
          rw [hrdw2 (by decide), hrdw1 (by decide), hfrw0 .x14, hfrv2_0 .x14 (by decide), ha4,
              hfrw1 .x15 (by decide), hfrw0 .x15, hfrv2_0 .x15 (by decide), ha5]; rfl
        have hiff104 : ((n1 >>> 40) ||| n2 = 0#64) ↔ N < 2 ^ 104 := by
          have hn3z : n3.toNat = 0 := by dsimp only [N] at h156; unfold pack4 at h156; omega
          constructor
          · intro hz; have ⟨h1s, h2z⟩ := (bv_or_eq_zero_iff _ _).mp hz
            have h2 : n2.toNat = 0 := by rw [h2z]; rfl
            have h1d : n1.toNat / 2 ^ 40 = 0 := by have := congrArg BitVec.toNat h1s; rwa [srli_toNat] at this
            have h1 : n1.toNat < 2 ^ 40 := by by_contra h; have := Nat.div_pos (Nat.le_of_not_lt h) (by decide : 0 < 2 ^ 40); omega
            dsimp only [N]; unfold pack4; omega
          · intro hlt; dsimp only [N] at hlt; unfold pack4 at hlt
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_or, srli_toNat, show n2.toNat = 0 by omega, Nat.div_eq_of_lt (by omega : n1.toNat < 2 ^ 40)]; rfl
        have hrw2_all := RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrv2_all hrw0) hrw1) hrw2
        have hD_eq : pack2 d0 d1 = d0.toNat := by dsimp only [D] at hD38; unfold pack2 at hD38 ⊢; omega
        have hd0_pos : 1 ≤ d0.toNat := by omega
        have hd0_38 : d0.toNat < 2 ^ 38 := by omega
        by_cases h104 : N < 2 ^ 104
        · rcases step_bne_false (regions := regions) (Prog.f_411 w2 hpcw2) hpcw2
            (by rw [ht0_w2, hiff104.mpr h104, getReg_x0]) with ⟨t2_4, hrt2_4, hpct2_4, hmt2_4, hfrt2_4⟩
          rcases step_slli (regions := regions) (Prog.f_412 t2_4 hpct2_4) hpct2_4 with ⟨s_r26a4_1, hr_r26a4_1, hpc_r26a4_1, hm_r26a4_1, hrd_r26a4_1, hfr_r26a4_1⟩
          have hval_r26a4_1 : s_r26a4_1.getReg .x11 = (n1 <<< 24) := by rw [hrd_r26a4_1 (by decide), (hfrt2_4 .x14).trans ((hfrt2c .x14 (by decide)).trans ha4)]; rfl
          have h_r26a4_a3_1 : s_r26a4_1.getReg .x13 = n0 := by rw [hfr_r26a4_1 .x13 (by decide), (hfrt2_4 .x13).trans ((hfrt2c .x13 (by decide)).trans ha3)]
          rcases step_srli (regions := regions) (Prog.f_413 s_r26a4_1 hpc_r26a4_1) hpc_r26a4_1 with ⟨s_r26a4_2, hr_r26a4_2, hpc_r26a4_2, hm_r26a4_2, hrd_r26a4_2, hfr_r26a4_2⟩
          have hval_r26a4_2 : s_r26a4_2.getReg .x5 = (n0 >>> 40) := by rw [hrd_r26a4_2 (by decide), h_r26a4_a3_1]; rfl
          have hrun_r26a4_2 := RunsWithin.thenDo hr_r26a4_1 hr_r26a4_2
          have hmem_r26a4_2 : s_r26a4_2.mem = t2_4.mem := hm_r26a4_2.trans hm_r26a4_1
          have h_r26a4_a1_2 : s_r26a4_2.getReg .x11 = (n1 <<< 24) := by rw [hfr_r26a4_2 .x11 (by decide), hval_r26a4_1]
          rcases step_or (regions := regions) (Prog.f_414 s_r26a4_2 hpc_r26a4_2) hpc_r26a4_2 with ⟨s_r26a4_3, hr_r26a4_3, hpc_r26a4_3, hm_r26a4_3, hrd_r26a4_3, hfr_r26a4_3⟩
          have hval_r26a4_3 : s_r26a4_3.getReg .x11 = ((n1 <<< 24) ||| (n0 >>> 40)) := by rw [hrd_r26a4_3 (by decide), h_r26a4_a1_2, hval_r26a4_2]
          have hrun_r26a4_3 := RunsWithin.thenDo hrun_r26a4_2 hr_r26a4_3
          have hmem_r26a4_3 : s_r26a4_3.mem = t2_4.mem := hm_r26a4_3.trans hmem_r26a4_2
          have h_r26a4_a3_3 : s_r26a4_3.getReg .x13 = n0 := by rw [hfr_r26a4_3 .x13 (by decide), hfr_r26a4_2 .x13 (by decide), h_r26a4_a3_1]
          rcases step_slli (regions := regions) (Prog.f_415 s_r26a4_3 hpc_r26a4_3) hpc_r26a4_3 with ⟨s_r26a4_4, hr_r26a4_4, hpc_r26a4_4, hm_r26a4_4, hrd_r26a4_4, hfr_r26a4_4⟩
          have hval_r26a4_4 : s_r26a4_4.getReg .x15 = (n0 <<< 24) := by rw [hrd_r26a4_4 (by decide), h_r26a4_a3_3]; rfl
          have hrun_r26a4_4 := RunsWithin.thenDo hrun_r26a4_3 hr_r26a4_4
          have hmem_r26a4_4 : s_r26a4_4.mem = t2_4.mem := hm_r26a4_4.trans hmem_r26a4_3
          rcases step_addi (regions := regions) (Prog.f_416 s_r26a4_4 hpc_r26a4_4) hpc_r26a4_4 with ⟨s_r26a4_5, hr_r26a4_5, hpc_r26a4_5, hm_r26a4_5, hrd_r26a4_5, hfr_r26a4_5⟩
          have hval_r26a4_5 : s_r26a4_5.getReg .x14 = 0#64 := by rw [hrd_r26a4_5 (by decide), getReg_x0]; rfl
          have hrun_r26a4_5 := RunsWithin.thenDo hrun_r26a4_4 hr_r26a4_5
          have hmem_r26a4_5 : s_r26a4_5.mem = t2_4.mem := hm_r26a4_5.trans hmem_r26a4_4
          rcases step_addi (regions := regions) (Prog.f_417 s_r26a4_5 hpc_r26a4_5) hpc_r26a4_5 with ⟨s_r26a4_6, hr_r26a4_6, hpc_r26a4_6, hm_r26a4_6, hrd_r26a4_6, hfr_r26a4_6⟩
          have hval_r26a4_6 : s_r26a4_6.getReg .x13 = 0#64 := by rw [hrd_r26a4_6 (by decide), getReg_x0]; rfl
          have hrun_r26a4_6 := RunsWithin.thenDo hrun_r26a4_5 hr_r26a4_6
          have hmem_r26a4_6 : s_r26a4_6.mem = t2_4.mem := hm_r26a4_6.trans hmem_r26a4_5
          rcases step_addi (regions := regions) (Prog.f_418 s_r26a4_6 hpc_r26a4_6) hpc_r26a4_6 with ⟨s_r26a4_7, hr_r26a4_7, hpc_r26a4_7, hm_r26a4_7, hrd_r26a4_7, hfr_r26a4_7⟩
          have hval_r26a4_7 : s_r26a4_7.getReg .x2 = (4#64) := by rw [hrd_r26a4_7 (by decide), getReg_x0]; rfl
          have hrun_r26a4_7 := RunsWithin.thenDo hrun_r26a4_6 hr_r26a4_7
          have hmem_r26a4_7 : s_r26a4_7.mem = t2_4.mem := hm_r26a4_7.trans hmem_r26a4_6
          have h_r26a4_a3_7 : s_r26a4_7.getReg .x13 = 0#64 := by rw [hfr_r26a4_7 .x13 (by decide), hval_r26a4_6]
          have h_r26a4_a4_7 : s_r26a4_7.getReg .x14 = 0#64 := by rw [hfr_r26a4_7 .x14 (by decide), hfr_r26a4_6 .x14 (by decide), hval_r26a4_5]
          have h_r26a4_a5_7 : s_r26a4_7.getReg .x15 = (n0 <<< 24) := by rw [hfr_r26a4_7 .x15 (by decide), hfr_r26a4_6 .x15 (by decide), hfr_r26a4_5 .x15 (by decide), hval_r26a4_4]
          have h_r26a4_a1_7 : s_r26a4_7.getReg .x11 = ((n1 <<< 24) ||| (n0 >>> 40)) := by rw [hfr_r26a4_7 .x11 (by decide), hfr_r26a4_6 .x11 (by decide), hfr_r26a4_5 .x11 (by decide), hfr_r26a4_4 .x11 (by decide), hval_r26a4_3]
          rcases step_jal (regions := regions) (Prog.f_419 s_r26a4_7 hpc_r26a4_7) hpc_r26a4_7 (target := 429) (by decide) with ⟨x1, hrx1, hpcx1, hmx1, _, hfrx1⟩
          rcases step_addi (regions := regions) (Prog.f_429 x1 hpcx1) hpcx1 with ⟨x2, hrx2, hpcx2, hmx2, hrdx2, hfrx2⟩
          have hpres_x2 : PreservesUdKeep s x2 := fun r hr => by
            by_cases hr0 : r = .x0; · subst hr0; rfl
            have h2 : r ≠ .x2 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h5 : r ≠ .x5 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h11 : r ≠ .x11 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h13 : r ≠ .x13 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h14 : r ≠ .x14 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h15 : r ≠ .x15 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            rw [hfrx2 r (by simp [h5]), hfrx1 r (by simp [hr0]), hfr_r26a4_7 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a4_6 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a4_5 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a4_4 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a4_3 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a4_2 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a4_1 r (by simp [h2, h5, h11, h13, h14, h15]), hfrt2_4 r, hfrt2c r (by simp [h5])]
          have hpack_x2 : pack4 (x2.getReg .x13) (x2.getReg .x14) (x2.getReg .x15) (x2.getReg .x11) = 0 + N * 2 ^ (256 - 26 * 4) := by
            rw [hfrx2 .x13 (by decide), hfrx1 .x13 (by decide), h_r26a4_a3_7, hfrx2 .x14 (by decide), hfrx1 .x14 (by decide), h_r26a4_a4_7,
                hfrx2 .x15 (by decide), hfrx1 .x15 (by decide), h_r26a4_a5_7, hfrx2 .x11 (by decide), hfrx1 .x11 (by decide), h_r26a4_a1_7]
            have h104' := h104; dsimp only [N] at h104'; unfold pack4 at h104'
            have hp := pack4_shl_hi2 n0 n1 24 (by decide) (by decide) (by omega)
            rw [show 64 - 24 = 40 by rfl] at hp; rw [hp]; dsimp only [N]; unfold pack4
            rw [show n2.toNat = 0 by omega, show n3.toNat = 0 by omega]; simp
          rcases spec_r26_loop regions d0 4 hd0_pos hd0_38 (by decide) 4 x2 0 0 N (by decide) le_rfl hpcx2
            (by rw [hfrx2 .x2 (by decide), hfrx1 .x2 (by decide), hval_r26a4_7])
            ((hpres_x2 .x3 (by decide)).trans hgp)
            (by rw [hrdx2 (by decide), getReg_x0]; rfl) (by omega) (by decide) (by simpa using h104) hpack_x2
            with ⟨x3, hrx3, hpcx3, hmx3, hpack_x3, hpres_x3⟩
          have hpres_all := hpres_x2.trans hpres_x3
          rcases step_jalr_ret (regions := regions) (Prog.f_449 x3 hpcx3) hpcx3
            ((hpres_all .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
          refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrw2_all hrt2_4) hrun_r26a4_7) hrx1) hrx2) hrx3) hrf)
            (by dsimp only [N, D] at h64 hD38 h104; simp only [udivBound, h64, hD38, h104, ↓reduceIte, and_self]; omega), hpcf,
            hmf.trans (hmx3.trans (hmx2.trans (hmx1.trans (hmem_r26a4_7.trans (hmt2_4.trans hmw2_0))))),
            by rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11, hpack_x3, hD_eq]; simp; rfl, hpres_all.of_all hfrf⟩
        · -- 6 chunks (N < 2^156)
          rcases step_bne_true (regions := regions) (Prog.f_411 w2 hpcw2) hpcw2
            (by rw [ht0_w2, getReg_x0]; intro hz; exact h104 (hiff104.mp hz)) (target := 420) (by decide) with ⟨t2_6, hrt2_6, hpct2_6, hmt2_6, hfrt2_6⟩
          rcases step_slli (regions := regions) (Prog.f_420 t2_6 hpct2_6) hpct2_6 with ⟨s_r26a6_1, hr_r26a6_1, hpc_r26a6_1, hm_r26a6_1, hrd_r26a6_1, hfr_r26a6_1⟩
          have hval_r26a6_1 : s_r26a6_1.getReg .x11 = (n2 <<< 36) := by rw [hrd_r26a6_1 (by decide), (hfrt2_6 .x15).trans ((hfrt2c .x15 (by decide)).trans ha5)]; rfl
          have h_r26a6_a4_1 : s_r26a6_1.getReg .x14 = n1 := by rw [hfr_r26a6_1 .x14 (by decide), (hfrt2_6 .x14).trans ((hfrt2c .x14 (by decide)).trans ha4)]
          rcases step_srli (regions := regions) (Prog.f_421 s_r26a6_1 hpc_r26a6_1) hpc_r26a6_1 with ⟨s_r26a6_2, hr_r26a6_2, hpc_r26a6_2, hm_r26a6_2, hrd_r26a6_2, hfr_r26a6_2⟩
          have hval_r26a6_2 : s_r26a6_2.getReg .x5 = (n1 >>> 28) := by rw [hrd_r26a6_2 (by decide), h_r26a6_a4_1]; rfl
          have hrun_r26a6_2 := RunsWithin.thenDo hr_r26a6_1 hr_r26a6_2
          have hmem_r26a6_2 : s_r26a6_2.mem = t2_6.mem := hm_r26a6_2.trans hm_r26a6_1
          have h_r26a6_a1_2 : s_r26a6_2.getReg .x11 = (n2 <<< 36) := by rw [hfr_r26a6_2 .x11 (by decide), hval_r26a6_1]
          rcases step_or (regions := regions) (Prog.f_422 s_r26a6_2 hpc_r26a6_2) hpc_r26a6_2 with ⟨s_r26a6_3, hr_r26a6_3, hpc_r26a6_3, hm_r26a6_3, hrd_r26a6_3, hfr_r26a6_3⟩
          have hval_r26a6_3 : s_r26a6_3.getReg .x11 = ((n2 <<< 36) ||| (n1 >>> 28)) := by rw [hrd_r26a6_3 (by decide), h_r26a6_a1_2, hval_r26a6_2]
          have hrun_r26a6_3 := RunsWithin.thenDo hrun_r26a6_2 hr_r26a6_3
          have hmem_r26a6_3 : s_r26a6_3.mem = t2_6.mem := hm_r26a6_3.trans hmem_r26a6_2
          have h_r26a6_a4_3 : s_r26a6_3.getReg .x14 = n1 := by rw [hfr_r26a6_3 .x14 (by decide), hfr_r26a6_2 .x14 (by decide), h_r26a6_a4_1]
          rcases step_slli (regions := regions) (Prog.f_423 s_r26a6_3 hpc_r26a6_3) hpc_r26a6_3 with ⟨s_r26a6_4, hr_r26a6_4, hpc_r26a6_4, hm_r26a6_4, hrd_r26a6_4, hfr_r26a6_4⟩
          have hval_r26a6_4 : s_r26a6_4.getReg .x15 = (n1 <<< 36) := by rw [hrd_r26a6_4 (by decide), h_r26a6_a4_3]; rfl
          have hrun_r26a6_4 := RunsWithin.thenDo hrun_r26a6_3 hr_r26a6_4
          have hmem_r26a6_4 : s_r26a6_4.mem = t2_6.mem := hm_r26a6_4.trans hmem_r26a6_3
          have h_r26a6_a3_4 : s_r26a6_4.getReg .x13 = n0 := by rw [hfr_r26a6_4 .x13 (by decide), hfr_r26a6_3 .x13 (by decide), hfr_r26a6_2 .x13 (by decide), hfr_r26a6_1 .x13 (by decide), (hfrt2_6 .x13).trans ((hfrt2c .x13 (by decide)).trans ha3)]
          rcases step_srli (regions := regions) (Prog.f_424 s_r26a6_4 hpc_r26a6_4) hpc_r26a6_4 with ⟨s_r26a6_5, hr_r26a6_5, hpc_r26a6_5, hm_r26a6_5, hrd_r26a6_5, hfr_r26a6_5⟩
          have hval_r26a6_5 : s_r26a6_5.getReg .x5 = (n0 >>> 28) := by rw [hrd_r26a6_5 (by decide), h_r26a6_a3_4]; rfl
          have hrun_r26a6_5 := RunsWithin.thenDo hrun_r26a6_4 hr_r26a6_5
          have hmem_r26a6_5 : s_r26a6_5.mem = t2_6.mem := hm_r26a6_5.trans hmem_r26a6_4
          have h_r26a6_a5_5 : s_r26a6_5.getReg .x15 = (n1 <<< 36) := by rw [hfr_r26a6_5 .x15 (by decide), hval_r26a6_4]
          rcases step_or (regions := regions) (Prog.f_425 s_r26a6_5 hpc_r26a6_5) hpc_r26a6_5 with ⟨s_r26a6_6, hr_r26a6_6, hpc_r26a6_6, hm_r26a6_6, hrd_r26a6_6, hfr_r26a6_6⟩
          have hval_r26a6_6 : s_r26a6_6.getReg .x15 = ((n1 <<< 36) ||| (n0 >>> 28)) := by rw [hrd_r26a6_6 (by decide), h_r26a6_a5_5, hval_r26a6_5]
          have hrun_r26a6_6 := RunsWithin.thenDo hrun_r26a6_5 hr_r26a6_6
          have hmem_r26a6_6 : s_r26a6_6.mem = t2_6.mem := hm_r26a6_6.trans hmem_r26a6_5
          have h_r26a6_a3_6 : s_r26a6_6.getReg .x13 = n0 := by rw [hfr_r26a6_6 .x13 (by decide), hfr_r26a6_5 .x13 (by decide), h_r26a6_a3_4]
          rcases step_slli (regions := regions) (Prog.f_426 s_r26a6_6 hpc_r26a6_6) hpc_r26a6_6 with ⟨s_r26a6_7, hr_r26a6_7, hpc_r26a6_7, hm_r26a6_7, hrd_r26a6_7, hfr_r26a6_7⟩
          have hval_r26a6_7 : s_r26a6_7.getReg .x14 = (n0 <<< 36) := by rw [hrd_r26a6_7 (by decide), h_r26a6_a3_6]; rfl
          have hrun_r26a6_7 := RunsWithin.thenDo hrun_r26a6_6 hr_r26a6_7
          have hmem_r26a6_7 : s_r26a6_7.mem = t2_6.mem := hm_r26a6_7.trans hmem_r26a6_6
          rcases step_addi (regions := regions) (Prog.f_427 s_r26a6_7 hpc_r26a6_7) hpc_r26a6_7 with ⟨s_r26a6_8, hr_r26a6_8, hpc_r26a6_8, hm_r26a6_8, hrd_r26a6_8, hfr_r26a6_8⟩
          have hval_r26a6_8 : s_r26a6_8.getReg .x13 = 0#64 := by rw [hrd_r26a6_8 (by decide), getReg_x0]; rfl
          have hrun_r26a6_8 := RunsWithin.thenDo hrun_r26a6_7 hr_r26a6_8
          have hmem_r26a6_8 : s_r26a6_8.mem = t2_6.mem := hm_r26a6_8.trans hmem_r26a6_7
          rcases step_addi (regions := regions) (Prog.f_428 s_r26a6_8 hpc_r26a6_8) hpc_r26a6_8 with ⟨s_r26a6_9, hr_r26a6_9, hpc_r26a6_9, hm_r26a6_9, hrd_r26a6_9, hfr_r26a6_9⟩
          have hval_r26a6_9 : s_r26a6_9.getReg .x2 = (6#64) := by rw [hrd_r26a6_9 (by decide), getReg_x0]; rfl
          have hrun_r26a6_9 := RunsWithin.thenDo hrun_r26a6_8 hr_r26a6_9
          have hmem_r26a6_9 : s_r26a6_9.mem = t2_6.mem := hm_r26a6_9.trans hmem_r26a6_8
          have h_r26a6_a3_9 : s_r26a6_9.getReg .x13 = 0#64 := by rw [hfr_r26a6_9 .x13 (by decide), hval_r26a6_8]
          have h_r26a6_a4_9 : s_r26a6_9.getReg .x14 = (n0 <<< 36) := by rw [hfr_r26a6_9 .x14 (by decide), hfr_r26a6_8 .x14 (by decide), hval_r26a6_7]
          have h_r26a6_a5_9 : s_r26a6_9.getReg .x15 = ((n1 <<< 36) ||| (n0 >>> 28)) := by rw [hfr_r26a6_9 .x15 (by decide), hfr_r26a6_8 .x15 (by decide), hfr_r26a6_7 .x15 (by decide), hval_r26a6_6]
          have h_r26a6_a1_9 : s_r26a6_9.getReg .x11 = ((n2 <<< 36) ||| (n1 >>> 28)) := by rw [hfr_r26a6_9 .x11 (by decide), hfr_r26a6_8 .x11 (by decide), hfr_r26a6_7 .x11 (by decide), hfr_r26a6_6 .x11 (by decide), hfr_r26a6_5 .x11 (by decide), hfr_r26a6_4 .x11 (by decide), hval_r26a6_3]
          rcases step_addi (regions := regions) (Prog.f_429 s_r26a6_9 hpc_r26a6_9) hpc_r26a6_9 with ⟨x2, hrx2, hpcx2, hmx2, hrdx2, hfrx2⟩
          have hpres_x2 : PreservesUdKeep s x2 := fun r hr => by
            have h2 : r ≠ .x2 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h5 : r ≠ .x5 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h11 : r ≠ .x11 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h13 : r ≠ .x13 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h14 : r ≠ .x14 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h15 : r ≠ .x15 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            rw [hfrx2 r (by simp [h5]), hfr_r26a6_9 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a6_8 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a6_7 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a6_6 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a6_5 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a6_4 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a6_3 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a6_2 r (by simp [h2, h5, h11, h13, h14, h15]), hfr_r26a6_1 r (by simp [h2, h5, h11, h13, h14, h15]), hfrt2_6 r, hfrt2c r (by simp [h5])]
          have hpack_x2 : pack4 (x2.getReg .x13) (x2.getReg .x14) (x2.getReg .x15) (x2.getReg .x11) = 0 + N * 2 ^ (256 - 26 * 6) := by
            rw [hfrx2 .x13 (by decide), h_r26a6_a3_9, hfrx2 .x14 (by decide), h_r26a6_a4_9,
                hfrx2 .x15 (by decide), h_r26a6_a5_9, hfrx2 .x11 (by decide), h_r26a6_a1_9]
            have h156' := h156; dsimp only [N] at h156'; unfold pack4 at h156'
            rw [pack4_shl_hi3 n0 n1 n2 (by omega)]; dsimp only [N]; unfold pack4
            rw [show n3.toNat = 0 by omega]; simp
          rcases spec_r26_loop regions d0 6 hd0_pos hd0_38 le_rfl 6 x2 0 0 N (by decide) le_rfl hpcx2
            (by rw [hfrx2 .x2 (by decide), hval_r26a6_9])
            ((hpres_x2 .x3 (by decide)).trans hgp)
            (by rw [hrdx2 (by decide), getReg_x0]; rfl) (by omega) (by decide) (by simpa using h156) hpack_x2
            with ⟨x3, hrx3, hpcx3, hmx3, hpack_x3, hpres_x3⟩
          have hpres_all := hpres_x2.trans hpres_x3
          rcases step_jalr_ret (regions := regions) (Prog.f_449 x3 hpcx3) hpcx3
            ((hpres_all .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
          refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrw2_all hrt2_6) hrun_r26a6_9) hrx2) hrx3) hrf)
            (by dsimp only [N, D] at h64 hD38 h104 h156; simp only [udivBound, h64, hD38, h104, h156, ↓reduceIte, and_false, and_self]; omega), hpcf,
            hmf.trans (hmx3.trans (hmx2.trans (hmem_r26a6_9.trans (hmt2_6.trans hmw2_0)))),
            by rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11, hpack_x3, hD_eq]; simp; rfl, hpres_all.of_all hfrf⟩
      · -- D < 2^38 but N >= 2^156 -> Tier 3!
        rcases step_bne_true (regions := regions) (Prog.f_408 v2 hpcv2) hpcv2
          (by rw [ht0_v2, getReg_x0]; intro hz; exact h156 (hiff156.mp hz)) (target := 450) (by decide) with ⟨v3, hrv3, hpcv3, hmv3, hfrv3⟩
        have hpres_v3 : PreservesUdKeep s v3 := fun r hr => by
          have h5 : r ≠ .x5 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hfrv3 r, hfrv2_0 r (by simp [h5])]
        rcases htier3 v3 hpcv3 ((hfrv3 .x13).trans ((hfrv2_0 .x13 (by decide)).trans ha3))
          ((hfrv3 .x14).trans ((hfrv2_0 .x14 (by decide)).trans ha4))
          ((hfrv3 .x15).trans ((hfrv2_0 .x15 (by decide)).trans ha5))
          ((hfrv3 .x11).trans ((hfrv2_0 .x11 (by decide)).trans ha1))
          ((hpres_v3 .x3 (by decide)).trans hgp) ((hpres_v3 .x4 (by decide)).trans htp)
          ((hpres_v3 .x1 (by decide)).trans hra) with ⟨sf, hrf, hpcf, hmf, hpack_f, hpres_f⟩
        have h104f : ¬(N < 2 ^ 104) := by omega
        refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrv2_all hrv3) hrf)
          (by dsimp only [N, D] at h64 hD38 h104f h156; simp only [udivBound, alignCyc, alignDigits, h64, hD38, h104f, h156, ↓reduceIte, false_and, and_false]; split_ifs <;> omega),
          hpcf, hmf.trans (hmv3.trans hmv2_0), hpack_f, hpres_v3.trans hpres_f⟩
    · -- D >= 2^38 -> Tier 3!
      rcases step_bne_true (regions := regions) (Prog.f_405 u2 hpcu2) hpcu2
        (by rw [ht0_u2, getReg_x0]; intro hz; exact hD38 (hiffD38.mp hz)) (target := 450) (by decide) with ⟨u3, hru3, hpcu3, hmu3, hfru3⟩
      have hpres_u3 : PreservesUdKeep s u3 := fun r hr => by
        have h5 : r ≠ .x5 := by simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [hfru3 r, hfru2_0 r (by simp [h5])]
      rcases htier3 u3 hpcu3 ((hfru3 .x13).trans ((hfru2_0 .x13 (by decide)).trans ha3))
        ((hfru3 .x14).trans ((hfru2_0 .x14 (by decide)).trans ha4))
        ((hfru3 .x15).trans ((hfru2_0 .x15 (by decide)).trans ha5))
        ((hfru3 .x11).trans ((hfru2_0 .x11 (by decide)).trans ha1))
        ((hpres_u3 .x3 (by decide)).trans hgp) ((hpres_u3 .x4 (by decide)).trans htp)
        ((hpres_u3 .x1 (by decide)).trans hra) with ⟨sf, hrf, hpcf, hmf, hpack_f, hpres_f⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hru2_all hru3) hrf)
        (by dsimp only [N, D] at h64 hD38; simp only [udivBound, alignCyc, alignDigits, h64, hD38, ↓reduceIte, false_and]; split_ifs <;> omega),
        hpcf, hmf.trans (hmu3.trans hmu2_0), hpack_f, hpres_u3.trans hpres_f⟩

/-! ## 7. `i256_div_exact` & `i256_round_div`: Unified Signed & Rounding Division -/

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

private theorem step_sdiv_neg1 (regions : MemoryRegions) (s : State) (w0 w1 w2 w3 : Word)
    (hpc : s.pc = pcOf 623)
    (ha3 : s.getReg .x13 = w0) (ha4 : s.getReg .x14 = w1)
    (ha5 : s.getReg .x15 = w2) (ha1 : s.getReg .x11 = w3) :
    ∃ s', RunsWithin regions Prog.image s s' 11 ∧
      s'.pc = pcOf 634 ∧ s'.mem = s.mem ∧
      BitVec.ofNat 256 (pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11)) =
        -(BitVec.ofNat 256 (pack4 w0 w1 w2 w3)) ∧
      RegsEqExcept s s' [.x5, .x11, .x13, .x14, .x15] := by
  rcases step_xori (regions := regions) (Prog.f_623 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (w0 ^^^ signExtend12 4095#12)
  have hval_1 : s_1.getReg .x13 = w_1 := by rw [hrd_1 (by decide), ha3]
  have h_a4_1 : s_1.getReg .x14 = w1 := by rw [hfr_1 .x14 (by decide), ha4]
  rcases step_xori (regions := regions) (Prog.f_624 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (w1 ^^^ signExtend12 4095#12)
  have hval_2 : s_2.getReg .x14 = w_2 := by rw [hrd_2 (by decide), h_a4_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_a5_2 : s_2.getReg .x15 = w2 := by rw [hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_xori (regions := regions) (Prog.f_625 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w2 ^^^ signExtend12 4095#12)
  have hval_3 : s_3.getReg .x15 = w_3 := by rw [hrd_3 (by decide), h_a5_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a1_3 : s_3.getReg .x11 = w3 := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_xori (regions := regions) (Prog.f_626 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (w3 ^^^ signExtend12 4095#12)
  have hval_4 : s_4.getReg .x11 = w_4 := by rw [hrd_4 (by decide), h_a1_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_a3_4 : s_4.getReg .x13 = w_1 := by rw [hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hval_1]
  rcases step_addi (regions := regions) (Prog.f_627 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (w_1 + signExtend12 1#12)
  have hval_5 : s_5.getReg .x13 = w_5 := by rw [hrd_5 (by decide), h_a3_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  rcases step_sltiu (regions := regions) (Prog.f_628 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (if BitVec.ult w_5 (signExtend12 1#12) then 1#64 else 0#64)
  have hval_6 : s_6.getReg .x5 = w_6 := by rw [hrd_6 (by decide), hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_a4_6 : s_6.getReg .x14 = w_2 := by rw [hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hval_2]
  rcases step_add (regions := regions) (Prog.f_629 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_2 + w_6)
  have hval_7 : s_7.getReg .x14 = w_7 := by rw [hrd_7 (by decide), h_a4_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_t0_7 : s_7.getReg .x5 = w_6 := by rw [hfr_7 .x5 (by decide), hval_6]
  rcases step_sltu (regions := regions) (Prog.f_630 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult w_7 w_6 then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x5 = w_8 := by rw [hrd_8 (by decide), hval_7, h_t0_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_a5_8 : s_8.getReg .x15 = w_3 := by rw [hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_631 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_3 + w_8)
  have hval_9 : s_9.getReg .x15 = w_9 := by rw [hrd_9 (by decide), h_a5_8, hval_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_t0_9 : s_9.getReg .x5 = w_8 := by rw [hfr_9 .x5 (by decide), hval_8]
  rcases step_sltu (regions := regions) (Prog.f_632 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (if BitVec.ult w_9 w_8 then 1#64 else 0#64)
  have hval_10 : s_10.getReg .x5 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t0_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_a1_10 : s_10.getReg .x11 = w_4 := by rw [hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_633 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (w_4 + w_10)
  have hval_11 : s_11.getReg .x11 = w_11 := by rw [hrd_11 (by decide), h_a1_10, hval_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_a3_11 : s_11.getReg .x13 = w_5 := by rw [hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hval_5]
  have h_a4_11 : s_11.getReg .x14 = w_7 := by rw [hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hval_7]
  have h_a5_11 : s_11.getReg .x15 = w_9 := by rw [hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hval_9]
  have hneg : BitVec.ofNat 256 (pack4 (s_11.getReg .x13) (s_11.getReg .x14) (s_11.getReg .x15) (s_11.getReg .x11)) =
      -(BitVec.ofNat 256 (pack4 w0 w1 w2 w3)) := by
    rw [h_a3_11, h_a4_11, h_a5_11, hval_11]
    have hse1 : signExtend12 1#12 = 1#64 := rfl
    have hse_neg1 : signExtend12 4095#12 = signExtend12 (-1#12) := rfl
    have hn := neg4_limbs_exact w0 w1 w2 w3
    dsimp only at hn
    simpa [w_1, w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, w_10, w_11, hse1, hse_neg1] using hn
  refine ⟨s_11, hrun_11, hpc_11, hmem_11, hneg, ?_⟩
  intro reg hreg
  have h5 : reg ≠ .x5 := fun h => hreg (by simp [h])
  have h11 : reg ≠ .x11 := fun h => hreg (by simp [h])
  have h13 : reg ≠ .x13 := fun h => hreg (by simp [h])
  have h14 : reg ≠ .x14 := fun h => hreg (by simp [h])
  have h15 : reg ≠ .x15 := fun h => hreg (by simp [h])
  rw [hfr_11 reg (by simp [h5, h11, h13, h14, h15]), hfr_10 reg (by simp [h5, h11, h13, h14, h15]), hfr_9 reg (by simp [h5, h11, h13, h14, h15]), hfr_8 reg (by simp [h5, h11, h13, h14, h15]), hfr_7 reg (by simp [h5, h11, h13, h14, h15]), hfr_6 reg (by simp [h5, h11, h13, h14, h15]), hfr_5 reg (by simp [h5, h11, h13, h14, h15]), hfr_4 reg (by simp [h5, h11, h13, h14, h15]), hfr_3 reg (by simp [h5, h11, h13, h14, h15]), hfr_2 reg (by simp [h5, h11, h13, h14, h15]), hfr_1 reg (by simp [h5, h11, h13, h14, h15])]

private theorem step_sdiv_neg2 (regions : MemoryRegions) (s : State) (w0 w1 w2 w3 : Word)
    (hpc : s.pc = pcOf 661)
    (ha3 : s.getReg .x13 = w0) (ha4 : s.getReg .x14 = w1)
    (ha5 : s.getReg .x15 = w2) (ha1 : s.getReg .x11 = w3) :
    ∃ s', RunsWithin regions Prog.image s s' 11 ∧
      s'.pc = pcOf 672 ∧ s'.mem = s.mem ∧
      BitVec.ofNat 256 (pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11)) =
        -(BitVec.ofNat 256 (pack4 w0 w1 w2 w3)) ∧
      RegsEqExcept s s' [.x6, .x11, .x13, .x14, .x15] := by
  rcases step_xori (regions := regions) (Prog.f_661 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (w0 ^^^ signExtend12 4095#12)
  have hval_1 : s_1.getReg .x13 = w_1 := by rw [hrd_1 (by decide), ha3]
  have h_a4_1 : s_1.getReg .x14 = w1 := by rw [hfr_1 .x14 (by decide), ha4]
  rcases step_xori (regions := regions) (Prog.f_662 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (w1 ^^^ signExtend12 4095#12)
  have hval_2 : s_2.getReg .x14 = w_2 := by rw [hrd_2 (by decide), h_a4_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_a5_2 : s_2.getReg .x15 = w2 := by rw [hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_xori (regions := regions) (Prog.f_663 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w2 ^^^ signExtend12 4095#12)
  have hval_3 : s_3.getReg .x15 = w_3 := by rw [hrd_3 (by decide), h_a5_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a1_3 : s_3.getReg .x11 = w3 := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_xori (regions := regions) (Prog.f_664 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (w3 ^^^ signExtend12 4095#12)
  have hval_4 : s_4.getReg .x11 = w_4 := by rw [hrd_4 (by decide), h_a1_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_a3_4 : s_4.getReg .x13 = w_1 := by rw [hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hval_1]
  rcases step_addi (regions := regions) (Prog.f_665 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (w_1 + signExtend12 1#12)
  have hval_5 : s_5.getReg .x13 = w_5 := by rw [hrd_5 (by decide), h_a3_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  rcases step_sltiu (regions := regions) (Prog.f_666 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (if BitVec.ult w_5 (signExtend12 1#12) then 1#64 else 0#64)
  have hval_6 : s_6.getReg .x6 = w_6 := by rw [hrd_6 (by decide), hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_a4_6 : s_6.getReg .x14 = w_2 := by rw [hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hval_2]
  rcases step_add (regions := regions) (Prog.f_667 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_2 + w_6)
  have hval_7 : s_7.getReg .x14 = w_7 := by rw [hrd_7 (by decide), h_a4_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_t1_7 : s_7.getReg .x6 = w_6 := by rw [hfr_7 .x6 (by decide), hval_6]
  rcases step_sltu (regions := regions) (Prog.f_668 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult w_7 w_6 then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x6 = w_8 := by rw [hrd_8 (by decide), hval_7, h_t1_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_a5_8 : s_8.getReg .x15 = w_3 := by rw [hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_669 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_3 + w_8)
  have hval_9 : s_9.getReg .x15 = w_9 := by rw [hrd_9 (by decide), h_a5_8, hval_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_t1_9 : s_9.getReg .x6 = w_8 := by rw [hfr_9 .x6 (by decide), hval_8]
  rcases step_sltu (regions := regions) (Prog.f_670 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (if BitVec.ult w_9 w_8 then 1#64 else 0#64)
  have hval_10 : s_10.getReg .x6 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t1_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_a1_10 : s_10.getReg .x11 = w_4 := by rw [hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_671 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (w_4 + w_10)
  have hval_11 : s_11.getReg .x11 = w_11 := by rw [hrd_11 (by decide), h_a1_10, hval_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_a3_11 : s_11.getReg .x13 = w_5 := by rw [hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hval_5]
  have h_a4_11 : s_11.getReg .x14 = w_7 := by rw [hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hval_7]
  have h_a5_11 : s_11.getReg .x15 = w_9 := by rw [hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hval_9]
  have hneg : BitVec.ofNat 256 (pack4 (s_11.getReg .x13) (s_11.getReg .x14) (s_11.getReg .x15) (s_11.getReg .x11)) =
      -(BitVec.ofNat 256 (pack4 w0 w1 w2 w3)) := by
    rw [h_a3_11, h_a4_11, h_a5_11, hval_11]
    have hse1 : signExtend12 1#12 = 1#64 := rfl
    have hse_neg1 : signExtend12 4095#12 = signExtend12 (-1#12) := rfl
    have hn := neg4_limbs_exact w0 w1 w2 w3
    dsimp only at hn
    simpa [w_1, w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, w_10, w_11, hse1, hse_neg1] using hn
  refine ⟨s_11, hrun_11, hpc_11, hmem_11, hneg, ?_⟩
  intro reg hreg
  have h6 : reg ≠ .x6 := fun h => hreg (by simp [h])
  have h11 : reg ≠ .x11 := fun h => hreg (by simp [h])
  have h13 : reg ≠ .x13 := fun h => hreg (by simp [h])
  have h14 : reg ≠ .x14 := fun h => hreg (by simp [h])
  have h15 : reg ≠ .x15 := fun h => hreg (by simp [h])
  rw [hfr_11 reg (by simp [h6, h11, h13, h14, h15]), hfr_10 reg (by simp [h6, h11, h13, h14, h15]), hfr_9 reg (by simp [h6, h11, h13, h14, h15]), hfr_8 reg (by simp [h6, h11, h13, h14, h15]), hfr_7 reg (by simp [h6, h11, h13, h14, h15]), hfr_6 reg (by simp [h6, h11, h13, h14, h15]), hfr_5 reg (by simp [h6, h11, h13, h14, h15]), hfr_4 reg (by simp [h6, h11, h13, h14, h15]), hfr_3 reg (by simp [h6, h11, h13, h14, h15]), hfr_2 reg (by simp [h6, h11, h13, h14, h15]), hfr_1 reg (by simp [h6, h11, h13, h14, h15])]

private theorem round_prep_add_exact (a0 a1 a2 a3 d0 d1 : Word)
    (hbound : pack4 a0 a1 a2 a3 + pack2 d0 d1 < 2 ^ 256) :
    let r0 := a0 + d0
    let c0 := if BitVec.ult r0 d0 then (1#64 : Word) else 0#64
    let s1 := a1 + d1
    let c1a := if BitVec.ult s1 a1 then (1#64 : Word) else 0#64
    let r1 := s1 + c0
    let c1b := if BitVec.ult r1 s1 then (1#64 : Word) else 0#64
    let c1 := c1b + c1a
    let r2 := a2 + c1
    let c2 := if BitVec.ult r2 c1 then (1#64 : Word) else 0#64
    let r3 := a3 + c2
    pack4 r0 r1 r2 r3 = pack4 a0 a1 a2 a3 + pack2 d0 d1 := by
  intro r0 c0 s1 c1a r1 c1b c1 r2 c2 r3
  have ha0 := add_carry_nat a0 d0
  have ha1a := add_carry_nat a1 d1
  have ha1b := add_carry_nat s1 c0
  have ha2 := add_carry_nat a2 c1
  have hult_symm : ∀ a b : Word, (if BitVec.ult (a + b) b then (1#64 : Word) else 0#64).toNat =
      if BitVec.ult (a + b) a then 1 else 0 := fun a b => by
    simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
    have ha := a.isLt; have hb := b.isLt
    by_cases h : a.toNat + b.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt h]; split_ifs <;> simp_all <;> omega
    · have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
      rw [hmod]; split_ifs <;> simp_all <;> omega
  have hc0 : c0.toNat = if BitVec.ult r0 a0 then 1 else 0 := hult_symm a0 d0
  have hc1a : c1a.toNat = if BitVec.ult s1 a1 then 1 else 0 := by dsimp [c1a]; split_ifs <;> rfl
  have hc1b : c1b.toNat = if BitVec.ult r1 s1 then 1 else 0 := by dsimp [c1b]; split_ifs <;> rfl
  have hc1 : c1.toNat = c1b.toNat + c1a.toNat := by
    change (c1b + c1a).toNat = _; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by rw [hc1a, hc1b]; split_ifs <;> omega)]
  have hc2 : c2.toNat = if BitVec.ult r2 a2 then 1 else 0 := hult_symm a2 c1
  have h0 : r0.toNat + 2 ^ 64 * c0.toNat = a0.toNat + d0.toNat := by rw [hc0]; exact ha0
  have h1a : s1.toNat + 2 ^ 64 * c1a.toNat = a1.toNat + d1.toNat := by rw [hc1a]; exact ha1a
  have h1b : r1.toNat + 2 ^ 64 * c1b.toNat = s1.toNat + c0.toNat := by rw [hc1b]; exact ha1b
  have h2 : r2.toNat + 2 ^ 64 * c2.toNat = a2.toNat + c1.toNat := by rw [hc2]; exact ha2
  have hcomb : r0.toNat + 2 ^ 64 * r1.toNat + 2 ^ 128 * r2.toNat + 2 ^ 192 * (a3.toNat + c2.toNat) =
      pack4 a0 a1 a2 a3 + pack2 d0 d1 := by
    unfold pack4 pack2
    have m1a := congrArg (2 ^ 64 * ·) h1a
    have m1b := congrArg (2 ^ 64 * ·) h1b
    have m2 := congrArg (2 ^ 128 * ·) h2
    have m17 := congrArg (2 ^ 128 * ·) hc1
    linarith
  have hr3_lt : a3.toNat + c2.toNat < 2 ^ 64 := by linarith
  have hr3 : r3.toNat = a3.toNat + c2.toNat := by
    change (a3 + c2).toNat = _; rw [BitVec.toNat_add, Nat.mod_eq_of_lt hr3_lt]
  unfold pack4; rw [hr3]; exact hcomb

private theorem step_sdiv_round_prep (regions : MemoryRegions) (s : State) (n0 n1 n2 n3 d0 d1 : Word)
    (hpc : s.pc = pcOf 635)
    (ha3 : s.getReg .x13 = n0) (ha4 : s.getReg .x14 = n1)
    (ha5 : s.getReg .x15 = n2) (ha1 : s.getReg .x11 = n3)
    (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hN_bound : 2 * pack4 n0 n1 n2 n3 + pack2 d0 d1 < 2 ^ 256)
    (hD_bound : pack2 d0 d1 < 2 ^ 127) :
    ∃ s', RunsWithin regions Prog.image s s' 24 ∧
      s'.pc = pcOf 659 ∧ s'.mem = s.mem ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        2 * pack4 n0 n1 n2 n3 + pack2 d0 d1 ∧
      pack2 (s'.getReg .x3) (s'.getReg .x4) = 2 * pack2 d0 d1 ∧
      RegsEqExcept s s' [.x3, .x4, .x5, .x6, .x7, .x11, .x13, .x14, .x15] := by
  rcases step_slli (regions := regions) (Prog.f_635 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (n3 <<< 1)
  have hval_1 : s_1.getReg .x11 = w_1 := by rw [hrd_1 (by decide), ha1]; rfl
  have h_a5_1 : s_1.getReg .x15 = n2 := by rw [hfr_1 .x15 (by decide), ha5]
  rcases step_srli (regions := regions) (Prog.f_636 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (n2 >>> 63)
  have hval_2 : s_2.getReg .x5 = w_2 := by rw [hrd_2 (by decide), h_a5_1]; rfl
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_a1_2 : s_2.getReg .x11 = w_1 := by rw [hfr_2 .x11 (by decide), hval_1]
  rcases step_or (regions := regions) (Prog.f_637 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w_1 ||| w_2)
  have hval_3 : s_3.getReg .x11 = w_3 := by rw [hrd_3 (by decide), h_a1_2, hval_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a5_3 : s_3.getReg .x15 = n2 := by rw [hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), h_a5_1]
  rcases step_slli (regions := regions) (Prog.f_638 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (n2 <<< 1)
  have hval_4 : s_4.getReg .x15 = w_4 := by rw [hrd_4 (by decide), h_a5_3]; rfl
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_a4_4 : s_4.getReg .x14 = n1 := by rw [hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), ha4]
  rcases step_srli (regions := regions) (Prog.f_639 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (n1 >>> 63)
  have hval_5 : s_5.getReg .x5 = w_5 := by rw [hrd_5 (by decide), h_a4_4]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have h_a5_5 : s_5.getReg .x15 = w_4 := by rw [hfr_5 .x15 (by decide), hval_4]
  rcases step_or (regions := regions) (Prog.f_640 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (w_4 ||| w_5)
  have hval_6 : s_6.getReg .x15 = w_6 := by rw [hrd_6 (by decide), h_a5_5, hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_a4_6 : s_6.getReg .x14 = n1 := by rw [hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), h_a4_4]
  rcases step_slli (regions := regions) (Prog.f_641 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (n1 <<< 1)
  have hval_7 : s_7.getReg .x14 = w_7 := by rw [hrd_7 (by decide), h_a4_6]; rfl
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_a3_7 : s_7.getReg .x13 = n0 := by rw [hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  rcases step_srli (regions := regions) (Prog.f_642 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (n0 >>> 63)
  have hval_8 : s_8.getReg .x5 = w_8 := by rw [hrd_8 (by decide), h_a3_7]; rfl
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_a4_8 : s_8.getReg .x14 = w_7 := by rw [hfr_8 .x14 (by decide), hval_7]
  rcases step_or (regions := regions) (Prog.f_643 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_7 ||| w_8)
  have hval_9 : s_9.getReg .x14 = w_9 := by rw [hrd_9 (by decide), h_a4_8, hval_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_a3_9 : s_9.getReg .x13 = n0 := by rw [hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), h_a3_7]
  rcases step_slli (regions := regions) (Prog.f_644 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (n0 <<< 1)
  have hval_10 : s_10.getReg .x13 = w_10 := by rw [hrd_10 (by decide), h_a3_9]; rfl
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_gp_10 : s_10.getReg .x3 = d0 := by rw [hfr_10 .x3 (by decide), hfr_9 .x3 (by decide), hfr_8 .x3 (by decide), hfr_7 .x3 (by decide), hfr_6 .x3 (by decide), hfr_5 .x3 (by decide), hfr_4 .x3 (by decide), hfr_3 .x3 (by decide), hfr_2 .x3 (by decide), hfr_1 .x3 (by decide), hgp]
  rcases step_add (regions := regions) (Prog.f_645 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (w_10 + d0)
  have hval_11 : s_11.getReg .x13 = w_11 := by rw [hrd_11 (by decide), hval_10, h_gp_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_gp_11 : s_11.getReg .x3 = d0 := by rw [hfr_11 .x3 (by decide), h_gp_10]
  rcases step_sltu (regions := regions) (Prog.f_646 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (if BitVec.ult w_11 d0 then 1#64 else 0#64)
  have hval_12 : s_12.getReg .x5 = w_12 := by rw [hrd_12 (by decide), hval_11, h_gp_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have h_a4_12 : s_12.getReg .x14 = w_9 := by rw [hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hval_9]
  have h_tp_12 : s_12.getReg .x4 = d1 := by rw [hfr_12 .x4 (by decide), hfr_11 .x4 (by decide), hfr_10 .x4 (by decide), hfr_9 .x4 (by decide), hfr_8 .x4 (by decide), hfr_7 .x4 (by decide), hfr_6 .x4 (by decide), hfr_5 .x4 (by decide), hfr_4 .x4 (by decide), hfr_3 .x4 (by decide), hfr_2 .x4 (by decide), hfr_1 .x4 (by decide), htp]
  rcases step_add (regions := regions) (Prog.f_647 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (w_9 + d1)
  have hval_13 : s_13.getReg .x6 = w_13 := by rw [hrd_13 (by decide), h_a4_12, h_tp_12]
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have h_a4_13 : s_13.getReg .x14 = w_9 := by rw [hfr_13 .x14 (by decide), h_a4_12]
  rcases step_sltu (regions := regions) (Prog.f_648 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (if BitVec.ult w_13 w_9 then 1#64 else 0#64)
  have hval_14 : s_14.getReg .x7 = w_14 := by rw [hrd_14 (by decide), hval_13, h_a4_13]
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have h_t1_14 : s_14.getReg .x6 = w_13 := by rw [hfr_14 .x6 (by decide), hval_13]
  have h_t0_14 : s_14.getReg .x5 = w_12 := by rw [hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hval_12]
  rcases step_add (regions := regions) (Prog.f_649 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_13 + w_12)
  have hval_15 : s_15.getReg .x14 = w_15 := by rw [hrd_15 (by decide), h_t1_14, h_t0_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have h_t1_15 : s_15.getReg .x6 = w_13 := by rw [hfr_15 .x6 (by decide), h_t1_14]
  rcases step_sltu (regions := regions) (Prog.f_650 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (if BitVec.ult w_15 w_13 then 1#64 else 0#64)
  have hval_16 : s_16.getReg .x5 = w_16 := by rw [hrd_16 (by decide), hval_15, h_t1_15]
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have h_t2_16 : s_16.getReg .x7 = w_14 := by rw [hfr_16 .x7 (by decide), hfr_15 .x7 (by decide), hval_14]
  rcases step_add (regions := regions) (Prog.f_651 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (w_16 + w_14)
  have hval_17 : s_17.getReg .x5 = w_17 := by rw [hrd_17 (by decide), hval_16, h_t2_16]
  have hrun_17 := RunsWithin.thenDo hrun_16 hr_17
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have h_a5_17 : s_17.getReg .x15 = w_6 := by rw [hfr_17 .x15 (by decide), hfr_16 .x15 (by decide), hfr_15 .x15 (by decide), hfr_14 .x15 (by decide), hfr_13 .x15 (by decide), hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hval_6]
  rcases step_add (regions := regions) (Prog.f_652 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_6 + w_17)
  have hval_18 : s_18.getReg .x15 = w_18 := by rw [hrd_18 (by decide), h_a5_17, hval_17]
  have hrun_18 := RunsWithin.thenDo hrun_17 hr_18
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have h_t0_18 : s_18.getReg .x5 = w_17 := by rw [hfr_18 .x5 (by decide), hval_17]
  rcases step_sltu (regions := regions) (Prog.f_653 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  let w_19 : Word := (if BitVec.ult w_18 w_17 then 1#64 else 0#64)
  have hval_19 : s_19.getReg .x5 = w_19 := by rw [hrd_19 (by decide), hval_18, h_t0_18]
  have hrun_19 := RunsWithin.thenDo hrun_18 hr_19
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have h_a1_19 : s_19.getReg .x11 = w_3 := by rw [hfr_19 .x11 (by decide), hfr_18 .x11 (by decide), hfr_17 .x11 (by decide), hfr_16 .x11 (by decide), hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_654 s_19 hpc_19) hpc_19 with ⟨s_20, hr_20, hpc_20, hm_20, hrd_20, hfr_20⟩
  let w_20 : Word := (w_3 + w_19)
  have hval_20 : s_20.getReg .x11 = w_20 := by rw [hrd_20 (by decide), h_a1_19, hval_19]
  have hrun_20 := RunsWithin.thenDo hrun_19 hr_20
  have hmem_20 : s_20.mem = s.mem := hm_20.trans hmem_19
  have h_tp_20 : s_20.getReg .x4 = d1 := by rw [hfr_20 .x4 (by decide), hfr_19 .x4 (by decide), hfr_18 .x4 (by decide), hfr_17 .x4 (by decide), hfr_16 .x4 (by decide), hfr_15 .x4 (by decide), hfr_14 .x4 (by decide), hfr_13 .x4 (by decide), h_tp_12]
  rcases step_slli (regions := regions) (Prog.f_655 s_20 hpc_20) hpc_20 with ⟨s_21, hr_21, hpc_21, hm_21, hrd_21, hfr_21⟩
  let w_21 : Word := (d1 <<< 1)
  have hval_21 : s_21.getReg .x4 = w_21 := by rw [hrd_21 (by decide), h_tp_20]; rfl
  have hrun_21 := RunsWithin.thenDo hrun_20 hr_21
  have hmem_21 : s_21.mem = s.mem := hm_21.trans hmem_20
  have h_gp_21 : s_21.getReg .x3 = d0 := by rw [hfr_21 .x3 (by decide), hfr_20 .x3 (by decide), hfr_19 .x3 (by decide), hfr_18 .x3 (by decide), hfr_17 .x3 (by decide), hfr_16 .x3 (by decide), hfr_15 .x3 (by decide), hfr_14 .x3 (by decide), hfr_13 .x3 (by decide), hfr_12 .x3 (by decide), h_gp_11]
  rcases step_srli (regions := regions) (Prog.f_656 s_21 hpc_21) hpc_21 with ⟨s_22, hr_22, hpc_22, hm_22, hrd_22, hfr_22⟩
  let w_22 : Word := (d0 >>> 63)
  have hval_22 : s_22.getReg .x5 = w_22 := by rw [hrd_22 (by decide), h_gp_21]; rfl
  have hrun_22 := RunsWithin.thenDo hrun_21 hr_22
  have hmem_22 : s_22.mem = s.mem := hm_22.trans hmem_21
  have h_tp_22 : s_22.getReg .x4 = w_21 := by rw [hfr_22 .x4 (by decide), hval_21]
  rcases step_or (regions := regions) (Prog.f_657 s_22 hpc_22) hpc_22 with ⟨s_23, hr_23, hpc_23, hm_23, hrd_23, hfr_23⟩
  let w_23 : Word := (w_21 ||| w_22)
  have hval_23 : s_23.getReg .x4 = w_23 := by rw [hrd_23 (by decide), h_tp_22, hval_22]
  have hrun_23 := RunsWithin.thenDo hrun_22 hr_23
  have hmem_23 : s_23.mem = s.mem := hm_23.trans hmem_22
  have h_gp_23 : s_23.getReg .x3 = d0 := by rw [hfr_23 .x3 (by decide), hfr_22 .x3 (by decide), h_gp_21]
  rcases step_slli (regions := regions) (Prog.f_658 s_23 hpc_23) hpc_23 with ⟨s_24, hr_24, hpc_24, hm_24, hrd_24, hfr_24⟩
  let w_24 : Word := (d0 <<< 1)
  have hval_24 : s_24.getReg .x3 = w_24 := by rw [hrd_24 (by decide), h_gp_23]; rfl
  have hrun_24 := RunsWithin.thenDo hrun_23 hr_24
  have hmem_24 : s_24.mem = s.mem := hm_24.trans hmem_23
  have h_a3_24 : s_24.getReg .x13 = w_11 := by rw [hfr_24 .x13 (by decide), hfr_23 .x13 (by decide), hfr_22 .x13 (by decide), hfr_21 .x13 (by decide), hfr_20 .x13 (by decide), hfr_19 .x13 (by decide), hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hval_11]
  have h_a4_24 : s_24.getReg .x14 = w_15 := by rw [hfr_24 .x14 (by decide), hfr_23 .x14 (by decide), hfr_22 .x14 (by decide), hfr_21 .x14 (by decide), hfr_20 .x14 (by decide), hfr_19 .x14 (by decide), hfr_18 .x14 (by decide), hfr_17 .x14 (by decide), hfr_16 .x14 (by decide), hval_15]
  have h_a5_24 : s_24.getReg .x15 = w_18 := by rw [hfr_24 .x15 (by decide), hfr_23 .x15 (by decide), hfr_22 .x15 (by decide), hfr_21 .x15 (by decide), hfr_20 .x15 (by decide), hfr_19 .x15 (by decide), hval_18]
  have h_a1_24 : s_24.getReg .x11 = w_20 := by rw [hfr_24 .x11 (by decide), hfr_23 .x11 (by decide), hfr_22 .x11 (by decide), hfr_21 .x11 (by decide), hval_20]
  have h_tp_24 : s_24.getReg .x4 = w_23 := by rw [hfr_24 .x4 (by decide), hval_23]
  have h2N : pack4 w_10 w_9 w_6 w_3 = 2 * pack4 n0 n1 n2 n3 := by
    have hsh := pack4_shl_k n0 n1 n2 n3 0#64 1 (by omega) (by omega) (by decide)
    dsimp only at hsh
    rw [show 64 - 1 = 63 by rfl] at hsh
    change pack4 (n0 <<< 1) ((n1 <<< 1) ||| (n0 >>> 63)) ((n2 <<< 1) ||| (n1 >>> 63)) ((n3 <<< 1) ||| (n2 >>> 63)) = _
    rw [show (n0 <<< 1) = (n0 <<< 1) ||| 0#64 from BitVec.or_zero.symm, hsh, show (0#64 : Word).toNat = 0 by rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; ring
  have hadd : pack4 (s_24.getReg .x13) (s_24.getReg .x14) (s_24.getReg .x15) (s_24.getReg .x11) =
      2 * pack4 n0 n1 n2 n3 + pack2 d0 d1 := by
    rw [h_a3_24, h_a4_24, h_a5_24, h_a1_24]
    rw [← h2N]; exact round_prep_add_exact w_10 w_9 w_6 w_3 d0 d1 (by rw [h2N]; exact hN_bound)
  have h2D : pack2 (s_24.getReg .x3) (s_24.getReg .x4) = 2 * pack2 d0 d1 := by
    rw [hval_24, h_tp_24]
    unfold pack2 at hD_bound ⊢
    have hd0 := d0.isLt; have hd1 := d1.isLt
    have hd1_63 : d1.toNat < 2 ^ 63 := by omega
    have hlo : (d0 <<< 1).toNat = (d0.toNat * 2) % 2 ^ 64 := by
      have h := shl_or_toNat d0 0#64 1 (by omega) (by decide)
      rw [BitVec.or_zero, show (0#64 : Word).toNat = 0 by rfl, Nat.add_zero] at h; simpa using h
    have hhi : ((d1 <<< 1) ||| (d0 >>> 63)).toNat = d1.toNat * 2 + d0.toNat / 2 ^ 63 := by
      have hor := shl_or_toNat d1 (d0 >>> 63) 1 (by omega) (by rw [srli_toNat]; omega)
      rw [hor, srli_toNat, Nat.mod_eq_of_lt (by omega)]; ring
    have hdec : (d0.toNat * 2) % 2 ^ 64 + 2 ^ 64 * (d0.toNat / 2 ^ 63) = 2 * d0.toNat := by
      have hdiv : (d0.toNat * 2) / 2 ^ 64 = d0.toNat / 2 ^ 63 := by
        rw [show (2 ^ 64 : Nat) = 2 ^ 63 * 2 by decide, Nat.mul_div_mul_right _ _ (by decide)]
      rw [← hdiv, Nat.mod_add_div]; omega
    change (d0 <<< 1).toNat + 2 ^ 64 * ((d1 <<< 1) ||| (d0 >>> 63)).toNat = _
    rw [hlo, hhi]; omega
  refine ⟨s_24, hrun_24, hpc_24, hmem_24, hadd, h2D, ?_⟩
  intro reg hreg
  have h3 : reg ≠ .x3 := fun h => hreg (by simp [h])
  have h4 : reg ≠ .x4 := fun h => hreg (by simp [h])
  have h5 : reg ≠ .x5 := fun h => hreg (by simp [h])
  have h6 : reg ≠ .x6 := fun h => hreg (by simp [h])
  have h7 : reg ≠ .x7 := fun h => hreg (by simp [h])
  have h11 : reg ≠ .x11 := fun h => hreg (by simp [h])
  have h13 : reg ≠ .x13 := fun h => hreg (by simp [h])
  have h14 : reg ≠ .x14 := fun h => hreg (by simp [h])
  have h15 : reg ≠ .x15 := fun h => hreg (by simp [h])
  rw [hfr_24 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_23 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_22 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_21 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_20 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_19 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_18 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_17 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_16 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_15 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_14 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_13 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_12 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_11 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_10 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_9 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_8 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_7 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_6 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_5 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_4 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_3 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_2 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15]), hfr_1 reg (by simp [h3, h4, h5, h6, h7, h11, h13, h14, h15])]

private theorem spec_i256_sdiv_core (regions : MemoryRegions) (s : State)
    (dst x y retIdx : Nat) (isRound : Bool)
    (hpc : s.pc = pcOf 614)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (ht6 : s.getReg .x31 = if isRound then 1#64 else 0#64)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hy_pos : 1 ≤ read256Int s y)
    (hy_lt : read256Int s y < if isRound then 2 ^ 127 else 2 ^ 128)
    (hN_bound : (if isRound then 2 * (read256Int s x).natAbs + (read256Int s y).toNat else (read256Int s x).natAbs) < 2 ^ 248) :
    let q_val : Int := if isRound then roundDivSym (read256Int s x) (read256Int s y)
                       else Int.tdiv (read256Int s x) (read256Int s y)
    let N_eff : Nat := if isRound then 2 * (read256Int s x).natAbs + (read256Int s y).toNat
                       else (read256Int s x).natAbs
    let D_eff : Nat := if isRound then 2 * (read256Int s y).toNat else (read256Int s y).toNat
    ∃ s', RunsWithin regions Prog.image s s' (udivBound N_eff D_eff + (if isRound then 68 else 44)) ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = q_val ∧
      s'.getReg .x10 = BitVec.ofInt 64 q_val ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesS09 s s' := by
  intro q_val N_eff D_eff
  have hdst_lt := hdst.hlt
  let x0 := s.getMem (BitVec.ofNat 64 x)
  let x1 := s.getMem (BitVec.ofNat 64 (x + 8))
  let x2 := s.getMem (BitVec.ofNat 64 (x + 16))
  let x3 := s.getMem (BitVec.ofNat 64 (x + 24))
  let y0 := s.getMem (BitVec.ofNat 64 y)
  let y1 := s.getMem (BitVec.ofNat 64 (y + 8))
  rcases step_addi (regions := regions) (Prog.f_614 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ha1_1 : s1.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_615 s1 hpc1) hpc1 (by rw [ha1_1, bv64_add_zero]; exact hx.acc0.1) (by rw [ha1_1, bv64_add_zero]; exact hx.acc0.2 false) with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ha1_2 : s2.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr2 .x11 (by decide), ha1_1]
  rcases step_ld (Prog.f_616 s2 hpc2) hpc2 (by rw [ha1_2, bv64_add_off x 8 _ rfl]; exact hx.acc8.1) (by rw [ha1_2, bv64_add_off x 8 _ rfl]; exact hx.acc8.2 false) with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ha1_3 : s3.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr3 .x11 (by decide), ha1_2]
  rcases step_ld (Prog.f_617 s3 hpc3) hpc3 (by rw [ha1_3, bv64_add_off x 16 _ rfl]; exact hx.acc16.1) (by rw [ha1_3, bv64_add_off x 16 _ rfl]; exact hx.acc16.2 false) with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ha1_4 : s4.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr4 .x11 (by decide), ha1_3]
  rcases step_ld (Prog.f_618 s4 hpc4) hpc4 (by rw [ha1_4, bv64_add_off x 24 _ rfl]; exact hx.acc24.1) (by rw [ha1_4, bv64_add_off x 24 _ rfl]; exact hx.acc24.2 false) with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have ha2_5 : s5.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr5 .x12 (by decide), hfr4 .x12 (by decide), hfr3 .x12 (by decide), hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_619 s5 hpc5) hpc5 (by rw [ha2_5, bv64_add_zero]; exact hy.acc0.1) (by rw [ha2_5, bv64_add_zero]; exact hy.acc0.2 false) with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have ha2_6 : s6.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr6 .x12 (by decide), ha2_5]
  rcases step_ld (Prog.f_620 s6 hpc6) hpc6 (by rw [ha2_6, bv64_add_off y 8 _ rfl]; exact hy.acc8.1) (by rw [ha2_6, bv64_add_off y 8 _ rfl]; exact hy.acc8.2 false) with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  rcases step_slt (regions := regions) (Prog.f_621 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  have hm8' : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hrun8 : RunsWithin regions Prog.image s s8 8 := (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8)
  have hp8 : PreservesS09 s s8 :=
    ((((((((PreservesS09.refl s).step hfr1 (by decide)).step hfr2 (by decide)).step hfr3 (by decide)).step hfr4 (by decide)).step hfr5 (by decide)).step hfr6 (by decide)).step hfr7 (by decide)).step hfr8 (by decide)
  have hs11_8 : s8.getReg .x27 = pcOf retIdx := by
    rw [hfr8 .x27 (by decide), hfr7 .x27 (by decide), hfr6 .x27 (by decide), hfr5 .x27 (by decide), hfr4 .x27 (by decide), hfr3 .x27 (by decide), hfr2 .x27 (by decide), hrd1 (by decide), hra, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have ha0_8 : s8.getReg .x10 = BitVec.ofNat 64 dst := by
    rw [hfr8 .x10 (by decide), hfr7 .x10 (by decide), hfr6 .x10 (by decide), hfr5 .x10 (by decide), hfr4 .x10 (by decide), hfr3 .x10 (by decide), hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0]
  have ht6_8 : s8.getReg .x31 = if isRound then 1#64 else 0#64 := by
    rw [hfr8 .x31 (by decide), hfr7 .x31 (by decide), hfr6 .x31 (by decide), hfr5 .x31 (by decide), hfr4 .x31 (by decide), hfr3 .x31 (by decide), hfr2 .x31 (by decide), hfr1 .x31 (by decide), ht6]
  have ha3_8 : s8.getReg .x13 = x0 := by
    rw [hfr8 .x13 (by decide), hfr7 .x13 (by decide), hfr6 .x13 (by decide), hfr5 .x13 (by decide), hfr4 .x13 (by decide), hfr3 .x13 (by decide)]
    rw [ha1_1, bv64_add_zero] at hrd2; rw [hrd2 (by decide), getMem_of_mem_eq hm1]
  have ha4_8 : s8.getReg .x14 = x1 := by
    rw [hfr8 .x14 (by decide), hfr7 .x14 (by decide), hfr6 .x14 (by decide), hfr5 .x14 (by decide), hfr4 .x14 (by decide)]
    rw [ha1_2, bv64_add_off x 8 _ rfl] at hrd3; rw [hrd3 (by decide), getMem_of_mem_eq (hm2.trans hm1)]
  have ha5_8 : s8.getReg .x15 = x2 := by
    rw [hfr8 .x15 (by decide), hfr7 .x15 (by decide), hfr6 .x15 (by decide), hfr5 .x15 (by decide)]
    rw [ha1_3, bv64_add_off x 16 _ rfl] at hrd4; rw [hrd4 (by decide), getMem_of_mem_eq (hm3.trans (hm2.trans hm1))]
  have ha1_8 : s8.getReg .x11 = x3 := by
    rw [hfr8 .x11 (by decide), hfr7 .x11 (by decide), hfr6 .x11 (by decide)]
    rw [ha1_4, bv64_add_off x 24 _ rfl] at hrd5; rw [hrd5 (by decide), getMem_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1)))]
  have hgp_8 : s8.getReg .x3 = y0 := by
    rw [hfr8 .x3 (by decide), hfr7 .x3 (by decide)]
    rw [ha2_5, bv64_add_zero] at hrd6; rw [hrd6 (by decide), getMem_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))]
  have htp_8 : s8.getReg .x4 = y1 := by
    rw [hfr8 .x4 (by decide)]
    rw [ha2_6, bv64_add_off y 8 _ rfl] at hrd7; rw [hrd7 (by decide), getMem_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))]
  have hy_pack : pack2 y0 y1 = (read256Int s y).toNat := by
    have hy_nat : read256Nat s y < 2 ^ 128 := by
      unfold read256Int at hy_pos hy_lt
      rw [BitVec.toInt_eq_toNat_cond, read256Bv_toNat] at hy_pos hy_lt
      have hlt256 := read256Nat_lt s y
      split_ifs at hy_pos hy_lt <;> omega
    have hy_int : read256Int s y = (read256Nat s y : Int) := by
      unfold read256Int; rw [BitVec.toInt_eq_toNat_cond, read256Bv_toNat]
      rw [if_pos (by omega)]
    unfold read256Nat at hy_nat hy_int
    have hy2z : (s.getMem (BitVec.ofNat 64 (y + 16))).toNat = 0 := by omega
    have hy3z : (s.getMem (BitVec.ofNat 64 (y + 24))).toNat = 0 := by omega
    unfold pack2; dsimp [y0, y1]; omega
  have hx_sgn_iff : BitVec.slt x3 0#64 = true ↔ read256Int s x < 0 := by
    unfold read256Int read256Bv read256Nat
    have hp := pack4_lt x0 x1 x2 x3
    have hx0 := x0.isLt; have hx1 := x1.isLt; have hx2 := x2.isLt; have hx3 := x3.isLt
    change BitVec.slt x3 0#64 = true ↔ (BitVec.ofNat 256 (pack4 x0 x1 x2 x3)).toInt < 0
    rw [BitVec.slt, BitVec.toInt_eq_toNat_cond, show (0#64 : Word).toInt = 0 from rfl,
        BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]
    unfold pack4; simp only [decide_eq_true_eq]; split_ifs <;> omega
  have hs10_8 : s8.getReg .x26 = if read256Int s x < 0 then 1#64 else 0#64 := by
    rw [hrd8 (by decide), hfr7 .x11 (by decide), hfr6 .x11 (by decide)]
    have : s5.getReg .x11 = x3 := by rw [ha1_4, bv64_add_off x 24 _ rfl] at hrd5; rw [hrd5 (by decide), getMem_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1)))]
    rw [this, getReg_x0]; by_cases hneg : read256Int s x < 0
    · rw [if_pos hneg, if_pos (hx_sgn_iff.mpr hneg)]
    · rw [if_neg hneg, if_neg (fun h => hneg (hx_sgn_iff.mp h))]
  have habs_phase : ∃ sa, RunsWithin regions Prog.image s8 sa 12 ∧
      sa.pc = pcOf 634 ∧ sa.mem = s.mem ∧
      pack4 (sa.getReg .x13) (sa.getReg .x14) (sa.getReg .x15) (sa.getReg .x11) = (read256Int s x).natAbs ∧
      sa.getReg .x3 = y0 ∧ sa.getReg .x4 = y1 ∧
      sa.getReg .x10 = BitVec.ofNat 64 dst ∧
      sa.getReg .x26 = (if read256Int s x < 0 then 1#64 else 0#64) ∧
      sa.getReg .x27 = pcOf retIdx ∧
      sa.getReg .x31 = (if isRound then 1#64 else 0#64) ∧
      PreservesS09 s sa := by
    have hx_abs_lt : (read256Int s x).natAbs < 2 ^ 248 := by cases isRound <;> simp only [Bool.false_eq_true, ↓reduceIte] at hN_bound <;> omega
    by_cases hneg : read256Int s x < 0
    · rcases step_beq_false (regions := regions) (Prog.f_622 s8 hpc8) hpc8 (by rw [hs10_8, if_pos hneg, getReg_x0]; decide) with ⟨sa0, hra0, hpca0, hma0, hfra0⟩
      rcases step_sdiv_neg1 regions sa0 x0 x1 x2 x3 hpca0 ((hfra0 .x13).trans ha3_8) ((hfra0 .x14).trans ha4_8) ((hfra0 .x15).trans ha5_8) ((hfra0 .x11).trans ha1_8)
        with ⟨sa1, hra1, hpca1, hma1, hneg1, hfra1⟩
      have hpack_abs : pack4 (sa1.getReg .x13) (sa1.getReg .x14) (sa1.getReg .x15) (sa1.getReg .x11) = (read256Int s x).natAbs := by
        have h1 := congrArg BitVec.toNat hneg1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pack4_lt _ _ _ _), BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pack4_lt x0 x1 x2 x3)] at h1
        have hrx : read256Int s x = (pack4 x0 x1 x2 x3 : Int) - 2 ^ 256 := by
          unfold read256Int read256Bv read256Nat at hneg ⊢
          change (BitVec.ofNat 256 (pack4 x0 x1 x2 x3)).toInt < 0 at hneg
          change (BitVec.ofNat 256 (pack4 x0 x1 x2 x3)).toInt = _
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pack4_lt x0 x1 x2 x3)] at hneg ⊢
          split_ifs at hneg ⊢ <;> omega
        have hlt_x := pack4_lt x0 x1 x2 x3
        have hnz : pack4 x0 x1 x2 x3 ≠ 0 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega), hrx]; omega
      refine ⟨sa1, RunsWithin.thenDo hra0 hra1, hpca1, hma1.trans (hma0.trans hm8'), hpack_abs,
        by rw [hfra1 .x3 (by decide), hfra0 .x3, hgp_8],
        by rw [hfra1 .x4 (by decide), hfra0 .x4, htp_8],
        by rw [hfra1 .x10 (by decide), hfra0 .x10, ha0_8],
        by rw [hfra1 .x26 (by decide), hfra0 .x26, hs10_8],
        by rw [hfra1 .x27 (by decide), hfra0 .x27, hs11_8],
        by rw [hfra1 .x31 (by decide), hfra0 .x31, ht6_8],
        fun r hr => by
          have hnr : r ∉ ([.x5, .x11, .x13, .x14, .x15] : List Reg) := by
            simp only [S09Regs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hfra1 r hnr, hfra0 r, hp8 r hr]⟩
    · rcases step_beq_true (regions := regions) (Prog.f_622 s8 hpc8) hpc8 (by rw [hs10_8, if_neg hneg, getReg_x0]) (target := 634) (by decide) with ⟨sa1, hra1, hpca1, hma1, hfra1⟩
      have hpack_abs : pack4 (sa1.getReg .x13) (sa1.getReg .x14) (sa1.getReg .x15) (sa1.getReg .x11) = (read256Int s x).natAbs := by
        rw [hfra1 .x13, hfra1 .x14, hfra1 .x15, hfra1 .x11, ha3_8, ha4_8, ha5_8, ha1_8]
        unfold read256Int read256Bv read256Nat at hneg ⊢
        change ¬((BitVec.ofNat 256 (pack4 x0 x1 x2 x3)).toInt < 0) at hneg
        change pack4 x0 x1 x2 x3 = (BitVec.ofNat 256 (pack4 x0 x1 x2 x3)).toInt.natAbs
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pack4_lt x0 x1 x2 x3)] at hneg ⊢
        split_ifs at hneg ⊢
        · exact (Int.natAbs_natCast _).symm
        · have := pack4_lt x0 x1 x2 x3; omega
      exact ⟨sa1, RunsWithin.mono hra1 (by omega), hpca1, hma1.trans hm8', hpack_abs,
        (hfra1 .x3).trans hgp_8, (hfra1 .x4).trans htp_8, (hfra1 .x10).trans ha0_8,
        (hfra1 .x26).trans hs10_8, (hfra1 .x27).trans hs11_8, (hfra1 .x31).trans ht6_8,
        hp8.of_all hfra1⟩
  rcases habs_phase with ⟨sa, hra_p, hpca, hma, hpack_sa, hgp_sa, htp_sa, ha0_sa, hs10_sa, hs11_sa, ht6_sa, hpsa⟩
  have hprep_phase : ∃ sc, RunsWithin regions Prog.image sa sc (if isRound then 25 else 1) ∧
      sc.pc = pcOf 659 ∧ sc.mem = s.mem ∧
      pack4 (sc.getReg .x13) (sc.getReg .x14) (sc.getReg .x15) (sc.getReg .x11) = N_eff ∧
      pack2 (sc.getReg .x3) (sc.getReg .x4) = (if isRound then 2 * (read256Int s y).toNat else (read256Int s y).toNat) ∧
      sc.getReg .x10 = BitVec.ofNat 64 dst ∧
      sc.getReg .x26 = (if read256Int s x < 0 then 1#64 else 0#64) ∧
      sc.getReg .x27 = pcOf retIdx ∧
      PreservesS09 s sc := by
    cases isRound with
    | false =>
      rcases step_beq_true (regions := regions) (Prog.f_634 sa hpca) hpca (by rw [ht6_sa, getReg_x0]; rfl) (target := 659) (by decide) with ⟨sc, hrc, hpcc, hmc, hfrc⟩
      exact ⟨sc, hrc, hpcc, hmc.trans hma,
        by rw [hfrc .x13, hfrc .x14, hfrc .x15, hfrc .x11]; exact hpack_sa,
        by rw [hfrc .x3, hfrc .x4, hgp_sa, htp_sa]; exact hy_pack,
        (hfrc .x10).trans ha0_sa, (hfrc .x26).trans hs10_sa, (hfrc .x27).trans hs11_sa, hpsa.of_all hfrc⟩
    | true =>
      rcases step_beq_false (regions := regions) (Prog.f_634 sa hpca) hpca (by rw [ht6_sa, getReg_x0]; decide) with ⟨sc0, hrc0, hpcc0, hmc0, hfrc0⟩
      rcases step_sdiv_round_prep regions sc0 (sa.getReg .x13) (sa.getReg .x14) (sa.getReg .x15) (sa.getReg .x11) y0 y1 hpcc0
        (hfrc0 .x13) (hfrc0 .x14) (hfrc0 .x15) (hfrc0 .x11) ((hfrc0 .x3).trans hgp_sa) ((hfrc0 .x4).trans htp_sa)
        (by rw [hpack_sa, hy_pack]; simp only [↓reduceIte] at hN_bound; omega)
        (by rw [hy_pack]; simp only [↓reduceIte] at hy_lt; omega)
        with ⟨sc, hrc1, hpcc, hmc1, hpack_sc, hD_sc, hfrc1⟩
      refine ⟨sc, RunsWithin.mono (RunsWithin.thenDo hrc0 hrc1) (by simp), hpcc, hmc1.trans (hmc0.trans hma),
        by rw [hpack_sc, hpack_sa, hy_pack]; rfl, by rw [hD_sc, hy_pack]; rfl,
        by rw [hfrc1 .x10 (by decide), hfrc0 .x10, ha0_sa],
        by rw [hfrc1 .x26 (by decide), hfrc0 .x26, hs10_sa],
        by rw [hfrc1 .x27 (by decide), hfrc0 .x27, hs11_sa],
        fun r hr => by
          have hnr : r ∉ ([.x3, .x4, .x5, .x6, .x7, .x11, .x13, .x14, .x15] : List Reg) := by
            simp only [S09Regs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hfrc1 r hnr, hfrc0 r, hpsa r hr]⟩
  rcases hprep_phase with ⟨sc, hr_prep, hpcc, hmc, hpack_sc, hD_sc, ha0_sc, hs10_sc, hs11_sc, hpsc⟩
  rcases step_jal (regions := regions) (Prog.f_659 sc hpcc) hpcc (target := 397) (by decide) with ⟨su0, hru0, hpcu0, hmu0, hrdu0, hfru0⟩
  have hD_pos : 1 ≤ pack2 (su0.getReg .x3) (su0.getReg .x4) := by
    rw [hfru0 .x3 (by decide), hfru0 .x4 (by decide), hD_sc]; split_ifs <;> omega
  have hpack_su0 : pack4 (su0.getReg .x13) (su0.getReg .x14) (su0.getReg .x15) (su0.getReg .x11) = N_eff := by
    rw [hfru0 .x13 (by decide), hfru0 .x14 (by decide), hfru0 .x15 (by decide), hfru0 .x11 (by decide)]; exact hpack_sc
  rcases spec_udiv248_r31 regions su0 (su0.getReg .x13) (su0.getReg .x14) (su0.getReg .x15) (su0.getReg .x11)
    (su0.getReg .x3) (su0.getReg .x4) 660 hpcu0 rfl rfl rfl rfl rfl rfl (hrdu0 (by decide)) (by decide)
    (by rw [hpack_su0]; exact hN_bound) hD_pos
    with ⟨su1, hru1, hpcu1, hmu1, hQ_su1, hpres_u1⟩
  rw [hpack_su0] at hru1 hQ_su1
  have hD_su0 : pack2 (su0.getReg .x3) (su0.getReg .x4) = if isRound then 2 * (read256Int s y).toNat else (read256Int s y).toNat := by
    rw [hfru0 .x3 (by decide), hfru0 .x4 (by decide)]; exact hD_sc
  rw [hD_su0] at hru1 hQ_su1
  have hq_nat_abs : pack4 (su1.getReg .x13) (su1.getReg .x14) (su1.getReg .x15) (su1.getReg .x11) = q_val.natAbs ∧
      q_val.natAbs < 2 ^ 248 ∧ (read256Int s x < 0 → q_val = -(q_val.natAbs : Int)) ∧
      (¬(read256Int s x < 0) → q_val = (q_val.natAbs : Int)) := by
    have hD_eq : ((read256Int s y).toNat : Int) = read256Int s y := Int.toNat_of_nonneg (by omega)
    have hq_lt : N_eff / (if isRound then 2 * (read256Int s y).toNat else (read256Int s y).toNat) < 2 ^ 248 :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hN_bound
    cases isRound with
    | false =>
      have hq_val_eq : q_val = Int.tdiv (read256Int s x) (read256Int s y) := rfl
      have hN_eff_eq : N_eff = (read256Int s x).natAbs := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hN_eff_eq] at hQ_su1 hq_lt
      have htdiv_abs : (Int.tdiv (read256Int s x) (read256Int s y)).natAbs = (read256Int s x).natAbs / (read256Int s y).toNat := by
        rw [Int.natAbs_tdiv, show (read256Int s y).natAbs = (read256Int s y).toNat by omega]; rfl
      rw [hq_val_eq]
      refine ⟨by rw [hQ_su1, htdiv_abs], by rw [htdiv_abs]; exact hq_lt, ?_, ?_⟩
      · intro hneg
        have h1 : Int.tdiv (read256Int s x) (read256Int s y) = -Int.tdiv (-(read256Int s x)) (read256Int s y) := by
          rw [Int.neg_tdiv, neg_neg]
        have h2 : 0 ≤ Int.tdiv (-(read256Int s x)) (read256Int s y) := Int.tdiv_nonneg (by omega) (by omega)
        omega
      · intro hnn
        have hge : 0 ≤ Int.tdiv (read256Int s x) (read256Int s y) := Int.tdiv_nonneg (by omega) (by omega)
        omega
    | true =>
      have hq_val_eq : q_val = roundDivSym (read256Int s x) (read256Int s y) := rfl
      have hN_eff_eq : N_eff = 2 * (read256Int s x).natAbs + (read256Int s y).toNat := rfl
      have hy_na : (read256Int s y).natAbs = (read256Int s y).toNat := by omega
      simp only [↓reduceIte, hN_eff_eq] at hQ_su1 hq_lt
      rw [hq_val_eq]; unfold roundDivSym; rw [hy_na]
      set qn := (2 * (read256Int s x).natAbs + (read256Int s y).toNat) / (2 * (read256Int s y).toNat)
      by_cases hneg : read256Int s x < 0
      · rw [if_neg (by omega : ¬(0 ≤ read256Int s x))]
        refine ⟨by rw [hQ_su1, Int.natAbs_neg, Int.natAbs_natCast], by rw [Int.natAbs_neg, Int.natAbs_natCast]; exact hq_lt,
          fun _ => by rw [Int.natAbs_neg, Int.natAbs_natCast], fun h => absurd hneg h⟩
      · rw [if_pos (by omega : 0 ≤ read256Int s x)]
        refine ⟨by rw [hQ_su1, Int.natAbs_natCast], by rw [Int.natAbs_natCast]; exact hq_lt,
          fun h => absurd h hneg, fun _ => by rw [Int.natAbs_natCast]⟩
  have hneg_phase : ∃ sn, RunsWithin regions Prog.image su1 sn 12 ∧
      sn.pc = pcOf 672 ∧ sn.mem = s.mem ∧
      BitVec.ofNat 256 (pack4 (sn.getReg .x13) (sn.getReg .x14) (sn.getReg .x15) (sn.getReg .x11)) = BitVec.ofInt 256 q_val ∧
      sn.getReg .x10 = BitVec.ofNat 64 dst ∧
      sn.getReg .x27 = pcOf retIdx ∧
      PreservesS09 s sn := by
    have ha0_u1 : su1.getReg .x10 = BitVec.ofNat 64 dst := (hpres_u1 .x10 (by decide)).trans ((hfru0 .x10 (by decide)).trans ha0_sc)
    have hs10_u1 : su1.getReg .x26 = if read256Int s x < 0 then 1#64 else 0#64 := (hpres_u1 .x26 (by decide)).trans ((hfru0 .x26 (by decide)).trans hs10_sc)
    have hs11_u1 : su1.getReg .x27 = pcOf retIdx := (hpres_u1 .x27 (by decide)).trans ((hfru0 .x27 (by decide)).trans hs11_sc)
    have hpsu1 : PreservesS09 s su1 := (hpsc.step hfru0 (by decide)).trans hpres_u1.cs.s09
    have hmu1' : su1.mem = s.mem := hmu1.trans (hmu0.trans hmc)
    by_cases hneg : read256Int s x < 0
    · rcases step_beq_false (regions := regions) (Prog.f_660 su1 hpcu1) hpcu1 (by rw [hs10_u1, if_pos hneg, getReg_x0]; decide) with ⟨sn0, hrn0, hpcn0, hmn0, hfrn0⟩
      rcases step_sdiv_neg2 regions sn0 (su1.getReg .x13) (su1.getReg .x14) (su1.getReg .x15) (su1.getReg .x11) hpcn0
        (hfrn0 .x13) (hfrn0 .x14) (hfrn0 .x15) (hfrn0 .x11) with ⟨sn1, hrn1, hpcn1, hmn1, hneg2, hfrn1⟩
      have hbv_eq : BitVec.ofNat 256 (pack4 (sn1.getReg .x13) (sn1.getReg .x14) (sn1.getReg .x15) (sn1.getReg .x11)) = BitVec.ofInt 256 q_val := by
        rw [hneg2, hq_nat_abs.1]
        conv_rhs => rw [hq_nat_abs.2.2.1 hneg]
        rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
      refine ⟨sn1, RunsWithin.thenDo hrn0 hrn1, hpcn1, hmn1.trans (hmn0.trans hmu1'), hbv_eq,
        by rw [hfrn1 .x10 (by decide), hfrn0 .x10, ha0_u1],
        by rw [hfrn1 .x27 (by decide), hfrn0 .x27, hs11_u1],
        fun r hr => by
          have hnr : r ∉ ([.x6, .x11, .x13, .x14, .x15] : List Reg) := by
            simp only [S09Regs, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hfrn1 r hnr, hfrn0 r, hpsu1 r hr]⟩
    · rcases step_beq_true (regions := regions) (Prog.f_660 su1 hpcu1) hpcu1 (by rw [hs10_u1, if_neg hneg, getReg_x0]) (target := 672) (by decide) with ⟨sn1, hrn1, hpcn1, hmn1, hfrn1⟩
      have hbv_eq : BitVec.ofNat 256 (pack4 (sn1.getReg .x13) (sn1.getReg .x14) (sn1.getReg .x15) (sn1.getReg .x11)) = BitVec.ofInt 256 q_val := by
        rw [hfrn1 .x13, hfrn1 .x14, hfrn1 .x15, hfrn1 .x11, hq_nat_abs.1]
        conv_rhs => rw [hq_nat_abs.2.2.2 hneg]
        rw [BitVec.ofInt_natCast]
      exact ⟨sn1, RunsWithin.mono hrn1 (by omega), hpcn1, hmn1.trans hmu1', hbv_eq, (hfrn1 .x10).trans ha0_u1, (hfrn1 .x27).trans hs11_u1, hpsu1.of_all hfrn1⟩
  rcases hneg_phase with ⟨sn, hr_neg, hpcn, hmn, hbv_sn, ha0_sn, hs11_sn, hpsn⟩
  rcases step_sd (Prog.f_672 sn hpcn) hpcn (by rw [ha0_sn, bv64_add_zero]; exact hdst.acc0.1) (by rw [ha0_sn, bv64_add_zero]; exact hdst.acc0.2 true) with ⟨st1, hrst1, hpcst1, hmst1, hmost1, hfrst1⟩
  rcases step_sd (Prog.f_673 st1 hpcst1) hpcst1 (by rw [hfrst1 .x10, ha0_sn, bv64_add_off dst 8 _ rfl]; exact hdst.acc8.1) (by rw [hfrst1 .x10, ha0_sn, bv64_add_off dst 8 _ rfl]; exact hdst.acc8.2 true) with ⟨st2, hrst2, hpcst2, hmst2, hmost2, hfrst2⟩
  rcases step_sd (Prog.f_674 st2 hpcst2) hpcst2 (by rw [hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 16 _ rfl]; exact hdst.acc16.1) (by rw [hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 16 _ rfl]; exact hdst.acc16.2 true) with ⟨st3, hrst3, hpcst3, hmst3, hmost3, hfrst3⟩
  rcases step_sd (Prog.f_675 st3 hpcst3) hpcst3 (by rw [hfrst3 .x10, hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 24 _ rfl]; exact hdst.acc24.1) (by rw [hfrst3 .x10, hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 24 _ rfl]; exact hdst.acc24.2 true) with ⟨st4, hrst4, hpcst4, hmst4, hmost4, hfrst4⟩
  rcases step_addi (regions := regions) (Prog.f_676 st4 hpcst4) hpcst4 with ⟨st5, hrst5, hpcst5, hmst5, hrdst5, hfrst5⟩
  rcases step_jalr_reg (regions := regions) (Prog.f_677 st5 hpcst5) hpcst5
    (by rw [hfrst5 .x27 (by decide), hfrst4 .x27, hfrst3 .x27, hfrst2 .x27, hfrst1 .x27, hs11_sn]) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
  rw [ha0_sn, bv64_add_zero] at hmst1 hmost1
  rw [hfrst1 .x10, ha0_sn, bv64_add_off dst 8 _ rfl] at hmst2 hmost2
  rw [hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 16 _ rfl] at hmst3 hmost3
  rw [hfrst3 .x10, hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 24 _ rfl] at hmst4 hmost4
  have hread_sf : read256Bv sf dst = BitVec.ofInt 256 q_val := by
    have hl0 : sf.getMem (BitVec.ofNat 64 dst) = sn.getReg .x13 := by
      rw [getMem_of_mem_eq (hmf.trans hmst5), hmost4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmost3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmost2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hmst1
    have hl1 : sf.getMem (BitVec.ofNat 64 (dst + 8)) = sn.getReg .x14 := by
      rw [getMem_of_mem_eq (hmf.trans hmst5), hmost4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmost3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmst2, hfrst1 .x14]
    have hl2 : sf.getMem (BitVec.ofNat 64 (dst + 16)) = sn.getReg .x15 := by
      rw [getMem_of_mem_eq (hmf.trans hmst5), hmost4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmst3, hfrst2 .x15, hfrst1 .x15]
    have hl3 : sf.getMem (BitVec.ofNat 64 (dst + 24)) = sn.getReg .x11 := by
      rw [getMem_of_mem_eq (hmf.trans hmst5), hmst4, hfrst3 .x11, hfrst2 .x11, hfrst1 .x11]
    unfold read256Bv read256Nat; rw [hl0, hl1, hl2, hl3]; exact hbv_sn
  have hint_sf : read256Int sf dst = q_val :=
    read256Int_eq_of_ofInt hread_sf (by have := hq_nat_abs.2.1; omega) (by have := hq_nat_abs.2.1; omega)
  have ha0_sf : sf.getReg .x10 = BitVec.ofInt 64 q_val := by
    rw [hfrf .x10, hrdst5 (by decide), hfrst4 .x13, hfrst3 .x13, hfrst2 .x13, hfrst1 .x13, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hnat : (sn.getReg .x13).toNat = (BitVec.ofInt 256 q_val).toNat % 2 ^ 64 := by
      have h1 := congrArg BitVec.toNat hbv_sn
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pack4_lt _ _ _ _)] at h1
      rw [← h1]; unfold pack4
      rw [show (sn.getReg .x13).toNat + 2 ^ 64 * (sn.getReg .x14).toNat + 2 ^ 128 * (sn.getReg .x15).toNat + 2 ^ 192 * (sn.getReg .x11).toNat =
          (sn.getReg .x13).toNat + 2 ^ 64 * ((sn.getReg .x14).toNat + 2 ^ 64 * (sn.getReg .x15).toNat + 2 ^ 128 * (sn.getReg .x11).toNat) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (sn.getReg .x13).isLt]
    apply BitVec.eq_of_toNat_eq
    rw [hnat, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hdiv : (2 ^ 64 : Int) ∣ (2 ^ 256 : Int) := ⟨2 ^ 192, by decide⟩
    have hmod : (q_val % (2 ^ 256 : Int)) % (2 ^ 64 : Int) = q_val % (2 ^ 64 : Int) := Int.emod_emod_of_dvd q_val hdiv
    have hnn1 : 0 ≤ q_val % (2 ^ 256 : Int) := Int.emod_nonneg _ (by decide)
    have hnn2 : 0 ≤ q_val % (2 ^ 64 : Int) := Int.emod_nonneg _ (by decide)
    omega
  have hmout : MemEqOutside s sf dst (dst + 32) := by
    exact (memEqOutside_of_mem_eq hmn).trans
      ((memEqOutside_of_store hmost1 (by omega) (by omega) hdst_lt).trans
      ((memEqOutside_of_store hmost2 (by omega) (by omega) hdst_lt).trans
      ((memEqOutside_of_store hmost3 (by omega) (by omega) hdst_lt).trans
      ((memEqOutside_of_store hmost4 (by omega) (by omega) hdst_lt).trans
      ((memEqOutside_of_mem_eq hmst5).trans (memEqOutside_of_mem_eq hmf))))))
  have hps_all : PreservesS09 s sf :=
    ((((((hpsn.of_all hfrst1).of_all hfrst2).of_all hfrst3).of_all hfrst4).step hfrst5 (by decide)).of_all hfrf)
  have hrun_all : RunsWithin regions Prog.image s sf (udivBound N_eff D_eff + (if isRound then 68 else 44)) := by
    have h := (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun8 hra_p) hr_prep) hru0) hru1) hr_neg) hrst1) hrst2) hrst3) hrst4) hrst5) hrf)
    cases isRound <;> (simp only [D_eff, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact RunsWithin.mono h (by omega))
  exact ⟨sf, hrun_all, hpcf, hint_sf, ha0_sf, hmout, hps_all⟩

theorem spec_i256_div_exact (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 611)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hy_pos : 1 ≤ read256Int s y) (hy_lt : read256Int s y < 2 ^ 128)
    (hx_lt : (read256Int s x).natAbs < 2 ^ 248) :
    ∃ s', RunsWithin regions Prog.image s s' (udivBound (read256Int s x).natAbs (read256Int s y).toNat + 46) ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = Int.tdiv (read256Int s x) (read256Int s y) ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesS09 s s' := by
  rcases step_addi (regions := regions) (Prog.f_611 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_jal (regions := regions) (Prog.f_612 s1 hpc1) hpc1 (target := 614) (by decide) with ⟨s2, hr2, hpc2, hm2, _, hfr2⟩
  have hm2' : s2.mem = s.mem := hm2.trans hm1
  have hp2 : PreservesS09 s s2 := ((PreservesS09.refl s).step hfr1 (by decide)).step hfr2 (by decide)
  rcases spec_i256_sdiv_core regions s2 dst x y retIdx false hpc2
    (by rw [hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0])
    (by rw [hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1])
    (by rw [hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2])
    (by rw [hfr2 .x31 (by decide), hrd1 (by decide), getReg_x0]; rfl)
    (by rw [hfr2 .x1 (by decide), hfr1 .x1 (by decide), hra]) hret hdst hx hy
    (by rw [read256Int_of_mem_eq hm2']; exact hy_pos)
    (by rw [read256Int_of_mem_eq hm2']; exact hy_lt)
    (by rw [read256Int_of_mem_eq hm2']; exact hx_lt)
    with ⟨sf, hrf, hpcf, hint, _, hmout, hpf⟩
  simp only [read256Int_of_mem_eq hm2', Bool.false_eq_true, ↓reduceIte] at hrf hint
  refine ⟨sf, ?_, hpcf, hint, (memEqOutside_of_mem_eq hm2').trans hmout, hp2.trans hpf⟩
  have h := RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hrf
  exact RunsWithin.mono h (by omega)

theorem spec_i256_round_div (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 613)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hy_pos : 1 ≤ read256Int s y) (hy_lt : read256Int s y < 2 ^ 127)
    (hN_bound : 2 * (read256Int s x).natAbs + (read256Int s y).toNat < 2 ^ 248) :
    ∃ s', RunsWithin regions Prog.image s s' (udivBound (2 * (read256Int s x).natAbs + (read256Int s y).toNat) (2 * (read256Int s y).toNat) + 69) ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = roundDivSym (read256Int s x) (read256Int s y) ∧
      s'.getReg .x10 = BitVec.ofInt 64 (roundDivSym (read256Int s x) (read256Int s y)) ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesS09 s s' := by
  rcases step_addi (regions := regions) (Prog.f_613 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hp1 : PreservesS09 s s1 := (PreservesS09.refl s).step hfr1 (by decide)
  rcases spec_i256_sdiv_core regions s1 dst x y retIdx true hpc1
    (by rw [hfr1 .x10 (by decide), ha0]) (by rw [hfr1 .x11 (by decide), ha1])
    (by rw [hfr1 .x12 (by decide), ha2]) (by rw [hrd1 (by decide), getReg_x0]; rfl)
    (by rw [hfr1 .x1 (by decide), hra]) hret hdst hx hy
    (by rw [read256Int_of_mem_eq hm1]; exact hy_pos)
    (by rw [read256Int_of_mem_eq hm1]; exact hy_lt)
    (by simp only [read256Int_of_mem_eq hm1, ↓reduceIte]; omega)
    with ⟨sf, hrf, hpcf, hint, ha0f, hmout, hpf⟩
  simp only [read256Int_of_mem_eq hm1, ↓reduceIte] at hrf hint ha0f
  refine ⟨sf, ?_, hpcf, hint, ha0f, (memEqOutside_of_mem_eq hm1).trans hmout, hp1.trans hpf⟩
  have h := RunsWithin.thenDo hr1 hrf
  exact RunsWithin.mono h (by omega)

end HermiteSVP.Dim4
