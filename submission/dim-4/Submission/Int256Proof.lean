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
    (hpc : s.pc = pcOf 308)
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
  rcases step_addi (regions := regions) (Prog.f_308 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (BitVec.ofNat 64 r + signExtend12 1#12) := by rw [hrd_1 (by decide), ha0]
  have h_a0_1 : s_1.getReg .x10 = BitVec.ofNat 64 r := by rw [hfr_1 .x10 (by decide), ha0]
  rcases step_mul (regions := regions) (Prog.f_309 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x5 = ((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) := by rw [hrd_2 (by decide), hval_1, h_a0_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  rcases step_srli (regions := regions) (Prog.f_310 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x5 = (((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) := by rw [hrd_3 (by decide), hval_2]; rfl
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a1_3 : s_3.getReg .x11 = BitVec.ofNat 64 c := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_add (regions := regions) (Prog.f_311 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  have hval_4 : s_4.getReg .x5 = ((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) := by rw [hrd_4 (by decide), hval_3, h_a1_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  rcases step_slli (regions := regions) (Prog.f_312 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x5 = (((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) := by rw [hrd_5 (by decide), hval_4]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  rcases step_addi (regions := regions) (Prog.f_313 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x5 = ((((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) + signExtend12 128#12) := by rw [hrd_6 (by decide), hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_s0_6 : s_6.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_6 .x8 (by decide), hfr_5 .x8 (by decide), hfr_4 .x8 (by decide), hfr_3 .x8 (by decide), hfr_2 .x8 (by decide), hfr_1 .x8 (by decide), hs0]
  rcases step_add (regions := regions) (Prog.f_314 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  have hval_7 : s_7.getReg .x10 = (BitVec.ofNat 64 s0 + ((((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) + signExtend12 128#12)) := by rw [hrd_7 (by decide), h_s0_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_ra_7 : s_7.getReg .x1 = pcOf retIdx := by rw [hfr_7 .x1 (by decide), hfr_6 .x1 (by decide), hfr_5 .x1 (by decide), hfr_4 .x1 (by decide), hfr_3 .x1 (by decide), hfr_2 .x1 (by decide), hfr_1 .x1 (by decide), hra]
  rcases step_jalr_ret (regions := regions) (Prog.f_315 s_7 hpc_7) hpc_7 h_ra_7 hret with ⟨s_8, hr_8, hpc_8, hm_8, hfr_8⟩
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

/-! ## 2. Unified `i256_add` / `i256_sub` (`i256_addsub`, 21 insns, `≤ 61` cycles) -/
private theorem limb4_add_cin_spec (x0 x1 x2 x3 y0 y1 y2 y3 : Word) (c0 : Word)
    (hc0 : c0.toNat ≤ 1) :
    let s0 := (x0 + y0) + c0
    let k0 : Word := (if BitVec.ult (x0 + y0) x0 then 1#64 else 0#64) +
      (if BitVec.ult s0 (x0 + y0) then 1#64 else 0#64)
    let s1 := (x1 + y1) + k0
    let k1 : Word := (if BitVec.ult (x1 + y1) x1 then 1#64 else 0#64) +
      (if BitVec.ult s1 (x1 + y1) then 1#64 else 0#64)
    let s2 := (x2 + y2) + k1
    let k2 : Word := (if BitVec.ult (x2 + y2) x2 then 1#64 else 0#64) +
      (if BitVec.ult s2 (x2 + y2) then 1#64 else 0#64)
    let s3 := (x3 + y3) + k2
    pack4Bv s0 s1 s2 s3 = pack4Bv x0 x1 x2 x3 + pack4Bv y0 y1 y2 y3 + BitVec.ofNat 256 c0.toNat := by
  intro s0 k0 s1 k1 s2 k2 s3
  have hstep : ∀ a b c : Word, c.toNat ≤ 1 →
      ((a + b) + c).toNat + 2 ^ 64 *
        ((if BitVec.ult (a + b) a then (1#64 : Word) else 0#64) +
         (if BitVec.ult ((a + b) + c) (a + b) then 1#64 else 0#64)).toNat =
      a.toNat + b.toNat + c.toNat ∧
      ((if BitVec.ult (a + b) a then (1#64 : Word) else 0#64) +
       (if BitVec.ult ((a + b) + c) (a + b) then 1#64 else 0#64)).toNat ≤ 1 := by
    intro a b c hc
    have h1 := add_carry_nat a b
    have h2 := add_carry_nat (a + b) c
    have ha := a.isLt; have hb := b.isLt
    set c1 : Word := if BitVec.ult (a + b) a then 1#64 else 0#64
    set c2 : Word := if BitVec.ult ((a + b) + c) (a + b) then 1#64 else 0#64
    have hc1 : c1.toNat = if BitVec.ult (a + b) a then 1 else 0 := by dsimp [c1]; split_ifs <;> rfl
    have hc2 : c2.toNat = if BitVec.ult ((a + b) + c) (a + b) then 1 else 0 := by dsimp [c2]; split_ifs <;> rfl
    have hnotboth : ¬(c1.toNat = 1 ∧ c2.toNat = 1) := by
      rintro ⟨e1, e2⟩
      have h1' : (a + b).toNat + 2 ^ 64 = a.toNat + b.toNat := by rw [← hc1, e1] at h1; linarith
      have h2' : ((a + b) + c).toNat + 2 ^ 64 = (a + b).toNat + c.toNat := by rw [← hc2, e2] at h2; linarith
      omega
    have hc1_le : c1.toNat ≤ 1 := by rw [hc1]; split_ifs <;> omega
    have hc2_le : c2.toNat ≤ 1 := by rw [hc2]; split_ifs <;> omega
    have hsum_c : (c1 + c2).toNat = c1.toNat + c2.toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    rw [hsum_c]
    exact ⟨by rw [← hc1] at h1; rw [← hc2] at h2; linarith, by omega⟩
  obtain ⟨h0, hk0⟩ := hstep x0 y0 c0 hc0
  obtain ⟨h1, hk1⟩ := hstep x1 y1 k0 hk0
  obtain ⟨h2, hk2⟩ := hstep x2 y2 k1 hk1
  apply BitVec.eq_of_toNat_eq
  rw [pack4Bv_toNat, BitVec.toNat_add, BitVec.toNat_add, pack4Bv_toNat, pack4Bv_toNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : c0.toNat < 2 ^ 256), Nat.mod_add_mod]
  have hs3 : s3.toNat = (x3.toNat + y3.toNat + k2.toNat) % 2 ^ 64 := by
    change ((x3 + y3) + k2).toNat = _; simp [BitVec.toNat_add, Nat.add_mod]
  have hdiv := Nat.mod_add_div (x3.toNat + y3.toNat + k2.toNat) (2 ^ 64)
  have hsum : pack4 s0 s1 s2 s3 + 2 ^ 256 * ((x3.toNat + y3.toNat + k2.toNat) / 2 ^ 64) =
      pack4 x0 x1 x2 x3 + pack4 y0 y1 y2 y3 + c0.toNat := by
    unfold pack4; rw [hs3]; linarith
  rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack4_lt s0 s1 s2 s3)]

private theorem pack4Bv_not_add_one (y0 y1 y2 y3 : Word) :
    pack4Bv (y0 ^^^ (18446744073709551615#64)) (y1 ^^^ (18446744073709551615#64))
      (y2 ^^^ (18446744073709551615#64)) (y3 ^^^ (18446744073709551615#64)) + 1#256 =
    -pack4Bv y0 y1 y2 y3 := by
  have hnot : ∀ w : Word, (w ^^^ (18446744073709551615#64)).toNat = 2 ^ 64 - 1 - w.toNat := fun w => by
    have h1 : w ^^^ (18446744073709551615#64) = ~~~w := by
      rw [show (18446744073709551615#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes]
    rw [h1, BitVec.toNat_not]
  apply BitVec.eq_of_toNat_eq
  unfold pack4Bv pack4
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat, hnot]
  have hy0 := y0.isLt; have hy1 := y1.isLt; have hy2 := y2.isLt; have hy3 := y3.isLt
  have hsum : (2 ^ 64 - 1 - y0.toNat) + 2 ^ 64 * (2 ^ 64 - 1 - y1.toNat) +
      2 ^ 128 * (2 ^ 64 - 1 - y2.toNat) + 2 ^ 192 * (2 ^ 64 - 1 - y3.toNat) +
      (y0.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat) = 2 ^ 256 - 1 := by omega
  have hlt : y0.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat < 2 ^ 256 := by omega
  have hlt2 : (2 ^ 64 - 1 - y0.toNat) + 2 ^ 64 * (2 ^ 64 - 1 - y1.toNat) +
      2 ^ 128 * (2 ^ 64 - 1 - y2.toNat) + 2 ^ 192 * (2 ^ 64 - 1 - y3.toNat) < 2 ^ 256 := by omega
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 256)]
  omega

private theorem step_addsub_limb (regions : MemoryRegions) (s : State)
    (dst_i x_i y_i cnt : Nat) (mask cin vx vy : Word)
    (hpc : s.pc = pcOf 321)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst_i)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x_i)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y_i)
    (ha7 : s.getReg .x17 = mask)
    (ht0 : s.getReg .x5 = cin)
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (cnt + 1))
    (hcnt : cnt < 4) (hdst_lt : dst_i + 8 < 2 ^ 64)
    (hdst_acc : accessValid (BitVec.ofNat 64 dst_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 dst_i).toNat 8 store = true)
    (hx_acc : accessValid (BitVec.ofNat 64 x_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 x_i).toNat 8 store = true)
    (hy_acc : accessValid (BitVec.ofNat 64 y_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 y_i).toNat 8 store = true)
    (hvx : s.getMem (BitVec.ofNat 64 x_i) = vx)
    (hvy : s.getMem (BitVec.ofNat 64 y_i) = vy) :
    let vy' := vy ^^^ mask
    let s1 := vx + vy'
    let c1 := if BitVec.ult s1 vx then (1#64 : Word) else 0#64
    let res := s1 + cin
    let c2 := if BitVec.ult res s1 then (1#64 : Word) else 0#64
    let cout := c1 ||| c2
    ∃ s', RunsWithin regions Prog.image s s' 14 ∧
      s'.pc = pcOf (if cnt = 0 then 335 else 321) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (dst_i + 8) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (x_i + 8) ∧
      s'.getReg .x12 = BitVec.ofNat 64 (y_i + 8) ∧
      s'.getReg .x17 = mask ∧
      s'.getReg .x5 = cout ∧
      s'.getReg .x6 = BitVec.ofNat 64 cnt ∧
      s'.getMem (BitVec.ofNat 64 dst_i) = res ∧
      (∀ a, a ≠ BitVec.ofNat 64 dst_i → s'.getMem a = s.getMem a) ∧
      PreservesCalleeSaved s s' := by
  intro vy' s1 c1 res c2 cout
  rcases step_ld (Prog.f_321 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact hx_acc.1)
    (by rw [ha1, bv64_add_zero]; exact hx_acc.2 false)
    with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x7 = vx := by rw [ha1, bv64_add_zero] at hrd_1; rw [hrd_1 (by decide)]; exact hvx
  have hp_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a2_1 : s_1.getReg .x12 = BitVec.ofNat 64 y_i := by rw [hfr_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_322 s_1 hpc_1) hpc_1
    (by rw [h_a2_1, bv64_add_zero]; exact hy_acc.1)
    (by rw [h_a2_1, bv64_add_zero]; exact hy_acc.2 false)
    with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x28 = vy := by rw [h_a2_1, bv64_add_zero] at hrd_2; rw [hrd_2 (by decide), getMem_of_mem_eq hm_1]; exact hvy
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp_2 := hp_1.step hfr_2 (by decide)
  have h_a7_2 : s_2.getReg .x17 = mask := by rw [hfr_2 .x17 (by decide), hfr_1 .x17 (by decide), ha7]
  rcases step_xor (regions := regions) (Prog.f_323 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (vy ^^^ mask)
  have hval_3 : s_3.getReg .x28 = w_3 := by rw [hrd_3 (by decide), hval_2, h_a7_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hp_3 := hp_2.step hfr_3 (by decide)
  have h_t2_3 : s_3.getReg .x7 = vx := by rw [hfr_3 .x7 (by decide), hfr_2 .x7 (by decide), hval_1]
  rcases step_add (regions := regions) (Prog.f_324 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (vx + w_3)
  have hval_4 : s_4.getReg .x29 = w_4 := by rw [hrd_4 (by decide), h_t2_3, hval_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hp_4 := hp_3.step hfr_4 (by decide)
  have h_t2_4 : s_4.getReg .x7 = vx := by rw [hfr_4 .x7 (by decide), h_t2_3]
  rcases step_sltu (regions := regions) (Prog.f_325 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (if BitVec.ult w_4 vx then 1#64 else 0#64)
  have hval_5 : s_5.getReg .x30 = w_5 := by rw [hrd_5 (by decide), hval_4, h_t2_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hp_5 := hp_4.step hfr_5 (by decide)
  have h_t4_5 : s_5.getReg .x29 = w_4 := by rw [hfr_5 .x29 (by decide), hval_4]
  have h_t0_5 : s_5.getReg .x5 = cin := by rw [hfr_5 .x5 (by decide), hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0]
  rcases step_add (regions := regions) (Prog.f_326 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (w_4 + cin)
  have hval_6 : s_6.getReg .x31 = w_6 := by rw [hrd_6 (by decide), h_t4_5, h_t0_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hp_6 := hp_5.step hfr_6 (by decide)
  have h_t4_6 : s_6.getReg .x29 = w_4 := by rw [hfr_6 .x29 (by decide), h_t4_5]
  rcases step_sltu (regions := regions) (Prog.f_327 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (if BitVec.ult w_6 w_4 then 1#64 else 0#64)
  have hval_7 : s_7.getReg .x5 = w_7 := by rw [hrd_7 (by decide), hval_6, h_t4_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hp_7 := hp_6.step hfr_7 (by decide)
  have h_t5_7 : s_7.getReg .x30 = w_5 := by rw [hfr_7 .x30 (by decide), hfr_6 .x30 (by decide), hval_5]
  rcases step_or (regions := regions) (Prog.f_328 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (w_5 ||| w_7)
  have hval_8 : s_8.getReg .x5 = w_8 := by rw [hrd_8 (by decide), h_t5_7, hval_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hp_8 := hp_7.step hfr_8 (by decide)
  have h_a0_8 : s_8.getReg .x10 = BitVec.ofNat 64 dst_i := by rw [hfr_8 .x10 (by decide), hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have h_t6_8 : s_8.getReg .x31 = w_6 := by rw [hfr_8 .x31 (by decide), hfr_7 .x31 (by decide), hval_6]
  rcases step_sd (Prog.f_329 s_8 hpc_8) hpc_8
    (by rw [h_a0_8, bv64_add_zero]; exact hdst_acc.1)
    (by rw [h_a0_8, bv64_add_zero]; exact hdst_acc.2 true)
    with ⟨s_9, hr_9, hpc_9, hms_9, hmo_9, hfr_9⟩
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hp_9 := hp_8.of_all hfr_9
  have h_a0_9 : s_9.getReg .x10 = BitVec.ofNat 64 dst_i := by rw [hfr_9 .x10, h_a0_8]
  rcases step_addi (regions := regions) (Prog.f_330 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  have hval_10 : s_10.getReg .x10 = (BitVec.ofNat 64 dst_i + signExtend12 8#12) := by rw [hrd_10 (by decide), h_a0_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hp_10 := hp_9.step hfr_10 (by decide)
  have h_a1_10 : s_10.getReg .x11 = BitVec.ofNat 64 x_i := by rw [hfr_10 .x11 (by decide), hfr_9 .x11, hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_addi (regions := regions) (Prog.f_331 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  have hval_11 : s_11.getReg .x11 = (BitVec.ofNat 64 x_i + signExtend12 8#12) := by rw [hrd_11 (by decide), h_a1_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hp_11 := hp_10.step hfr_11 (by decide)
  have h_a2_11 : s_11.getReg .x12 = BitVec.ofNat 64 y_i := by rw [hfr_11 .x12 (by decide), hfr_10 .x12 (by decide), hfr_9 .x12, hfr_8 .x12 (by decide), hfr_7 .x12 (by decide), hfr_6 .x12 (by decide), hfr_5 .x12 (by decide), hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), h_a2_1]
  rcases step_addi (regions := regions) (Prog.f_332 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  have hval_12 : s_12.getReg .x12 = (BitVec.ofNat 64 y_i + signExtend12 8#12) := by rw [hrd_12 (by decide), h_a2_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hp_12 := hp_11.step hfr_12 (by decide)
  have h_t1_12 : s_12.getReg .x6 = BitVec.ofNat 64 (cnt + 1) := by rw [hfr_12 .x6 (by decide), hfr_11 .x6 (by decide), hfr_10 .x6 (by decide), hfr_9 .x6, hfr_8 .x6 (by decide), hfr_7 .x6 (by decide), hfr_6 .x6 (by decide), hfr_5 .x6 (by decide), hfr_4 .x6 (by decide), hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), hfr_1 .x6 (by decide), ht1]
  rcases step_addi (regions := regions) (Prog.f_333 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  have hval_13 : s_13.getReg .x6 = (BitVec.ofNat 64 (cnt + 1) + signExtend12 4095#12) := by rw [hrd_13 (by decide), h_t1_12]
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hp_13 := hp_12.step hfr_13 (by decide)
  have h_a0_13 : s_13.getReg .x10 = (BitVec.ofNat 64 dst_i + signExtend12 8#12) := by rw [hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hval_10]
  have h_a1_13 : s_13.getReg .x11 = (BitVec.ofNat 64 x_i + signExtend12 8#12) := by rw [hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hval_11]
  have h_a2_13 : s_13.getReg .x12 = (BitVec.ofNat 64 y_i + signExtend12 8#12) := by rw [hfr_13 .x12 (by decide), hval_12]
  have h_a7_13 : s_13.getReg .x17 = mask := by rw [hfr_13 .x17 (by decide), hfr_12 .x17 (by decide), hfr_11 .x17 (by decide), hfr_10 .x17 (by decide), hfr_9 .x17, hfr_8 .x17 (by decide), hfr_7 .x17 (by decide), hfr_6 .x17 (by decide), hfr_5 .x17 (by decide), hfr_4 .x17 (by decide), hfr_3 .x17 (by decide), h_a7_2]
  have h_t0_13 : s_13.getReg .x5 = w_8 := by rw [hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hfr_9 .x5, hval_8]
  have ha0_f : s_13.getReg .x10 = BitVec.ofNat 64 (dst_i + 8) := by rw [h_a0_13]; exact bv64_add_off dst_i 8 _ rfl
  have ha1_f : s_13.getReg .x11 = BitVec.ofNat 64 (x_i + 8) := by rw [h_a1_13]; exact bv64_add_off x_i 8 _ rfl
  have ha2_f : s_13.getReg .x12 = BitVec.ofNat 64 (y_i + 8) := by rw [h_a2_13]; exact bv64_add_off y_i 8 _ rfl
  have ht1_f : s_13.getReg .x6 = BitVec.ofNat 64 cnt := by rw [hval_13]; exact bv64_add_neg1 cnt
  have hm_eq : s_13.mem = s_9.mem := by rw [hm_13, hm_12, hm_11, hm_10]
  have hstore : s_13.getMem (BitVec.ofNat 64 dst_i) = res := by
    rw [getMem_of_mem_eq hm_eq]; rw [h_a0_8, bv64_add_zero, h_t6_8] at hms_9; exact hms_9
  have hother : ∀ a, a ≠ BitVec.ofNat 64 dst_i → s_13.getMem a = s.getMem a := by
    intro a hne; rw [getMem_of_mem_eq hm_eq]; rw [h_a0_8, bv64_add_zero] at hmo_9
    exact (hmo_9 a hne).trans (getMem_of_mem_eq hmem_8 a)
  by_cases hcnt0 : cnt = 0
  · subst hcnt0
    rcases step_bne_false (regions := regions) (Prog.f_334 s_13 hpc_13) hpc_13
      (by rw [ht1_f, getReg_x0]) with ⟨s_b, hr_b, hpc_b, hm_b, hfr_b⟩
    exact ⟨s_b, RunsWithin.thenDo hrun_13 hr_b, by simpa using hpc_b,
      (hfr_b .x10).trans ha0_f, (hfr_b .x11).trans ha1_f, (hfr_b .x12).trans ha2_f,
      (hfr_b .x17).trans h_a7_13, (hfr_b .x5).trans h_t0_13, (hfr_b .x6).trans ht1_f,
      (getMem_of_mem_eq hm_b _).trans hstore,
      fun a hne => (getMem_of_mem_eq hm_b a).trans (hother a hne),
      hp_13.of_all hfr_b⟩
  · rcases step_bne_true (regions := regions) (Prog.f_334 s_13 hpc_13) hpc_13
      (by rw [ht1_f, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) hcnt0)
      (target := 321) (by decide) with ⟨s_b, hr_b, hpc_b, hm_b, hfr_b⟩
    exact ⟨s_b, RunsWithin.thenDo hrun_13 hr_b, by simp [hcnt0, hpc_b],
      (hfr_b .x10).trans ha0_f, (hfr_b .x11).trans ha1_f, (hfr_b .x12).trans ha2_f,
      (hfr_b .x17).trans h_a7_13, (hfr_b .x5).trans h_t0_13, (hfr_b .x6).trans ht1_f,
      (getMem_of_mem_eq hm_b _).trans hstore,
      fun a hne => (getMem_of_mem_eq hm_b a).trans (hother a hne),
      hp_13.of_all hfr_b⟩

private theorem spec_addsub_go (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat) (isSub : Bool)
    (hpc : s.pc = pcOf 319)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (ht0 : s.getReg .x5 = if isSub then 1#64 else 0#64)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (halx : dst = x ∨ dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (haly : dst = y ∨ dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 59 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = (if isSub then read256Bv s x - read256Bv s y else read256Bv s x + read256Bv s y) ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  let x0 := s.getMem (BitVec.ofNat 64 x)
  let x1 := s.getMem (BitVec.ofNat 64 (x + 8))
  let x2 := s.getMem (BitVec.ofNat 64 (x + 16))
  let x3 := s.getMem (BitVec.ofNat 64 (x + 24))
  let y0 := s.getMem (BitVec.ofNat 64 y)
  let y1 := s.getMem (BitVec.ofNat 64 (y + 8))
  let y2 := s.getMem (BitVec.ofNat 64 (y + 16))
  let y3 := s.getMem (BitVec.ofNat 64 (y + 24))
  have hdst_lt := hdst.hlt; have hx_lt := hx.hlt; have hy_lt := hy.hlt
  have hne_limb : ∀ i j : Nat, i < j → j < 4 → ∀ base : Nat, base + 32 < 2 ^ 64 →
      (dst = base ∨ dst + 32 ≤ base ∨ base + 32 ≤ dst) →
      BitVec.ofNat 64 (base + 8 * j) ≠ BitVec.ofNat 64 (dst + 8 * i) := fun i j hij hj base hb hal =>
    bv64_ne_of_nat_ne (by omega) (by omega) (by rcases hal with rfl | h | h <;> omega)
  let c0 : Word := if isSub then 1#64 else 0#64
  let mask : Word := (0#64 : Word) - c0
  rcases step_sub (regions := regions) (Prog.f_319 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  rcases step_addi (regions := regions) (Prog.f_320 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hm2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp2 : PreservesCalleeSaved s s_2 := ((PreservesCalleeSaved.refl s).step hfr_1 (by decide)).step hfr_2 (by decide)
  rcases step_addsub_limb regions s_2 dst x y 3 mask c0 x0 y0 hpc_2
    (by rw [hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0])
    (by rw [hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1])
    (by rw [hfr_2 .x12 (by decide), hfr_1 .x12 (by decide), ha2])
    (by rw [hfr_2 .x17 (by decide), hrd_1 (by decide), getReg_x0, ht0])
    (by rw [hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0])
    (by rw [hrd_2 (by decide), getReg_x0]; rfl)
    (by omega) (by omega) hdst.acc0 hx.acc0 hy.acc0
    (getMem_of_mem_eq hm2 _) (getMem_of_mem_eq hm2 _)
    with ⟨t0, hrt0, hpct0, ha0_t0, ha1_t0, ha2_t0, ha7_t0, hc_t0, hcnt_t0, hm0_t0, hmo_t0, hp_t0⟩
  simp only [show (3 = 0) = False from by decide, ↓reduceIte] at hpct0
  rcases step_addsub_limb regions t0 (dst + 8) (x + 8) (y + 8) 2 mask _ x1 y1 hpct0
    ha0_t0 ha1_t0 ha2_t0 ha7_t0 hc_t0 hcnt_t0 (by omega) (by omega) hdst.acc8 hx.acc8 hy.acc8
    (by rw [hmo_t0 _ (by simpa using hne_limb 0 1 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t0 _ (by simpa using hne_limb 0 1 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t1, hrt1, hpct1, ha0_t1, ha1_t1, ha2_t1, ha7_t1, hc_t1, hcnt_t1, hm1_t1, hmo_t1, hp_t1⟩
  simp only [show (2 = 0) = False from by decide, ↓reduceIte] at hpct1
  rcases step_addsub_limb regions t1 (dst + 16) (x + 16) (y + 16) 1 mask _ x2 y2 hpct1
    (by simpa [Nat.add_assoc] using ha0_t1) (by simpa [Nat.add_assoc] using ha1_t1) (by simpa [Nat.add_assoc] using ha2_t1)
    ha7_t1 hc_t1 hcnt_t1 (by omega) (by omega) hdst.acc16 hx.acc16 hy.acc16
    (by rw [hmo_t1 _ (by simpa using hne_limb 1 2 (by omega) (by omega) x hx_lt halx),
            hmo_t0 _ (by simpa using hne_limb 0 2 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t1 _ (by simpa using hne_limb 1 2 (by omega) (by omega) y hy_lt haly),
            hmo_t0 _ (by simpa using hne_limb 0 2 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t2, hrt2, hpct2, ha0_t2, ha1_t2, ha2_t2, ha7_t2, hc_t2, hcnt_t2, hm2_t2, hmo_t2, hp_t2⟩
  simp only [show (1 = 0) = False from by decide, ↓reduceIte] at hpct2
  rcases step_addsub_limb regions t2 (dst + 24) (x + 24) (y + 24) 0 mask _ x3 y3 hpct2
    (by simpa [Nat.add_assoc] using ha0_t2) (by simpa [Nat.add_assoc] using ha1_t2) (by simpa [Nat.add_assoc] using ha2_t2)
    ha7_t2 hc_t2 hcnt_t2 (by omega) (by omega) hdst.acc24 hx.acc24 hy.acc24
    (by rw [hmo_t2 _ (by simpa using hne_limb 2 3 (by omega) (by omega) x hx_lt halx),
            hmo_t1 _ (by simpa using hne_limb 1 3 (by omega) (by omega) x hx_lt halx),
            hmo_t0 _ (by simpa using hne_limb 0 3 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t2 _ (by simpa using hne_limb 2 3 (by omega) (by omega) y hy_lt haly),
            hmo_t1 _ (by simpa using hne_limb 1 3 (by omega) (by omega) y hy_lt haly),
            hmo_t0 _ (by simpa using hne_limb 0 3 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t3, hrt3, hpct3, _, _, _, _, _, _, hm3_t3, hmo_t3, hp_t3⟩
  simp only [↓reduceIte] at hpct3
  have hp_all : PreservesCalleeSaved s t3 := hp2.trans (hp_t0.trans (hp_t1.trans (hp_t2.trans hp_t3)))
  rcases step_jalr_ret (regions := regions) (Prog.f_335 t3 hpct3) hpct3
    ((hp_all .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
  have hrun : RunsWithin regions Prog.image s sf 59 :=
    RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr_1 hr_2) hrt0) hrt1) hrt2) hrt3) hrf) (by decide)
  have hm_out : MemEqOutside s sf dst (dst + 32) := by
    have h0 := memEqOutside_of_store hmo_t0 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h1 := memEqOutside_of_store hmo_t1 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h2 := memEqOutside_of_store hmo_t2 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h3 := memEqOutside_of_store hmo_t3 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    exact (memEqOutside_of_mem_eq hm2).trans (h0.trans (h1.trans (h2.trans (h3.trans (memEqOutside_of_mem_eq hmf)))))
  have hval : read256Bv sf dst = (if isSub then read256Bv s x - read256Bv s y else read256Bv s x + read256Bv s y) := by
    have hl0 := (getMem_of_mem_eq hmf _).trans
      ((hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans
      ((hmo_t2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans
      ((hmo_t1 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans hm0_t0)))
    have hl1 := (getMem_of_mem_eq hmf _).trans
      ((hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans
      ((hmo_t2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans hm1_t1))
    have hl2 := (getMem_of_mem_eq hmf _).trans
      ((hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans hm2_t2)
    have hl3 := (getMem_of_mem_eq hmf _).trans hm3_t3
    have hor_add : ∀ (a b c : Word), c.toNat ≤ 1 →
        ((if BitVec.ult (a + b) a then (1#64 : Word) else 0#64) |||
         (if BitVec.ult ((a + b) + c) (a + b) then 1#64 else 0#64)) =
        ((if BitVec.ult (a + b) a then 1#64 else 0#64) +
         (if BitVec.ult ((a + b) + c) (a + b) then 1#64 else 0#64)) ∧
        (((if BitVec.ult (a + b) a then (1#64 : Word) else 0#64) +
          (if BitVec.ult ((a + b) + c) (a + b) then 1#64 else 0#64)).toNat ≤ 1) := fun a b c hc => by
      by_cases h1 : BitVec.ult (a + b) a = true
      · have h2 : BitVec.ult ((a + b) + c) (a + b) = false := by
          simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
          have ha := a.isLt; have hb := b.isLt; omega
        rw [if_pos h1, if_neg (by rw [h2]; decide)]; exact ⟨by decide, by decide⟩
      · rw [if_neg h1]; by_cases h2 : BitVec.ult ((a + b) + c) (a + b) = true <;> simp [h2]
    have hc0_le : c0.toNat ≤ 1 := by cases isSub <;> decide
    have ⟨hk0_eq, hk0_le⟩ := hor_add x0 (y0 ^^^ mask) c0 hc0_le
    have ⟨hk1_eq, hk1_le⟩ := hor_add x1 (y1 ^^^ mask) _ hk0_le
    have ⟨hk2_eq, _⟩ := hor_add x2 (y2 ^^^ mask) _ hk1_le
    rw [hk0_eq] at hl1 hl2 hl3
    rw [hk1_eq] at hl2 hl3
    rw [hk2_eq] at hl3
    have hpack := limb4_add_cin_spec x0 x1 x2 x3 (y0 ^^^ mask) (y1 ^^^ mask) (y2 ^^^ mask) (y3 ^^^ mask) c0 hc0_le
    unfold read256Bv read256Nat; unfold pack4Bv pack4 at hpack
    rw [hl0, hl1, hl2, hl3, hpack]
    cases isSub
    · simp only [c0, mask, Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.xor_zero, BitVec.toNat_ofNat]
      change _ + 0#256 = _; rw [BitVec.add_zero]
    · simp only [c0, mask, ↓reduceIte, show (0#64 : Word) - 1#64 = 18446744073709551615#64 from rfl, BitVec.toNat_ofNat]
      change pack4Bv x0 x1 x2 x3 + pack4Bv (y0 ^^^ 18446744073709551615#64) (y1 ^^^ 18446744073709551615#64)
        (y2 ^^^ 18446744073709551615#64) (y3 ^^^ 18446744073709551615#64) + 1#256 = pack4Bv x0 x1 x2 x3 - pack4Bv y0 y1 y2 y3
      rw [BitVec.add_assoc, pack4Bv_not_add_one, ← BitVec.sub_eq_add_neg]
  exact ⟨sf, hrun, hpcf, hval, hm_out, hp_all.of_all hfrf⟩

theorem spec_i256_add (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 316)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (halx : dst = x ∨ dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (haly : dst = y ∨ dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 61 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s x + read256Bv s y ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  rcases step_addi (regions := regions) (Prog.f_316 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_jal (regions := regions) (target := 319) (Prog.f_317 s1 hpc1) hpc1 (by decide) with ⟨s2, hr2, hpc2, hm2, _, hfr2⟩
  have hm20 : s2.mem = s.mem := hm2.trans hm1
  have hp2 : PreservesCalleeSaved s s2 := ((PreservesCalleeSaved.refl s).step hfr1 (by decide)).step hfr2 (by decide)
  rcases spec_addsub_go regions s2 dst x y retIdx false hpc2
    (by rw [hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0])
    (by rw [hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1])
    (by rw [hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2])
    (by rw [hfr2 .x5 (by decide), hrd1 (by decide), getReg_x0]; rfl)
    (by rw [hfr2 .x1 (by decide), hfr1 .x1 (by decide), hra])
    hret hdst hx hy halx haly with ⟨sf, hrf, hpcf, hval, hmo, hpf⟩
  simp only [Bool.false_eq_true, ↓reduceIte, read256Bv, read256Nat_of_mem_eq hm20] at hval
  exact ⟨sf, ((hr1.thenDo hr2).thenDo hrf).mono (by decide), hpcf, hval,
    (memEqOutside_of_mem_eq hm20).trans hmo, hp2.trans hpf⟩

theorem spec_i256_sub (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 318)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (halx : dst = x ∨ dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (haly : dst = y ∨ dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 60 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s x - read256Bv s y ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesCalleeSaved s s' := by
  rcases step_addi (regions := regions) (Prog.f_318 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hp1 : PreservesCalleeSaved s s1 := (PreservesCalleeSaved.refl s).step hfr1 (by decide)
  rcases spec_addsub_go regions s1 dst x y retIdx true hpc1
    (by rw [hfr1 .x10 (by decide), ha0])
    (by rw [hfr1 .x11 (by decide), ha1])
    (by rw [hfr1 .x12 (by decide), ha2])
    (by rw [hrd1 (by decide), getReg_x0]; rfl)
    (by rw [hfr1 .x1 (by decide), hra])
    hret hdst hx hy halx haly with ⟨sf, hrf, hpcf, hval, hmo, hpf⟩
  simp only [↓reduceIte, read256Bv, read256Nat_of_mem_eq hm1] at hval
  exact ⟨sf, (hr1.thenDo hrf).mono (by decide), hpcf, hval,
    (memEqOutside_of_mem_eq hm1).trans hmo, hp1.trans hpf⟩

/-! ## 5. `i256_mul`: Rolled 4×4 Low-256-Bit Multiply -/

private theorem mul_mac_step (cur xi yj carry : Word) :
    let lo := xi * yj
    let hi := rv64_mulhu xi yj
    let s1 := cur + lo
    let c1 := if BitVec.ult s1 cur then (1#64 : Word) else 0#64
    let hi1 := hi + c1
    let s2 := s1 + carry
    let c2 := if BitVec.ult s2 s1 then (1#64 : Word) else 0#64
    let carry' := hi1 + c2
    s2.toNat + 2 ^ 64 * carry'.toNat = cur.toNat + xi.toNat * yj.toNat + carry.toNat := by
  intro lo hi s1 c1 hi1 s2 c2 carry'
  have hm := mul_mulhu_nat xi yj
  have ha1 := add_carry_nat cur lo
  have ha2 := add_carry_nat s1 carry
  have hc1 : c1.toNat = if BitVec.ult s1 cur then 1 else 0 := by dsimp [c1]; split_ifs <;> rfl
  have hc2 : c2.toNat = if BitVec.ult s2 s1 then 1 else 0 := by dsimp [c2]; split_ifs <;> rfl
  have hcur := cur.isLt; have hxi := xi.isLt; have hyj := yj.isLt; have hcar := carry.isLt
  have hprod : cur.toNat + xi.toNat * yj.toNat + carry.toNat < 2 ^ 64 * 2 ^ 64 := by
    have : xi.toNat * yj.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have h1 : lo.toNat + 2 ^ 64 * hi.toNat = xi.toNat * yj.toNat := hm
  have h2 : s1.toNat + 2 ^ 64 * c1.toNat = cur.toNat + lo.toNat := by rw [hc1]; exact ha1
  have h3 : s2.toNat + 2 ^ 64 * c2.toNat = s1.toNat + carry.toNat := by rw [hc2]; exact ha2
  have hhi_sum : hi.toNat + c1.toNat + c2.toNat < 2 ^ 64 := by omega
  have hhi1 : hi1.toNat = hi.toNat + c1.toNat := by
    change (hi + c1).toNat = _; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hcar' : carry'.toNat = hi.toNat + c1.toNat + c2.toNat := by
    change (hi1 + c2).toNat = _; rw [BitVec.toNat_add, hhi1, Nat.mod_eq_of_lt (by omega)]
  rw [hcar']; omega

private theorem step_mul_j (regions : MemoryRegions) (s : State)
    (dst x y i j : Nat) (xi yj cur carry : Word)
    (hpc : s.pc = pcOf 348)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 i)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 j)
    (ha5 : s.getReg .x15 = xi)
    (ha6 : s.getReg .x16 = carry)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (4 - i))
    (hij : i + j < 4)
    (hdst : ScratchSlot regions dst) (hy : ScratchSlot regions y)
    (hyj : s.getMem (BitVec.ofNat 64 (y + 8 * j)) = yj)
    (hcur : s.getMem (BitVec.ofNat 64 (dst + 8 * (i + j))) = cur) :
    ∃ (s' : State) (s2 carry' : Word), RunsWithin regions Prog.image s s' 20 ∧
      s'.pc = pcOf (if j + 1 < 4 - i then 348 else 366) ∧
      s'.getReg .x10 = BitVec.ofNat 64 dst ∧
      s'.getReg .x11 = BitVec.ofNat 64 x ∧
      s'.getReg .x12 = BitVec.ofNat 64 y ∧
      s'.getReg .x13 = BitVec.ofNat 64 i ∧
      s'.getReg .x14 = BitVec.ofNat 64 (j + 1) ∧
      s'.getReg .x15 = xi ∧
      s'.getReg .x16 = carry' ∧
      s'.getReg .x17 = BitVec.ofNat 64 (4 - i) ∧
      s'.getMem (BitVec.ofNat 64 (dst + 8 * (i + j))) = s2 ∧
      (∀ a, a ≠ BitVec.ofNat 64 (dst + 8 * (i + j)) → s'.getMem a = s.getMem a) ∧
      s2.toNat + 2 ^ 64 * carry'.toNat = cur.toNat + xi.toNat * yj.toNat + carry.toNat ∧
      PreservesCalleeSaved s s' := by
  have haddr_y : BitVec.ofNat 64 y + (BitVec.ofNat 64 j <<< 3) = BitVec.ofNat 64 (y + 8 * j) := by
    have hsh : BitVec.ofNat 64 j <<< 3 = BitVec.ofNat 64 (8 * j) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    rw [hsh, ← BitVec.ofNat_add]
  have haddr_d : BitVec.ofNat 64 dst + ((BitVec.ofNat 64 i + BitVec.ofNat 64 j) <<< 3) = BitVec.ofNat 64 (dst + 8 * (i + j)) := by
    have hsh : (BitVec.ofNat 64 i + BitVec.ofNat 64 j) <<< 3 = BitVec.ofNat 64 (8 * (i + j)) := by
      rw [← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    rw [hsh, ← BitVec.ofNat_add]
  rcases step_slli (regions := regions) (Prog.f_348 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (BitVec.ofNat 64 j <<< 3) := by rw [hrd_1 (by decide), ha4]; rfl
  have hp_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a2_1 : s_1.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_1 .x12 (by decide), ha2]
  rcases step_add (regions := regions) (Prog.f_349 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x5 = (BitVec.ofNat 64 y + (BitVec.ofNat 64 j <<< 3)) := by rw [hrd_2 (by decide), h_a2_1, hval_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp_2 := hp_1.step hfr_2 (by decide)
  rcases step_ld (Prog.f_350 s_2 hpc_2) hpc_2
    (by rw [hval_2, haddr_y, bv64_add_zero]; exact (hy.acc_limb j (by omega)).1)
    (by rw [hval_2, haddr_y, bv64_add_zero]; exact (hy.acc_limb j (by omega)).2 false)
    with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x6 = yj := by rw [hval_2, haddr_y, bv64_add_zero] at hrd_3; rw [hrd_3 (by decide), getMem_of_mem_eq hmem_2]; exact hyj
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hp_3 := hp_2.step hfr_3 (by decide)
  have h_a5_3 : s_3.getReg .x15 = xi := by rw [hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_mul (regions := regions) (Prog.f_351 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (xi * yj)
  have hval_4 : s_4.getReg .x7 = w_4 := by rw [hrd_4 (by decide), h_a5_3, hval_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hp_4 := hp_3.step hfr_4 (by decide)
  have h_a5_4 : s_4.getReg .x15 = xi := by rw [hfr_4 .x15 (by decide), h_a5_3]
  have h_t1_4 : s_4.getReg .x6 = yj := by rw [hfr_4 .x6 (by decide), hval_3]
  rcases step_mulhu (regions := regions) (Prog.f_352 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (rv64_mulhu xi yj)
  have hval_5 : s_5.getReg .x28 = w_5 := by rw [hrd_5 (by decide), h_a5_4, h_t1_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hp_5 := hp_4.step hfr_5 (by decide)
  have h_a3_5 : s_5.getReg .x13 = BitVec.ofNat 64 i := by rw [hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  have h_a4_5 : s_5.getReg .x14 = BitVec.ofNat 64 j := by rw [hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), ha4]
  rcases step_add (regions := regions) (Prog.f_353 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x5 = (BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by rw [hrd_6 (by decide), h_a3_5, h_a4_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hp_6 := hp_5.step hfr_6 (by decide)
  rcases step_slli (regions := regions) (Prog.f_354 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  have hval_7 : s_7.getReg .x5 = ((BitVec.ofNat 64 i + BitVec.ofNat 64 j) <<< 3) := by rw [hrd_7 (by decide), hval_6]; rfl
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hp_7 := hp_6.step hfr_7 (by decide)
  have h_a0_7 : s_7.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  rcases step_add (regions := regions) (Prog.f_355 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  have hval_8 : s_8.getReg .x5 = (BitVec.ofNat 64 dst + ((BitVec.ofNat 64 i + BitVec.ofNat 64 j) <<< 3)) := by rw [hrd_8 (by decide), h_a0_7, hval_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hp_8 := hp_7.step hfr_8 (by decide)
  rcases step_ld (Prog.f_356 s_8 hpc_8) hpc_8
    (by rw [hval_8, haddr_d, bv64_add_zero]; exact (hdst.acc_limb (i + j) (by omega)).1)
    (by rw [hval_8, haddr_d, bv64_add_zero]; exact (hdst.acc_limb (i + j) (by omega)).2 false)
    with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  have hval_9 : s_9.getReg .x29 = cur := by rw [hval_8, haddr_d, bv64_add_zero] at hrd_9; rw [hrd_9 (by decide), getMem_of_mem_eq hmem_8]; exact hcur
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hp_9 := hp_8.step hfr_9 (by decide)
  have h_t2_9 : s_9.getReg .x7 = w_4 := by rw [hfr_9 .x7 (by decide), hfr_8 .x7 (by decide), hfr_7 .x7 (by decide), hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_357 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (cur + w_4)
  have hval_10 : s_10.getReg .x30 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t2_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hp_10 := hp_9.step hfr_10 (by decide)
  have h_t4_10 : s_10.getReg .x29 = cur := by rw [hfr_10 .x29 (by decide), hval_9]
  rcases step_sltu (regions := regions) (Prog.f_358 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (if BitVec.ult w_10 cur then 1#64 else 0#64)
  have hval_11 : s_11.getReg .x31 = w_11 := by rw [hrd_11 (by decide), hval_10, h_t4_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hp_11 := hp_10.step hfr_11 (by decide)
  have h_t3_11 : s_11.getReg .x28 = w_5 := by rw [hfr_11 .x28 (by decide), hfr_10 .x28 (by decide), hfr_9 .x28 (by decide), hfr_8 .x28 (by decide), hfr_7 .x28 (by decide), hfr_6 .x28 (by decide), hval_5]
  rcases step_add (regions := regions) (Prog.f_359 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_5 + w_11)
  have hval_12 : s_12.getReg .x28 = w_12 := by rw [hrd_12 (by decide), h_t3_11, hval_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hp_12 := hp_11.step hfr_12 (by decide)
  have h_t5_12 : s_12.getReg .x30 = w_10 := by rw [hfr_12 .x30 (by decide), hfr_11 .x30 (by decide), hval_10]
  have h_a6_12 : s_12.getReg .x16 = carry := by rw [hfr_12 .x16 (by decide), hfr_11 .x16 (by decide), hfr_10 .x16 (by decide), hfr_9 .x16 (by decide), hfr_8 .x16 (by decide), hfr_7 .x16 (by decide), hfr_6 .x16 (by decide), hfr_5 .x16 (by decide), hfr_4 .x16 (by decide), hfr_3 .x16 (by decide), hfr_2 .x16 (by decide), hfr_1 .x16 (by decide), ha6]
  rcases step_add (regions := regions) (Prog.f_360 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (w_10 + carry)
  have hval_13 : s_13.getReg .x29 = w_13 := by rw [hrd_13 (by decide), h_t5_12, h_a6_12]
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hp_13 := hp_12.step hfr_13 (by decide)
  have h_t5_13 : s_13.getReg .x30 = w_10 := by rw [hfr_13 .x30 (by decide), h_t5_12]
  rcases step_sltu (regions := regions) (Prog.f_361 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (if BitVec.ult w_13 w_10 then 1#64 else 0#64)
  have hval_14 : s_14.getReg .x31 = w_14 := by rw [hrd_14 (by decide), hval_13, h_t5_13]
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have hp_14 := hp_13.step hfr_14 (by decide)
  have h_t3_14 : s_14.getReg .x28 = w_12 := by rw [hfr_14 .x28 (by decide), hfr_13 .x28 (by decide), hval_12]
  rcases step_add (regions := regions) (Prog.f_362 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_12 + w_14)
  have hval_15 : s_15.getReg .x16 = w_15 := by rw [hrd_15 (by decide), h_t3_14, hval_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have hp_15 := hp_14.step hfr_15 (by decide)
  have h_t0_15 : s_15.getReg .x5 = (BitVec.ofNat 64 dst + ((BitVec.ofNat 64 i + BitVec.ofNat 64 j) <<< 3)) := by rw [hfr_15 .x5 (by decide), hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hfr_9 .x5 (by decide), hval_8]
  have h_t4_15 : s_15.getReg .x29 = w_13 := by rw [hfr_15 .x29 (by decide), hfr_14 .x29 (by decide), hval_13]
  rcases step_sd (Prog.f_363 s_15 hpc_15) hpc_15
    (by rw [h_t0_15, haddr_d, bv64_add_zero]; exact (hdst.acc_limb (i + j) (by omega)).1)
    (by rw [h_t0_15, haddr_d, bv64_add_zero]; exact (hdst.acc_limb (i + j) (by omega)).2 true)
    with ⟨s_16, hr_16, hpc_16, hms_16, hmo_16, hfr_16⟩
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hp_16 := hp_15.of_all hfr_16
  have h_a4_16 : s_16.getReg .x14 = BitVec.ofNat 64 j := by rw [hfr_16 .x14, hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), h_a4_5]
  rcases step_addi (regions := regions) (Prog.f_364 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  have hval_17 : s_17.getReg .x14 = (BitVec.ofNat 64 j + signExtend12 1#12) := by rw [hrd_17 (by decide), h_a4_16]
  have hrun_17 := RunsWithin.thenDo hrun_16 hr_17
  have hp_17 := hp_16.step hfr_17 (by decide)
  have h_a0_17 : s_17.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_17 .x10 (by decide), hfr_16 .x10, hfr_15 .x10 (by decide), hfr_14 .x10 (by decide), hfr_13 .x10 (by decide), hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hfr_9 .x10 (by decide), hfr_8 .x10 (by decide), h_a0_7]
  have h_a1_17 : s_17.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_17 .x11 (by decide), hfr_16 .x11, hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  have h_a2_17 : s_17.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_17 .x12 (by decide), hfr_16 .x12, hfr_15 .x12 (by decide), hfr_14 .x12 (by decide), hfr_13 .x12 (by decide), hfr_12 .x12 (by decide), hfr_11 .x12 (by decide), hfr_10 .x12 (by decide), hfr_9 .x12 (by decide), hfr_8 .x12 (by decide), hfr_7 .x12 (by decide), hfr_6 .x12 (by decide), hfr_5 .x12 (by decide), hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), h_a2_1]
  have h_a3_17 : s_17.getReg .x13 = BitVec.ofNat 64 i := by rw [hfr_17 .x13 (by decide), hfr_16 .x13, hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), h_a3_5]
  have h_a5_17 : s_17.getReg .x15 = xi := by rw [hfr_17 .x15 (by decide), hfr_16 .x15, hfr_15 .x15 (by decide), hfr_14 .x15 (by decide), hfr_13 .x15 (by decide), hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), h_a5_4]
  have h_a6_17 : s_17.getReg .x16 = w_15 := by rw [hfr_17 .x16 (by decide), hfr_16 .x16, hval_15]
  have h_a7_17 : s_17.getReg .x17 = BitVec.ofNat 64 (4 - i) := by rw [hfr_17 .x17 (by decide), hfr_16 .x17, hfr_15 .x17 (by decide), hfr_14 .x17 (by decide), hfr_13 .x17 (by decide), hfr_12 .x17 (by decide), hfr_11 .x17 (by decide), hfr_10 .x17 (by decide), hfr_9 .x17 (by decide), hfr_8 .x17 (by decide), hfr_7 .x17 (by decide), hfr_6 .x17 (by decide), hfr_5 .x17 (by decide), hfr_4 .x17 (by decide), hfr_3 .x17 (by decide), hfr_2 .x17 (by decide), hfr_1 .x17 (by decide), ha7]
  have ha4_f : s_17.getReg .x14 = BitVec.ofNat 64 (j + 1) := by
    rw [hval_17]; exact bv64_add_off j 1 _ rfl
  have hstore : s_17.getMem (BitVec.ofNat 64 (dst + 8 * (i + j))) = w_13 := by
    rw [getMem_of_mem_eq hm_17]
    rw [h_t0_15, haddr_d, bv64_add_zero, h_t4_15] at hms_16
    exact hms_16
  have hother : ∀ a, a ≠ BitVec.ofNat 64 (dst + 8 * (i + j)) → s_17.getMem a = s.getMem a := by
    intro a hne
    rw [getMem_of_mem_eq hm_17]
    rw [h_t0_15, haddr_d, bv64_add_zero] at hmo_16
    exact (hmo_16 a hne).trans (getMem_of_mem_eq hmem_15 a)
  have hmac : w_13.toNat + 2 ^ 64 * w_15.toNat = cur.toNat + xi.toNat * yj.toNat + carry.toNat :=
    mul_mac_step cur xi yj carry
  by_cases hlt : j + 1 < 4 - i
  · have hslt : BitVec.slt (s_17.getReg .x14) (s_17.getReg .x17) = true := by
      have hi4 : i < 4 := by omega
      have hj4 : j < 4 := by omega
      rw [ha4_f, h_a7_17]; interval_cases i <;> interval_cases j <;> (try omega) <;> decide
    rcases step_blt_true (regions := regions) (Prog.f_365 s_17 hpc_17) hpc_17 hslt
      (target := 348) (by decide) with ⟨sb, hrb, hpcb, hmb, hfrb⟩
    exact ⟨sb, w_13, w_15, RunsWithin.thenDo hrun_17 hrb, by simp [hlt, hpcb],
      (hfrb .x10).trans h_a0_17, (hfrb .x11).trans h_a1_17, (hfrb .x12).trans h_a2_17,
      (hfrb .x13).trans h_a3_17, (hfrb .x14).trans ha4_f, (hfrb .x15).trans h_a5_17,
      (hfrb .x16).trans h_a6_17, (hfrb .x17).trans h_a7_17,
      (getMem_of_mem_eq hmb _).trans hstore,
      fun a hne => (getMem_of_mem_eq hmb a).trans (hother a hne),
      hmac, hp_17.of_all hfrb⟩
  · have hslt : BitVec.slt (s_17.getReg .x14) (s_17.getReg .x17) = false := by
      have hi4 : i < 4 := by omega
      have hj4 : j < 4 := by omega
      rw [ha4_f, h_a7_17]; interval_cases i <;> interval_cases j <;> (try omega) <;> decide
    rcases step_blt_false (regions := regions) (Prog.f_365 s_17 hpc_17) hpc_17 hslt
      with ⟨sb, hrb, hpcb, hmb, hfrb⟩
    exact ⟨sb, w_13, w_15, RunsWithin.thenDo hrun_17 hrb, by simp [hlt, hpcb],
      (hfrb .x10).trans h_a0_17, (hfrb .x11).trans h_a1_17, (hfrb .x12).trans h_a2_17,
      (hfrb .x13).trans h_a3_17, (hfrb .x14).trans ha4_f, (hfrb .x15).trans h_a5_17,
      (hfrb .x16).trans h_a6_17, (hfrb .x17).trans h_a7_17,
      (getMem_of_mem_eq hmb _).trans hstore,
      fun a hne => (getMem_of_mem_eq hmb a).trans (hother a hne),
      hmac, hp_17.of_all hfrb⟩

private theorem step_mul_i_head (regions : MemoryRegions) (s : State)
    (dst x y i : Nat) (xi : Word)
    (hpc : s.pc = pcOf 341)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 i)
    (hi : i < 4) (hx : ScratchSlot regions x)
    (hxi : s.getMem (BitVec.ofNat 64 (x + 8 * i)) = xi) :
    ∃ s', RunsWithin regions Prog.image s s' 7 ∧
      s'.pc = pcOf 348 ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 dst ∧
      s'.getReg .x11 = BitVec.ofNat 64 x ∧
      s'.getReg .x12 = BitVec.ofNat 64 y ∧
      s'.getReg .x13 = BitVec.ofNat 64 i ∧
      s'.getReg .x14 = BitVec.ofNat 64 0 ∧
      s'.getReg .x15 = xi ∧
      s'.getReg .x16 = 0#64 ∧
      s'.getReg .x17 = BitVec.ofNat 64 (4 - i) ∧
      PreservesCalleeSaved s s' := by
  have haddr_x : BitVec.ofNat 64 x + (BitVec.ofNat 64 i <<< 3) = BitVec.ofNat 64 (x + 8 * i) := by
    have hsh : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    rw [hsh, ← BitVec.ofNat_add]
  rcases step_slli (regions := regions) (Prog.f_341 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (BitVec.ofNat 64 i <<< 3) := by rw [hrd_1 (by decide), ha3]; rfl
  have hp_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a1_1 : s_1.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_1 .x11 (by decide), ha1]
  rcases step_add (regions := regions) (Prog.f_342 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x5 = (BitVec.ofNat 64 x + (BitVec.ofNat 64 i <<< 3)) := by rw [hrd_2 (by decide), h_a1_1, hval_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp_2 := hp_1.step hfr_2 (by decide)
  rcases step_ld (Prog.f_343 s_2 hpc_2) hpc_2
    (by rw [hval_2, haddr_x, bv64_add_zero]; exact (hx.acc_limb i hi).1)
    (by rw [hval_2, haddr_x, bv64_add_zero]; exact (hx.acc_limb i hi).2 false)
    with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x15 = xi := by rw [hval_2, haddr_x, bv64_add_zero] at hrd_3; rw [hrd_3 (by decide), getMem_of_mem_eq hmem_2]; exact hxi
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hp_3 := hp_2.step hfr_3 (by decide)
  rcases step_addi (regions := regions) (Prog.f_344 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  have hval_4 : s_4.getReg .x14 = 0#64 := by rw [hrd_4 (by decide), getReg_x0]; rfl
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hp_4 := hp_3.step hfr_4 (by decide)
  rcases step_addi (regions := regions) (Prog.f_345 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x16 = 0#64 := by rw [hrd_5 (by decide), getReg_x0]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hp_5 := hp_4.step hfr_5 (by decide)
  rcases step_addi (regions := regions) (Prog.f_346 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x17 = (4#64) := by rw [hrd_6 (by decide), getReg_x0]; rfl
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hp_6 := hp_5.step hfr_6 (by decide)
  have h_a3_6 : s_6.getReg .x13 = BitVec.ofNat 64 i := by rw [hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  rcases step_sub (regions := regions) (Prog.f_347 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  have hval_7 : s_7.getReg .x17 = ((4#64) - BitVec.ofNat 64 i) := by rw [hrd_7 (by decide), hval_6, h_a3_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hp_7 := hp_6.step hfr_7 (by decide)
  have h_a0_7 : s_7.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have h_a1_7 : s_7.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), h_a1_1]
  have h_a2_7 : s_7.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_7 .x12 (by decide), hfr_6 .x12 (by decide), hfr_5 .x12 (by decide), hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), hfr_1 .x12 (by decide), ha2]
  have h_a3_7 : s_7.getReg .x13 = BitVec.ofNat 64 i := by rw [hfr_7 .x13 (by decide), h_a3_6]
  have h_a4_7 : s_7.getReg .x14 = 0#64 := by rw [hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hval_4]
  have h_a5_7 : s_7.getReg .x15 = xi := by rw [hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hval_3]
  have h_a6_7 : s_7.getReg .x16 = 0#64 := by rw [hfr_7 .x16 (by decide), hfr_6 .x16 (by decide), hval_5]
  have ha7_f : s_7.getReg .x17 = BitVec.ofNat 64 (4 - i) := by
    rw [hval_7]; interval_cases i <;> decide
  exact ⟨s_7, hrun_7, hpc_7, hmem_7,
    h_a0_7, h_a1_7, h_a2_7, h_a3_7, h_a4_7, h_a5_7, h_a6_7, ha7_f, hp_7⟩

private theorem step_mul_i_tail (regions : MemoryRegions) (s : State)
    (dst x y i : Nat)
    (hpc : s.pc = pcOf 366)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 i)
    (hi : i < 4) :
    ∃ s', RunsWithin regions Prog.image s s' 3 ∧
      s'.pc = pcOf (if i + 1 < 4 then 341 else 369) ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 dst ∧
      s'.getReg .x11 = BitVec.ofNat 64 x ∧
      s'.getReg .x12 = BitVec.ofNat 64 y ∧
      s'.getReg .x13 = BitVec.ofNat 64 (i + 1) ∧
      PreservesCalleeSaved s s' := by
  rcases step_addi (regions := regions) (Prog.f_366 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_367 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ha3_2 : s2.getReg .x13 = BitVec.ofNat 64 (i + 1) := by
    rw [hfr2 .x13 (by decide), hrd1 (by decide), ha3]; exact bv64_add_off i 1 _ rfl
  have ht0_2 : s2.getReg .x5 = 4#64 := by rw [hrd2 (by decide), getReg_x0]; rfl
  have hp2 : PreservesCalleeSaved s s2 := ((PreservesCalleeSaved.refl s).step hfr1 (by decide)).step hfr2 (by decide)
  by_cases hlt : i + 1 < 4
  · have hslt : BitVec.slt (s2.getReg .x13) (s2.getReg .x5) = true := by
      rw [ha3_2, ht0_2]; interval_cases i <;> (try omega) <;> decide
    rcases step_blt_true (regions := regions) (Prog.f_368 s2 hpc2) hpc2 hslt (target := 341) (by decide) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
    exact ⟨s3, (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3), by simp [hlt, hpc3], hm3.trans (hm2.trans hm1),
      by rw [hfr3 .x10, hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0],
      by rw [hfr3 .x11, hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1],
      by rw [hfr3 .x12, hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2],
      (hfr3 .x13).trans ha3_2, hp2.of_all hfr3⟩
  · have hslt : BitVec.slt (s2.getReg .x13) (s2.getReg .x5) = false := by
      have hi3 : i = 3 := by omega
      rw [ha3_2, ht0_2, hi3]; decide
    rcases step_blt_false (regions := regions) (Prog.f_368 s2 hpc2) hpc2 hslt with ⟨s3, hr3, hpc3, hm3, hfr3⟩
    exact ⟨s3, (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3), by simp [hlt, hpc3], hm3.trans (hm2.trans hm1),
      by rw [hfr3 .x10, hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0],
      by rw [hfr3 .x11, hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1],
      by rw [hfr3 .x12, hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2],
      (hfr3 .x13).trans ha3_2, hp2.of_all hfr3⟩

theorem spec_i256_mul (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 336)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hdisj_x : dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (hdisj_y : dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 250 ∧
      s'.pc = pcOf retIdx ∧
      read256Bv s' dst = read256Bv s x * read256Bv s y ∧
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
  rcases step_sd (Prog.f_336 s hpc) hpc
    (by rw [ha0, bv64_add_zero]; exact hdst.acc0.1) (by rw [ha0, bv64_add_zero]; exact hdst.acc0.2 true) with ⟨z1, hrz1, hpcz1, hmsz1, hmoz1, hfrz1⟩
  rcases step_sd (Prog.f_337 z1 hpcz1) hpcz1
    (by rw [hfrz1 .x10, ha0, bv64_add_off dst 8 _ rfl]; exact hdst.acc8.1)
    (by rw [hfrz1 .x10, ha0, bv64_add_off dst 8 _ rfl]; exact hdst.acc8.2 true) with ⟨z2, hrz2, hpcz2, hmsz2, hmoz2, hfrz2⟩
  rcases step_sd (Prog.f_338 z2 hpcz2) hpcz2
    (by rw [hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 16 _ rfl]; exact hdst.acc16.1)
    (by rw [hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 16 _ rfl]; exact hdst.acc16.2 true) with ⟨z3, hrz3, hpcz3, hmsz3, hmoz3, hfrz3⟩
  rcases step_sd (Prog.f_339 z3 hpcz3) hpcz3
    (by rw [hfrz3 .x10, hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 24 _ rfl]; exact hdst.acc24.1)
    (by rw [hfrz3 .x10, hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 24 _ rfl]; exact hdst.acc24.2 true) with ⟨z4, hrz4, hpcz4, hmsz4, hmoz4, hfrz4⟩
  rcases step_addi (regions := regions) (Prog.f_340 z4 hpcz4) hpcz4 with ⟨z5, hrz5, hpcz5, hmz5, hrdz5, hfrz5⟩
  have hrun_z : RunsWithin regions Prog.image s z5 5 := (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrz1 hrz2) hrz3) hrz4) hrz5)
  have hp_z : PreservesCalleeSaved s z5 :=
    (((((PreservesCalleeSaved.refl s).of_all hfrz1).of_all hfrz2).of_all hfrz3).of_all hfrz4).step hfrz5 (by decide)
  have hmout_z : MemEqOutside s z5 dst (dst + 32) := by
    rw [ha0, bv64_add_zero] at hmoz1
    rw [hfrz1 .x10, ha0, bv64_add_off dst 8 _ rfl] at hmoz2
    rw [hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 16 _ rfl] at hmoz3
    rw [hfrz3 .x10, hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 24 _ rfl] at hmoz4
    exact ((memEqOutside_of_store hmoz1 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt).trans
          ((memEqOutside_of_store hmoz2 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt).trans
          ((memEqOutside_of_store hmoz3 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt).trans
          (memEqOutside_of_store hmoz4 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt)))).trans (memEqOutside_of_mem_eq hmz5)
  have hz_d : ∀ l < 4, z5.getMem (BitVec.ofNat 64 (dst + 8 * l)) = 0#64 := by
    intro l hl
    rw [ha0, bv64_add_zero, getReg_x0] at hmsz1
    rw [hfrz1 .x10, ha0, bv64_add_off dst 8 _ rfl, getReg_x0] at hmsz2
    rw [hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 16 _ rfl, getReg_x0] at hmsz3
    rw [hfrz3 .x10, hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 24 _ rfl, getReg_x0] at hmsz4
    rw [ha0, bv64_add_zero] at hmoz1
    rw [hfrz1 .x10, ha0, bv64_add_off dst 8 _ rfl] at hmoz2
    rw [hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 16 _ rfl] at hmoz3
    rw [hfrz3 .x10, hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 24 _ rfl] at hmoz4
    rw [getMem_of_mem_eq hmz5]
    interval_cases l
    · rw [hmoz4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmoz3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmoz2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; simpa using hmsz1
    · rw [hmoz4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmoz3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hmsz2
    · rw [hmoz4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hmsz3
    · exact hmsz4
  have hread_x : ∀ (st : State), MemEqOutside s st dst (dst + 32) → ∀ l < 4,
      st.getMem (BitVec.ofNat 64 (x + 8 * l)) = s.getMem (BitVec.ofNat 64 (x + 8 * l)) := by
    intro st hm l hl
    exact hm _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdisj_x with h | h <;> omega)
  have hread_y : ∀ (st : State), MemEqOutside s st dst (dst + 32) → ∀ l < 4,
      st.getMem (BitVec.ofNat 64 (y + 8 * l)) = s.getMem (BitVec.ofNat 64 (y + 8 * l)) := by
    intro st hm l hl
    exact hm _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rcases hdisj_y with h | h <;> omega)
  have ha0_z5 : z5.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfrz5 .x10 (by decide), hfrz4 .x10, hfrz3 .x10, hfrz2 .x10, hfrz1 .x10, ha0]
  have ha1_z5 : z5.getReg .x11 = BitVec.ofNat 64 x := by rw [hfrz5 .x11 (by decide), hfrz4 .x11, hfrz3 .x11, hfrz2 .x11, hfrz1 .x11, ha1]
  have ha2_z5 : z5.getReg .x12 = BitVec.ofNat 64 y := by rw [hfrz5 .x12 (by decide), hfrz4 .x12, hfrz3 .x12, hfrz2 .x12, hfrz1 .x12, ha2]
  have ha3_z5 : z5.getReg .x13 = BitVec.ofNat 64 0 := by rw [hrdz5 (by decide), getReg_x0]; rfl
  -- Row i = 0
  rcases step_mul_i_head regions z5 dst x y 0 x0 hpcz5 ha0_z5 ha1_z5 ha2_z5 ha3_z5 (by omega) hx (by simpa using hread_x z5 hmout_z 0 (by omega))
    with ⟨r0h, hrr0h, hpcr0h, hmr0h, ha0_r0h, ha1_r0h, ha2_r0h, ha3_r0h, ha4_r0h, ha5_r0h, ha6_r0h, ha7_r0h, hpr0h⟩
  have hmout_r0h : MemEqOutside s r0h dst (dst + 32) := hmout_z.trans (memEqOutside_of_mem_eq hmr0h)
  rcases step_mul_j regions r0h dst x y 0 0 x0 y0 0#64 0#64 hpcr0h ha0_r0h ha1_r0h ha2_r0h ha3_r0h ha4_r0h ha5_r0h ha6_r0h ha7_r0h (by omega) hdst hy
    (by simpa using hread_y r0h hmout_r0h 0 (by omega)) (by rw [getMem_of_mem_eq hmr0h]; exact hz_d 0 (by omega))
    with ⟨r00, d00, c00, hrr00, hpcr00, ha0_r00, ha1_r00, ha2_r00, ha3_r00, ha4_r00, ha5_r00, ha6_r00, ha7_r00, hmd00, hmo00, hmac00, hpr00⟩
  simp only [show (0 + 1 < 4 - 0) = True from by decide, ↓reduceIte] at hpcr00
  have hmout_r00 : MemEqOutside s r00 dst (dst + 32) := hmout_r0h.trans (memEqOutside_of_store hmo00 (by omega) (by omega) hdst_lt)
  rcases step_mul_j regions r00 dst x y 0 1 x0 y1 0#64 c00 hpcr00 ha0_r00 ha1_r00 ha2_r00 ha3_r00 ha4_r00 ha5_r00 ha6_r00 ha7_r00 (by omega) hdst hy
    (by simpa using hread_y r00 hmout_r00 1 (by omega)) (by rw [hmo00 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr0h]; exact hz_d 1 (by omega))
    with ⟨r01, d01, c01, hrr01, hpcr01, ha0_r01, ha1_r01, ha2_r01, ha3_r01, ha4_r01, ha5_r01, ha6_r01, ha7_r01, hmd01, hmo01, hmac01, hpr01⟩
  simp only [show (1 + 1 < 4 - 0) = True from by decide, ↓reduceIte] at hpcr01
  have hmout_r01 : MemEqOutside s r01 dst (dst + 32) := hmout_r00.trans (memEqOutside_of_store hmo01 (by omega) (by omega) hdst_lt)
  rcases step_mul_j regions r01 dst x y 0 2 x0 y2 0#64 c01 hpcr01 ha0_r01 ha1_r01 ha2_r01 ha3_r01 ha4_r01 ha5_r01 ha6_r01 ha7_r01 (by omega) hdst hy
    (by simpa using hread_y r01 hmout_r01 2 (by omega))
    (by rw [hmo01 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo00 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr0h]; exact hz_d 2 (by omega))
    with ⟨r02, d02, c02, hrr02, hpcr02, ha0_r02, ha1_r02, ha2_r02, ha3_r02, ha4_r02, ha5_r02, ha6_r02, ha7_r02, hmd02, hmo02, hmac02, hpr02⟩
  simp only [show (2 + 1 < 4 - 0) = True from by decide, ↓reduceIte] at hpcr02
  have hmout_r02 : MemEqOutside s r02 dst (dst + 32) := hmout_r01.trans (memEqOutside_of_store hmo02 (by omega) (by omega) hdst_lt)
  rcases step_mul_j regions r02 dst x y 0 3 x0 y3 0#64 c02 hpcr02 ha0_r02 ha1_r02 ha2_r02 ha3_r02 ha4_r02 ha5_r02 ha6_r02 ha7_r02 (by omega) hdst hy
    (by simpa using hread_y r02 hmout_r02 3 (by omega))
    (by rw [hmo02 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo01 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo00 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr0h]; exact hz_d 3 (by omega))
    with ⟨r03, d03, c03, hrr03, hpcr03, ha0_r03, ha1_r03, ha2_r03, ha3_r03, _, _, _, _, hmd03, hmo03, hmac03, hpr03⟩
  simp only [show (3 + 1 < 4 - 0) = False from by decide, ↓reduceIte] at hpcr03
  have hmout_r03 : MemEqOutside s r03 dst (dst + 32) := hmout_r02.trans (memEqOutside_of_store hmo03 (by omega) (by omega) hdst_lt)
  rcases step_mul_i_tail regions r03 dst x y 0 hpcr03 ha0_r03 ha1_r03 ha2_r03 ha3_r03 (by omega)
    with ⟨r0t, hrr0t, hpcr0t, hmr0t, ha0_r0t, ha1_r0t, ha2_r0t, ha3_r0t, hpr0t⟩
  simp only [show (0 + 1 < 4) = True from by decide, ↓reduceIte] at hpcr0t
  have hmout_r0t : MemEqOutside s r0t dst (dst + 32) := hmout_r03.trans (memEqOutside_of_mem_eq hmr0t)
  have hr0_d0 : r0t.getMem (BitVec.ofNat 64 dst) = d00 := by
    rw [getMem_of_mem_eq hmr0t, hmo03 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo02 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo01 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; simpa using hmd00
  have hr0_d1 : r0t.getMem (BitVec.ofNat 64 (dst + 8)) = d01 := by
    rw [getMem_of_mem_eq hmr0t, hmo03 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo02 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hmd01
  have hr0_d2 : r0t.getMem (BitVec.ofNat 64 (dst + 16)) = d02 := by
    rw [getMem_of_mem_eq hmr0t, hmo03 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hmd02
  have hr0_d3 : r0t.getMem (BitVec.ofNat 64 (dst + 24)) = d03 := by
    rw [getMem_of_mem_eq hmr0t]; exact hmd03
  -- Row i = 1
  rcases step_mul_i_head regions r0t dst x y 1 x1 hpcr0t ha0_r0t ha1_r0t ha2_r0t ha3_r0t (by omega) hx (by simpa using hread_x r0t hmout_r0t 1 (by omega))
    with ⟨r1h, hrr1h, hpcr1h, hmr1h, ha0_r1h, ha1_r1h, ha2_r1h, ha3_r1h, ha4_r1h, ha5_r1h, ha6_r1h, ha7_r1h, hpr1h⟩
  have hmout_r1h : MemEqOutside s r1h dst (dst + 32) := hmout_r0t.trans (memEqOutside_of_mem_eq hmr1h)
  rcases step_mul_j regions r1h dst x y 1 0 x1 y0 d01 0#64 hpcr1h ha0_r1h ha1_r1h ha2_r1h ha3_r1h ha4_r1h ha5_r1h ha6_r1h ha7_r1h (by omega) hdst hy
    (by simpa using hread_y r1h hmout_r1h 0 (by omega)) (by rw [getMem_of_mem_eq hmr1h]; exact hr0_d1)
    with ⟨r10, d11, c10, hrr10, hpcr10, ha0_r10, ha1_r10, ha2_r10, ha3_r10, ha4_r10, ha5_r10, ha6_r10, ha7_r10, hmd10, hmo10, hmac10, hpr10⟩
  simp only [show (0 + 1 < 4 - 1) = True from by decide, ↓reduceIte] at hpcr10
  have hmout_r10 : MemEqOutside s r10 dst (dst + 32) := hmout_r1h.trans (memEqOutside_of_store hmo10 (by omega) (by omega) hdst_lt)
  rcases step_mul_j regions r10 dst x y 1 1 x1 y1 d02 c10 hpcr10 ha0_r10 ha1_r10 ha2_r10 ha3_r10 ha4_r10 ha5_r10 ha6_r10 ha7_r10 (by omega) hdst hy
    (by simpa using hread_y r10 hmout_r10 1 (by omega)) (by rw [hmo10 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr1h]; exact hr0_d2)
    with ⟨r11, d12, c11, hrr11, hpcr11, ha0_r11, ha1_r11, ha2_r11, ha3_r11, ha4_r11, ha5_r11, ha6_r11, ha7_r11, hmd11, hmo11, hmac11, hpr11⟩
  simp only [show (1 + 1 < 4 - 1) = True from by decide, ↓reduceIte] at hpcr11
  have hmout_r11 : MemEqOutside s r11 dst (dst + 32) := hmout_r10.trans (memEqOutside_of_store hmo11 (by omega) (by omega) hdst_lt)
  rcases step_mul_j regions r11 dst x y 1 2 x1 y2 d03 c11 hpcr11 ha0_r11 ha1_r11 ha2_r11 ha3_r11 ha4_r11 ha5_r11 ha6_r11 ha7_r11 (by omega) hdst hy
    (by simpa using hread_y r11 hmout_r11 2 (by omega))
    (by rw [hmo11 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo10 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr1h]; exact hr0_d3)
    with ⟨r12, d13, c12, hrr12, hpcr12, ha0_r12, ha1_r12, ha2_r12, ha3_r12, _, _, _, _, hmd12, hmo12, hmac12, hpr12⟩
  simp only [show (2 + 1 < 4 - 1) = False from by decide, ↓reduceIte] at hpcr12
  have hmout_r12 : MemEqOutside s r12 dst (dst + 32) := hmout_r11.trans (memEqOutside_of_store hmo12 (by omega) (by omega) hdst_lt)
  rcases step_mul_i_tail regions r12 dst x y 1 hpcr12 ha0_r12 ha1_r12 ha2_r12 ha3_r12 (by omega)
    with ⟨r1t, hrr1t, hpcr1t, hmr1t, ha0_r1t, ha1_r1t, ha2_r1t, ha3_r1t, hpr1t⟩
  simp only [show (1 + 1 < 4) = True from by decide, ↓reduceIte] at hpcr1t
  have hmout_r1t : MemEqOutside s r1t dst (dst + 32) := hmout_r12.trans (memEqOutside_of_mem_eq hmr1t)
  have hr1_d0 : r1t.getMem (BitVec.ofNat 64 dst) = d00 := by
    rw [getMem_of_mem_eq hmr1t, hmo12 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo11 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo10 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr1h]; exact hr0_d0
  have hr1_d1 : r1t.getMem (BitVec.ofNat 64 (dst + 8)) = d11 := by
    rw [getMem_of_mem_eq hmr1t, hmo12 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo11 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hmd10
  have hr1_d2 : r1t.getMem (BitVec.ofNat 64 (dst + 16)) = d12 := by
    rw [getMem_of_mem_eq hmr1t, hmo12 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hmd11
  have hr1_d3 : r1t.getMem (BitVec.ofNat 64 (dst + 24)) = d13 := by
    rw [getMem_of_mem_eq hmr1t]; exact hmd12
  -- Row i = 2
  rcases step_mul_i_head regions r1t dst x y 2 x2 hpcr1t ha0_r1t ha1_r1t ha2_r1t ha3_r1t (by omega) hx (by simpa using hread_x r1t hmout_r1t 2 (by omega))
    with ⟨r2h, hrr2h, hpcr2h, hmr2h, ha0_r2h, ha1_r2h, ha2_r2h, ha3_r2h, ha4_r2h, ha5_r2h, ha6_r2h, ha7_r2h, hpr2h⟩
  have hmout_r2h : MemEqOutside s r2h dst (dst + 32) := hmout_r1t.trans (memEqOutside_of_mem_eq hmr2h)
  rcases step_mul_j regions r2h dst x y 2 0 x2 y0 d12 0#64 hpcr2h ha0_r2h ha1_r2h ha2_r2h ha3_r2h ha4_r2h ha5_r2h ha6_r2h ha7_r2h (by omega) hdst hy
    (by simpa using hread_y r2h hmout_r2h 0 (by omega)) (by rw [getMem_of_mem_eq hmr2h]; exact hr1_d2)
    with ⟨r20, d22, c20, hrr20, hpcr20, ha0_r20, ha1_r20, ha2_r20, ha3_r20, ha4_r20, ha5_r20, ha6_r20, ha7_r20, hmd20, hmo20, hmac20, hpr20⟩
  simp only [show (0 + 1 < 4 - 2) = True from by decide, ↓reduceIte] at hpcr20
  have hmout_r20 : MemEqOutside s r20 dst (dst + 32) := hmout_r2h.trans (memEqOutside_of_store hmo20 (by omega) (by omega) hdst_lt)
  rcases step_mul_j regions r20 dst x y 2 1 x2 y1 d13 c20 hpcr20 ha0_r20 ha1_r20 ha2_r20 ha3_r20 ha4_r20 ha5_r20 ha6_r20 ha7_r20 (by omega) hdst hy
    (by simpa using hread_y r20 hmout_r20 1 (by omega)) (by rw [hmo20 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr2h]; exact hr1_d3)
    with ⟨r21, d23, c21, hrr21, hpcr21, ha0_r21, ha1_r21, ha2_r21, ha3_r21, _, _, _, _, hmd21, hmo21, hmac21, hpr21⟩
  simp only [show (1 + 1 < 4 - 2) = False from by decide, ↓reduceIte] at hpcr21
  have hmout_r21 : MemEqOutside s r21 dst (dst + 32) := hmout_r20.trans (memEqOutside_of_store hmo21 (by omega) (by omega) hdst_lt)
  rcases step_mul_i_tail regions r21 dst x y 2 hpcr21 ha0_r21 ha1_r21 ha2_r21 ha3_r21 (by omega)
    with ⟨r2t, hrr2t, hpcr2t, hmr2t, ha0_r2t, ha1_r2t, ha2_r2t, ha3_r2t, hpr2t⟩
  simp only [show (2 + 1 < 4) = True from by decide, ↓reduceIte] at hpcr2t
  have hmout_r2t : MemEqOutside s r2t dst (dst + 32) := hmout_r21.trans (memEqOutside_of_mem_eq hmr2t)
  have hr2_d0 : r2t.getMem (BitVec.ofNat 64 dst) = d00 := by
    rw [getMem_of_mem_eq hmr2t, hmo21 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo20 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr2h]; exact hr1_d0
  have hr2_d1 : r2t.getMem (BitVec.ofNat 64 (dst + 8)) = d11 := by
    rw [getMem_of_mem_eq hmr2t, hmo21 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmo20 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr2h]; exact hr1_d1
  have hr2_d2 : r2t.getMem (BitVec.ofNat 64 (dst + 16)) = d22 := by
    rw [getMem_of_mem_eq hmr2t, hmo21 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hmd20
  have hr2_d3 : r2t.getMem (BitVec.ofNat 64 (dst + 24)) = d23 := by
    rw [getMem_of_mem_eq hmr2t]; exact hmd21
  -- Row i = 3
  rcases step_mul_i_head regions r2t dst x y 3 x3 hpcr2t ha0_r2t ha1_r2t ha2_r2t ha3_r2t (by omega) hx (by simpa using hread_x r2t hmout_r2t 3 (by omega))
    with ⟨r3h, hrr3h, hpcr3h, hmr3h, ha0_r3h, ha1_r3h, ha2_r3h, ha3_r3h, ha4_r3h, ha5_r3h, ha6_r3h, ha7_r3h, hpr3h⟩
  have hmout_r3h : MemEqOutside s r3h dst (dst + 32) := hmout_r2t.trans (memEqOutside_of_mem_eq hmr3h)
  rcases step_mul_j regions r3h dst x y 3 0 x3 y0 d23 0#64 hpcr3h ha0_r3h ha1_r3h ha2_r3h ha3_r3h ha4_r3h ha5_r3h ha6_r3h ha7_r3h (by omega) hdst hy
    (by simpa using hread_y r3h hmout_r3h 0 (by omega)) (by rw [getMem_of_mem_eq hmr3h]; exact hr2_d3)
    with ⟨r30, d33, c30, hrr30, hpcr30, ha0_r30, ha1_r30, ha2_r30, ha3_r30, _, _, _, _, hmd30, hmo30, hmac30, hpr30⟩
  simp only [show (0 + 1 < 4 - 3) = False from by decide, ↓reduceIte] at hpcr30
  have hmout_r30 : MemEqOutside s r30 dst (dst + 32) := hmout_r3h.trans (memEqOutside_of_store hmo30 (by omega) (by omega) hdst_lt)
  rcases step_mul_i_tail regions r30 dst x y 3 hpcr30 ha0_r30 ha1_r30 ha2_r30 ha3_r30 (by omega)
    with ⟨r3t, hrr3t, hpcr3t, hmr3t, _, _, _, _, hpr3t⟩
  simp only [show (3 + 1 < 4) = False from by decide, ↓reduceIte] at hpcr3t
  have hmout_r3t : MemEqOutside s r3t dst (dst + 32) := hmout_r30.trans (memEqOutside_of_mem_eq hmr3t)
  have hp_all : PreservesCalleeSaved s r3t :=
    hp_z.trans (hpr0h.trans (hpr00.trans (hpr01.trans (hpr02.trans (hpr03.trans (hpr0t.trans
      (hpr1h.trans (hpr10.trans (hpr11.trans (hpr12.trans (hpr1t.trans
        (hpr2h.trans (hpr20.trans (hpr21.trans (hpr2t.trans (hpr3h.trans (hpr30.trans hpr3t)))))))))))))))))
  rcases step_jalr_ret (regions := regions) (Prog.f_369 r3t hpcr3t) hpcr3t
    ((hp_all .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
  have hrun : RunsWithin regions Prog.image s sf 250 :=
    RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_z hrr0h) hrr00) hrr01) hrr02) hrr03) hrr0t) hrr1h) hrr10) hrr11) hrr12) hrr1t) hrr2h) hrr20) hrr21) hrr2t) hrr3h) hrr30) hrr3t) hrf) (by omega)
  have hval : read256Bv sf dst = read256Bv s x * read256Bv s y := by
    have hl0 : sf.getMem (BitVec.ofNat 64 dst) = d00 := by
      rw [getMem_of_mem_eq (hmf.trans hmr3t), hmo30 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr3h]; exact hr2_d0
    have hl1 : sf.getMem (BitVec.ofNat 64 (dst + 8)) = d11 := by
      rw [getMem_of_mem_eq (hmf.trans hmr3t), hmo30 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr3h]; exact hr2_d1
    have hl2 : sf.getMem (BitVec.ofNat 64 (dst + 16)) = d22 := by
      rw [getMem_of_mem_eq (hmf.trans hmr3t), hmo30 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hmr3h]; exact hr2_d2
    have hl3 : sf.getMem (BitVec.ofNat 64 (dst + 24)) = d33 := by
      rw [getMem_of_mem_eq (hmf.trans hmr3t)]; exact hmd30
    apply BitVec.eq_of_toNat_eq
    rw [read256Bv_toNat, BitVec.toNat_mul, read256Bv_toNat, read256Bv_toNat]
    unfold read256Nat; rw [hl0, hl1, hl2, hl3]
    have h0z : (0#64 : Word).toNat = 0 := rfl
    rw [h0z] at hmac00 hmac01 hmac02 hmac03 hmac10 hmac20 hmac30
    have hsum : d00.toNat + 2 ^ 64 * d11.toNat + 2 ^ 128 * d22.toNat + 2 ^ 192 * d33.toNat +
        2 ^ 256 * (c03.toNat + c12.toNat + c21.toNat + c30.toNat +
          x1.toNat * y3.toNat + x2.toNat * y2.toNat + x3.toNat * y1.toNat +
          2 ^ 64 * (x2.toNat * y3.toNat + x3.toNat * y2.toNat) + 2 ^ 128 * (x3.toNat * y3.toNat)) =
        (x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * x2.toNat + 2 ^ 192 * x3.toNat) *
        (y0.toNat + 2 ^ 64 * y1.toNat + 2 ^ 128 * y2.toNat + 2 ^ 192 * y3.toNat) := by
      have hm01 := congrArg (2 ^ 64 * ·) hmac01
      have hm02 := congrArg (2 ^ 128 * ·) hmac02
      have hm03 := congrArg (2 ^ 192 * ·) hmac03
      have hm10 := congrArg (2 ^ 64 * ·) hmac10
      have hm11 := congrArg (2 ^ 128 * ·) hmac11
      have hm12 := congrArg (2 ^ 192 * ·) hmac12
      have hm20 := congrArg (2 ^ 128 * ·) hmac20
      have hm21 := congrArg (2 ^ 192 * ·) hmac21
      have hm30 := congrArg (2 ^ 192 * ·) hmac30
      have hLHS : d00.toNat + 2 ^ 64 * d11.toNat + 2 ^ 128 * d22.toNat + 2 ^ 192 * d33.toNat +
          2 ^ 256 * (c03.toNat + c12.toNat + c21.toNat + c30.toNat) =
          x0.toNat * y0.toNat + 2 ^ 64 * (x0.toNat * y1.toNat + x1.toNat * y0.toNat) +
          2 ^ 128 * (x0.toNat * y2.toNat + x1.toNat * y1.toNat + x2.toNat * y0.toNat) +
          2 ^ 192 * (x0.toNat * y3.toNat + x1.toNat * y2.toNat + x2.toNat * y1.toNat + x3.toNat * y0.toNat) := by
        linarith [hmac00, hm01, hm02, hm03, hm10, hm11, hm12, hm20, hm21, hm30]
      calc d00.toNat + 2 ^ 64 * d11.toNat + 2 ^ 128 * d22.toNat + 2 ^ 192 * d33.toNat +
            2 ^ 256 * (c03.toNat + c12.toNat + c21.toNat + c30.toNat +
              x1.toNat * y3.toNat + x2.toNat * y2.toNat + x3.toNat * y1.toNat +
              2 ^ 64 * (x2.toNat * y3.toNat + x3.toNat * y2.toNat) + 2 ^ 128 * (x3.toNat * y3.toNat))
          = (d00.toNat + 2 ^ 64 * d11.toNat + 2 ^ 128 * d22.toNat + 2 ^ 192 * d33.toNat +
              2 ^ 256 * (c03.toNat + c12.toNat + c21.toNat + c30.toNat)) +
            2 ^ 256 * (x1.toNat * y3.toNat + x2.toNat * y2.toNat + x3.toNat * y1.toNat +
              2 ^ 64 * (x2.toNat * y3.toNat + x3.toNat * y2.toNat) + 2 ^ 128 * (x3.toNat * y3.toNat)) := by ring
        _ = _ := by rw [hLHS]; ring
    have hlt_d := pack4_lt d00 d11 d22 d33; unfold pack4 at hlt_d
    rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_d]
  exact ⟨sf, hrun, hpcf, hval, hmout_r3t.trans (memEqOutside_of_mem_eq hmf), hp_all.of_all hfrf⟩

/-! ## 4. `udiv248_r31` (v4-mini Bitwise Restoring Division, 34 insns, `≤ 7,684` cycles) -/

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

private theorem bv64_shl1_or_shr63 (hi lo : Word) :
    ((hi <<< 1) ||| (lo >>> 63)).toNat = (2 * hi.toNat) % 2 ^ 64 + lo.toNat / 2 ^ 63 := by
  have hlo : (lo >>> 63).toNat ≤ 1 := by rw [srli63_toNat]; have := lo.isLt; omega
  rw [shl1_or_bit_toNat hi (lo >>> 63) hlo, srli63_toNat]

private theorem pack4_shl1_spec (n0 n1 n2 n3 : Word) :
    let top := (n3 >>> 63).toNat
    let n3' := (n3 <<< 1) ||| (n2 >>> 63)
    let n2' := (n2 <<< 1) ||| (n1 >>> 63)
    let n1' := (n1 <<< 1) ||| (n0 >>> 63)
    let n0' := n0 <<< 1
    top = pack4 n0 n1 n2 n3 / 2 ^ 255 ∧
    pack4 n0' n1' n2' n3' = (2 * pack4 n0 n1 n2 n3) % 2 ^ 256 := by
  intro top n3' n2' n1' n0'
  refine ⟨?_, limb4_shl1_zero n0 n1 n2 n3⟩
  have h0 := n0.isLt; have h1 := n1.isLt; have h2 := n2.isLt; have h3 := n3.isLt
  dsimp only [top]; rw [srli63_toNat]; unfold pack4; omega

private theorem pack2_shl1_or_bit_spec (r0 r1 b : Word) (hb : b.toNat ≤ 1) :
    let r2' := r1 >>> 63
    let r1' := (r1 <<< 1) ||| (r0 >>> 63)
    let r0' := (r0 <<< 1) ||| b
    r0'.toNat + 2 ^ 64 * r1'.toNat + 2 ^ 128 * r2'.toNat = 2 * pack2 r0 r1 + b.toNat ∧
    r2'.toNat ≤ 1 := by
  intro r2' r1' r0'
  have h0 := r0.isLt; have h1 := r1.isLt
  have e2 : r2'.toNat = r1.toNat / 2 ^ 63 := srli63_toNat r1
  have e1 := bv64_shl1_or_shr63 r1 r0
  have e0 := shl1_or_bit_toNat r0 b hb
  unfold pack2
  rw [e2, e1, e0]; omega

private theorem sub129_trial_spec (r0 r1 r2 d0 d1 : Word) (hr2 : r2.toNat ≤ 1)
    (hlt2d : r0.toNat + 2 ^ 64 * r1.toNat + 2 ^ 128 * r2.toNat < 2 * pack2 d0 d1) :
    let b0 : Word := if BitVec.ult r0 d0 then 1#64 else 0#64
    let t4 := r0 - d0
    let b1a : Word := if BitVec.ult r1 d1 then 1#64 else 0#64
    let tmp1 := r1 - d1
    let b1b : Word := if BitVec.ult tmp1 b0 then 1#64 else 0#64
    let t5 := tmp1 - b0
    let b1 := b1a ||| b1b
    let R := r0.toNat + 2 ^ 64 * r1.toNat + 2 ^ 128 * r2.toNat
    let D := pack2 d0 d1
    (BitVec.ult r2 b1 = true ↔ R < D) ∧
    (BitVec.ult r2 b1 = false → pack2 t4 t5 = R - D ∧ R - D < D) := by
  intro b0 t4 b1a tmp1 b1b t5 b1 R D
  have h0 := sub_borrow_nat r0 d0
  have hb0 : b0.toNat = if BitVec.ult r0 d0 then 1 else 0 := by dsimp [b0]; split_ifs <;> rfl
  have hb0_le : b0.toNat ≤ 1 := by rw [hb0]; split_ifs <;> omega
  have h1a := sub_borrow_nat r1 d1
  have h1b := sub_borrow_nat tmp1 b0
  have hb1a : b1a.toNat = if BitVec.ult r1 d1 then 1 else 0 := by dsimp [b1a]; split_ifs <;> rfl
  have hb1b : b1b.toNat = if BitVec.ult tmp1 b0 then 1 else 0 := by dsimp [b1b]; split_ifs <;> rfl
  have hnotboth : ¬(BitVec.ult r1 d1 = true ∧ BitVec.ult tmp1 b0 = true) := by
    rintro ⟨u1, u2⟩
    have hr1 := r1.isLt; have hd1 := d1.isLt
    have htmp : tmp1.toNat + d1.toNat = r1.toNat + 2 ^ 64 := by
      have : (if BitVec.ult r1 d1 then 1 else 0) = 1 := if_pos u1
      rw [this] at h1a; linarith
    simp only [BitVec.ult, decide_eq_true_eq] at u1 u2
    omega
  have hb1_eq : b1.toNat = (if BitVec.ult r1 d1 then 1 else 0) + (if BitVec.ult tmp1 b0 then 1 else 0) ∧ b1.toNat ≤ 1 := by
    change (b1a ||| b1b).toNat = _ ∧ _
    rw [BitVec.toNat_or, hb1a, hb1b]
    by_cases u1 : BitVec.ult r1 d1 = true <;> by_cases u2 : BitVec.ult tmp1 b0 = true
    · exact absurd ⟨u1, u2⟩ hnotboth
    · simp [u1, u2]
    · simp [u1, u2]
    · simp [u1, u2]
  have hcomb : pack2 t4 t5 + D = r0.toNat + 2 ^ 64 * r1.toNat + 2 ^ 128 * b1.toNat := by
    unfold D pack2
    have h0' : t4.toNat + d0.toNat = r0.toNat + 2 ^ 64 * b0.toNat := by rw [hb0]; exact h0
    have h1' : t5.toNat + d1.toNat + b0.toNat = r1.toNat + 2 ^ 64 * b1.toNat := by rw [hb1_eq.1]; linarith
    linarith
  have hlt_t45 : pack2 t4 t5 < 2 ^ 128 := pack2_lt t4 t5
  have hult_iff : BitVec.ult r2 b1 = true ↔ r2.toNat < b1.toNat := by simp [BitVec.ult]
  have hb1_le := hb1_eq.2
  constructor
  · rw [hult_iff]; dsimp only [R]; omega
  · intro hf
    have hge : b1.toNat ≤ r2.toNat := by simp [BitVec.ult] at hf; omega
    dsimp only [R, D] at hlt2d ⊢; omega

private theorem step_ud_bit_iter (regions : MemoryRegions) (s : State)
    (n0 n1 n2 n3 d0 d1 r0 r1 : Word) (rem : Nat)
    (hpc : s.pc = pcOf 373)
    (ha3 : s.getReg .x13 = n0) (ha4 : s.getReg .x14 = n1)
    (ha5 : s.getReg .x15 = n2) (ha1 : s.getReg .x11 = n3)
    (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (ht0 : s.getReg .x5 = r0) (ht1 : s.getReg .x6 = r1)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (rem + 1))
    (hrem : rem < 256) (hR_lt : pack2 r0 r1 < pack2 d0 d1) :
    let top := pack4 n0 n1 n2 n3 / 2 ^ 255
    let R' := 2 * pack2 r0 r1 + top
    let D := pack2 d0 d1
    let qbit := if R' < D then 0 else 1
    let R_next := if R' < D then R' else R' - D
    ∃ s', RunsWithin regions Prog.image s s' 30 ∧
      s'.pc = pcOf (if rem = 0 then 403 else 373) ∧
      s'.mem = s.mem ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        (2 * pack4 n0 n1 n2 n3) % 2 ^ 256 + qbit ∧
      pack2 (s'.getReg .x5) (s'.getReg .x6) = R_next ∧
      R_next < D ∧
      s'.getReg .x2 = BitVec.ofNat 64 rem ∧
      PreservesUdKeep s s' := by
  intro top R' D qbit R_next
  rcases step_srli (regions := regions) (Prog.f_373 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (n3 >>> 63)
  have hval_1 : s_1.getReg .x28 = w_1 := by rw [hrd_1 (by decide), ha1]; rfl
  have h_a1_1 : s_1.getReg .x11 = n3 := by rw [hfr_1 .x11 (by decide), ha1]
  rcases step_slli (regions := regions) (Prog.f_374 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (n3 <<< 1)
  have hval_2 : s_2.getReg .x11 = w_2 := by rw [hrd_2 (by decide), h_a1_1]; rfl
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_a5_2 : s_2.getReg .x15 = n2 := by rw [hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_srli (regions := regions) (Prog.f_375 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (n2 >>> 63)
  have hval_3 : s_3.getReg .x29 = w_3 := by rw [hrd_3 (by decide), h_a5_2]; rfl
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a1_3 : s_3.getReg .x11 = w_2 := by rw [hfr_3 .x11 (by decide), hval_2]
  rcases step_or (regions := regions) (Prog.f_376 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (w_2 ||| w_3)
  have hval_4 : s_4.getReg .x11 = w_4 := by rw [hrd_4 (by decide), h_a1_3, hval_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_a5_4 : s_4.getReg .x15 = n2 := by rw [hfr_4 .x15 (by decide), hfr_3 .x15 (by decide), h_a5_2]
  rcases step_slli (regions := regions) (Prog.f_377 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (n2 <<< 1)
  have hval_5 : s_5.getReg .x15 = w_5 := by rw [hrd_5 (by decide), h_a5_4]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have h_a4_5 : s_5.getReg .x14 = n1 := by rw [hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), ha4]
  rcases step_srli (regions := regions) (Prog.f_378 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (n1 >>> 63)
  have hval_6 : s_6.getReg .x29 = w_6 := by rw [hrd_6 (by decide), h_a4_5]; rfl
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_a5_6 : s_6.getReg .x15 = w_5 := by rw [hfr_6 .x15 (by decide), hval_5]
  rcases step_or (regions := regions) (Prog.f_379 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_5 ||| w_6)
  have hval_7 : s_7.getReg .x15 = w_7 := by rw [hrd_7 (by decide), h_a5_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_a4_7 : s_7.getReg .x14 = n1 := by rw [hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), h_a4_5]
  rcases step_slli (regions := regions) (Prog.f_380 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (n1 <<< 1)
  have hval_8 : s_8.getReg .x14 = w_8 := by rw [hrd_8 (by decide), h_a4_7]; rfl
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_a3_8 : s_8.getReg .x13 = n0 := by rw [hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  rcases step_srli (regions := regions) (Prog.f_381 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (n0 >>> 63)
  have hval_9 : s_9.getReg .x29 = w_9 := by rw [hrd_9 (by decide), h_a3_8]; rfl
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_a4_9 : s_9.getReg .x14 = w_8 := by rw [hfr_9 .x14 (by decide), hval_8]
  rcases step_or (regions := regions) (Prog.f_382 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (w_8 ||| w_9)
  have hval_10 : s_10.getReg .x14 = w_10 := by rw [hrd_10 (by decide), h_a4_9, hval_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_a3_10 : s_10.getReg .x13 = n0 := by rw [hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), h_a3_8]
  rcases step_slli (regions := regions) (Prog.f_383 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (n0 <<< 1)
  have hval_11 : s_11.getReg .x13 = w_11 := by rw [hrd_11 (by decide), h_a3_10]; rfl
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_t1_11 : s_11.getReg .x6 = r1 := by rw [hfr_11 .x6 (by decide), hfr_10 .x6 (by decide), hfr_9 .x6 (by decide), hfr_8 .x6 (by decide), hfr_7 .x6 (by decide), hfr_6 .x6 (by decide), hfr_5 .x6 (by decide), hfr_4 .x6 (by decide), hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), hfr_1 .x6 (by decide), ht1]
  rcases step_srli (regions := regions) (Prog.f_384 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (r1 >>> 63)
  have hval_12 : s_12.getReg .x7 = w_12 := by rw [hrd_12 (by decide), h_t1_11]; rfl
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have h_t1_12 : s_12.getReg .x6 = r1 := by rw [hfr_12 .x6 (by decide), h_t1_11]
  rcases step_slli (regions := regions) (Prog.f_385 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (r1 <<< 1)
  have hval_13 : s_13.getReg .x6 = w_13 := by rw [hrd_13 (by decide), h_t1_12]; rfl
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have h_t0_13 : s_13.getReg .x5 = r0 := by rw [hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hfr_9 .x5 (by decide), hfr_8 .x5 (by decide), hfr_7 .x5 (by decide), hfr_6 .x5 (by decide), hfr_5 .x5 (by decide), hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0]
  rcases step_srli (regions := regions) (Prog.f_386 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (r0 >>> 63)
  have hval_14 : s_14.getReg .x29 = w_14 := by rw [hrd_14 (by decide), h_t0_13]; rfl
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have h_t1_14 : s_14.getReg .x6 = w_13 := by rw [hfr_14 .x6 (by decide), hval_13]
  rcases step_or (regions := regions) (Prog.f_387 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_13 ||| w_14)
  have hval_15 : s_15.getReg .x6 = w_15 := by rw [hrd_15 (by decide), h_t1_14, hval_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have h_t0_15 : s_15.getReg .x5 = r0 := by rw [hfr_15 .x5 (by decide), hfr_14 .x5 (by decide), h_t0_13]
  rcases step_slli (regions := regions) (Prog.f_388 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (r0 <<< 1)
  have hval_16 : s_16.getReg .x5 = w_16 := by rw [hrd_16 (by decide), h_t0_15]; rfl
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have h_t3_16 : s_16.getReg .x28 = w_1 := by rw [hfr_16 .x28 (by decide), hfr_15 .x28 (by decide), hfr_14 .x28 (by decide), hfr_13 .x28 (by decide), hfr_12 .x28 (by decide), hfr_11 .x28 (by decide), hfr_10 .x28 (by decide), hfr_9 .x28 (by decide), hfr_8 .x28 (by decide), hfr_7 .x28 (by decide), hfr_6 .x28 (by decide), hfr_5 .x28 (by decide), hfr_4 .x28 (by decide), hfr_3 .x28 (by decide), hfr_2 .x28 (by decide), hval_1]
  rcases step_or (regions := regions) (Prog.f_389 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (w_16 ||| w_1)
  have hval_17 : s_17.getReg .x5 = w_17 := by rw [hrd_17 (by decide), hval_16, h_t3_16]
  have hrun_17 := RunsWithin.thenDo hrun_16 hr_17
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have h_gp_17 : s_17.getReg .x3 = d0 := by rw [hfr_17 .x3 (by decide), hfr_16 .x3 (by decide), hfr_15 .x3 (by decide), hfr_14 .x3 (by decide), hfr_13 .x3 (by decide), hfr_12 .x3 (by decide), hfr_11 .x3 (by decide), hfr_10 .x3 (by decide), hfr_9 .x3 (by decide), hfr_8 .x3 (by decide), hfr_7 .x3 (by decide), hfr_6 .x3 (by decide), hfr_5 .x3 (by decide), hfr_4 .x3 (by decide), hfr_3 .x3 (by decide), hfr_2 .x3 (by decide), hfr_1 .x3 (by decide), hgp]
  rcases step_sltu (regions := regions) (Prog.f_390 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (if BitVec.ult w_17 d0 then 1#64 else 0#64)
  have hval_18 : s_18.getReg .x28 = w_18 := by rw [hrd_18 (by decide), hval_17, h_gp_17]
  have hrun_18 := RunsWithin.thenDo hrun_17 hr_18
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have h_t0_18 : s_18.getReg .x5 = w_17 := by rw [hfr_18 .x5 (by decide), hval_17]
  have h_gp_18 : s_18.getReg .x3 = d0 := by rw [hfr_18 .x3 (by decide), h_gp_17]
  rcases step_sub (regions := regions) (Prog.f_391 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  let w_19 : Word := (w_17 - d0)
  have hval_19 : s_19.getReg .x29 = w_19 := by rw [hrd_19 (by decide), h_t0_18, h_gp_18]
  have hrun_19 := RunsWithin.thenDo hrun_18 hr_19
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have h_t1_19 : s_19.getReg .x6 = w_15 := by rw [hfr_19 .x6 (by decide), hfr_18 .x6 (by decide), hfr_17 .x6 (by decide), hfr_16 .x6 (by decide), hval_15]
  have h_tp_19 : s_19.getReg .x4 = d1 := by rw [hfr_19 .x4 (by decide), hfr_18 .x4 (by decide), hfr_17 .x4 (by decide), hfr_16 .x4 (by decide), hfr_15 .x4 (by decide), hfr_14 .x4 (by decide), hfr_13 .x4 (by decide), hfr_12 .x4 (by decide), hfr_11 .x4 (by decide), hfr_10 .x4 (by decide), hfr_9 .x4 (by decide), hfr_8 .x4 (by decide), hfr_7 .x4 (by decide), hfr_6 .x4 (by decide), hfr_5 .x4 (by decide), hfr_4 .x4 (by decide), hfr_3 .x4 (by decide), hfr_2 .x4 (by decide), hfr_1 .x4 (by decide), htp]
  rcases step_sltu (regions := regions) (Prog.f_392 s_19 hpc_19) hpc_19 with ⟨s_20, hr_20, hpc_20, hm_20, hrd_20, hfr_20⟩
  let w_20 : Word := (if BitVec.ult w_15 d1 then 1#64 else 0#64)
  have hval_20 : s_20.getReg .x31 = w_20 := by rw [hrd_20 (by decide), h_t1_19, h_tp_19]
  have hrun_20 := RunsWithin.thenDo hrun_19 hr_20
  have hmem_20 : s_20.mem = s.mem := hm_20.trans hmem_19
  have h_t1_20 : s_20.getReg .x6 = w_15 := by rw [hfr_20 .x6 (by decide), h_t1_19]
  have h_tp_20 : s_20.getReg .x4 = d1 := by rw [hfr_20 .x4 (by decide), h_tp_19]
  rcases step_sub (regions := regions) (Prog.f_393 s_20 hpc_20) hpc_20 with ⟨s_21, hr_21, hpc_21, hm_21, hrd_21, hfr_21⟩
  let w_21 : Word := (w_15 - d1)
  have hval_21 : s_21.getReg .x30 = w_21 := by rw [hrd_21 (by decide), h_t1_20, h_tp_20]
  have hrun_21 := RunsWithin.thenDo hrun_20 hr_21
  have hmem_21 : s_21.mem = s.mem := hm_21.trans hmem_20
  have h_t3_21 : s_21.getReg .x28 = w_18 := by rw [hfr_21 .x28 (by decide), hfr_20 .x28 (by decide), hfr_19 .x28 (by decide), hval_18]
  rcases step_sltu (regions := regions) (Prog.f_394 s_21 hpc_21) hpc_21 with ⟨s_22, hr_22, hpc_22, hm_22, hrd_22, hfr_22⟩
  let w_22 : Word := (if BitVec.ult w_21 w_18 then 1#64 else 0#64)
  have hval_22 : s_22.getReg .x12 = w_22 := by rw [hrd_22 (by decide), hval_21, h_t3_21]
  have hrun_22 := RunsWithin.thenDo hrun_21 hr_22
  have hmem_22 : s_22.mem = s.mem := hm_22.trans hmem_21
  have h_t5_22 : s_22.getReg .x30 = w_21 := by rw [hfr_22 .x30 (by decide), hval_21]
  have h_t3_22 : s_22.getReg .x28 = w_18 := by rw [hfr_22 .x28 (by decide), h_t3_21]
  rcases step_sub (regions := regions) (Prog.f_395 s_22 hpc_22) hpc_22 with ⟨s_23, hr_23, hpc_23, hm_23, hrd_23, hfr_23⟩
  let w_23 : Word := (w_21 - w_18)
  have hval_23 : s_23.getReg .x30 = w_23 := by rw [hrd_23 (by decide), h_t5_22, h_t3_22]
  have hrun_23 := RunsWithin.thenDo hrun_22 hr_23
  have hmem_23 : s_23.mem = s.mem := hm_23.trans hmem_22
  have h_t6_23 : s_23.getReg .x31 = w_20 := by rw [hfr_23 .x31 (by decide), hfr_22 .x31 (by decide), hfr_21 .x31 (by decide), hval_20]
  have h_a2_23 : s_23.getReg .x12 = w_22 := by rw [hfr_23 .x12 (by decide), hval_22]
  rcases step_or (regions := regions) (Prog.f_396 s_23 hpc_23) hpc_23 with ⟨s_24, hr_24, hpc_24, hm_24, hrd_24, hfr_24⟩
  let w_24 : Word := (w_20 ||| w_22)
  have hval_24 : s_24.getReg .x31 = w_24 := by rw [hrd_24 (by decide), h_t6_23, h_a2_23]
  have hrun_24 := RunsWithin.thenDo hrun_23 hr_24
  have hmem_24 : s_24.mem = s.mem := hm_24.trans hmem_23
  have h_a3_24 : s_24.getReg .x13 = w_11 := by rw [hfr_24 .x13 (by decide), hfr_23 .x13 (by decide), hfr_22 .x13 (by decide), hfr_21 .x13 (by decide), hfr_20 .x13 (by decide), hfr_19 .x13 (by decide), hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hval_11]
  have h_a4_24 : s_24.getReg .x14 = w_10 := by rw [hfr_24 .x14 (by decide), hfr_23 .x14 (by decide), hfr_22 .x14 (by decide), hfr_21 .x14 (by decide), hfr_20 .x14 (by decide), hfr_19 .x14 (by decide), hfr_18 .x14 (by decide), hfr_17 .x14 (by decide), hfr_16 .x14 (by decide), hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hval_10]
  have h_a5_24 : s_24.getReg .x15 = w_7 := by rw [hfr_24 .x15 (by decide), hfr_23 .x15 (by decide), hfr_22 .x15 (by decide), hfr_21 .x15 (by decide), hfr_20 .x15 (by decide), hfr_19 .x15 (by decide), hfr_18 .x15 (by decide), hfr_17 .x15 (by decide), hfr_16 .x15 (by decide), hfr_15 .x15 (by decide), hfr_14 .x15 (by decide), hfr_13 .x15 (by decide), hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hval_7]
  have h_a1_24 : s_24.getReg .x11 = w_4 := by rw [hfr_24 .x11 (by decide), hfr_23 .x11 (by decide), hfr_22 .x11 (by decide), hfr_21 .x11 (by decide), hfr_20 .x11 (by decide), hfr_19 .x11 (by decide), hfr_18 .x11 (by decide), hfr_17 .x11 (by decide), hfr_16 .x11 (by decide), hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hval_4]
  have h_t0_24 : s_24.getReg .x5 = w_17 := by rw [hfr_24 .x5 (by decide), hfr_23 .x5 (by decide), hfr_22 .x5 (by decide), hfr_21 .x5 (by decide), hfr_20 .x5 (by decide), hfr_19 .x5 (by decide), h_t0_18]
  have h_t1_24 : s_24.getReg .x6 = w_15 := by rw [hfr_24 .x6 (by decide), hfr_23 .x6 (by decide), hfr_22 .x6 (by decide), hfr_21 .x6 (by decide), h_t1_20]
  have h_t2_24 : s_24.getReg .x7 = w_12 := by rw [hfr_24 .x7 (by decide), hfr_23 .x7 (by decide), hfr_22 .x7 (by decide), hfr_21 .x7 (by decide), hfr_20 .x7 (by decide), hfr_19 .x7 (by decide), hfr_18 .x7 (by decide), hfr_17 .x7 (by decide), hfr_16 .x7 (by decide), hfr_15 .x7 (by decide), hfr_14 .x7 (by decide), hfr_13 .x7 (by decide), hval_12]
  have h_t4_24 : s_24.getReg .x29 = w_19 := by rw [hfr_24 .x29 (by decide), hfr_23 .x29 (by decide), hfr_22 .x29 (by decide), hfr_21 .x29 (by decide), hfr_20 .x29 (by decide), hval_19]
  have h_t5_24 : s_24.getReg .x30 = w_23 := by rw [hfr_24 .x30 (by decide), hval_23]
  have h_sp_24 : s_24.getReg .x2 = BitVec.ofNat 64 (rem + 1) := by rw [hfr_24 .x2 (by decide), hfr_23 .x2 (by decide), hfr_22 .x2 (by decide), hfr_21 .x2 (by decide), hfr_20 .x2 (by decide), hfr_19 .x2 (by decide), hfr_18 .x2 (by decide), hfr_17 .x2 (by decide), hfr_16 .x2 (by decide), hfr_15 .x2 (by decide), hfr_14 .x2 (by decide), hfr_13 .x2 (by decide), hfr_12 .x2 (by decide), hfr_11 .x2 (by decide), hfr_10 .x2 (by decide), hfr_9 .x2 (by decide), hfr_8 .x2 (by decide), hfr_7 .x2 (by decide), hfr_6 .x2 (by decide), hfr_5 .x2 (by decide), hfr_4 .x2 (by decide), hfr_3 .x2 (by decide), hfr_2 .x2 (by decide), hfr_1 .x2 (by decide), hsp]
  have hpk_0 : PreservesUdKeep s s := PreservesUdKeep.refl s
  have hpk_1 : PreservesUdKeep s s_1 := hpk_0.step hfr_1 (by decide)
  have hpk_2 : PreservesUdKeep s s_2 := hpk_1.step hfr_2 (by decide)
  have hpk_3 : PreservesUdKeep s s_3 := hpk_2.step hfr_3 (by decide)
  have hpk_4 : PreservesUdKeep s s_4 := hpk_3.step hfr_4 (by decide)
  have hpk_5 : PreservesUdKeep s s_5 := hpk_4.step hfr_5 (by decide)
  have hpk_6 : PreservesUdKeep s s_6 := hpk_5.step hfr_6 (by decide)
  have hpk_7 : PreservesUdKeep s s_7 := hpk_6.step hfr_7 (by decide)
  have hpk_8 : PreservesUdKeep s s_8 := hpk_7.step hfr_8 (by decide)
  have hpk_9 : PreservesUdKeep s s_9 := hpk_8.step hfr_9 (by decide)
  have hpk_10 : PreservesUdKeep s s_10 := hpk_9.step hfr_10 (by decide)
  have hpk_11 : PreservesUdKeep s s_11 := hpk_10.step hfr_11 (by decide)
  have hpk_12 : PreservesUdKeep s s_12 := hpk_11.step hfr_12 (by decide)
  have hpk_13 : PreservesUdKeep s s_13 := hpk_12.step hfr_13 (by decide)
  have hpk_14 : PreservesUdKeep s s_14 := hpk_13.step hfr_14 (by decide)
  have hpk_15 : PreservesUdKeep s s_15 := hpk_14.step hfr_15 (by decide)
  have hpk_16 : PreservesUdKeep s s_16 := hpk_15.step hfr_16 (by decide)
  have hpk_17 : PreservesUdKeep s s_17 := hpk_16.step hfr_17 (by decide)
  have hpk_18 : PreservesUdKeep s s_18 := hpk_17.step hfr_18 (by decide)
  have hpk_19 : PreservesUdKeep s s_19 := hpk_18.step hfr_19 (by decide)
  have hpk_20 : PreservesUdKeep s s_20 := hpk_19.step hfr_20 (by decide)
  have hpk_21 : PreservesUdKeep s s_21 := hpk_20.step hfr_21 (by decide)
  have hpk_22 : PreservesUdKeep s s_22 := hpk_21.step hfr_22 (by decide)
  have hpk_23 : PreservesUdKeep s s_23 := hpk_22.step hfr_23 (by decide)
  have hpk_24 : PreservesUdKeep s s_24 := hpk_23.step hfr_24 (by decide)
  have hshN := pack4_shl1_spec n0 n1 n2 n3
  have htop_le : w_1.toNat ≤ 1 := by simp [w_1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := n3.isLt; omega
  have hshR := pack2_shl1_or_bit_spec r0 r1 w_1 htop_le
  have hR'_eq : w_17.toNat + 2 ^ 64 * w_15.toNat + 2 ^ 128 * w_12.toNat = R' := by
    have htop_eq : w_1.toNat = top := hshN.1
    rw [hshR.1, htop_eq]
  have hlt2d : w_17.toNat + 2 ^ 64 * w_15.toNat + 2 ^ 128 * w_12.toNat < 2 * pack2 d0 d1 := by
    rw [hR'_eq]; dsimp only [R', D]
    have htop1 : top ≤ 1 := by dsimp only [top]; rw [← hshN.1]; exact htop_le
    omega
  have hsub := sub129_trial_spec w_17 w_15 w_12 d0 d1 hshR.2 hlt2d
  have hto_next : ∃ sn, RunsWithin regions Prog.image s_24 sn 4 ∧
      sn.pc = pcOf 401 ∧ sn.mem = s_24.mem ∧
      pack4 (sn.getReg .x13) (sn.getReg .x14) (sn.getReg .x15) (sn.getReg .x11) =
        (2 * pack4 n0 n1 n2 n3) % 2 ^ 256 + qbit ∧
      pack2 (sn.getReg .x5) (sn.getReg .x6) = R_next ∧
      sn.getReg .x2 = BitVec.ofNat 64 (rem + 1) ∧
      PreservesUdKeep s_24 sn := by
    by_cases hlt_RD : R' < D
    · have hult_t : BitVec.ult (s_24.getReg .x7) (s_24.getReg .x31) = true := by
        rw [h_t2_24, hval_24, hsub.1, hR'_eq]; exact hlt_RD
      rcases step_bltu_true (regions := regions) (target := 401) (Prog.f_397 s_24 hpc_24) hpc_24
        hult_t (by decide) with ⟨sn, hrn, hpcn, hmn, hfrn⟩
      have hr2_0 : w_12.toNat = 0 := by
        have h1 : w_12.toNat < w_24.toNat := by simp [BitVec.ult] at hult_t; rw [h_t2_24, hval_24] at hult_t; exact hult_t
        have h2 : w_24.toNat ≤ 1 := by
          dsimp only [w_24, w_20, w_22]
          by_cases a : BitVec.ult w_15 d1 = true <;> by_cases b : BitVec.ult w_21 w_18 = true <;> simp [a, b]
        omega
      refine ⟨sn, hrn.mono (by decide), hpcn, hmn, ?_, ?_, (hfrn .x2).trans h_sp_24, (PreservesUdKeep.refl _).of_all hfrn⟩
      · rw [hfrn .x13, hfrn .x14, hfrn .x15, hfrn .x11, h_a3_24, h_a4_24, h_a5_24, h_a1_24]
        simp only [qbit, hlt_RD, ↓reduceIte, Nat.add_zero]; exact hshN.2
      · rw [hfrn .x5, hfrn .x6, h_t0_24, h_t1_24]
        simp only [R_next, hlt_RD, ↓reduceIte]
        rw [← hR'_eq, hr2_0]; unfold pack2; omega
    · have hult_f : BitVec.ult (s_24.getReg .x7) (s_24.getReg .x31) = false := by
        rw [h_t2_24, hval_24]; rw [Bool.eq_false_iff]; intro ht; exact hlt_RD (by rw [← hR'_eq]; exact hsub.1.mp ht)
      rcases step_bltu_false (regions := regions) (Prog.f_397 s_24 hpc_24) hpc_24 hult_f
        with ⟨u1, hru1, hpcu1, hmu1, hfru1⟩
      rcases step_addi (regions := regions) (Prog.f_398 u1 hpcu1) hpcu1 with ⟨u2, hru2, hpcu2, hmu2, hrdu2, hfru2⟩
      rcases step_addi (regions := regions) (Prog.f_399 u2 hpcu2) hpcu2 with ⟨u3, hru3, hpcu3, hmu3, hrdu3, hfru3⟩
      rcases step_ori (regions := regions) (Prog.f_400 u3 hpcu3) hpcu3 with ⟨sn, hrn, hpcn, hmn, hrdn, hfrn⟩
      have hsub_ge := hsub.2 (by change BitVec.ult w_12 w_24 = false; rw [← h_t2_24, ← hval_24]; exact hult_f)
      have ha3_or : (w_11 ||| signExtend12 1#12).toNat = w_11.toNat + 1 := by
        have heq1 : signExtend12 1#12 = 1#64 := rfl
        rw [heq1]
        have h1 := shl1_or_bit_toNat n0 1#64 (by decide)
        have h2 : w_11.toNat = (2 * n0.toNat) % 2 ^ 64 := by
          dsimp only [w_11]; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; ring_nf
        dsimp only [w_11] at h1 ⊢; rw [h1, h2]; rfl
      refine ⟨sn, (((hru1.thenDo hru2).thenDo hru3).thenDo hrn).mono (by decide), hpcn,
        hmn.trans (hmu3.trans (hmu2.trans hmu1)), ?_, ?_,
        by rw [hfrn .x2 (by decide), hfru3 .x2 (by decide), hfru2 .x2 (by decide), hfru1 .x2, h_sp_24],
        ((((PreservesUdKeep.refl _).of_all hfru1).step hfru2 (by decide)).step hfru3 (by decide)).step hfrn (by decide)⟩
      · rw [hrdn (by decide), hfru3 .x13 (by decide), hfru2 .x13 (by decide), hfru1 .x13, h_a3_24,
            hfrn .x14 (by decide), hfru3 .x14 (by decide), hfru2 .x14 (by decide), hfru1 .x14, h_a4_24,
            hfrn .x15 (by decide), hfru3 .x15 (by decide), hfru2 .x15 (by decide), hfru1 .x15, h_a5_24,
            hfrn .x11 (by decide), hfru3 .x11 (by decide), hfru2 .x11 (by decide), hfru1 .x11, h_a1_24]
        simp only [qbit, hlt_RD, ↓reduceIte]
        have hpack := hshN.2; unfold pack4 at hpack ⊢; rw [ha3_or]; linarith
      · rw [hfrn .x5 (by decide), hfru3 .x5 (by decide), hrdu2 (by decide), hfru1 .x29, h_t4_24,
            show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero,
            hfrn .x6 (by decide), hrdu3 (by decide), hfru2 .x30 (by decide), hfru1 .x30, h_t5_24,
            show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        simp only [R_next, hlt_RD, ↓reduceIte]; rw [← hR'_eq]; exact hsub_ge.1
  rcases hto_next with ⟨sn, hrn, hpcn, hmn, hN_sn, hR_sn, hsp_sn, hpk_sn⟩
  rcases step_addi (regions := regions) (Prog.f_401 sn hpcn) hpcn with ⟨sd, hrd, hpcd, hmd, hrdd, hfrd⟩
  have hsp_sd : sd.getReg .x2 = BitVec.ofNat 64 rem := by rw [hrdd (by decide), hsp_sn, bv64_add_neg1]
  have hRnext_lt : R_next < D := by dsimp only [R_next]; split_ifs with h; exact h; omega
  have hpk_sd : PreservesUdKeep s sd := (hpk_24.trans hpk_sn).step hfrd (by decide)
  have hm_sd : sd.mem = s.mem := hmd.trans (hmn.trans hmem_24)
  have hN_sd : pack4 (sd.getReg .x13) (sd.getReg .x14) (sd.getReg .x15) (sd.getReg .x11) =
      (2 * pack4 n0 n1 n2 n3) % 2 ^ 256 + qbit := by
    rw [hfrd .x13 (by decide), hfrd .x14 (by decide), hfrd .x15 (by decide), hfrd .x11 (by decide)]; exact hN_sn
  have hR_sd : pack2 (sd.getReg .x5) (sd.getReg .x6) = R_next := by
    rw [hfrd .x5 (by decide), hfrd .x6 (by decide)]; exact hR_sn
  by_cases hrem0 : rem = 0
  · subst hrem0
    rcases step_bne_false (regions := regions) (Prog.f_402 sd hpcd) hpcd (by rw [hsp_sd, getReg_x0])
      with ⟨sf, hrf, hpcf, hmf, hfrf⟩
    refine ⟨sf, (((hrun_24.thenDo hrn).thenDo hrd).thenDo hrf).mono (by decide),
      by simpa using hpcf, hmf.trans hm_sd, ?_, ?_, hRnext_lt, (hfrf .x2).trans hsp_sd, hpk_sd.of_all hfrf⟩
    · rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11]; exact hN_sd
    · rw [hfrf .x5, hfrf .x6]; exact hR_sd
  · rcases step_bne_true (regions := regions) (target := 373) (Prog.f_402 sd hpcd) hpcd
      (by rw [hsp_sd, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) hrem0) (by decide)
      with ⟨sf, hrf, hpcf, hmf, hfrf⟩
    refine ⟨sf, (((hrun_24.thenDo hrn).thenDo hrd).thenDo hrf).mono (by decide),
      by simp [hrem0, hpcf], hmf.trans hm_sd, ?_, ?_, hRnext_lt, (hfrf .x2).trans hsp_sd, hpk_sd.of_all hfrf⟩
    · rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11]; exact hN_sd
    · rw [hfrf .x5, hfrf .x6]; exact hR_sd

private theorem ud_bit_loop_spec (regions : MemoryRegions) (d0 d1 : Word) (N_orig : Nat)
    (hN_lt256 : N_orig < 2 ^ 256) (hD1 : 1 ≤ pack2 d0 d1) (rem : Nat) :
    ∀ (s : State) (Q_done R_cur : Nat),
      1 ≤ rem → rem ≤ 256 →
      s.pc = pcOf 373 →
      s.getReg .x3 = d0 → s.getReg .x4 = d1 →
      s.getReg .x2 = BitVec.ofNat 64 rem →
      pack4 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x11) =
        (N_orig % 2 ^ rem) * 2 ^ (256 - rem) + Q_done →
      Q_done < 2 ^ (256 - rem) →
      pack2 (s.getReg .x5) (s.getReg .x6) = R_cur →
      R_cur < pack2 d0 d1 →
      Q_done * pack2 d0 d1 + R_cur = N_orig / 2 ^ rem →
      ∃ sf, RunsWithin regions Prog.image s sf (30 * rem) ∧
        sf.pc = pcOf 403 ∧ sf.mem = s.mem ∧
        pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) = N_orig / pack2 d0 d1 ∧
        pack2 (sf.getReg .x5) (sf.getReg .x6) = N_orig % pack2 d0 d1 ∧
        PreservesUdKeep s sf := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ r ih =>
    intro s Q_done R_cur _ hr_le hpc hgp htp hsp hN_inv hQ_lt hR_inv hR_lt hdiv_inv
    set D := pack2 d0 d1
    rcases step_ud_bit_iter regions s (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x11)
      d0 d1 (s.getReg .x5) (s.getReg .x6) r hpc rfl rfl rfl rfl hgp htp rfl rfl hsp (by omega) (by rw [hR_inv]; exact hR_lt)
      with ⟨s1, hr1, hpc1, hm1, hN1, hR1, hR1_lt, hsp1, hpk1⟩
    set top := pack4 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x11) / 2 ^ 255
    set R' := 2 * pack2 (s.getReg .x5) (s.getReg .x6) + top
    set qbit := if R' < D then 0 else 1
    set R_next := if R' < D then R' else R' - D
    have hpow255 : 2 ^ 255 = 2 ^ r * 2 ^ (256 - (r + 1)) := by rw [← Nat.pow_add]; congr 1; omega
    have hpow256 : 2 ^ 256 = 2 * 2 ^ 255 := by decide
    have htop_bit : top = (N_orig % 2 ^ (r + 1)) / 2 ^ r := by
      dsimp only [top]; rw [hN_inv]
      have h1 : (N_orig % 2 ^ (r + 1)) * 2 ^ (256 - (r + 1)) + Q_done =
          ((N_orig % 2 ^ (r + 1)) / 2 ^ r) * 2 ^ 255 + ((N_orig % 2 ^ (r + 1)) % 2 ^ r) * 2 ^ (256 - (r + 1)) + Q_done := by
        have hdm := Nat.div_add_mod (N_orig % 2 ^ (r + 1)) (2 ^ r)
        have h2 : (N_orig % 2 ^ (r + 1)) * 2 ^ (256 - (r + 1)) =
            (2 ^ r * (N_orig % 2 ^ (r + 1) / 2 ^ r) + N_orig % 2 ^ (r + 1) % 2 ^ r) * 2 ^ (256 - (r + 1)) := by rw [hdm]
        rw [h2, Nat.add_mul, hpow255]; ring
      have hrem_lt : ((N_orig % 2 ^ (r + 1)) % 2 ^ r) * 2 ^ (256 - (r + 1)) + Q_done < 2 ^ 255 := by
        have ha : (N_orig % 2 ^ (r + 1)) % 2 ^ r + 1 ≤ 2 ^ r :=
          Nat.mod_lt (N_orig % 2 ^ (r + 1)) (Nat.two_pow_pos r)
        have hb : ((N_orig % 2 ^ (r + 1)) % 2 ^ r + 1) * 2 ^ (256 - (r + 1)) ≤ 2 ^ 255 := by
          rw [hpow255]; exact Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, Nat.one_mul] at hb
        linarith
      rw [h1, Nat.add_assoc, Nat.mul_comm _ (2 ^ 255), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hdiv_step : 2 * (N_orig / 2 ^ (r + 1)) + top = N_orig / 2 ^ r := by
      rw [htop_bit]
      set q := N_orig / 2 ^ (r + 1)
      set m := N_orig % 2 ^ (r + 1)
      have h1 : N_orig = 2 ^ (r + 1) * q + m := (Nat.div_add_mod N_orig (2 ^ (r + 1))).symm
      have h2 : m = 2 ^ r * (m / 2 ^ r) + m % 2 ^ r := (Nat.div_add_mod m (2 ^ r)).symm
      have h3 : N_orig = 2 ^ r * (2 * q + m / 2 ^ r) + m % 2 ^ r := by
        have hq_eq : 2 ^ (r + 1) * q = 2 ^ r * (2 * q) := by rw [Nat.pow_succ]; ring
        have hdist : 2 ^ r * (2 * q + m / 2 ^ r) = 2 ^ r * (2 * q) + 2 ^ r * (m / 2 ^ r) := Nat.mul_add _ _ _
        linarith [h1, h2, hq_eq, hdist]
      have hlt : m % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
      conv_rhs => rw [h3, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod_step : (2 * pack4 (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) (s.getReg .x11)) % 2 ^ 256 =
        (N_orig % 2 ^ r) * 2 ^ (256 - r) + 2 * Q_done := by
      rw [hN_inv]
      have hmod_eq : (N_orig % 2 ^ (r + 1)) % 2 ^ r = N_orig % 2 ^ r := by
        rw [Nat.pow_succ, Nat.mod_mul_right_mod]
      have hsplit : N_orig % 2 ^ (r + 1) = 2 ^ r * top + N_orig % 2 ^ r := by
        rw [htop_bit, ← hmod_eq]; exact (Nat.div_add_mod _ _).symm
      have hpow_next : 2 * 2 ^ (256 - (r + 1)) = 2 ^ (256 - r) := by
        rw [show 256 - r = (256 - (r + 1)) + 1 by omega, Nat.pow_succ]; ring
      have hexp : 2 * ((N_orig % 2 ^ (r + 1)) * 2 ^ (256 - (r + 1)) + Q_done) =
          2 ^ 256 * top + ((N_orig % 2 ^ r) * 2 ^ (256 - r) + 2 * Q_done) := by
        rw [hsplit, Nat.add_mul, Nat.mul_add, hpow256, hpow255]
        calc 2 * (2 ^ r * top * 2 ^ (256 - (r + 1)) + N_orig % 2 ^ r * 2 ^ (256 - (r + 1))) + 2 * Q_done
            = (2 * (2 ^ r * 2 ^ (256 - (r + 1)))) * top + N_orig % 2 ^ r * (2 * 2 ^ (256 - (r + 1))) + 2 * Q_done := by ring
          _ = (2 * (2 ^ r * 2 ^ (256 - (r + 1)))) * top + (N_orig % 2 ^ r * 2 ^ (256 - r) + 2 * Q_done) := by rw [hpow_next]; ring
      have hlt_rhs : (N_orig % 2 ^ r) * 2 ^ (256 - r) + 2 * Q_done < 2 ^ 256 := by
        have ha : N_orig % 2 ^ r + 1 ≤ 2 ^ r := Nat.mod_lt N_orig (Nat.two_pow_pos r)
        have hb : (N_orig % 2 ^ r + 1) * 2 ^ (256 - r) ≤ 2 ^ 256 := by
          have : 2 ^ r * 2 ^ (256 - r) = 2 ^ 256 := by rw [← Nat.pow_add, show r + (256 - r) = 256 by omega]
          rw [← this]; exact Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, Nat.one_mul] at hb
        have hc : 2 * Q_done < 2 ^ (256 - r) := by rw [← hpow_next]; linarith
        linarith
      rw [hexp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rhs]
    set Q_next := 2 * Q_done + qbit
    have hQ_next_lt : Q_next < 2 ^ (256 - r) := by
      have hpn : 2 ^ (256 - r) = 2 * 2 ^ (256 - (r + 1)) := by
        rw [show 256 - r = (256 - (r + 1)) + 1 by omega, Nat.pow_succ]; ring
      have hqb : qbit ≤ 1 := by dsimp only [qbit]; split_ifs <;> omega
      dsimp only [Q_next]; linarith
    have hdiv_next : Q_next * D + R_next = N_orig / 2 ^ r := by
      have hR' : R' = 2 * R_cur + top := by dsimp only [R']; rw [hR_inv]
      dsimp only [Q_next, qbit, R_next]
      split_ifs with hlt
      · calc (2 * Q_done + 0) * D + R' = 2 * (Q_done * D + R_cur) + top := by rw [hR']; ring
          _ = 2 * (N_orig / 2 ^ (r + 1)) + top := by rw [hdiv_inv]
          _ = N_orig / 2 ^ r := hdiv_step
      · have hge : D ≤ R' := by omega
        have hstep1 : (2 * Q_done + 1) * D + (R' - D) = 2 * Q_done * D + R' := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_sub_cancel' hge]
        calc (2 * Q_done + 1) * D + (R' - D) = 2 * Q_done * D + R' := hstep1
          _ = 2 * (Q_done * D + R_cur) + top := by rw [hR']; ring
          _ = 2 * (N_orig / 2 ^ (r + 1)) + top := by rw [hdiv_inv]
          _ = N_orig / 2 ^ r := hdiv_step
    cases r with
    | zero =>
      simp only [↓reduceIte] at hpc1
      have hN1_eq : pack4 (s1.getReg .x13) (s1.getReg .x14) (s1.getReg .x15) (s1.getReg .x11) = Q_next := by
        rw [hN1, hmod_step]; simp [Q_next, Nat.mod_one]
      have hdiv0 : Q_next * D + R_next = N_orig := by simpa using hdiv_next
      have hq_eq : Q_next = N_orig / D := by
        rw [← hdiv0, Nat.mul_comm, Nat.mul_add_div hD1, Nat.div_eq_of_lt hR1_lt, Nat.add_zero]
      have hr_eq : R_next = N_orig % D := by
        rw [← hdiv0, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hR1_lt]
      exact ⟨s1, hr1.mono (by decide), hpc1, hm1, by rw [hN1_eq, hq_eq], by rw [hR1, hr_eq], hpk1⟩
    | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc1
      rcases ih s1 Q_next R_next (by omega) (by omega) hpc1
        ((hpk1 .x3 (by decide)).trans hgp) ((hpk1 .x4 (by decide)).trans htp) hsp1
        (by rw [hN1, hmod_step]; dsimp only [Q_next]; ring) hQ_next_lt hR1 hR1_lt hdiv_next
        with ⟨sf, hrf, hpcf, hmf, hNf, hRf, hpkf⟩
      exact ⟨sf, (hr1.thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf, hmf.trans hm1, hNf, hRf, hpk1.trans hpkf⟩

theorem spec_udiv248_r31 (regions : MemoryRegions) (s : State) (n0 n1 n2 n3 d0 d1 : Word) (retIdx : Nat)
    (hpc : s.pc = pcOf 370)
    (ha3 : s.getReg .x13 = n0) (ha4 : s.getReg .x14 = n1)
    (ha5 : s.getReg .x15 = n2) (ha1 : s.getReg .x11 = n3)
    (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hN_lt : pack4 n0 n1 n2 n3 < 2 ^ 248)
    (hD1 : 1 ≤ pack2 d0 d1) :
    ∃ s', RunsWithin regions Prog.image s s' 7684 ∧
      s'.pc = pcOf retIdx ∧ s'.mem = s.mem ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        pack4 n0 n1 n2 n3 / pack2 d0 d1 ∧
      pack2 (s'.getReg .x5) (s'.getReg .x6) =
        pack4 n0 n1 n2 n3 % pack2 d0 d1 ∧
      PreservesUdKeep s s' := by
  rcases step_addi (regions := regions) (Prog.f_370 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_371 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_addi (regions := regions) (Prog.f_372 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have hm30 : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hpk3 : PreservesUdKeep s s3 :=
    (((PreservesUdKeep.refl s).step hfr1 (by decide)).step hfr2 (by decide)).step hfr3 (by decide)
  have hN256 : pack4 n0 n1 n2 n3 < 2 ^ 256 := pack4_lt n0 n1 n2 n3
  rcases ud_bit_loop_spec regions d0 d1 (pack4 n0 n1 n2 n3) hN256 hD1 256 s3 0 0 (by decide) le_rfl hpc3
    ((hpk3 .x3 (by decide)).trans hgp) ((hpk3 .x4 (by decide)).trans htp)
    (by rw [hrd3 (by decide), getReg_x0]; rfl)
    (by rw [hfr3 .x13 (by decide), hfr2 .x13 (by decide), hfr1 .x13 (by decide), ha3,
            hfr3 .x14 (by decide), hfr2 .x14 (by decide), hfr1 .x14 (by decide), ha4,
            hfr3 .x15 (by decide), hfr2 .x15 (by decide), hfr1 .x15 (by decide), ha5,
            hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1]
        rw [Nat.mod_eq_of_lt hN256]; simp)
    (by decide)
    (by rw [hfr3 .x5 (by decide), hfr2 .x5 (by decide), hrd1 (by decide), getReg_x0,
            hfr3 .x6 (by decide), hrd2 (by decide), getReg_x0]; rfl)
    (by omega)
    (by rw [Nat.div_eq_of_lt hN256]; simp)
    with ⟨s4, hr4, hpc4, hm4, hN4, hR4, hpk4⟩
  rcases step_jalr_ret (regions := regions) (Prog.f_403 s4 hpc4) hpc4
    (((hpk3.trans hpk4) .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
  exact ⟨sf, ((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrf).mono (by decide),
    hpcf, hmf.trans (hm4.trans hm30),
    by rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11]; exact hN4,
    by rw [hfrf .x5, hfrf .x6]; exact hR4,
    (hpk3.trans hpk4).of_all hfrf⟩

/-! ## 5. `neg256` & Unified Signed / Rounding Division (`i256_div_exact` / `i256_round_div`) -/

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

private theorem neg256_pack4_spec (v0 v1 v2 v3 : Word) :
    let x0 := v0 ^^^ signExtend12 4095#12
    let x1 := v1 ^^^ signExtend12 4095#12
    let x2 := v2 ^^^ signExtend12 4095#12
    let x3 := v3 ^^^ signExtend12 4095#12
    let r0 := x0 + signExtend12 1#12
    let c0 : Word := if BitVec.ult r0 (signExtend12 1#12) then 1#64 else 0#64
    let r1 := x1 + c0
    let c1 : Word := if BitVec.ult r1 c0 then 1#64 else 0#64
    let r2 := x2 + c1
    let c2 : Word := if BitVec.ult r2 c1 then 1#64 else 0#64
    let r3 := x3 + c2
    pack4Bv r0 r1 r2 r3 = -pack4Bv v0 v1 v2 v3 := by
  have h := neg4_limbs_exact v0 v1 v2 v3
  simpa [pack4Bv, show (4095#12 : BitVec 12) = -1#12 from rfl, show signExtend12 1#12 = 1#64 from rfl] using h

private theorem spec_neg256 (regions : MemoryRegions) (s : State) (v0 v1 v2 v3 : Word) (neg : Bool) (retIdx : Nat)
    (hpc : s.pc = pcOf 404)
    (ha3 : s.getReg .x13 = v0) (ha4 : s.getReg .x14 = v1)
    (ha5 : s.getReg .x15 = v2) (ha1 : s.getReg .x11 = v3)
    (hs10 : s.getReg .x26 = if neg then 1#64 else 0#64)
    (hra : s.getReg .x1 = pcOf retIdx) (hret : 0x1000 + 4 * retIdx < 2 ^ 64) :
    ∃ sf, RunsWithin regions Prog.image s sf 13 ∧
      sf.pc = pcOf retIdx ∧ sf.mem = s.mem ∧
      pack4Bv (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) =
        (if neg then -pack4Bv v0 v1 v2 v3 else pack4Bv v0 v1 v2 v3) ∧
      sf.getReg .x31 = s.getReg .x31 ∧
      PreservesUdKeep s sf := by
  cases neg
  · rcases step_beq_true (regions := regions) (target := 416) (Prog.f_404 s hpc) hpc
      (by rw [hs10, getReg_x0]; rfl) (by decide) with ⟨s1, hr1, hpc1, hm1, hfr1⟩
    rcases step_jalr_ret (regions := regions) (Prog.f_416 s1 hpc1) hpc1
      (by rw [hfr1 .x1, hra]) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
    exact ⟨sf, (hr1.thenDo hrf).mono (by decide), hpcf, hmf.trans hm1,
      by rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11, hfr1 .x13, hfr1 .x14, hfr1 .x15, hfr1 .x11, ha3, ha4, ha5, ha1]; rfl,
      (hfrf .x31).trans (hfr1 .x31),
      ((PreservesUdKeep.refl s).of_all hfr1).of_all hfrf⟩
  · rcases step_beq_false (regions := regions) (Prog.f_404 s hpc) hpc
      (by rw [hs10, getReg_x0]; decide) with ⟨s1, hr1, hpc1, hm1, hfr1⟩
    have ha3 : s1.getReg .x13 = v0 := (hfr1 .x13).trans ha3
    have ha4 : s1.getReg .x14 = v1 := (hfr1 .x14).trans ha4
    have ha5 : s1.getReg .x15 = v2 := (hfr1 .x15).trans ha5
    have ha1 : s1.getReg .x11 = v3 := (hfr1 .x11).trans ha1
    rcases step_xori (regions := regions) (Prog.f_405 s1 hpc1) hpc1 with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
    let w_1 : Word := (v0 ^^^ signExtend12 4095#12)
    have hval_1 : s_1.getReg .x13 = w_1 := by rw [hrd_1 (by decide), ha3]
    have h_a4_1 : s_1.getReg .x14 = v1 := by rw [hfr_1 .x14 (by decide), ha4]
    rcases step_xori (regions := regions) (Prog.f_406 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
    let w_2 : Word := (v1 ^^^ signExtend12 4095#12)
    have hval_2 : s_2.getReg .x14 = w_2 := by rw [hrd_2 (by decide), h_a4_1]
    have hrun_2 := RunsWithin.thenDo hr_1 hr_2
    have hmem_2 : s_2.mem = s1.mem := hm_2.trans hm_1
    have h_a5_2 : s_2.getReg .x15 = v2 := by rw [hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
    rcases step_xori (regions := regions) (Prog.f_407 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
    let w_3 : Word := (v2 ^^^ signExtend12 4095#12)
    have hval_3 : s_3.getReg .x15 = w_3 := by rw [hrd_3 (by decide), h_a5_2]
    have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
    have hmem_3 : s_3.mem = s1.mem := hm_3.trans hmem_2
    have h_a1_3 : s_3.getReg .x11 = v3 := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
    rcases step_xori (regions := regions) (Prog.f_408 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
    let w_4 : Word := (v3 ^^^ signExtend12 4095#12)
    have hval_4 : s_4.getReg .x11 = w_4 := by rw [hrd_4 (by decide), h_a1_3]
    have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
    have hmem_4 : s_4.mem = s1.mem := hm_4.trans hmem_3
    have h_a3_4 : s_4.getReg .x13 = w_1 := by rw [hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hval_1]
    rcases step_addi (regions := regions) (Prog.f_409 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
    let w_5 : Word := (w_1 + signExtend12 1#12)
    have hval_5 : s_5.getReg .x13 = w_5 := by rw [hrd_5 (by decide), h_a3_4]
    have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
    have hmem_5 : s_5.mem = s1.mem := hm_5.trans hmem_4
    rcases step_sltiu (regions := regions) (Prog.f_410 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
    let w_6 : Word := (if BitVec.ult w_5 (signExtend12 1#12) then 1#64 else 0#64)
    have hval_6 : s_6.getReg .x5 = w_6 := by rw [hrd_6 (by decide), hval_5]
    have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
    have hmem_6 : s_6.mem = s1.mem := hm_6.trans hmem_5
    have h_a4_6 : s_6.getReg .x14 = w_2 := by rw [hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hval_2]
    rcases step_add (regions := regions) (Prog.f_411 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
    let w_7 : Word := (w_2 + w_6)
    have hval_7 : s_7.getReg .x14 = w_7 := by rw [hrd_7 (by decide), h_a4_6, hval_6]
    have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
    have hmem_7 : s_7.mem = s1.mem := hm_7.trans hmem_6
    have h_t0_7 : s_7.getReg .x5 = w_6 := by rw [hfr_7 .x5 (by decide), hval_6]
    rcases step_sltu (regions := regions) (Prog.f_412 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
    let w_8 : Word := (if BitVec.ult w_7 w_6 then 1#64 else 0#64)
    have hval_8 : s_8.getReg .x5 = w_8 := by rw [hrd_8 (by decide), hval_7, h_t0_7]
    have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
    have hmem_8 : s_8.mem = s1.mem := hm_8.trans hmem_7
    have h_a5_8 : s_8.getReg .x15 = w_3 := by rw [hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hval_3]
    rcases step_add (regions := regions) (Prog.f_413 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
    let w_9 : Word := (w_3 + w_8)
    have hval_9 : s_9.getReg .x15 = w_9 := by rw [hrd_9 (by decide), h_a5_8, hval_8]
    have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
    have hmem_9 : s_9.mem = s1.mem := hm_9.trans hmem_8
    have h_t0_9 : s_9.getReg .x5 = w_8 := by rw [hfr_9 .x5 (by decide), hval_8]
    rcases step_sltu (regions := regions) (Prog.f_414 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
    let w_10 : Word := (if BitVec.ult w_9 w_8 then 1#64 else 0#64)
    have hval_10 : s_10.getReg .x5 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t0_9]
    have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
    have hmem_10 : s_10.mem = s1.mem := hm_10.trans hmem_9
    have h_a1_10 : s_10.getReg .x11 = w_4 := by rw [hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hval_4]
    rcases step_add (regions := regions) (Prog.f_415 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
    let w_11 : Word := (w_4 + w_10)
    have hval_11 : s_11.getReg .x11 = w_11 := by rw [hrd_11 (by decide), h_a1_10, hval_10]
    have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
    have hmem_11 : s_11.mem = s1.mem := hm_11.trans hmem_10
    have h_a3_11 : s_11.getReg .x13 = w_5 := by rw [hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hval_5]
    have h_a4_11 : s_11.getReg .x14 = w_7 := by rw [hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hval_7]
    have h_a5_11 : s_11.getReg .x15 = w_9 := by rw [hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hval_9]
    have hpn_0 : PreservesUdKeep s1 s1 := PreservesUdKeep.refl s1
    have hpt6_0 : s1.getReg .x31 = s1.getReg .x31 := rfl
    have hpn_1 : PreservesUdKeep s1 s_1 := hpn_0.step hfr_1 (by decide)
    have hpt6_1 : s_1.getReg .x31 = s1.getReg .x31 := (hfr_1 .x31 (by decide)).trans hpt6_0
    have hpn_2 : PreservesUdKeep s1 s_2 := hpn_1.step hfr_2 (by decide)
    have hpt6_2 : s_2.getReg .x31 = s1.getReg .x31 := (hfr_2 .x31 (by decide)).trans hpt6_1
    have hpn_3 : PreservesUdKeep s1 s_3 := hpn_2.step hfr_3 (by decide)
    have hpt6_3 : s_3.getReg .x31 = s1.getReg .x31 := (hfr_3 .x31 (by decide)).trans hpt6_2
    have hpn_4 : PreservesUdKeep s1 s_4 := hpn_3.step hfr_4 (by decide)
    have hpt6_4 : s_4.getReg .x31 = s1.getReg .x31 := (hfr_4 .x31 (by decide)).trans hpt6_3
    have hpn_5 : PreservesUdKeep s1 s_5 := hpn_4.step hfr_5 (by decide)
    have hpt6_5 : s_5.getReg .x31 = s1.getReg .x31 := (hfr_5 .x31 (by decide)).trans hpt6_4
    have hpn_6 : PreservesUdKeep s1 s_6 := hpn_5.step hfr_6 (by decide)
    have hpt6_6 : s_6.getReg .x31 = s1.getReg .x31 := (hfr_6 .x31 (by decide)).trans hpt6_5
    have hpn_7 : PreservesUdKeep s1 s_7 := hpn_6.step hfr_7 (by decide)
    have hpt6_7 : s_7.getReg .x31 = s1.getReg .x31 := (hfr_7 .x31 (by decide)).trans hpt6_6
    have hpn_8 : PreservesUdKeep s1 s_8 := hpn_7.step hfr_8 (by decide)
    have hpt6_8 : s_8.getReg .x31 = s1.getReg .x31 := (hfr_8 .x31 (by decide)).trans hpt6_7
    have hpn_9 : PreservesUdKeep s1 s_9 := hpn_8.step hfr_9 (by decide)
    have hpt6_9 : s_9.getReg .x31 = s1.getReg .x31 := (hfr_9 .x31 (by decide)).trans hpt6_8
    have hpn_10 : PreservesUdKeep s1 s_10 := hpn_9.step hfr_10 (by decide)
    have hpt6_10 : s_10.getReg .x31 = s1.getReg .x31 := (hfr_10 .x31 (by decide)).trans hpt6_9
    have hpn_11 : PreservesUdKeep s1 s_11 := hpn_10.step hfr_11 (by decide)
    have hpt6_11 : s_11.getReg .x31 = s1.getReg .x31 := (hfr_11 .x31 (by decide)).trans hpt6_10
    have hpk_all : PreservesUdKeep s s_11 := ((PreservesUdKeep.refl s).of_all hfr1).trans hpn_11
    rcases step_jalr_ret (regions := regions) (Prog.f_416 s_11 hpc_11) hpc_11
      ((hpk_all .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
    exact ⟨sf, ((hr1.thenDo hrun_11).thenDo hrf).mono (by decide), hpcf,
      hmf.trans (hmem_11.trans hm1),
      by rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11, h_a3_11, h_a4_11, h_a5_11, hval_11]
         exact neg256_pack4_spec v0 v1 v2 v3,
      (hfrf .x31).trans (hpt6_11.trans (hfr1 .x31)),
      hpk_all.of_all hfrf⟩

private theorem step_sdiv_add_half (regions : MemoryRegions) (s0r : State)
    (n0 n1 n2 n3 d0 d1 : Word)
    (hpc0r : s0r.pc = pcOf 430)
    (ha3 : s0r.getReg .x13 = n0) (ha4 : s0r.getReg .x14 = n1)
    (ha5 : s0r.getReg .x15 = n2) (ha1 : s0r.getReg .x11 = n3)
    (hgp : s0r.getReg .x3 = d0) (htp : s0r.getReg .x4 = d1)
    (hsum_lt : pack4 n0 n1 n2 n3 + pack2 d0 d1 / 2 < 2 ^ 256) :
    ∃ sf, RunsWithin regions Prog.image s0r sf 14 ∧
      sf.pc = pcOf 444 ∧ sf.mem = s0r.mem ∧
      pack4 (sf.getReg .x13) (sf.getReg .x14) (sf.getReg .x15) (sf.getReg .x11) =
        pack4 n0 n1 n2 n3 + pack2 d0 d1 / 2 ∧
      PreservesUdKeep s0r sf := by
  rcases step_srli (regions := regions) (Prog.f_430 s0r hpc0r) hpc0r with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (d0 >>> 1)
  have hval_1 : s_1.getReg .x6 = w_1 := by rw [hrd_1 (by decide), hgp]; rfl
  have h_tp_1 : s_1.getReg .x4 = d1 := by rw [hfr_1 .x4 (by decide), htp]
  rcases step_slli (regions := regions) (Prog.f_431 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (d1 <<< 63)
  have hval_2 : s_2.getReg .x5 = w_2 := by rw [hrd_2 (by decide), h_tp_1]; rfl
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s0r.mem := hm_2.trans hm_1
  have h_t1_2 : s_2.getReg .x6 = w_1 := by rw [hfr_2 .x6 (by decide), hval_1]
  rcases step_or (regions := regions) (Prog.f_432 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w_1 ||| w_2)
  have hval_3 : s_3.getReg .x6 = w_3 := by rw [hrd_3 (by decide), h_t1_2, hval_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s0r.mem := hm_3.trans hmem_2
  have h_tp_3 : s_3.getReg .x4 = d1 := by rw [hfr_3 .x4 (by decide), hfr_2 .x4 (by decide), h_tp_1]
  rcases step_srli (regions := regions) (Prog.f_433 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (d1 >>> 1)
  have hval_4 : s_4.getReg .x7 = w_4 := by rw [hrd_4 (by decide), h_tp_3]; rfl
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s0r.mem := hm_4.trans hmem_3
  have h_a3_4 : s_4.getReg .x13 = n0 := by rw [hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  have h_t1_4 : s_4.getReg .x6 = w_3 := by rw [hfr_4 .x6 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_434 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (n0 + w_3)
  have hval_5 : s_5.getReg .x13 = w_5 := by rw [hrd_5 (by decide), h_a3_4, h_t1_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s0r.mem := hm_5.trans hmem_4
  have h_t1_5 : s_5.getReg .x6 = w_3 := by rw [hfr_5 .x6 (by decide), h_t1_4]
  rcases step_sltu (regions := regions) (Prog.f_435 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (if BitVec.ult w_5 w_3 then 1#64 else 0#64)
  have hval_6 : s_6.getReg .x5 = w_6 := by rw [hrd_6 (by decide), hval_5, h_t1_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s0r.mem := hm_6.trans hmem_5
  have h_a4_6 : s_6.getReg .x14 = n1 := by rw [hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), ha4]
  have h_t2_6 : s_6.getReg .x7 = w_4 := by rw [hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_436 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (n1 + w_4)
  have hval_7 : s_7.getReg .x6 = w_7 := by rw [hrd_7 (by decide), h_a4_6, h_t2_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s0r.mem := hm_7.trans hmem_6
  have h_a4_7 : s_7.getReg .x14 = n1 := by rw [hfr_7 .x14 (by decide), h_a4_6]
  rcases step_sltu (regions := regions) (Prog.f_437 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult w_7 n1 then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x7 = w_8 := by rw [hrd_8 (by decide), hval_7, h_a4_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s0r.mem := hm_8.trans hmem_7
  have h_t1_8 : s_8.getReg .x6 = w_7 := by rw [hfr_8 .x6 (by decide), hval_7]
  have h_t0_8 : s_8.getReg .x5 = w_6 := by rw [hfr_8 .x5 (by decide), hfr_7 .x5 (by decide), hval_6]
  rcases step_add (regions := regions) (Prog.f_438 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_7 + w_6)
  have hval_9 : s_9.getReg .x14 = w_9 := by rw [hrd_9 (by decide), h_t1_8, h_t0_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s0r.mem := hm_9.trans hmem_8
  have h_t1_9 : s_9.getReg .x6 = w_7 := by rw [hfr_9 .x6 (by decide), h_t1_8]
  rcases step_sltu (regions := regions) (Prog.f_439 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (if BitVec.ult w_9 w_7 then 1#64 else 0#64)
  have hval_10 : s_10.getReg .x5 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t1_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s0r.mem := hm_10.trans hmem_9
  have h_t2_10 : s_10.getReg .x7 = w_8 := by rw [hfr_10 .x7 (by decide), hfr_9 .x7 (by decide), hval_8]
  rcases step_or (regions := regions) (Prog.f_440 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (w_10 ||| w_8)
  have hval_11 : s_11.getReg .x5 = w_11 := by rw [hrd_11 (by decide), hval_10, h_t2_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s0r.mem := hm_11.trans hmem_10
  have h_a5_11 : s_11.getReg .x15 = n2 := by rw [hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_add (regions := regions) (Prog.f_441 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (n2 + w_11)
  have hval_12 : s_12.getReg .x15 = w_12 := by rw [hrd_12 (by decide), h_a5_11, hval_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s0r.mem := hm_12.trans hmem_11
  have h_t0_12 : s_12.getReg .x5 = w_11 := by rw [hfr_12 .x5 (by decide), hval_11]
  rcases step_sltu (regions := regions) (Prog.f_442 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (if BitVec.ult w_12 w_11 then 1#64 else 0#64)
  have hval_13 : s_13.getReg .x5 = w_13 := by rw [hrd_13 (by decide), hval_12, h_t0_12]
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s0r.mem := hm_13.trans hmem_12
  have h_a1_13 : s_13.getReg .x11 = n3 := by rw [hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_add (regions := regions) (Prog.f_443 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (n3 + w_13)
  have hval_14 : s_14.getReg .x11 = w_14 := by rw [hrd_14 (by decide), h_a1_13, hval_13]
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s0r.mem := hm_14.trans hmem_13
  have h_a3_14 : s_14.getReg .x13 = w_5 := by rw [hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hval_5]
  have h_a4_14 : s_14.getReg .x14 = w_9 := by rw [hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hval_9]
  have h_a5_14 : s_14.getReg .x15 = w_12 := by rw [hfr_14 .x15 (by decide), hfr_13 .x15 (by decide), hval_12]
  have hpr_0 : PreservesUdKeep s0r s0r := PreservesUdKeep.refl s0r
  have hpr_1 : PreservesUdKeep s0r s_1 := hpr_0.step hfr_1 (by decide)
  have hpr_2 : PreservesUdKeep s0r s_2 := hpr_1.step hfr_2 (by decide)
  have hpr_3 : PreservesUdKeep s0r s_3 := hpr_2.step hfr_3 (by decide)
  have hpr_4 : PreservesUdKeep s0r s_4 := hpr_3.step hfr_4 (by decide)
  have hpr_5 : PreservesUdKeep s0r s_5 := hpr_4.step hfr_5 (by decide)
  have hpr_6 : PreservesUdKeep s0r s_6 := hpr_5.step hfr_6 (by decide)
  have hpr_7 : PreservesUdKeep s0r s_7 := hpr_6.step hfr_7 (by decide)
  have hpr_8 : PreservesUdKeep s0r s_8 := hpr_7.step hfr_8 (by decide)
  have hpr_9 : PreservesUdKeep s0r s_9 := hpr_8.step hfr_9 (by decide)
  have hpr_10 : PreservesUdKeep s0r s_10 := hpr_9.step hfr_10 (by decide)
  have hpr_11 : PreservesUdKeep s0r s_11 := hpr_10.step hfr_11 (by decide)
  have hpr_12 : PreservesUdKeep s0r s_12 := hpr_11.step hfr_12 (by decide)
  have hpr_13 : PreservesUdKeep s0r s_13 := hpr_12.step hfr_13 (by decide)
  have hpr_14 : PreservesUdKeep s0r s_14 := hpr_13.step hfr_14 (by decide)
  have hh01 : w_3.toNat + 2 ^ 64 * w_4.toNat = pack2 d0 d1 / 2 := by
    have hw3 : w_3.toNat = (pack2 d0 d1 / 2) % 2 ^ 64 := by
      simpa [w_3, w_1, w_2] using pair_shr_toNat d0 d1 1 (by decide) (by decide)
    have hw4 : w_4.toNat = d1.toNat / 2 := srli_toNat d1 1
    have hdiv : (pack2 d0 d1 / 2) / 2 ^ 64 = d1.toNat / 2 := by
      unfold pack2; have := d0.isLt; have := d1.isLt; omega
    rw [hw3, hw4, ← hdiv, Nat.mod_add_div]
  have hadd_eq : pack4 w_5 w_9 w_12 w_14 = pack4 n0 n1 n2 n3 + pack2 d0 d1 / 2 := by
    have h0 : w_5.toNat + 2 ^ 64 * w_6.toNat = n0.toNat + w_3.toNat ∧ w_6.toNat ≤ 1 := by
      have hc := add_carry_nat w_3 n0
      have hw5 : w_5 = w_3 + n0 := BitVec.add_comm n0 w_3
      have hw6 : w_6.toNat = if BitVec.ult (w_3 + n0) w_3 then 1 else 0 := by
        dsimp only [w_6]; rw [hw5]; split_ifs <;> rfl
      refine ⟨by rw [hw5, hw6]; linarith, by rw [hw6]; split_ifs <;> omega⟩
    have h1 : w_9.toNat + 2 ^ 64 * w_11.toNat = n1.toNat + w_4.toNat + w_6.toNat ∧ w_11.toNat ≤ 1 := by
      have ha := add_carry_nat n1 w_4
      have hb := add_carry_nat w_7 w_6
      have hw8 : w_8.toNat = if BitVec.ult w_7 n1 then 1 else 0 := by dsimp [w_8]; split_ifs <;> rfl
      have hw10 : w_10.toNat = if BitVec.ult w_9 w_7 then 1 else 0 := by dsimp [w_10]; split_ifs <;> rfl
      have hnotboth : ¬(BitVec.ult w_7 n1 = true ∧ BitVec.ult w_9 w_7 = true) := by
        rintro ⟨u1, u2⟩
        have hn1 := n1.isLt; have hw4lt := w_4.isLt; have hc := h0.2
        have e1 : w_7.toNat + 2 ^ 64 = n1.toNat + w_4.toNat := by
          have : (if BitVec.ult w_7 n1 then 1 else 0) = 1 := if_pos u1
          change (n1 + w_4).toNat + 2 ^ 64 = _; rw [this] at ha; linarith
        have e2 : w_9.toNat + 2 ^ 64 = w_7.toNat + w_6.toNat := by
          have : (if BitVec.ult w_9 w_7 then 1 else 0) = 1 := if_pos u2
          change (w_7 + w_6).toNat + 2 ^ 64 = _; rw [this] at hb; linarith
        omega
      have hw11 : w_11.toNat = w_8.toNat + w_10.toNat ∧ w_11.toNat ≤ 1 := by
        change (w_10 ||| w_8).toNat = _ ∧ _
        rw [BitVec.toNat_or, hw8, hw10]
        by_cases u1 : BitVec.ult w_7 n1 = true <;> by_cases u2 : BitVec.ult w_9 w_7 = true
        · exact absurd ⟨u1, u2⟩ hnotboth
        · simp [u1, u2]
        · simp [u1, u2]
        · simp [u1, u2]
      refine ⟨by rw [hw11.1, hw8, hw10]; linarith, hw11.2⟩
    have h2 : w_12.toNat + 2 ^ 64 * w_13.toNat = n2.toNat + w_11.toNat ∧ w_13.toNat ≤ 1 := by
      have hc := add_carry_nat w_11 n2
      have hw12 : w_12 = w_11 + n2 := BitVec.add_comm n2 w_11
      have hw13 : w_13.toNat = if BitVec.ult (w_11 + n2) w_11 then 1 else 0 := by
        dsimp only [w_13]; rw [hw12]; split_ifs <;> rfl
      refine ⟨by rw [hw12, hw13]; linarith, by rw [hw13]; split_ifs <;> omega⟩
    have h3 : w_14.toNat = n3.toNat + w_13.toNat := by
      dsimp only [w_14]; rw [BitVec.toNat_add]
      have hlt : n3.toNat + w_13.toNat < 2 ^ 64 := by
        unfold pack4 at hsum_lt; rw [← hh01] at hsum_lt; omega
      exact Nat.mod_eq_of_lt hlt
    unfold pack4 at hsum_lt ⊢; rw [← hh01]; linarith [h0.1, h1.1, h2.1, h3]
  exact ⟨s_14, hrun_14.mono (by decide), hpc_14, hmem_14,
    by rw [h_a3_14, h_a4_14, h_a5_14, hval_14]; exact hadd_eq, hpr_14⟩

private theorem nat_round_div_eq (N D : Nat) : (N + D / 2) / D = (2 * N + D) / (2 * D) := by
  rw [← Nat.div_div_eq_div_mul, show (2 * N + D) / 2 = N + D / 2 by omega]

private theorem pack4Bv_toInt_neg_of_lt {x : BitVec 256} (hx : x.toInt.natAbs < 2 ^ 255) :
    (-x).toInt = -x.toInt := by
  rw [BitVec.toInt_neg]
  have hlt := x.toInt_lt; have hge := x.le_toInt
  norm_num at hlt hge
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem spec_i256_sdiv_core (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat) (isRound : Bool)
    (hpc : s.pc = pcOf 420)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (ht6 : s.getReg .x31 = if isRound then 1#64 else 0#64)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hy_pos : 1 ≤ read256Int s y) (hy_lt : read256Int s y < 2 ^ 128)
    (hN_lt : (if isRound then (read256Int s x).natAbs + (read256Int s y).toNat / 2 else (read256Int s x).natAbs) < 2 ^ 248) :
    let q_int := if isRound then roundDivSym (read256Int s x) (read256Int s y) else Int.tdiv (read256Int s x) (read256Int s y)
    ∃ sf, RunsWithin regions Prog.image s sf (if isRound then 7742 else 7728) ∧
      sf.pc = pcOf retIdx ∧
      read256Int sf dst = q_int ∧
      sf.getReg .x10 = BitVec.ofInt 64 q_int ∧
      MemEqOutside s sf dst (dst + 32) ∧
      PreservesS09 s sf := by
  intro q_int
  have hdst_lt := hdst.hlt; have hx_lt := hx.hlt; have hy_lt_addr := hy.hlt
  -- Load x[0..3] into (a3,a4,a5,a1), y[0..1] into (gp,tp), s11 = ra, s10 = sign(x3)
  rcases step_addi (regions := regions) (Prog.f_420 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_ld (Prog.f_421 s1 hpc1) hpc1 (by rw [hfr1 .x11 (by decide), ha1, bv64_add_zero]; exact hx.acc0.1)
    (by rw [hfr1 .x11 (by decide), ha1, bv64_add_zero]; exact hx.acc0.2 false) with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_ld (Prog.f_422 s2 hpc2) hpc2 (by rw [hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 8 _ rfl]; exact hx.acc8.1)
    (by rw [hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 8 _ rfl]; exact hx.acc8.2 false) with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases step_ld (Prog.f_423 s3 hpc3) hpc3 (by rw [hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 16 _ rfl]; exact hx.acc16.1)
    (by rw [hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 16 _ rfl]; exact hx.acc16.2 false) with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  rcases step_ld (Prog.f_424 s4 hpc4) hpc4 (by rw [hfr4 .x11 (by decide), hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 24 _ rfl]; exact hx.acc24.1)
    (by rw [hfr4 .x11 (by decide), hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 24 _ rfl]; exact hx.acc24.2 false) with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  rcases step_ld (Prog.f_425 s5 hpc5) hpc5 (by rw [hfr5 .x12 (by decide), hfr4 .x12 (by decide), hfr3 .x12 (by decide), hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2, bv64_add_zero]; exact hy.acc0.1)
    (by rw [hfr5 .x12 (by decide), hfr4 .x12 (by decide), hfr3 .x12 (by decide), hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2, bv64_add_zero]; exact hy.acc0.2 false) with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  rcases step_ld (Prog.f_426 s6 hpc6) hpc6 (by rw [hfr6 .x12 (by decide), hfr5 .x12 (by decide), hfr4 .x12 (by decide), hfr3 .x12 (by decide), hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2, bv64_add_off _ 8 _ rfl]; exact hy.acc8.1)
    (by rw [hfr6 .x12 (by decide), hfr5 .x12 (by decide), hfr4 .x12 (by decide), hfr3 .x12 (by decide), hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2, bv64_add_off _ 8 _ rfl]; exact hy.acc8.2 false) with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  rcases step_slt (regions := regions) (Prog.f_427 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  have hm80 : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hps8 : PreservesS09 s s8 :=
    ((((((((PreservesS09.refl s).step hfr1 (by decide)).step hfr2 (by decide)).step hfr3 (by decide)).step hfr4 (by decide)).step hfr5 (by decide)).step hfr6 (by decide)).step hfr7 (by decide)).step hfr8 (by decide)
  let x0 := s.getMem (BitVec.ofNat 64 x); let x1 := s.getMem (BitVec.ofNat 64 (x + 8))
  let x2 := s.getMem (BitVec.ofNat 64 (x + 16)); let x3 := s.getMem (BitVec.ofNat 64 (x + 24))
  let d0 := s.getMem (BitVec.ofNat 64 y); let d1 := s.getMem (BitVec.ofNat 64 (y + 8))
  have hx_neg_iff : BitVec.slt x3 0#64 = decide (read256Int s x < 0) := by
    rw [BitVec.slt_eq_decide]; unfold read256Int read256Bv read256Nat
    have hx3lt := x3.isLt; have h0 := x0.isLt; have h1 := x1.isLt; have h2 := x2.isLt
    have hbv : (BitVec.ofNat 256 (x0.toNat + 2 ^ 64 * x1.toNat + 2 ^ 128 * x2.toNat + 2 ^ 192 * x3.toNat)).toInt < 0 ↔
        2 ^ 63 ≤ x3.toNat := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      split_ifs with h <;> omega
    have hx3s : x3.toInt < 0 ↔ 2 ^ 63 ≤ x3.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split_ifs <;> omega
    have hz0 : (0#64 : Word).toInt = 0 := rfl
    rw [hz0]; exact decide_eq_decide.mpr (hx3s.trans hbv.symm)
  have hd_eq : pack2 d0 d1 = (read256Int s y).toNat := by
    have hy256 : read256Nat s y < 2 ^ 128 := by
      unfold read256Int read256Bv at hy_pos hy_lt
      have hlt256 : read256Nat s y < 2 ^ 256 := by unfold read256Nat; have := (s.getMem (BitVec.ofNat 64 y)).isLt; have := (s.getMem (BitVec.ofNat 64 (y + 8))).isLt; have := (s.getMem (BitVec.ofNat 64 (y + 16))).isLt; have := (s.getMem (BitVec.ofNat 64 (y + 24))).isLt; omega
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256] at hy_pos hy_lt
      split_ifs at hy_pos hy_lt <;> omega
    have hy_nat : read256Nat s y = (read256Int s y).toNat := by
      unfold read256Int read256Bv
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hy256 (by decide))]
      rw [if_pos (by omega)]; simp
    rw [← hy_nat]; unfold read256Nat pack2; dsimp only [d0, d1]
    have := (s.getMem (BitVec.ofNat 64 (y + 16))).isLt; have := (s.getMem (BitVec.ofNat 64 (y + 24))).isLt
    have hy256' : d0.toNat + 2 ^ 64 * d1.toNat + 2 ^ 128 * (s.getMem (BitVec.ofNat 64 (y + 16))).toNat +
        2 ^ 192 * (s.getMem (BitVec.ofNat 64 (y + 24))).toNat < 2 ^ 128 := hy256
    omega
  have ha3_8 : s8.getReg .x13 = x0 := by rw [hfr8 .x13 (by decide), hfr7 .x13 (by decide), hfr6 .x13 (by decide), hfr5 .x13 (by decide), hfr4 .x13 (by decide), hfr3 .x13 (by decide), hrd2 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_zero, getMem_of_mem_eq hm1]
  have ha4_8 : s8.getReg .x14 = x1 := by rw [hfr8 .x14 (by decide), hfr7 .x14 (by decide), hfr6 .x14 (by decide), hfr5 .x14 (by decide), hfr4 .x14 (by decide), hrd3 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq (hm2.trans hm1)]
  have ha5_8 : s8.getReg .x15 = x2 := by rw [hfr8 .x15 (by decide), hfr7 .x15 (by decide), hfr6 .x15 (by decide), hfr5 .x15 (by decide), hrd4 (by decide), hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 16 _ rfl, getMem_of_mem_eq (hm3.trans (hm2.trans hm1))]
  have ha1_8 : s8.getReg .x11 = x3 := by rw [hfr8 .x11 (by decide), hfr7 .x11 (by decide), hfr6 .x11 (by decide), hrd5 (by decide), hfr4 .x11 (by decide), hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 24 _ rfl, getMem_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1)))]
  have hgp_8 : s8.getReg .x3 = d0 := by rw [hfr8 .x3 (by decide), hfr7 .x3 (by decide), hrd6 (by decide), hfr5 .x12 (by decide), hfr4 .x12 (by decide), hfr3 .x12 (by decide), hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2, bv64_add_zero, getMem_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))]
  have htp_8 : s8.getReg .x4 = d1 := by rw [hfr8 .x4 (by decide), hrd7 (by decide), hfr6 .x12 (by decide), hfr5 .x12 (by decide), hfr4 .x12 (by decide), hfr3 .x12 (by decide), hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2, bv64_add_off _ 8 _ rfl, getMem_of_mem_eq (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))]
  have ha0_8 : s8.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr8 .x10 (by decide), hfr7 .x10 (by decide), hfr6 .x10 (by decide), hfr5 .x10 (by decide), hfr4 .x10 (by decide), hfr3 .x10 (by decide), hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0]
  have hs11_8 : s8.getReg .x27 = pcOf retIdx := by rw [hfr8 .x27 (by decide), hfr7 .x27 (by decide), hfr6 .x27 (by decide), hfr5 .x27 (by decide), hfr4 .x27 (by decide), hfr3 .x27 (by decide), hfr2 .x27 (by decide), hrd1 (by decide), hra, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have ht6_8 : s8.getReg .x31 = if isRound then 1#64 else 0#64 := by rw [hfr8 .x31 (by decide), hfr7 .x31 (by decide), hfr6 .x31 (by decide), hfr5 .x31 (by decide), hfr4 .x31 (by decide), hfr3 .x31 (by decide), hfr2 .x31 (by decide), hfr1 .x31 (by decide), ht6]
  set neg := decide (read256Int s x < 0)
  have hs10_8 : s8.getReg .x26 = if neg then 1#64 else 0#64 := by
    rw [hrd8 (by decide), getReg_x0, hfr7 .x11 (by decide), hfr6 .x11 (by decide), hrd5 (by decide),
        hfr4 .x11 (by decide), hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1, bv64_add_off _ 24 _ rfl,
        getMem_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hx_neg_iff]
  -- Call neg256 (s8 -> s10)
  rcases step_jal (regions := regions) (target := 404) (Prog.f_428 s8 hpc8) hpc8 (by decide) with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
  rcases spec_neg256 regions s9 x0 x1 x2 x3 neg (429) hpc9
    ((hfr9 .x13 (by decide)).trans ha3_8) ((hfr9 .x14 (by decide)).trans ha4_8)
    ((hfr9 .x15 (by decide)).trans ha5_8) ((hfr9 .x11 (by decide)).trans ha1_8)
    ((hfr9 .x26 (by decide)).trans hs10_8) (hrd9 (by decide)) (by decide)
    with ⟨s10, hr10, hpc10, hm10, hbv10, ht6_10_eq, hpk10⟩
  have habs10 : pack4 (s10.getReg .x13) (s10.getReg .x14) (s10.getReg .x15) (s10.getReg .x11) = (read256Int s x).natAbs := by
    have hxabs_lt : (read256Int s x).natAbs < 2 ^ 248 := by split_ifs at hN_lt <;> omega
    have hbv_eq : pack4Bv (s10.getReg .x13) (s10.getReg .x14) (s10.getReg .x15) (s10.getReg .x11) =
        BitVec.ofNat 256 (read256Int s x).natAbs := by
      rw [hbv10]
      have hx_bv : pack4Bv x0 x1 x2 x3 = read256Bv s x := rfl
      rw [hx_bv]; apply BitVec.eq_of_toInt_eq
      have htoInt_nat : (BitVec.ofNat 256 (read256Int s x).natAbs).toInt = ((read256Int s x).natAbs : Int) := by
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hxabs_lt (by decide))]
        rw [if_pos (by omega)]
      rw [htoInt_nat]
      by_cases hneg : read256Int s x < 0
      · simp only [neg, hneg, decide_true, ↓reduceIte]
        rw [pack4Bv_toInt_neg_of_lt (lt_trans hxabs_lt (by decide))]; change -read256Int s x = _; omega
      · simp only [neg, hneg, decide_false, ↓reduceIte]; change read256Int s x = _; omega
    have htoNat := congrArg BitVec.toNat hbv_eq
    have hlt10 : pack4 (s10.getReg .x13) (s10.getReg .x14) (s10.getReg .x15) (s10.getReg .x11) < 2 ^ 256 := by
      unfold pack4; have := (s10.getReg .x13).isLt; have := (s10.getReg .x14).isLt; have := (s10.getReg .x15).isLt; have := (s10.getReg .x11).isLt; omega
    unfold pack4Bv at htoNat
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt10, Nat.mod_eq_of_lt (lt_trans hxabs_lt (by decide))] at htoNat
    exact htoNat
  have hgp_10 : s10.getReg .x3 = d0 := (hpk10 .x3 (by decide)).trans ((hfr9 .x3 (by decide)).trans hgp_8)
  have htp_10 : s10.getReg .x4 = d1 := (hpk10 .x4 (by decide)).trans ((hfr9 .x4 (by decide)).trans htp_8)
  -- Conditional N += D >> 1 (s10 -> s11 at L_sd_call)
  have hto_call : ∃ s11, RunsWithin regions Prog.image s10 s11 (if isRound then 15 else 1) ∧
      s11.pc = pcOf 444 ∧ s11.mem = s10.mem ∧
      pack4 (s11.getReg .x13) (s11.getReg .x14) (s11.getReg .x15) (s11.getReg .x11) =
        (if isRound then (read256Int s x).natAbs + (read256Int s y).toNat / 2 else (read256Int s x).natAbs) ∧
      PreservesUdKeep s10 s11 := by
    have ht6_10 : s10.getReg .x31 = if isRound then 1#64 else 0#64 :=
      ht6_10_eq.trans ((hfr9 .x31 (by decide)).trans ht6_8)
    cases isRound
    · rcases step_beq_true (regions := regions) (target := 444) (Prog.f_429 s10 hpc10) hpc10
        (by rw [ht6_10, getReg_x0]; rfl) (by decide) with ⟨s11, hr11, hpc11, hm11, hfr11⟩
      exact ⟨s11, hr11, hpc11, hm11,
        by rw [hfr11 .x13, hfr11 .x14, hfr11 .x15, hfr11 .x11]; exact habs10,
        (PreservesUdKeep.refl _).of_all hfr11⟩
    · rcases step_beq_false (regions := regions) (Prog.f_429 s10 hpc10) hpc10
        (by rw [ht6_10, getReg_x0]; decide) with ⟨s10b, hr10b, hpc10b, hm10b, hfr10b⟩
      rcases step_sdiv_add_half regions s10b (s10.getReg .x13) (s10.getReg .x14) (s10.getReg .x15) (s10.getReg .x11) d0 d1
        hpc10b (hfr10b .x13) (hfr10b .x14) (hfr10b .x15) (hfr10b .x11) ((hfr10b .x3).trans hgp_10) ((hfr10b .x4).trans htp_10)
        (by rw [habs10, hd_eq]; simp only [↓reduceIte] at hN_lt; exact lt_trans hN_lt (by decide))
        with ⟨s11, hr11, hpc11, hm11, hN11, hpk11⟩
      rw [habs10, hd_eq] at hN11
      exact ⟨s11, (hr10b.thenDo hr11).mono (by decide), hpc11, hm11.trans hm10b, hN11,
        ((PreservesUdKeep.refl _).of_all hfr10b).trans hpk11⟩
  rcases hto_call with ⟨s11, hr11, hpc11, hm11, hN11, hpk11⟩
  -- Call udiv248_r31 (s11 -> s13)
  rcases step_jal (regions := regions) (target := 370) (Prog.f_444 s11 hpc11) hpc11 (by decide) with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
  rcases spec_udiv248_r31 regions s12 (s11.getReg .x13) (s11.getReg .x14) (s11.getReg .x15) (s11.getReg .x11) d0 d1
    (445) hpc12 (hfr12 .x13 (by decide)) (hfr12 .x14 (by decide)) (hfr12 .x15 (by decide)) (hfr12 .x11 (by decide))
    ((hfr12 .x3 (by decide)).trans ((hpk11 .x3 (by decide)).trans hgp_10))
    ((hfr12 .x4 (by decide)).trans ((hpk11 .x4 (by decide)).trans htp_10))
    (hrd12 (by decide)) (by decide) (by rw [hN11]; exact hN_lt) (by rw [hd_eq]; omega)
    with ⟨s13, hr13, hpc13, hm13, hQ13, _, hpk13⟩
  rw [hN11, hd_eq] at hQ13
  -- Call neg256 (s13 -> s15)
  have hs10_13 : s13.getReg .x26 = if neg then 1#64 else 0#64 :=
    (hpk13 .x26 (by decide)).trans ((hfr12 .x26 (by decide)).trans ((hpk11 .x26 (by decide)).trans ((hpk10 .x26 (by decide)).trans ((hfr9 .x26 (by decide)).trans hs10_8))))
  rcases step_jal (regions := regions) (target := 404) (Prog.f_445 s13 hpc13) hpc13 (by decide) with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
  rcases spec_neg256 regions s14 (s13.getReg .x13) (s13.getReg .x14) (s13.getReg .x15) (s13.getReg .x11) neg (446) hpc14
    (hfr14 .x13 (by decide)) (hfr14 .x14 (by decide)) (hfr14 .x15 (by decide)) (hfr14 .x11 (by decide))
    ((hfr14 .x26 (by decide)).trans hs10_13) (hrd14 (by decide)) (by decide)
    with ⟨s15, hr15, hpc15, hm15, hbv15, _, hpk15⟩
  have hpk_15_8 : ∀ r ∈ ([.x8, .x9, .x10, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27] : List Reg), s15.getReg r = s8.getReg r := by
    intro r hr
    have hru : r ∈ UdKeepRegs := by
      simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    have hne1 : r ≠ .x1 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hpk15 r hru, hfr14 r (by simp [hne1]), hpk13 r hru, hfr12 r (by simp [hne1]), hpk11 r hru, hpk10 r hru, hfr9 r (by simp [hne1])]
  have hm15_0 : s15.mem = s.mem := hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm80))))))
  have ha0_15 : s15.getReg .x10 = BitVec.ofNat 64 dst := (hpk_15_8 .x10 (by decide)).trans ha0_8
  have hs11_15 : s15.getReg .x27 = pcOf retIdx := (hpk_15_8 .x27 (by decide)).trans hs11_8
  -- Store 4 limbs to dst + 0, 8, 16, 24, copy a0 := a3, return via jalr s11!
  rcases step_sd (Prog.f_446 s15 hpc15) hpc15 (by rw [ha0_15, bv64_add_zero]; exact hdst.acc0.1)
    (by rw [ha0_15, bv64_add_zero]; exact hdst.acc0.2 true) with ⟨u1, hru1, hpcu1, hme1, hmn1, hfu1⟩
  rw [ha0_15, bv64_add_zero] at hme1 hmn1
  rcases step_sd (Prog.f_447 u1 hpcu1) hpcu1 (by rw [hfu1, ha0_15, bv64_add_off _ 8 _ rfl]; exact hdst.acc8.1)
    (by rw [hfu1, ha0_15, bv64_add_off _ 8 _ rfl]; exact hdst.acc8.2 true) with ⟨u2, hru2, hpcu2, hme2, hmn2, hfu2⟩
  rw [hfu1, ha0_15, bv64_add_off _ 8 _ rfl] at hme2 hmn2
  rcases step_sd (Prog.f_448 u2 hpcu2) hpcu2 (by rw [hfu2, hfu1, ha0_15, bv64_add_off _ 16 _ rfl]; exact hdst.acc16.1)
    (by rw [hfu2, hfu1, ha0_15, bv64_add_off _ 16 _ rfl]; exact hdst.acc16.2 true) with ⟨u3, hru3, hpcu3, hme3, hmn3, hfu3⟩
  rw [hfu2, hfu1, ha0_15, bv64_add_off _ 16 _ rfl] at hme3 hmn3
  rcases step_sd (Prog.f_449 u3 hpcu3) hpcu3 (by rw [hfu3, hfu2, hfu1, ha0_15, bv64_add_off _ 24 _ rfl]; exact hdst.acc24.1)
    (by rw [hfu3, hfu2, hfu1, ha0_15, bv64_add_off _ 24 _ rfl]; exact hdst.acc24.2 true) with ⟨u4, hru4, hpcu4, hme4, hmn4, hfu4⟩
  rw [hfu3, hfu2, hfu1, ha0_15, bv64_add_off _ 24 _ rfl] at hme4 hmn4
  rcases step_addi (regions := regions) (Prog.f_450 u4 hpcu4) hpcu4 with ⟨u5, hru5, hpcu5, hmu5, hrdu5, hfu5⟩
  rcases step_jalr_reg (regions := regions) (Prog.f_451 u5 hpcu5) hpcu5
    (by rw [hfu5 .x27 (by decide), hfu4, hfu3, hfu2, hfu1, hs11_15]) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
  have hq_nat_lt : (if isRound then (read256Int s x).natAbs + (read256Int s y).toNat / 2 else (read256Int s x).natAbs) / (read256Int s y).toNat < 2 ^ 248 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
  have hbv15_eq : pack4Bv (s15.getReg .x13) (s15.getReg .x14) (s15.getReg .x15) (s15.getReg .x11) = BitVec.ofInt 256 q_int := by
    rw [hbv15]
    have hq13_bv : pack4Bv (s13.getReg .x13) (s13.getReg .x14) (s13.getReg .x15) (s13.getReg .x11) =
        BitVec.ofNat 256 ((if isRound then (read256Int s x).natAbs + (read256Int s y).toNat / 2 else (read256Int s x).natAbs) / (read256Int s y).toNat) := by
      unfold pack4Bv; rw [hQ13]
    rw [hq13_bv]
    have hq_int_eq : q_int = if neg then -(((if isRound then (read256Int s x).natAbs + (read256Int s y).toNat / 2 else (read256Int s x).natAbs) / (read256Int s y).toNat : Nat) : Int)
        else (((if isRound then (read256Int s x).natAbs + (read256Int s y).toNat / 2 else (read256Int s x).natAbs) / (read256Int s y).toNat : Nat) : Int) := by
      dsimp only [q_int, neg]
      have hy_na : (read256Int s y).toNat = (read256Int s y).natAbs := by omega
      cases isRound
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hxneg : read256Int s x < 0
        · simp only [hxneg, decide_true, ↓reduceIte]
          have h1 : read256Int s x = -((read256Int s x).natAbs : Int) := by omega
          have h2 : read256Int s y = ((read256Int s y).toNat : Int) := by omega
          conv_lhs => rw [h1, h2]
          rw [Int.neg_tdiv]; rfl
        · simp only [hxneg, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h1 : read256Int s x = ((read256Int s x).natAbs : Int) := by omega
          have h2 : read256Int s y = ((read256Int s y).toNat : Int) := by omega
          conv_lhs => rw [h1, h2]
          rfl
      · simp only [↓reduceIte, roundDivSym, nat_round_div_eq, hy_na]
        by_cases hxneg : read256Int s x < 0
        · simp only [hxneg, decide_true, ↓reduceIte, show ¬(0 ≤ read256Int s x) by omega]
        · simp only [hxneg, decide_false, Bool.false_eq_true, ↓reduceIte, show 0 ≤ read256Int s x by omega]
    rw [hq_int_eq]; cases neg
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; rw [BitVec.ofInt_neg]; rfl
  have hdst_bv : read256Bv sf dst = BitVec.ofInt 256 q_int := by
    rw [← hbv15_eq]; unfold read256Bv read256Nat pack4Bv pack4
    have hl0 : sf.getMem (BitVec.ofNat 64 dst) = s15.getReg .x13 := by
      rw [getMem_of_mem_eq (hmf.trans hmu5), hmn4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmn3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hmn2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hme1]
    have hl1 : sf.getMem (BitVec.ofNat 64 (dst + 8)) = s15.getReg .x14 := by
      rw [getMem_of_mem_eq (hmf.trans hmu5), hmn4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmn3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hme2, hfu1]
    have hl2 : sf.getMem (BitVec.ofNat 64 (dst + 16)) = s15.getReg .x15 := by
      rw [getMem_of_mem_eq (hmf.trans hmu5), hmn4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), hme3, hfu2, hfu1]
    have hl3 : sf.getMem (BitVec.ofNat 64 (dst + 24)) = s15.getReg .x11 := by
      rw [getMem_of_mem_eq (hmf.trans hmu5), hme4, hfu3, hfu2, hfu1]
    rw [hl0, hl1, hl2, hl3]
  have hq_abs_lt : q_int.natAbs < 2 ^ 248 := by
    have hy_na : (read256Int s y).toNat = (read256Int s y).natAbs := by omega
    dsimp only [q_int]; cases isRound
    · simp only [Bool.false_eq_true, ↓reduceIte] at hN_lt ⊢
      have h1 : (Int.tdiv (read256Int s x) (read256Int s y)).natAbs = (read256Int s x).natAbs / (read256Int s y).natAbs := Int.natAbs_tdiv _ _
      rw [h1]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
    · simp only [↓reduceIte] at hN_lt
      simp only [↓reduceIte, roundDivSym]
      rw [← hy_na, ← nat_round_div_eq]
      split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
  have hdst_int : read256Int sf dst = q_int := by
    unfold read256Int; rw [hdst_bv, BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have ha0_sf : sf.getReg .x10 = BitVec.ofInt 64 q_int := by
    rw [hfrf .x10, hrdu5 (by decide), hfu4, hfu3, hfu2, hfu1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hlow := congrArg (BitVec.truncate 64) hbv15_eq
    have hlhs : BitVec.truncate 64 (pack4Bv (s15.getReg .x13) (s15.getReg .x14) (s15.getReg .x15) (s15.getReg .x11)) = s15.getReg .x13 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, pack4Bv_toNat]
      unfold pack4
      have hmod : ((s15.getReg .x13).toNat + 2 ^ 64 * ((s15.getReg .x14).toNat + 2 ^ 64 * (s15.getReg .x15).toNat + 2 ^ 128 * (s15.getReg .x11).toNat)) % 2 ^ 64 = (s15.getReg .x13).toNat := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s15.getReg .x13).isLt]
      have heq : (s15.getReg .x13).toNat + 2 ^ 64 * (s15.getReg .x14).toNat + 2 ^ 128 * (s15.getReg .x15).toNat + 2 ^ 192 * (s15.getReg .x11).toNat =
          (s15.getReg .x13).toNat + 2 ^ 64 * ((s15.getReg .x14).toNat + 2 ^ 64 * (s15.getReg .x15).toNat + 2 ^ 128 * (s15.getReg .x11).toNat) := by ring
      rw [heq, hmod]
    have hrhs : BitVec.truncate 64 (BitVec.ofInt 256 q_int) = BitVec.ofInt 64 q_int := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
      have hdvd : (2 ^ 64 : Int) ∣ 2 ^ 256 := by decide
      have h1 : (q_int % (2 ^ 256 : Int)) % (2 ^ 64 : Int) = q_int % (2 ^ 64 : Int) :=
        Int.emod_emod_of_dvd q_int hdvd
      have hnn1 : 0 ≤ q_int % (2 ^ 256 : Int) := Int.emod_nonneg q_int (by decide)
      have hnn2 : 0 ≤ q_int % (2 ^ 64 : Int) := Int.emod_nonneg q_int (by decide)
      omega
    rw [hlhs, hrhs] at hlow; exact hlow
  have hmo_all : MemEqOutside s sf dst (dst + 32) :=
    (memEqOutside_of_mem_eq hm15_0).trans
      ((memEqOutside_of_store hmn1 le_rfl (by omega) hdst_lt).trans
      ((memEqOutside_of_store hmn2 (by omega) (by omega) hdst_lt).trans
      ((memEqOutside_of_store hmn3 (by omega) (by omega) hdst_lt).trans
      ((memEqOutside_of_store hmn4 (by omega) (by omega) hdst_lt).trans
      (memEqOutside_of_mem_eq (hmf.trans hmu5))))))
  have hps_sf : PreservesS09 s sf := fun r hr => by
    have hrmem : r ∈ ([.x8, .x9, .x10, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27] : List Reg) := by
      simp only [S09Regs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    have hne10 : r ≠ .x10 := by
      simp only [S09Regs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hfrf r, hfu5 r (by simp [hne10]), hfu4, hfu3, hfu2, hfu1, hpk_15_8 r hrmem, hps8 r hr]
  have hrun_a := (((((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8).thenDo hr9).thenDo hr10)
  have hrun_b := (((((hrun_a.thenDo hr11).thenDo hr12).thenDo hr13).thenDo hr14).thenDo hr15)
  have hrun_c := ((((((hrun_b.thenDo hru1).thenDo hru2).thenDo hru3).thenDo hru4).thenDo hru5).thenDo hrf)
  exact ⟨sf, hrun_c.mono (by cases isRound <;> decide), hpcf, hdst_int, ha0_sf, hmo_all, hps_sf⟩

theorem spec_i256_div_exact (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 417)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hy_pos : 1 ≤ read256Int s y) (hy_lt : read256Int s y < 2 ^ 128)
    (hx_lt : (read256Int s x).natAbs < 2 ^ 248) :
    ∃ s', RunsWithin regions Prog.image s s' 7730 ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = Int.tdiv (read256Int s x) (read256Int s y) ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesS09 s s' := by
  rcases step_addi (regions := regions) (Prog.f_417 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_jal (regions := regions) (target := 420) (Prog.f_418 s1 hpc1) hpc1 (by decide) with ⟨s2, hr2, hpc2, hm2, _, hfr2⟩
  have hm20 : s2.mem = s.mem := hm2.trans hm1
  have hp2 : PreservesS09 s s2 := ((PreservesS09.refl s).step hfr1 (by decide)).step hfr2 (by decide)
  rcases spec_i256_sdiv_core regions s2 dst x y retIdx false hpc2
    (by rw [hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0])
    (by rw [hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1])
    (by rw [hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2])
    (by rw [hfr2 .x31 (by decide), hrd1 (by decide), getReg_x0]; rfl)
    (by rw [hfr2 .x1 (by decide), hfr1 .x1 (by decide), hra])
    hret hdst hx hy (by rw [read256Int_of_mem_eq hm20]; exact hy_pos)
    (by rw [read256Int_of_mem_eq hm20]; exact hy_lt)
    (by simp only [Bool.false_eq_true, ↓reduceIte, read256Int_of_mem_eq hm20]; exact hx_lt)
    with ⟨sf, hrf, hpcf, hval, _, hmo, hpf⟩
  simp only [Bool.false_eq_true, ↓reduceIte, read256Int_of_mem_eq hm20] at hval
  exact ⟨sf, ((hr1.thenDo hr2).thenDo hrf).mono (by decide), hpcf, hval,
    (memEqOutside_of_mem_eq hm20).trans hmo, hp2.trans hpf⟩

theorem spec_i256_round_div (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 419)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hy_pos : 1 ≤ read256Int s y) (hy_lt : read256Int s y < 2 ^ 127)
    (hN_bound : 2 * (read256Int s x).natAbs + (read256Int s y).toNat < 2 ^ 248) :
    ∃ s', RunsWithin regions Prog.image s s' 7743 ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = roundDivSym (read256Int s x) (read256Int s y) ∧
      s'.getReg .x10 = BitVec.ofInt 64 (roundDivSym (read256Int s x) (read256Int s y)) ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesS09 s s' := by
  rcases step_addi (regions := regions) (Prog.f_419 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hp1 : PreservesS09 s s1 := (PreservesS09.refl s).step hfr1 (by decide)
  rcases spec_i256_sdiv_core regions s1 dst x y retIdx true hpc1
    (by rw [hfr1 .x10 (by decide), ha0])
    (by rw [hfr1 .x11 (by decide), ha1])
    (by rw [hfr1 .x12 (by decide), ha2])
    (by rw [hrd1 (by decide), getReg_x0]; rfl)
    (by rw [hfr1 .x1 (by decide), hra])
    hret hdst hx hy (by rw [read256Int_of_mem_eq hm1]; exact hy_pos)
    (by rw [read256Int_of_mem_eq hm1]; omega)
    (by simp only [↓reduceIte, read256Int_of_mem_eq hm1]; omega)
    with ⟨sf, hrf, hpcf, hval, ha0f, hmo, hpf⟩
  simp only [↓reduceIte, read256Int_of_mem_eq hm1] at hval ha0f
  exact ⟨sf, (hr1.thenDo hrf).mono (by decide), hpcf, hval, ha0f,
    (memEqOutside_of_mem_eq hm1).trans hmo, hp1.trans hpf⟩

end HermiteSVP.Dim4

