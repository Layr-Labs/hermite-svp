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
    (hpc : s.pc = pcOf 306)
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
  rcases step_addi (regions := regions) (Prog.f_306 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (BitVec.ofNat 64 r + signExtend12 1#12) := by rw [hrd_1 (by decide), ha0]
  have h_a0_1 : s_1.getReg .x10 = BitVec.ofNat 64 r := by rw [hfr_1 .x10 (by decide), ha0]
  rcases step_mul (regions := regions) (Prog.f_307 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x5 = ((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) := by rw [hrd_2 (by decide), hval_1, h_a0_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  rcases step_srli (regions := regions) (Prog.f_308 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x5 = (((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) := by rw [hrd_3 (by decide), hval_2]; rfl
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a1_3 : s_3.getReg .x11 = BitVec.ofNat 64 c := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_add (regions := regions) (Prog.f_309 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  have hval_4 : s_4.getReg .x5 = ((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) := by rw [hrd_4 (by decide), hval_3, h_a1_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  rcases step_slli (regions := regions) (Prog.f_310 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x5 = (((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) := by rw [hrd_5 (by decide), hval_4]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  rcases step_addi (regions := regions) (Prog.f_311 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x5 = ((((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) + signExtend12 128#12) := by rw [hrd_6 (by decide), hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_s0_6 : s_6.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr_6 .x8 (by decide), hfr_5 .x8 (by decide), hfr_4 .x8 (by decide), hfr_3 .x8 (by decide), hfr_2 .x8 (by decide), hfr_1 .x8 (by decide), hs0]
  rcases step_add (regions := regions) (Prog.f_312 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  have hval_7 : s_7.getReg .x10 = (BitVec.ofNat 64 s0 + ((((((BitVec.ofNat 64 r + signExtend12 1#12) * BitVec.ofNat 64 r) >>> 1) + BitVec.ofNat 64 c) <<< 5) + signExtend12 128#12)) := by rw [hrd_7 (by decide), h_s0_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_ra_7 : s_7.getReg .x1 = pcOf retIdx := by rw [hfr_7 .x1 (by decide), hfr_6 .x1 (by decide), hfr_5 .x1 (by decide), hfr_4 .x1 (by decide), hfr_3 .x1 (by decide), hfr_2 .x1 (by decide), hfr_1 .x1 (by decide), hra]
  rcases step_jalr_ret (regions := regions) (Prog.f_313 s_7 hpc_7) hpc_7 h_ra_7 hret with ⟨s_8, hr_8, hpc_8, hm_8, hfr_8⟩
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

/-! ## 2. `i256_add`: Rolled 4-Limb Addition (Aliasing-Safe) -/
private theorem step_add_limb (regions : MemoryRegions) (s : State)
    (dst_i x_i y_i cnt : Nat) (cin vx vy : Word)
    (hpc : s.pc = pcOf 316)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst_i)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x_i)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y_i)
    (ht0 : s.getReg .x5 = cin)
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (cnt + 1))
    (hcnt : cnt < 4)
    (hdst_lt : dst_i + 8 < 2 ^ 64)
    (hdst_acc : accessValid (BitVec.ofNat 64 dst_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 dst_i).toNat 8 store = true)
    (hx_acc : accessValid (BitVec.ofNat 64 x_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 x_i).toNat 8 store = true)
    (hy_acc : accessValid (BitVec.ofNat 64 y_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 y_i).toNat 8 store = true)
    (hvx : s.getMem (BitVec.ofNat 64 x_i) = vx)
    (hvy : s.getMem (BitVec.ofNat 64 y_i) = vy) :
    let s1 := vx + vy
    let c1 := if BitVec.ult s1 vx then (1#64 : Word) else 0#64
    let res := s1 + cin
    let c2 := if BitVec.ult res s1 then (1#64 : Word) else 0#64
    let cout := c1 ||| c2
    ∃ s', RunsWithin regions Prog.image s s' 13 ∧
      s'.pc = pcOf (if cnt = 0 then 329 else 316) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (dst_i + 8) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (x_i + 8) ∧
      s'.getReg .x12 = BitVec.ofNat 64 (y_i + 8) ∧
      s'.getReg .x5 = cout ∧
      s'.getReg .x6 = BitVec.ofNat 64 cnt ∧
      s'.getMem (BitVec.ofNat 64 dst_i) = res ∧
      (∀ a, a ≠ BitVec.ofNat 64 dst_i → s'.getMem a = s.getMem a) ∧
      PreservesCalleeSaved s s' := by
  intro s1 c1 res c2 cout
  rcases step_ld (Prog.f_316 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact hx_acc.1)
    (by rw [ha1, bv64_add_zero]; exact hx_acc.2 false)
    with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x7 = vx := by rw [ha1, bv64_add_zero] at hrd_1; rw [hrd_1 (by decide)]; exact hvx
  have hp_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a2_1 : s_1.getReg .x12 = BitVec.ofNat 64 y_i := by rw [hfr_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_317 s_1 hpc_1) hpc_1
    (by rw [h_a2_1, bv64_add_zero]; exact hy_acc.1)
    (by rw [h_a2_1, bv64_add_zero]; exact hy_acc.2 false)
    with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x28 = vy := by rw [h_a2_1, bv64_add_zero] at hrd_2; rw [hrd_2 (by decide), getMem_of_mem_eq hm_1]; exact hvy
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp_2 := hp_1.step hfr_2 (by decide)
  have h_t2_2 : s_2.getReg .x7 = vx := by rw [hfr_2 .x7 (by decide), hval_1]
  rcases step_add (regions := regions) (Prog.f_318 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (vx + vy)
  have hval_3 : s_3.getReg .x29 = w_3 := by rw [hrd_3 (by decide), h_t2_2, hval_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hp_3 := hp_2.step hfr_3 (by decide)
  have h_t2_3 : s_3.getReg .x7 = vx := by rw [hfr_3 .x7 (by decide), h_t2_2]
  rcases step_sltu (regions := regions) (Prog.f_319 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (if BitVec.ult w_3 vx then 1#64 else 0#64)
  have hval_4 : s_4.getReg .x30 = w_4 := by rw [hrd_4 (by decide), hval_3, h_t2_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hp_4 := hp_3.step hfr_4 (by decide)
  have h_t4_4 : s_4.getReg .x29 = w_3 := by rw [hfr_4 .x29 (by decide), hval_3]
  have h_t0_4 : s_4.getReg .x5 = cin := by rw [hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0]
  rcases step_add (regions := regions) (Prog.f_320 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (w_3 + cin)
  have hval_5 : s_5.getReg .x31 = w_5 := by rw [hrd_5 (by decide), h_t4_4, h_t0_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hp_5 := hp_4.step hfr_5 (by decide)
  have h_t4_5 : s_5.getReg .x29 = w_3 := by rw [hfr_5 .x29 (by decide), h_t4_4]
  rcases step_sltu (regions := regions) (Prog.f_321 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (if BitVec.ult w_5 w_3 then 1#64 else 0#64)
  have hval_6 : s_6.getReg .x5 = w_6 := by rw [hrd_6 (by decide), hval_5, h_t4_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hp_6 := hp_5.step hfr_6 (by decide)
  have h_t5_6 : s_6.getReg .x30 = w_4 := by rw [hfr_6 .x30 (by decide), hfr_5 .x30 (by decide), hval_4]
  rcases step_or (regions := regions) (Prog.f_322 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_4 ||| w_6)
  have hval_7 : s_7.getReg .x5 = w_7 := by rw [hrd_7 (by decide), h_t5_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hp_7 := hp_6.step hfr_7 (by decide)
  have h_a0_7 : s_7.getReg .x10 = BitVec.ofNat 64 dst_i := by rw [hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have h_t6_7 : s_7.getReg .x31 = w_5 := by rw [hfr_7 .x31 (by decide), hfr_6 .x31 (by decide), hval_5]
  rcases step_sd (Prog.f_323 s_7 hpc_7) hpc_7
    (by rw [h_a0_7, bv64_add_zero]; exact hdst_acc.1)
    (by rw [h_a0_7, bv64_add_zero]; exact hdst_acc.2 true)
    with ⟨s_8, hr_8, hpc_8, hms_8, hmo_8, hfr_8⟩
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hp_8 := hp_7.of_all hfr_8
  have h_a0_8 : s_8.getReg .x10 = BitVec.ofNat 64 dst_i := by rw [hfr_8 .x10, h_a0_7]
  rcases step_addi (regions := regions) (Prog.f_324 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  have hval_9 : s_9.getReg .x10 = (BitVec.ofNat 64 dst_i + signExtend12 8#12) := by rw [hrd_9 (by decide), h_a0_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hp_9 := hp_8.step hfr_9 (by decide)
  have h_a1_9 : s_9.getReg .x11 = BitVec.ofNat 64 x_i := by rw [hfr_9 .x11 (by decide), hfr_8 .x11, hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_addi (regions := regions) (Prog.f_325 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  have hval_10 : s_10.getReg .x11 = (BitVec.ofNat 64 x_i + signExtend12 8#12) := by rw [hrd_10 (by decide), h_a1_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hp_10 := hp_9.step hfr_10 (by decide)
  have h_a2_10 : s_10.getReg .x12 = BitVec.ofNat 64 y_i := by rw [hfr_10 .x12 (by decide), hfr_9 .x12 (by decide), hfr_8 .x12, hfr_7 .x12 (by decide), hfr_6 .x12 (by decide), hfr_5 .x12 (by decide), hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), h_a2_1]
  rcases step_addi (regions := regions) (Prog.f_326 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  have hval_11 : s_11.getReg .x12 = (BitVec.ofNat 64 y_i + signExtend12 8#12) := by rw [hrd_11 (by decide), h_a2_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hp_11 := hp_10.step hfr_11 (by decide)
  have h_t1_11 : s_11.getReg .x6 = BitVec.ofNat 64 (cnt + 1) := by rw [hfr_11 .x6 (by decide), hfr_10 .x6 (by decide), hfr_9 .x6 (by decide), hfr_8 .x6, hfr_7 .x6 (by decide), hfr_6 .x6 (by decide), hfr_5 .x6 (by decide), hfr_4 .x6 (by decide), hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), hfr_1 .x6 (by decide), ht1]
  rcases step_addi (regions := regions) (Prog.f_327 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  have hval_12 : s_12.getReg .x6 = (BitVec.ofNat 64 (cnt + 1) + signExtend12 4095#12) := by rw [hrd_12 (by decide), h_t1_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hp_12 := hp_11.step hfr_12 (by decide)
  have h_a0_12 : s_12.getReg .x10 = (BitVec.ofNat 64 dst_i + signExtend12 8#12) := by rw [hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hval_9]
  have h_a1_12 : s_12.getReg .x11 = (BitVec.ofNat 64 x_i + signExtend12 8#12) := by rw [hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hval_10]
  have h_a2_12 : s_12.getReg .x12 = (BitVec.ofNat 64 y_i + signExtend12 8#12) := by rw [hfr_12 .x12 (by decide), hval_11]
  have h_t0_12 : s_12.getReg .x5 = w_7 := by rw [hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hfr_9 .x5 (by decide), hfr_8 .x5, hval_7]
  have ha0_f : s_12.getReg .x10 = BitVec.ofNat 64 (dst_i + 8) := by
    rw [h_a0_12]; exact bv64_add_off dst_i 8 _ rfl
  have ha1_f : s_12.getReg .x11 = BitVec.ofNat 64 (x_i + 8) := by
    rw [h_a1_12]; exact bv64_add_off x_i 8 _ rfl
  have ha2_f : s_12.getReg .x12 = BitVec.ofNat 64 (y_i + 8) := by
    rw [h_a2_12]; exact bv64_add_off y_i 8 _ rfl
  have ht1_f : s_12.getReg .x6 = BitVec.ofNat 64 cnt := by
    rw [hval_12]; exact bv64_add_neg1 cnt
  have hm_eq : s_12.mem = s_8.mem := by
    rw [hm_12, hm_11, hm_10, hm_9]
  have hstore : s_12.getMem (BitVec.ofNat 64 dst_i) = res := by
    rw [getMem_of_mem_eq hm_eq]
    rw [h_a0_7, bv64_add_zero, h_t6_7] at hms_8
    exact hms_8
  have hother : ∀ a, a ≠ BitVec.ofNat 64 dst_i → s_12.getMem a = s.getMem a := by
    intro a hne
    rw [getMem_of_mem_eq hm_eq]
    rw [h_a0_7, bv64_add_zero] at hmo_8
    exact (hmo_8 a hne).trans (getMem_of_mem_eq hmem_7 a)
  by_cases hcnt0 : cnt = 0
  · subst hcnt0
    rcases step_bne_false (regions := regions) (Prog.f_328 s_12 hpc_12) hpc_12
      (by rw [ht1_f, getReg_x0]) with ⟨s_b, hr_b, hpc_b, hm_b, hfr_b⟩
    exact ⟨s_b, RunsWithin.thenDo hrun_12 hr_b, by simpa using hpc_b,
      (hfr_b .x10).trans ha0_f, (hfr_b .x11).trans ha1_f, (hfr_b .x12).trans ha2_f,
      (hfr_b .x5).trans h_t0_12, (hfr_b .x6).trans ht1_f,
      (getMem_of_mem_eq hm_b _).trans hstore,
      fun a hne => (getMem_of_mem_eq hm_b a).trans (hother a hne),
      hp_12.of_all hfr_b⟩
  · rcases step_bne_true (regions := regions) (Prog.f_328 s_12 hpc_12) hpc_12
      (by rw [ht1_f, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) hcnt0)
      (target := 316) (by decide) with ⟨s_b, hr_b, hpc_b, hm_b, hfr_b⟩
    exact ⟨s_b, RunsWithin.thenDo hrun_12 hr_b, by simp [hcnt0, hpc_b],
      (hfr_b .x10).trans ha0_f, (hfr_b .x11).trans ha1_f, (hfr_b .x12).trans ha2_f,
      (hfr_b .x5).trans h_t0_12, (hfr_b .x6).trans ht1_f,
      (getMem_of_mem_eq hm_b _).trans hstore,
      fun a hne => (getMem_of_mem_eq hm_b a).trans (hother a hne),
      hp_12.of_all hfr_b⟩

theorem spec_i256_add (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 314)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (halx : dst = x ∨ dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (haly : dst = y ∨ dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 55 ∧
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
  rcases step_addi (regions := regions) (Prog.f_314 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  rcases step_addi (regions := regions) (Prog.f_315 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hm2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp2 : PreservesCalleeSaved s s_2 :=
    ((PreservesCalleeSaved.refl s).step hfr_1 (by decide)).step hfr_2 (by decide)
  have hne_limb : ∀ i j : Nat, i < j → j < 4 →
      (∀ z : Nat, z + 32 < 2 ^ 64 → (dst = z ∨ dst + 32 ≤ z ∨ z + 32 ≤ dst) →
        BitVec.ofNat 64 (z + 8 * j) ≠ BitVec.ofNat 64 (dst + 8 * i)) := by
    intro i j hij hj z hz hal
    exact bv64_ne_of_nat_ne (by omega) (by omega) (by rcases hal with rfl | h | h <;> omega)
  rcases step_add_limb regions s_2 dst x y 3 0#64 x0 y0 hpc_2
    (by rw [hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0])
    (by rw [hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1])
    (by rw [hfr_2 .x12 (by decide), hfr_1 .x12 (by decide), ha2])
    (by rw [hfr_2 .x5 (by decide), hrd_1 (by decide), getReg_x0]; rfl)
    (by rw [hrd_2 (by decide), getReg_x0]; rfl)
    (by omega) (by omega) hdst.acc0 hx.acc0 hy.acc0
    (getMem_of_mem_eq hm2 _) (getMem_of_mem_eq hm2 _)
    with ⟨t0, hrt0, hpct0, ha0_t0, ha1_t0, ha2_t0, hc_t0, hcnt_t0, hm0_t0, hmo_t0, hp_t0⟩
  simp only [show (3 = 0) = False from by decide, ↓reduceIte] at hpct0
  rcases step_add_limb regions t0 (dst + 8) (x + 8) (y + 8) 2 _ x1 y1 hpct0
    ha0_t0 ha1_t0 ha2_t0 hc_t0 hcnt_t0 (by omega) (by omega) hdst.acc8 hx.acc8 hy.acc8
    (by rw [hmo_t0 _ (by simpa using hne_limb 0 1 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t0 _ (by simpa using hne_limb 0 1 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t1, hrt1, hpct1, ha0_t1, ha1_t1, ha2_t1, hc_t1, hcnt_t1, hm1_t1, hmo_t1, hp_t1⟩
  simp only [show (2 = 0) = False from by decide, ↓reduceIte] at hpct1
  rcases step_add_limb regions t1 (dst + 16) (x + 16) (y + 16) 1 _ x2 y2 hpct1
    (by simpa [Nat.add_assoc] using ha0_t1) (by simpa [Nat.add_assoc] using ha1_t1) (by simpa [Nat.add_assoc] using ha2_t1)
    hc_t1 hcnt_t1 (by omega) (by omega) hdst.acc16 hx.acc16 hy.acc16
    (by rw [hmo_t1 _ (by simpa using hne_limb 1 2 (by omega) (by omega) x hx_lt halx),
            hmo_t0 _ (by simpa using hne_limb 0 2 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t1 _ (by simpa using hne_limb 1 2 (by omega) (by omega) y hy_lt haly),
            hmo_t0 _ (by simpa using hne_limb 0 2 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t2, hrt2, hpct2, ha0_t2, ha1_t2, ha2_t2, hc_t2, hcnt_t2, hm2_t2, hmo_t2, hp_t2⟩
  simp only [show (1 = 0) = False from by decide, ↓reduceIte] at hpct2
  rcases step_add_limb regions t2 (dst + 24) (x + 24) (y + 24) 0 _ x3 y3 hpct2
    (by simpa [Nat.add_assoc] using ha0_t2) (by simpa [Nat.add_assoc] using ha1_t2) (by simpa [Nat.add_assoc] using ha2_t2)
    hc_t2 hcnt_t2 (by omega) (by omega) hdst.acc24 hx.acc24 hy.acc24
    (by rw [hmo_t2 _ (by simpa using hne_limb 2 3 (by omega) (by omega) x hx_lt halx),
            hmo_t1 _ (by simpa using hne_limb 1 3 (by omega) (by omega) x hx_lt halx),
            hmo_t0 _ (by simpa using hne_limb 0 3 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t2 _ (by simpa using hne_limb 2 3 (by omega) (by omega) y hy_lt haly),
            hmo_t1 _ (by simpa using hne_limb 1 3 (by omega) (by omega) y hy_lt haly),
            hmo_t0 _ (by simpa using hne_limb 0 3 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t3, hrt3, hpct3, _, _, _, _, _, hm3_t3, hmo_t3, hp_t3⟩
  simp only [↓reduceIte] at hpct3
  have hp_all : PreservesCalleeSaved s t3 := hp2.trans (hp_t0.trans (hp_t1.trans (hp_t2.trans hp_t3)))
  rcases step_jalr_ret (regions := regions) (Prog.f_329 t3 hpct3) hpct3
    ((hp_all .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
  have hrun : RunsWithin regions Prog.image s sf 55 :=
    (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr_1 hr_2) hrt0) hrt1) hrt2) hrt3) hrf)
  have hm_out : MemEqOutside s sf dst (dst + 32) := by
    have h0 := memEqOutside_of_store hmo_t0 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h1 := memEqOutside_of_store hmo_t1 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h2 := memEqOutside_of_store hmo_t2 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h3 := memEqOutside_of_store hmo_t3 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    exact (memEqOutside_of_mem_eq hm2).trans (h0.trans (h1.trans (h2.trans (h3.trans (memEqOutside_of_mem_eq hmf)))))
  have hval : read256Bv sf dst = read256Bv s x + read256Bv s y := by
    have hl0 : sf.getMem (BitVec.ofNat 64 dst) = (x0 + y0) + 0#64 := by
      rw [getMem_of_mem_eq hmf, hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmo_t2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmo_t1 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hm0_t0
    have hl1 := (getMem_of_mem_eq hmf _).trans
      ((hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans
      ((hmo_t2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans hm1_t1))
    have hl2 := (getMem_of_mem_eq hmf _).trans
      ((hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans hm2_t2)
    have hl3 := (getMem_of_mem_eq hmf _).trans hm3_t3
    have hc0_eq : ((if BitVec.ult (x0 + y0) x0 then (1#64 : Word) else 0#64) |||
        (if BitVec.ult ((x0 + y0) + 0#64) (x0 + y0) then 1#64 else 0#64)) =
        (if BitVec.ult (x0 + y0) x0 then 1#64 else 0#64) := by
      rw [BitVec.add_zero]
      have hff : BitVec.ult (x0 + y0) (x0 + y0) = false := by simp [BitVec.ult]
      rw [hff]; simp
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
    have hc0_le : (if BitVec.ult (x0 + y0) x0 then (1#64 : Word) else 0#64).toNat ≤ 1 := by split_ifs <;> decide
    have ⟨hc1_eq, hc1_le⟩ := hor_add x1 y1 _ hc0_le
    have ⟨hc2_eq, _⟩ := hor_add x2 y2 _ hc1_le
    have hl0' : sf.getMem (BitVec.ofNat 64 dst) = x0 + y0 := by rw [hl0, BitVec.add_zero]
    rw [hc0_eq] at hl1 hl2 hl3
    rw [hc1_eq] at hl2 hl3
    rw [hc2_eq] at hl3
    have hpack := limb4_add_spec x0 x1 x2 x3 y0 y1 y2 y3
    unfold read256Bv read256Nat; unfold pack4Bv pack4 at hpack
    rw [hl0', hl1, hl2, hl3]
    exact hpack
  exact ⟨sf, hrun, hpcf, hval, hm_out, hp_all.of_all hfrf⟩

/-! ## 3. `i256_sub`: Rolled 4-Limb Subtraction (Aliasing-Safe) -/
private theorem step_sub_limb (regions : MemoryRegions) (s : State)
    (dst_i x_i y_i cnt : Nat) (bin vx vy : Word)
    (hpc : s.pc = pcOf 332)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst_i)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x_i)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y_i)
    (ht0 : s.getReg .x5 = bin)
    (ht1 : s.getReg .x6 = BitVec.ofNat 64 (cnt + 1))
    (hcnt : cnt < 4)
    (hdst_lt : dst_i + 8 < 2 ^ 64)
    (hdst_acc : accessValid (BitVec.ofNat 64 dst_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 dst_i).toNat 8 store = true)
    (hx_acc : accessValid (BitVec.ofNat 64 x_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 x_i).toNat 8 store = true)
    (hy_acc : accessValid (BitVec.ofNat 64 y_i) 8 = true ∧
      ∀ store : Bool, regions.permits Prog.image (BitVec.ofNat 64 y_i).toNat 8 store = true)
    (hvx : s.getMem (BitVec.ofNat 64 x_i) = vx)
    (hvy : s.getMem (BitVec.ofNat 64 y_i) = vy) :
    let d1 := vx - vy
    let b1 := if BitVec.ult vx vy then (1#64 : Word) else 0#64
    let b2 := if BitVec.ult d1 bin then (1#64 : Word) else 0#64
    let res := d1 - bin
    let bout := b1 ||| b2
    ∃ s', RunsWithin regions Prog.image s s' 13 ∧
      s'.pc = pcOf (if cnt = 0 then 345 else 332) ∧
      s'.getReg .x10 = BitVec.ofNat 64 (dst_i + 8) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (x_i + 8) ∧
      s'.getReg .x12 = BitVec.ofNat 64 (y_i + 8) ∧
      s'.getReg .x5 = bout ∧
      s'.getReg .x6 = BitVec.ofNat 64 cnt ∧
      s'.getMem (BitVec.ofNat 64 dst_i) = res ∧
      (∀ a, a ≠ BitVec.ofNat 64 dst_i → s'.getMem a = s.getMem a) ∧
      PreservesCalleeSaved s s' := by
  intro d1 b1 b2 res bout
  rcases step_ld (Prog.f_332 s hpc) hpc
    (by rw [ha1, bv64_add_zero]; exact hx_acc.1)
    (by rw [ha1, bv64_add_zero]; exact hx_acc.2 false)
    with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x7 = vx := by rw [ha1, bv64_add_zero] at hrd_1; rw [hrd_1 (by decide)]; exact hvx
  have hp_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a2_1 : s_1.getReg .x12 = BitVec.ofNat 64 y_i := by rw [hfr_1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_333 s_1 hpc_1) hpc_1
    (by rw [h_a2_1, bv64_add_zero]; exact hy_acc.1)
    (by rw [h_a2_1, bv64_add_zero]; exact hy_acc.2 false)
    with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x28 = vy := by rw [h_a2_1, bv64_add_zero] at hrd_2; rw [hrd_2 (by decide), getMem_of_mem_eq hm_1]; exact hvy
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp_2 := hp_1.step hfr_2 (by decide)
  have h_t2_2 : s_2.getReg .x7 = vx := by rw [hfr_2 .x7 (by decide), hval_1]
  rcases step_sub (regions := regions) (Prog.f_334 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (vx - vy)
  have hval_3 : s_3.getReg .x29 = w_3 := by rw [hrd_3 (by decide), h_t2_2, hval_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hp_3 := hp_2.step hfr_3 (by decide)
  have h_t2_3 : s_3.getReg .x7 = vx := by rw [hfr_3 .x7 (by decide), h_t2_2]
  have h_t3_3 : s_3.getReg .x28 = vy := by rw [hfr_3 .x28 (by decide), hval_2]
  rcases step_sltu (regions := regions) (Prog.f_335 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (if BitVec.ult vx vy then 1#64 else 0#64)
  have hval_4 : s_4.getReg .x30 = w_4 := by rw [hrd_4 (by decide), h_t2_3, h_t3_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hp_4 := hp_3.step hfr_4 (by decide)
  have h_t4_4 : s_4.getReg .x29 = w_3 := by rw [hfr_4 .x29 (by decide), hval_3]
  have h_t0_4 : s_4.getReg .x5 = bin := by rw [hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0]
  rcases step_sltu (regions := regions) (Prog.f_336 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (if BitVec.ult w_3 bin then 1#64 else 0#64)
  have hval_5 : s_5.getReg .x31 = w_5 := by rw [hrd_5 (by decide), h_t4_4, h_t0_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hp_5 := hp_4.step hfr_5 (by decide)
  have h_t4_5 : s_5.getReg .x29 = w_3 := by rw [hfr_5 .x29 (by decide), h_t4_4]
  have h_t0_5 : s_5.getReg .x5 = bin := by rw [hfr_5 .x5 (by decide), h_t0_4]
  rcases step_sub (regions := regions) (Prog.f_337 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (w_3 - bin)
  have hval_6 : s_6.getReg .x29 = w_6 := by rw [hrd_6 (by decide), h_t4_5, h_t0_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hp_6 := hp_5.step hfr_6 (by decide)
  have h_t5_6 : s_6.getReg .x30 = w_4 := by rw [hfr_6 .x30 (by decide), hfr_5 .x30 (by decide), hval_4]
  have h_t6_6 : s_6.getReg .x31 = w_5 := by rw [hfr_6 .x31 (by decide), hval_5]
  rcases step_or (regions := regions) (Prog.f_338 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_4 ||| w_5)
  have hval_7 : s_7.getReg .x5 = w_7 := by rw [hrd_7 (by decide), h_t5_6, h_t6_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hp_7 := hp_6.step hfr_7 (by decide)
  have h_a0_7 : s_7.getReg .x10 = BitVec.ofNat 64 dst_i := by rw [hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  have h_t4_7 : s_7.getReg .x29 = w_6 := by rw [hfr_7 .x29 (by decide), hval_6]
  rcases step_sd (Prog.f_339 s_7 hpc_7) hpc_7
    (by rw [h_a0_7, bv64_add_zero]; exact hdst_acc.1)
    (by rw [h_a0_7, bv64_add_zero]; exact hdst_acc.2 true)
    with ⟨s_8, hr_8, hpc_8, hms_8, hmo_8, hfr_8⟩
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hp_8 := hp_7.of_all hfr_8
  have h_a0_8 : s_8.getReg .x10 = BitVec.ofNat 64 dst_i := by rw [hfr_8 .x10, h_a0_7]
  rcases step_addi (regions := regions) (Prog.f_340 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  have hval_9 : s_9.getReg .x10 = (BitVec.ofNat 64 dst_i + signExtend12 8#12) := by rw [hrd_9 (by decide), h_a0_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hp_9 := hp_8.step hfr_9 (by decide)
  have h_a1_9 : s_9.getReg .x11 = BitVec.ofNat 64 x_i := by rw [hfr_9 .x11 (by decide), hfr_8 .x11, hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_addi (regions := regions) (Prog.f_341 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  have hval_10 : s_10.getReg .x11 = (BitVec.ofNat 64 x_i + signExtend12 8#12) := by rw [hrd_10 (by decide), h_a1_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hp_10 := hp_9.step hfr_10 (by decide)
  have h_a2_10 : s_10.getReg .x12 = BitVec.ofNat 64 y_i := by rw [hfr_10 .x12 (by decide), hfr_9 .x12 (by decide), hfr_8 .x12, hfr_7 .x12 (by decide), hfr_6 .x12 (by decide), hfr_5 .x12 (by decide), hfr_4 .x12 (by decide), hfr_3 .x12 (by decide), hfr_2 .x12 (by decide), h_a2_1]
  rcases step_addi (regions := regions) (Prog.f_342 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  have hval_11 : s_11.getReg .x12 = (BitVec.ofNat 64 y_i + signExtend12 8#12) := by rw [hrd_11 (by decide), h_a2_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hp_11 := hp_10.step hfr_11 (by decide)
  have h_t1_11 : s_11.getReg .x6 = BitVec.ofNat 64 (cnt + 1) := by rw [hfr_11 .x6 (by decide), hfr_10 .x6 (by decide), hfr_9 .x6 (by decide), hfr_8 .x6, hfr_7 .x6 (by decide), hfr_6 .x6 (by decide), hfr_5 .x6 (by decide), hfr_4 .x6 (by decide), hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), hfr_1 .x6 (by decide), ht1]
  rcases step_addi (regions := regions) (Prog.f_343 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  have hval_12 : s_12.getReg .x6 = (BitVec.ofNat 64 (cnt + 1) + signExtend12 4095#12) := by rw [hrd_12 (by decide), h_t1_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hp_12 := hp_11.step hfr_12 (by decide)
  have h_a0_12 : s_12.getReg .x10 = (BitVec.ofNat 64 dst_i + signExtend12 8#12) := by rw [hfr_12 .x10 (by decide), hfr_11 .x10 (by decide), hfr_10 .x10 (by decide), hval_9]
  have h_a1_12 : s_12.getReg .x11 = (BitVec.ofNat 64 x_i + signExtend12 8#12) := by rw [hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hval_10]
  have h_a2_12 : s_12.getReg .x12 = (BitVec.ofNat 64 y_i + signExtend12 8#12) := by rw [hfr_12 .x12 (by decide), hval_11]
  have h_t0_12 : s_12.getReg .x5 = w_7 := by rw [hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hfr_9 .x5 (by decide), hfr_8 .x5, hval_7]
  have ha0_f : s_12.getReg .x10 = BitVec.ofNat 64 (dst_i + 8) := by
    rw [h_a0_12]; exact bv64_add_off dst_i 8 _ rfl
  have ha1_f : s_12.getReg .x11 = BitVec.ofNat 64 (x_i + 8) := by
    rw [h_a1_12]; exact bv64_add_off x_i 8 _ rfl
  have ha2_f : s_12.getReg .x12 = BitVec.ofNat 64 (y_i + 8) := by
    rw [h_a2_12]; exact bv64_add_off y_i 8 _ rfl
  have ht1_f : s_12.getReg .x6 = BitVec.ofNat 64 cnt := by
    rw [hval_12]; exact bv64_add_neg1 cnt
  have hm_eq : s_12.mem = s_8.mem := by
    rw [hm_12, hm_11, hm_10, hm_9]
  have hstore : s_12.getMem (BitVec.ofNat 64 dst_i) = res := by
    rw [getMem_of_mem_eq hm_eq]
    rw [h_a0_7, bv64_add_zero, h_t4_7] at hms_8
    exact hms_8
  have hother : ∀ a, a ≠ BitVec.ofNat 64 dst_i → s_12.getMem a = s.getMem a := by
    intro a hne
    rw [getMem_of_mem_eq hm_eq]
    rw [h_a0_7, bv64_add_zero] at hmo_8
    exact (hmo_8 a hne).trans (getMem_of_mem_eq hmem_7 a)
  by_cases hcnt0 : cnt = 0
  · subst hcnt0
    rcases step_bne_false (regions := regions) (Prog.f_344 s_12 hpc_12) hpc_12
      (by rw [ht1_f, getReg_x0]) with ⟨s_b, hr_b, hpc_b, hm_b, hfr_b⟩
    exact ⟨s_b, RunsWithin.thenDo hrun_12 hr_b, by simpa using hpc_b,
      (hfr_b .x10).trans ha0_f, (hfr_b .x11).trans ha1_f, (hfr_b .x12).trans ha2_f,
      (hfr_b .x5).trans h_t0_12, (hfr_b .x6).trans ht1_f,
      (getMem_of_mem_eq hm_b _).trans hstore,
      fun a hne => (getMem_of_mem_eq hm_b a).trans (hother a hne),
      hp_12.of_all hfr_b⟩
  · rcases step_bne_true (regions := regions) (Prog.f_344 s_12 hpc_12) hpc_12
      (by rw [ht1_f, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) hcnt0)
      (target := 332) (by decide) with ⟨s_b, hr_b, hpc_b, hm_b, hfr_b⟩
    exact ⟨s_b, RunsWithin.thenDo hrun_12 hr_b, by simp [hcnt0, hpc_b],
      (hfr_b .x10).trans ha0_f, (hfr_b .x11).trans ha1_f, (hfr_b .x12).trans ha2_f,
      (hfr_b .x5).trans h_t0_12, (hfr_b .x6).trans ht1_f,
      (getMem_of_mem_eq hm_b _).trans hstore,
      fun a hne => (getMem_of_mem_eq hm_b a).trans (hother a hne),
      hp_12.of_all hfr_b⟩

theorem spec_i256_sub (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 330)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (halx : dst = x ∨ dst + 32 ≤ x ∨ x + 32 ≤ dst)
    (haly : dst = y ∨ dst + 32 ≤ y ∨ y + 32 ≤ dst) :
    ∃ s', RunsWithin regions Prog.image s s' 55 ∧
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
  rcases step_addi (regions := regions) (Prog.f_330 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  rcases step_addi (regions := regions) (Prog.f_331 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hm2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp2 : PreservesCalleeSaved s s_2 :=
    ((PreservesCalleeSaved.refl s).step hfr_1 (by decide)).step hfr_2 (by decide)
  have hne_limb : ∀ i j : Nat, i < j → j < 4 →
      (∀ z : Nat, z + 32 < 2 ^ 64 → (dst = z ∨ dst + 32 ≤ z ∨ z + 32 ≤ dst) →
        BitVec.ofNat 64 (z + 8 * j) ≠ BitVec.ofNat 64 (dst + 8 * i)) := by
    intro i j hij hj z hz hal
    exact bv64_ne_of_nat_ne (by omega) (by omega) (by rcases hal with rfl | h | h <;> omega)
  rcases step_sub_limb regions s_2 dst x y 3 0#64 x0 y0 hpc_2
    (by rw [hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0])
    (by rw [hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1])
    (by rw [hfr_2 .x12 (by decide), hfr_1 .x12 (by decide), ha2])
    (by rw [hfr_2 .x5 (by decide), hrd_1 (by decide), getReg_x0]; rfl)
    (by rw [hrd_2 (by decide), getReg_x0]; rfl)
    (by omega) (by omega) hdst.acc0 hx.acc0 hy.acc0
    (getMem_of_mem_eq hm2 _) (getMem_of_mem_eq hm2 _)
    with ⟨t0, hrt0, hpct0, ha0_t0, ha1_t0, ha2_t0, hc_t0, hcnt_t0, hm0_t0, hmo_t0, hp_t0⟩
  simp only [show (3 = 0) = False from by decide, ↓reduceIte] at hpct0
  rcases step_sub_limb regions t0 (dst + 8) (x + 8) (y + 8) 2 _ x1 y1 hpct0
    ha0_t0 ha1_t0 ha2_t0 hc_t0 hcnt_t0 (by omega) (by omega) hdst.acc8 hx.acc8 hy.acc8
    (by rw [hmo_t0 _ (by simpa using hne_limb 0 1 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t0 _ (by simpa using hne_limb 0 1 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t1, hrt1, hpct1, ha0_t1, ha1_t1, ha2_t1, hc_t1, hcnt_t1, hm1_t1, hmo_t1, hp_t1⟩
  simp only [show (2 = 0) = False from by decide, ↓reduceIte] at hpct1
  rcases step_sub_limb regions t1 (dst + 16) (x + 16) (y + 16) 1 _ x2 y2 hpct1
    (by simpa [Nat.add_assoc] using ha0_t1) (by simpa [Nat.add_assoc] using ha1_t1) (by simpa [Nat.add_assoc] using ha2_t1)
    hc_t1 hcnt_t1 (by omega) (by omega) hdst.acc16 hx.acc16 hy.acc16
    (by rw [hmo_t1 _ (by simpa using hne_limb 1 2 (by omega) (by omega) x hx_lt halx),
            hmo_t0 _ (by simpa using hne_limb 0 2 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t1 _ (by simpa using hne_limb 1 2 (by omega) (by omega) y hy_lt haly),
            hmo_t0 _ (by simpa using hne_limb 0 2 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t2, hrt2, hpct2, ha0_t2, ha1_t2, ha2_t2, hc_t2, hcnt_t2, hm2_t2, hmo_t2, hp_t2⟩
  simp only [show (1 = 0) = False from by decide, ↓reduceIte] at hpct2
  rcases step_sub_limb regions t2 (dst + 24) (x + 24) (y + 24) 0 _ x3 y3 hpct2
    (by simpa [Nat.add_assoc] using ha0_t2) (by simpa [Nat.add_assoc] using ha1_t2) (by simpa [Nat.add_assoc] using ha2_t2)
    hc_t2 hcnt_t2 (by omega) (by omega) hdst.acc24 hx.acc24 hy.acc24
    (by rw [hmo_t2 _ (by simpa using hne_limb 2 3 (by omega) (by omega) x hx_lt halx),
            hmo_t1 _ (by simpa using hne_limb 1 3 (by omega) (by omega) x hx_lt halx),
            hmo_t0 _ (by simpa using hne_limb 0 3 (by omega) (by omega) x hx_lt halx)]; exact getMem_of_mem_eq hm2 _)
    (by rw [hmo_t2 _ (by simpa using hne_limb 2 3 (by omega) (by omega) y hy_lt haly),
            hmo_t1 _ (by simpa using hne_limb 1 3 (by omega) (by omega) y hy_lt haly),
            hmo_t0 _ (by simpa using hne_limb 0 3 (by omega) (by omega) y hy_lt haly)]; exact getMem_of_mem_eq hm2 _)
    with ⟨t3, hrt3, hpct3, _, _, _, _, _, hm3_t3, hmo_t3, hp_t3⟩
  simp only [↓reduceIte] at hpct3
  have hp_all : PreservesCalleeSaved s t3 := hp2.trans (hp_t0.trans (hp_t1.trans (hp_t2.trans hp_t3)))
  rcases step_jalr_ret (regions := regions) (Prog.f_345 t3 hpct3) hpct3
    ((hp_all .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
  have hrun : RunsWithin regions Prog.image s sf 55 :=
    (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr_1 hr_2) hrt0) hrt1) hrt2) hrt3) hrf)
  have hm_out : MemEqOutside s sf dst (dst + 32) := by
    have h0 := memEqOutside_of_store hmo_t0 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h1 := memEqOutside_of_store hmo_t1 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h2 := memEqOutside_of_store hmo_t2 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    have h3 := memEqOutside_of_store hmo_t3 (lo := dst) (hi := dst + 32) (by omega) (by omega) hdst_lt
    exact (memEqOutside_of_mem_eq hm2).trans (h0.trans (h1.trans (h2.trans (h3.trans (memEqOutside_of_mem_eq hmf)))))
  have hval : read256Bv sf dst = read256Bv s x - read256Bv s y := by
    have hl0 : sf.getMem (BitVec.ofNat 64 dst) = (x0 - y0) - 0#64 := by
      rw [getMem_of_mem_eq hmf, hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmo_t2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
          hmo_t1 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hm0_t0
    have hl1 := (getMem_of_mem_eq hmf _).trans
      ((hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans
      ((hmo_t2 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans hm1_t1))
    have hl2 := (getMem_of_mem_eq hmf _).trans
      ((hmo_t3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))).trans hm2_t2)
    have hl3 := (getMem_of_mem_eq hmf _).trans hm3_t3
    have hb0_eq : ((if BitVec.ult x0 y0 then (1#64 : Word) else 0#64) |||
        (if BitVec.ult (x0 - y0) 0#64 then 1#64 else 0#64)) =
        (if BitVec.ult x0 y0 then 1#64 else 0#64) := by
      have hff : BitVec.ult (x0 - y0) 0#64 = false := by simp [BitVec.ult]
      rw [hff]; simp
    have hor_sub : ∀ (a b c : Word), c.toNat ≤ 1 →
        ((if BitVec.ult a b then (1#64 : Word) else 0#64) |||
         (if BitVec.ult (a - b) c then 1#64 else 0#64)) =
        ((if BitVec.ult a b then 1#64 else 0#64) +
         (if BitVec.ult (a - b) c then 1#64 else 0#64)) ∧
        (((if BitVec.ult a b then (1#64 : Word) else 0#64) +
          (if BitVec.ult (a - b) c then 1#64 else 0#64)).toNat ≤ 1) := fun a b c hc => by
      by_cases h1 : BitVec.ult a b = true
      · have h2 : BitVec.ult (a - b) c = false := by
          simp only [BitVec.ult, BitVec.toNat_sub, decide_eq_true_eq, decide_eq_false_iff_not] at h1 ⊢
          have ha := a.isLt; have hb := b.isLt; omega
        rw [if_pos h1, if_neg (by rw [h2]; decide)]; exact ⟨by decide, by decide⟩
      · rw [if_neg h1]; by_cases h2 : BitVec.ult (a - b) c = true <;> simp [h2]
    have hb0_le : (if BitVec.ult x0 y0 then (1#64 : Word) else 0#64).toNat ≤ 1 := by split_ifs <;> decide
    have ⟨hb1_eq, hb1_le⟩ := hor_sub x1 y1 _ hb0_le
    have ⟨hb2_eq, _⟩ := hor_sub x2 y2 _ hb1_le
    have hl0' : sf.getMem (BitVec.ofNat 64 dst) = x0 - y0 := by rw [hl0, BitVec.sub_zero]
    rw [hb0_eq] at hl1 hl2 hl3
    rw [hb1_eq] at hl2 hl3
    rw [hb2_eq] at hl3
    have hpack := limb4_sub_spec x0 x1 x2 x3 y0 y1 y2 y3
    unfold read256Bv read256Nat; unfold pack4Bv pack4 at hpack
    rw [hl0', hl1, hl2, hl3]
    exact hpack
  exact ⟨sf, hrun, hpcf, hval, hm_out, hp_all.of_all hfrf⟩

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
    (hpc : s.pc = pcOf 346)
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
  rcases step_ld (Prog.f_346 s hpc) hpc
    (by rw [ha0, bv64_add_off x 24 _ rfl]; exact hx.acc24.1)
    (by rw [ha0, bv64_add_off x 24 _ rfl]; exact hx.acc24.2 false) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have hx3_r : s1.getReg .x5 = x3 := by rw [ha0, bv64_add_off x 24 _ rfl] at hrd1; exact hrd1 (by decide)
  have ha1_1 : s1.getReg .x11 = BitVec.ofNat 64 y := by rw [hfr1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_347 s1 hpc1) hpc1
    (by rw [ha1_1, bv64_add_off y 24 _ rfl]; exact hy.acc24.1)
    (by rw [ha1_1, bv64_add_off y 24 _ rfl]; exact hy.acc24.2 false) with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hm2' : s2.mem = s.mem := hm2.trans hm1
  have hx3_2 : s2.getReg .x5 = x3 := by rw [hfr2 .x5 (by decide), hx3_r]
  have hy3_2 : s2.getReg .x6 = y3 := by
    rw [ha1_1, bv64_add_off y 24 _ rfl] at hrd2; rw [hrd2 (by decide), getMem_of_mem_eq hm1]
  have hp2 : PreservesCalleeSaved s s2 :=
    ((PreservesCalleeSaved.refl s).step hfr1 (by decide)).step hfr2 (by decide)
  by_cases h3 : x3 = y3
  · rcases step_beq_true (regions := regions) (Prog.f_348 s2 hpc2) hpc2
      (by rw [hx3_2, hy3_2, h3]) (target := 351) (by decide) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
    rcases step_addi (regions := regions) (Prog.f_351 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    rcases step_addi (regions := regions) (Prog.f_352 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    rcases step_addi (regions := regions) (Prog.f_353 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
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
    rcases step_ld (Prog.f_354 s6 hpc6) hpc6
      (by rw [ha0_6, bv64_add_zero]; exact hx.acc16.1)
      (by rw [ha0_6, bv64_add_zero]; exact hx.acc16.2 false) with ⟨a1, hra1, hpca1, hma1, hrda1, hfra1⟩
    have ha1_a1 : a1.getReg .x11 = BitVec.ofNat 64 (y + 16) := by rw [hfra1 .x11 (by decide), ha1_6]
    rcases step_ld (Prog.f_355 a1 hpca1) hpca1
      (by rw [ha1_a1, bv64_add_zero]; exact hy.acc16.1)
      (by rw [ha1_a1, bv64_add_zero]; exact hy.acc16.2 false) with ⟨a2, hra2, hpca2, hma2, hrda2, hfra2⟩
    have hma2' : a2.mem = s.mem := hma2.trans (hma1.trans hm6')
    have hpa2 : PreservesCalleeSaved s a2 := (hp6.step hfra1 (by decide)).step hfra2 (by decide)
    have hx2_a2 : a2.getReg .x5 = x2 := by
      rw [hfra2 .x5 (by decide)]; rw [ha0_6, bv64_add_zero] at hrda1; rw [hrda1 (by decide), getMem_of_mem_eq hm6']
    have hy2_a2 : a2.getReg .x6 = y2 := by
      rw [ha1_a1, bv64_add_zero] at hrda2; rw [hrda2 (by decide), getMem_of_mem_eq (hma1.trans hm6')]
    by_cases h2 : x2 = y2
    · rcases step_bne_false (regions := regions) (Prog.f_356 a2 hpca2) hpca2 (by rw [hx2_a2, hy2_a2, h2]) with ⟨a3, hra3, hpca3, hma3, hfra3⟩
      rcases step_addi (regions := regions) (Prog.f_357 a3 hpca3) hpca3 with ⟨a4, hra4, hpca4, hma4, hrda4, hfra4⟩
      rcases step_addi (regions := regions) (Prog.f_358 a4 hpca4) hpca4 with ⟨a5, hra5, hpca5, hma5, hrda5, hfra5⟩
      rcases step_addi (regions := regions) (Prog.f_359 a5 hpca5) hpca5 with ⟨a6, hra6, hpca6, hma6, hrda6, hfra6⟩
      have ht2_a6 : a6.getReg .x7 = 2#64 := by
        rw [hrda6 (by decide), hfra5 .x7 (by decide), hfra4 .x7 (by decide), hfra3 .x7, hfra2 .x7 (by decide), hfra1 .x7 (by decide), ht2_6]; rfl
      rcases step_bne_true (regions := regions) (Prog.f_360 a6 hpca6) hpca6
        (by rw [ht2_a6, getReg_x0]; decide) (target := 354) (by decide) with ⟨a7, hra7, hpca7, hma7, hfra7⟩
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
      rcases step_ld (Prog.f_354 a7 hpca7) hpca7
        (by rw [ha0_a7, bv64_add_zero]; exact hx.acc8.1)
        (by rw [ha0_a7, bv64_add_zero]; exact hx.acc8.2 false) with ⟨b1, hrb1, hpcb1, hmb1, hrdb1, hfrb1⟩
      have ha1_b1 : b1.getReg .x11 = BitVec.ofNat 64 (y + 8) := by rw [hfrb1 .x11 (by decide), ha1_a7]
      rcases step_ld (Prog.f_355 b1 hpcb1) hpcb1
        (by rw [ha1_b1, bv64_add_zero]; exact hy.acc8.1)
        (by rw [ha1_b1, bv64_add_zero]; exact hy.acc8.2 false) with ⟨b2, hrb2, hpcb2, hmb2, hrdb2, hfrb2⟩
      have hmb2' : b2.mem = s.mem := hmb2.trans (hmb1.trans hma7')
      have hpb2 : PreservesCalleeSaved s b2 := (hpa7.step hfrb1 (by decide)).step hfrb2 (by decide)
      have hx1_b2 : b2.getReg .x5 = x1 := by
        rw [hfrb2 .x5 (by decide)]; rw [ha0_a7, bv64_add_zero] at hrdb1; rw [hrdb1 (by decide), getMem_of_mem_eq hma7']
      have hy1_b2 : b2.getReg .x6 = y1 := by
        rw [ha1_b1, bv64_add_zero] at hrdb2; rw [hrdb2 (by decide), getMem_of_mem_eq (hmb1.trans hma7')]
      by_cases h1 : x1 = y1
      · rcases step_bne_false (regions := regions) (Prog.f_356 b2 hpcb2) hpcb2 (by rw [hx1_b2, hy1_b2, h1]) with ⟨b3, hrb3, hpcb3, hmb3, hfrb3⟩
        rcases step_addi (regions := regions) (Prog.f_357 b3 hpcb3) hpcb3 with ⟨b4, hrb4, hpcb4, hmb4, hrdb4, hfrb4⟩
        rcases step_addi (regions := regions) (Prog.f_358 b4 hpcb4) hpcb4 with ⟨b5, hrb5, hpcb5, hmb5, hrdb5, hfrb5⟩
        rcases step_addi (regions := regions) (Prog.f_359 b5 hpcb5) hpcb5 with ⟨b6, hrb6, hpcb6, hmb6, hrdb6, hfrb6⟩
        have ht2_b6 : b6.getReg .x7 = 1#64 := by
          rw [hrdb6 (by decide), hfrb5 .x7 (by decide), hfrb4 .x7 (by decide), hfrb3 .x7, hfrb2 .x7 (by decide), hfrb1 .x7 (by decide), hfra7 .x7, ht2_a6]; rfl
        rcases step_bne_true (regions := regions) (Prog.f_360 b6 hpcb6) hpcb6
          (by rw [ht2_b6, getReg_x0]; decide) (target := 354) (by decide) with ⟨b7, hrb7, hpcb7, hmb7, hfrb7⟩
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
        rcases step_ld (Prog.f_354 b7 hpcb7) hpcb7
          (by rw [ha0_b7, bv64_add_zero]; exact hx.acc0.1)
          (by rw [ha0_b7, bv64_add_zero]; exact hx.acc0.2 false) with ⟨c1, hrc1, hpcc1, hmc1, hrdc1, hfrc1⟩
        have ha1_c1 : c1.getReg .x11 = BitVec.ofNat 64 y := by rw [hfrc1 .x11 (by decide), ha1_b7]
        rcases step_ld (Prog.f_355 c1 hpcc1) hpcc1
          (by rw [ha1_c1, bv64_add_zero]; exact hy.acc0.1)
          (by rw [ha1_c1, bv64_add_zero]; exact hy.acc0.2 false) with ⟨c2, hrc2, hpcc2, hmc2, hrdc2, hfrc2⟩
        have hmc2' : c2.mem = s.mem := hmc2.trans (hmc1.trans hmb7')
        have hpc2 : PreservesCalleeSaved s c2 := (hpb7.step hfrc1 (by decide)).step hfrc2 (by decide)
        have hx0_c2 : c2.getReg .x5 = x0 := by
          rw [hfrc2 .x5 (by decide)]; rw [ha0_b7, bv64_add_zero] at hrdc1; rw [hrdc1 (by decide), getMem_of_mem_eq hmb7']
        have hy0_c2 : c2.getReg .x6 = y0 := by
          rw [ha1_c1, bv64_add_zero] at hrdc2; rw [hrdc2 (by decide), getMem_of_mem_eq (hmc1.trans hmb7')]
        by_cases h0 : x0 = y0
        · rcases step_bne_false (regions := regions) (Prog.f_356 c2 hpcc2) hpcc2 (by rw [hx0_c2, hy0_c2, h0]) with ⟨c3, hrc3, hpcc3, hmc3, hfrc3⟩
          rcases step_addi (regions := regions) (Prog.f_357 c3 hpcc3) hpcc3 with ⟨c4, hrc4, hpcc4, hmc4, hrdc4, hfrc4⟩
          rcases step_addi (regions := regions) (Prog.f_358 c4 hpcc4) hpcc4 with ⟨c5, hrc5, hpcc5, hmc5, hrdc5, hfrc5⟩
          rcases step_addi (regions := regions) (Prog.f_359 c5 hpcc5) hpcc5 with ⟨c6, hrc6, hpcc6, hmc6, hrdc6, hfrc6⟩
          have ht2_c6 : c6.getReg .x7 = 0#64 := by
            rw [hrdc6 (by decide), hfrc5 .x7 (by decide), hfrc4 .x7 (by decide), hfrc3 .x7, hfrc2 .x7 (by decide), hfrc1 .x7 (by decide), hfrb7 .x7, ht2_b6]; rfl
          rcases step_bne_false (regions := regions) (Prog.f_360 c6 hpcc6) hpcc6 (by rw [ht2_c6, getReg_x0]) with ⟨c7, hrc7, hpcc7, hmc7, hfrc7⟩
          rcases step_addi (regions := regions) (Prog.f_361 c7 hpcc7) hpcc7 with ⟨c8, hrc8, hpcc8, hmc8, hrdc8, hfrc8⟩
          have hpc8 : PreservesCalleeSaved s c8 :=
            (((((hpc2.of_all hfrc3).step hfrc4 (by decide)).step hfrc5 (by decide)).step hfrc6 (by decide)).of_all hfrc7).step hfrc8 (by decide)
          rcases step_jalr_ret (regions := regions) (Prog.f_362 c8 hpcc8) hpcc8
            ((hpc8 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
          have hnot : ¬(read256Int s x < read256Int s y) := by rw [hlt_eq]; simp [h3, h2, h1, h0]
          exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_b7 hrc1) hrc2) hrc3) hrc4) hrc5) hrc6) hrc7) hrc8) hrf) (by omega),
            hpcf, hmf.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans hmc2')))))),
            by rw [hfrf .x10, hrdc8 (by decide), getReg_x0, if_neg hnot]; rfl, hpc8.of_all hfrf⟩
        · rcases step_bne_true (regions := regions) (Prog.f_356 c2 hpcc2) hpcc2
            (by rw [hx0_c2, hy0_c2]; exact h0) (target := 363) (by decide) with ⟨c3, hrc3, hpcc3, hmc3, hfrc3⟩
          rcases step_sltu (regions := regions) (Prog.f_363 c3 hpcc3) hpcc3 with ⟨c4, hrc4, hpcc4, hmc4, hrdc4, hfrc4⟩
          have hpc4 : PreservesCalleeSaved s c4 := (hpc2.of_all hfrc3).step hfrc4 (by decide)
          rcases step_jalr_ret (regions := regions) (Prog.f_364 c4 hpcc4) hpcc4
            ((hpc4 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
          have heq_cond : (read256Int s x < read256Int s y) ↔ (BitVec.ult x0 y0 = true) := by rw [hlt_eq]; simp [h3, h2, h1, h0]
          exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_b7 hrc1) hrc2) hrc3) hrc4) hrf) (by omega),
            hpcf, hmf.trans (hmc4.trans (hmc3.trans hmc2')),
            by rw [hfrf .x10, hrdc4 (by decide), hfrc3 .x5, hfrc3 .x6, hx0_c2, hy0_c2]; by_cases hlt : BitVec.ult x0 y0 = true <;> simp [heq_cond, hlt],
            hpc4.of_all hfrf⟩
      · rcases step_bne_true (regions := regions) (Prog.f_356 b2 hpcb2) hpcb2
          (by rw [hx1_b2, hy1_b2]; exact h1) (target := 363) (by decide) with ⟨b3, hrb3, hpcb3, hmb3, hfrb3⟩
        rcases step_sltu (regions := regions) (Prog.f_363 b3 hpcb3) hpcb3 with ⟨b4, hrb4, hpcb4, hmb4, hrdb4, hfrb4⟩
        have hpb4 : PreservesCalleeSaved s b4 := (hpb2.of_all hfrb3).step hfrb4 (by decide)
        rcases step_jalr_ret (regions := regions) (Prog.f_364 b4 hpcb4) hpcb4
          ((hpb4 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
        have heq_cond : (read256Int s x < read256Int s y) ↔ (BitVec.ult x1 y1 = true) := by rw [hlt_eq]; simp [h3, h2, h1]
        exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun_a7 hrb1) hrb2) hrb3) hrb4) hrf) (by omega),
          hpcf, hmf.trans (hmb4.trans (hmb3.trans hmb2')),
          by rw [hfrf .x10, hrdb4 (by decide), hfrb3 .x5, hfrb3 .x6, hx1_b2, hy1_b2]; by_cases hlt : BitVec.ult x1 y1 = true <;> simp [heq_cond, hlt],
          hpb4.of_all hfrf⟩
    · rcases step_bne_true (regions := regions) (Prog.f_356 a2 hpca2) hpca2
        (by rw [hx2_a2, hy2_a2]; exact h2) (target := 363) (by decide) with ⟨a3, hra3, hpca3, hma3, hfra3⟩
      rcases step_sltu (regions := regions) (Prog.f_363 a3 hpca3) hpca3 with ⟨a4, hra4, hpca4, hma4, hrda4, hfra4⟩
      have hpa4 : PreservesCalleeSaved s a4 := (hpa2.of_all hfra3).step hfra4 (by decide)
      rcases step_jalr_ret (regions := regions) (Prog.f_364 a4 hpca4) hpca4
        ((hpa4 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
      have heq_cond : (read256Int s x < read256Int s y) ↔ (BitVec.ult x2 y2 = true) := by rw [hlt_eq]; simp [h3, h2]
      exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun6 hra1) hra2) hra3) hra4) hrf) (by omega),
        hpcf, hmf.trans (hma4.trans (hma3.trans hma2')),
        by rw [hfrf .x10, hrda4 (by decide), hfra3 .x5, hfra3 .x6, hx2_a2, hy2_a2]; by_cases hlt : BitVec.ult x2 y2 = true <;> simp [heq_cond, hlt],
        hpa4.of_all hfrf⟩
  · rcases step_beq_false (regions := regions) (Prog.f_348 s2 hpc2) hpc2 (by rw [hx3_2, hy3_2]; exact h3) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
    rcases step_slt (regions := regions) (Prog.f_349 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hp4 : PreservesCalleeSaved s s4 := (hp2.of_all hfr3).step hfr4 (by decide)
    rcases step_jalr_ret (regions := regions) (Prog.f_350 s4 hpc4) hpc4
      ((hp4 .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
    have heq_cond : (read256Int s x < read256Int s y) ↔ (BitVec.slt x3 y3 = true) := by rw [hlt_eq]; simp [h3]
    exact ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hrf) (by omega),
      hpcf, hmf.trans (hm4.trans (hm3.trans hm2')),
      by rw [hfrf .x10, hrd4 (by decide), hfr3 .x5, hfr3 .x6, hx3_2, hy3_2]; by_cases hlt : BitVec.slt x3 y3 = true <;> simp [heq_cond, hlt],
      hp4.of_all hfrf⟩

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
    (hpc : s.pc = pcOf 377)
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
      s'.pc = pcOf (if j + 1 < 4 - i then 377 else 395) ∧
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
  rcases step_slli (regions := regions) (Prog.f_377 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (BitVec.ofNat 64 j <<< 3) := by rw [hrd_1 (by decide), ha4]; rfl
  have hp_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a2_1 : s_1.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr_1 .x12 (by decide), ha2]
  rcases step_add (regions := regions) (Prog.f_378 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x5 = (BitVec.ofNat 64 y + (BitVec.ofNat 64 j <<< 3)) := by rw [hrd_2 (by decide), h_a2_1, hval_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp_2 := hp_1.step hfr_2 (by decide)
  rcases step_ld (Prog.f_379 s_2 hpc_2) hpc_2
    (by rw [hval_2, haddr_y, bv64_add_zero]; exact (hy.acc_limb j (by omega)).1)
    (by rw [hval_2, haddr_y, bv64_add_zero]; exact (hy.acc_limb j (by omega)).2 false)
    with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x6 = yj := by rw [hval_2, haddr_y, bv64_add_zero] at hrd_3; rw [hrd_3 (by decide), getMem_of_mem_eq hmem_2]; exact hyj
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hp_3 := hp_2.step hfr_3 (by decide)
  have h_a5_3 : s_3.getReg .x15 = xi := by rw [hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_mul (regions := regions) (Prog.f_380 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (xi * yj)
  have hval_4 : s_4.getReg .x7 = w_4 := by rw [hrd_4 (by decide), h_a5_3, hval_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hp_4 := hp_3.step hfr_4 (by decide)
  have h_a5_4 : s_4.getReg .x15 = xi := by rw [hfr_4 .x15 (by decide), h_a5_3]
  have h_t1_4 : s_4.getReg .x6 = yj := by rw [hfr_4 .x6 (by decide), hval_3]
  rcases step_mulhu (regions := regions) (Prog.f_381 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (rv64_mulhu xi yj)
  have hval_5 : s_5.getReg .x28 = w_5 := by rw [hrd_5 (by decide), h_a5_4, h_t1_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hp_5 := hp_4.step hfr_5 (by decide)
  have h_a3_5 : s_5.getReg .x13 = BitVec.ofNat 64 i := by rw [hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  have h_a4_5 : s_5.getReg .x14 = BitVec.ofNat 64 j := by rw [hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), ha4]
  rcases step_add (regions := regions) (Prog.f_382 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x5 = (BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by rw [hrd_6 (by decide), h_a3_5, h_a4_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hp_6 := hp_5.step hfr_6 (by decide)
  rcases step_slli (regions := regions) (Prog.f_383 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  have hval_7 : s_7.getReg .x5 = ((BitVec.ofNat 64 i + BitVec.ofNat 64 j) <<< 3) := by rw [hrd_7 (by decide), hval_6]; rfl
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have hp_7 := hp_6.step hfr_7 (by decide)
  have h_a0_7 : s_7.getReg .x10 = BitVec.ofNat 64 dst := by rw [hfr_7 .x10 (by decide), hfr_6 .x10 (by decide), hfr_5 .x10 (by decide), hfr_4 .x10 (by decide), hfr_3 .x10 (by decide), hfr_2 .x10 (by decide), hfr_1 .x10 (by decide), ha0]
  rcases step_add (regions := regions) (Prog.f_384 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  have hval_8 : s_8.getReg .x5 = (BitVec.ofNat 64 dst + ((BitVec.ofNat 64 i + BitVec.ofNat 64 j) <<< 3)) := by rw [hrd_8 (by decide), h_a0_7, hval_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have hp_8 := hp_7.step hfr_8 (by decide)
  rcases step_ld (Prog.f_385 s_8 hpc_8) hpc_8
    (by rw [hval_8, haddr_d, bv64_add_zero]; exact (hdst.acc_limb (i + j) (by omega)).1)
    (by rw [hval_8, haddr_d, bv64_add_zero]; exact (hdst.acc_limb (i + j) (by omega)).2 false)
    with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  have hval_9 : s_9.getReg .x29 = cur := by rw [hval_8, haddr_d, bv64_add_zero] at hrd_9; rw [hrd_9 (by decide), getMem_of_mem_eq hmem_8]; exact hcur
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have hp_9 := hp_8.step hfr_9 (by decide)
  have h_t2_9 : s_9.getReg .x7 = w_4 := by rw [hfr_9 .x7 (by decide), hfr_8 .x7 (by decide), hfr_7 .x7 (by decide), hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_386 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (cur + w_4)
  have hval_10 : s_10.getReg .x30 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t2_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have hp_10 := hp_9.step hfr_10 (by decide)
  have h_t4_10 : s_10.getReg .x29 = cur := by rw [hfr_10 .x29 (by decide), hval_9]
  rcases step_sltu (regions := regions) (Prog.f_387 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (if BitVec.ult w_10 cur then 1#64 else 0#64)
  have hval_11 : s_11.getReg .x31 = w_11 := by rw [hrd_11 (by decide), hval_10, h_t4_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have hp_11 := hp_10.step hfr_11 (by decide)
  have h_t3_11 : s_11.getReg .x28 = w_5 := by rw [hfr_11 .x28 (by decide), hfr_10 .x28 (by decide), hfr_9 .x28 (by decide), hfr_8 .x28 (by decide), hfr_7 .x28 (by decide), hfr_6 .x28 (by decide), hval_5]
  rcases step_add (regions := regions) (Prog.f_388 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_5 + w_11)
  have hval_12 : s_12.getReg .x28 = w_12 := by rw [hrd_12 (by decide), h_t3_11, hval_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have hp_12 := hp_11.step hfr_12 (by decide)
  have h_t5_12 : s_12.getReg .x30 = w_10 := by rw [hfr_12 .x30 (by decide), hfr_11 .x30 (by decide), hval_10]
  have h_a6_12 : s_12.getReg .x16 = carry := by rw [hfr_12 .x16 (by decide), hfr_11 .x16 (by decide), hfr_10 .x16 (by decide), hfr_9 .x16 (by decide), hfr_8 .x16 (by decide), hfr_7 .x16 (by decide), hfr_6 .x16 (by decide), hfr_5 .x16 (by decide), hfr_4 .x16 (by decide), hfr_3 .x16 (by decide), hfr_2 .x16 (by decide), hfr_1 .x16 (by decide), ha6]
  rcases step_add (regions := regions) (Prog.f_389 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (w_10 + carry)
  have hval_13 : s_13.getReg .x29 = w_13 := by rw [hrd_13 (by decide), h_t5_12, h_a6_12]
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have hp_13 := hp_12.step hfr_13 (by decide)
  have h_t5_13 : s_13.getReg .x30 = w_10 := by rw [hfr_13 .x30 (by decide), h_t5_12]
  rcases step_sltu (regions := regions) (Prog.f_390 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (if BitVec.ult w_13 w_10 then 1#64 else 0#64)
  have hval_14 : s_14.getReg .x31 = w_14 := by rw [hrd_14 (by decide), hval_13, h_t5_13]
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have hp_14 := hp_13.step hfr_14 (by decide)
  have h_t3_14 : s_14.getReg .x28 = w_12 := by rw [hfr_14 .x28 (by decide), hfr_13 .x28 (by decide), hval_12]
  rcases step_add (regions := regions) (Prog.f_391 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_12 + w_14)
  have hval_15 : s_15.getReg .x16 = w_15 := by rw [hrd_15 (by decide), h_t3_14, hval_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have hp_15 := hp_14.step hfr_15 (by decide)
  have h_t0_15 : s_15.getReg .x5 = (BitVec.ofNat 64 dst + ((BitVec.ofNat 64 i + BitVec.ofNat 64 j) <<< 3)) := by rw [hfr_15 .x5 (by decide), hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hfr_12 .x5 (by decide), hfr_11 .x5 (by decide), hfr_10 .x5 (by decide), hfr_9 .x5 (by decide), hval_8]
  have h_t4_15 : s_15.getReg .x29 = w_13 := by rw [hfr_15 .x29 (by decide), hfr_14 .x29 (by decide), hval_13]
  rcases step_sd (Prog.f_392 s_15 hpc_15) hpc_15
    (by rw [h_t0_15, haddr_d, bv64_add_zero]; exact (hdst.acc_limb (i + j) (by omega)).1)
    (by rw [h_t0_15, haddr_d, bv64_add_zero]; exact (hdst.acc_limb (i + j) (by omega)).2 true)
    with ⟨s_16, hr_16, hpc_16, hms_16, hmo_16, hfr_16⟩
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hp_16 := hp_15.of_all hfr_16
  have h_a4_16 : s_16.getReg .x14 = BitVec.ofNat 64 j := by rw [hfr_16 .x14, hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), h_a4_5]
  rcases step_addi (regions := regions) (Prog.f_393 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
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
    rcases step_blt_true (regions := regions) (Prog.f_394 s_17 hpc_17) hpc_17 hslt
      (target := 377) (by decide) with ⟨sb, hrb, hpcb, hmb, hfrb⟩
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
    rcases step_blt_false (regions := regions) (Prog.f_394 s_17 hpc_17) hpc_17 hslt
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
    (hpc : s.pc = pcOf 370)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 i)
    (hi : i < 4) (hx : ScratchSlot regions x)
    (hxi : s.getMem (BitVec.ofNat 64 (x + 8 * i)) = xi) :
    ∃ s', RunsWithin regions Prog.image s s' 7 ∧
      s'.pc = pcOf 377 ∧ s'.mem = s.mem ∧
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
  rcases step_slli (regions := regions) (Prog.f_370 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  have hval_1 : s_1.getReg .x5 = (BitVec.ofNat 64 i <<< 3) := by rw [hrd_1 (by decide), ha3]; rfl
  have hp_1 := (PreservesCalleeSaved.refl s).step hfr_1 (by decide)
  have h_a1_1 : s_1.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr_1 .x11 (by decide), ha1]
  rcases step_add (regions := regions) (Prog.f_371 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  have hval_2 : s_2.getReg .x5 = (BitVec.ofNat 64 x + (BitVec.ofNat 64 i <<< 3)) := by rw [hrd_2 (by decide), h_a1_1, hval_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have hp_2 := hp_1.step hfr_2 (by decide)
  rcases step_ld (Prog.f_372 s_2 hpc_2) hpc_2
    (by rw [hval_2, haddr_x, bv64_add_zero]; exact (hx.acc_limb i hi).1)
    (by rw [hval_2, haddr_x, bv64_add_zero]; exact (hx.acc_limb i hi).2 false)
    with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  have hval_3 : s_3.getReg .x15 = xi := by rw [hval_2, haddr_x, bv64_add_zero] at hrd_3; rw [hrd_3 (by decide), getMem_of_mem_eq hmem_2]; exact hxi
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have hp_3 := hp_2.step hfr_3 (by decide)
  rcases step_addi (regions := regions) (Prog.f_373 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  have hval_4 : s_4.getReg .x14 = 0#64 := by rw [hrd_4 (by decide), getReg_x0]; rfl
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have hp_4 := hp_3.step hfr_4 (by decide)
  rcases step_addi (regions := regions) (Prog.f_374 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  have hval_5 : s_5.getReg .x16 = 0#64 := by rw [hrd_5 (by decide), getReg_x0]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have hp_5 := hp_4.step hfr_5 (by decide)
  rcases step_addi (regions := regions) (Prog.f_375 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  have hval_6 : s_6.getReg .x17 = (4#64) := by rw [hrd_6 (by decide), getReg_x0]; rfl
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have hp_6 := hp_5.step hfr_6 (by decide)
  have h_a3_6 : s_6.getReg .x13 = BitVec.ofNat 64 i := by rw [hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  rcases step_sub (regions := regions) (Prog.f_376 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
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
    (hpc : s.pc = pcOf 395)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 i)
    (hi : i < 4) :
    ∃ s', RunsWithin regions Prog.image s s' 3 ∧
      s'.pc = pcOf (if i + 1 < 4 then 370 else 398) ∧ s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 dst ∧
      s'.getReg .x11 = BitVec.ofNat 64 x ∧
      s'.getReg .x12 = BitVec.ofNat 64 y ∧
      s'.getReg .x13 = BitVec.ofNat 64 (i + 1) ∧
      PreservesCalleeSaved s s' := by
  rcases step_addi (regions := regions) (Prog.f_395 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_396 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ha3_2 : s2.getReg .x13 = BitVec.ofNat 64 (i + 1) := by
    rw [hfr2 .x13 (by decide), hrd1 (by decide), ha3]; exact bv64_add_off i 1 _ rfl
  have ht0_2 : s2.getReg .x5 = 4#64 := by rw [hrd2 (by decide), getReg_x0]; rfl
  have hp2 : PreservesCalleeSaved s s2 := ((PreservesCalleeSaved.refl s).step hfr1 (by decide)).step hfr2 (by decide)
  by_cases hlt : i + 1 < 4
  · have hslt : BitVec.slt (s2.getReg .x13) (s2.getReg .x5) = true := by
      rw [ha3_2, ht0_2]; interval_cases i <;> (try omega) <;> decide
    rcases step_blt_true (regions := regions) (Prog.f_397 s2 hpc2) hpc2 hslt (target := 370) (by decide) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
    exact ⟨s3, (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3), by simp [hlt, hpc3], hm3.trans (hm2.trans hm1),
      by rw [hfr3 .x10, hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0],
      by rw [hfr3 .x11, hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1],
      by rw [hfr3 .x12, hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2],
      (hfr3 .x13).trans ha3_2, hp2.of_all hfr3⟩
  · have hslt : BitVec.slt (s2.getReg .x13) (s2.getReg .x5) = false := by
      have hi3 : i = 3 := by omega
      rw [ha3_2, ht0_2, hi3]; decide
    rcases step_blt_false (regions := regions) (Prog.f_397 s2 hpc2) hpc2 hslt with ⟨s3, hr3, hpc3, hm3, hfr3⟩
    exact ⟨s3, (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3), by simp [hlt, hpc3], hm3.trans (hm2.trans hm1),
      by rw [hfr3 .x10, hfr2 .x10 (by decide), hfr1 .x10 (by decide), ha0],
      by rw [hfr3 .x11, hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1],
      by rw [hfr3 .x12, hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2],
      (hfr3 .x13).trans ha3_2, hp2.of_all hfr3⟩

theorem spec_i256_mul (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 365)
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
  rcases step_sd (Prog.f_365 s hpc) hpc
    (by rw [ha0, bv64_add_zero]; exact hdst.acc0.1) (by rw [ha0, bv64_add_zero]; exact hdst.acc0.2 true) with ⟨z1, hrz1, hpcz1, hmsz1, hmoz1, hfrz1⟩
  rcases step_sd (Prog.f_366 z1 hpcz1) hpcz1
    (by rw [hfrz1 .x10, ha0, bv64_add_off dst 8 _ rfl]; exact hdst.acc8.1)
    (by rw [hfrz1 .x10, ha0, bv64_add_off dst 8 _ rfl]; exact hdst.acc8.2 true) with ⟨z2, hrz2, hpcz2, hmsz2, hmoz2, hfrz2⟩
  rcases step_sd (Prog.f_367 z2 hpcz2) hpcz2
    (by rw [hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 16 _ rfl]; exact hdst.acc16.1)
    (by rw [hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 16 _ rfl]; exact hdst.acc16.2 true) with ⟨z3, hrz3, hpcz3, hmsz3, hmoz3, hfrz3⟩
  rcases step_sd (Prog.f_368 z3 hpcz3) hpcz3
    (by rw [hfrz3 .x10, hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 24 _ rfl]; exact hdst.acc24.1)
    (by rw [hfrz3 .x10, hfrz2 .x10, hfrz1 .x10, ha0, bv64_add_off dst 24 _ rfl]; exact hdst.acc24.2 true) with ⟨z4, hrz4, hpcz4, hmsz4, hmoz4, hfrz4⟩
  rcases step_addi (regions := regions) (Prog.f_369 z4 hpcz4) hpcz4 with ⟨z5, hrz5, hpcz5, hmz5, hrdz5, hfrz5⟩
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
  rcases step_jalr_ret (regions := regions) (Prog.f_398 r3t hpcr3t) hpcr3t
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
    (hpc : s.pc = pcOf 399)
    (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hD1 : 1 ≤ pack2 d0 d1) :
    ∃ (s' : State) (sh : Nat), RunsWithin regions Prog.image s s' 32 ∧
      s'.pc = pcOf 436 ∧ s'.mem = s.mem ∧
      s'.getReg .x16 = BitVec.ofNat 64 sh ∧
      (s'.getReg .x17).toNat = pack2 d0 d1 / 2 ^ sh ∧
      sh ≤ 96 ∧
      ((sh = 0 ∧ pack2 d0 d1 < 2 ^ 32) ∨ (2 ^ 31 ≤ pack2 d0 d1 / 2 ^ sh ∧ pack2 d0 d1 / 2 ^ sh < 2 ^ 32)) ∧
      RegsEqExcept s s' [.x5, .x6, .x16, .x17] := by
  let D := pack2 d0 d1
  have hD_lt : D < 2 ^ 128 := pack2_lt d0 d1
  have hnorm_chain : ∀ (sn : State) (sh0 : Nat),
      sn.pc = pcOf 412 →
      sn.getReg .x16 = BitVec.ofNat 64 sh0 →
      (sn.getReg .x17).toNat = D / 2 ^ sh0 →
      sh0 < 128 → D / 2 ^ sh0 < 2 ^ 64 → (sh0 > 0 → 2 ^ 31 ≤ D / 2 ^ sh0) →
      ∃ (sf : State) (sh : Nat), RunsWithin regions Prog.image sn sf 24 ∧
        sf.pc = pcOf 436 ∧ sf.mem = sn.mem ∧
        sf.getReg .x16 = BitVec.ofNat 64 sh ∧
        (sf.getReg .x17).toNat = D / 2 ^ sh ∧
        sh ≤ 96 ∧
        ((sh = 0 ∧ D < 2 ^ 32) ∨ (2 ^ 31 ≤ D / 2 ^ sh ∧ D / 2 ^ sh < 2 ^ 32)) ∧
        RegsEqExcept sn sf [.x5, .x16, .x17] := by
    intro sn sh0 hpc0 ha6_0 ha7_0 hsh0 hhi0 hlo0
    rcases step_ud_norm_bit regions sn 412 16 48 sh0 D (Prog.f_412 sn hpc0) Prog.f_413 Prog.f_414 Prog.f_415 hpc0 (by decide) (by decide) ha6_0 ha7_0 (by omega) (by omega) hsh0 hhi0 (by omega) hlo0 hD_lt with ⟨s1, sh1, hr1, hpc1, hm1, ha6_1, ha7_1, hhi1, hlo1, hsh1, hfr1⟩
    rcases step_ud_norm_bit regions s1 416 8 40 sh1 D (Prog.f_416 s1 hpc1) Prog.f_417 Prog.f_418 Prog.f_419 hpc1 (by decide) (by decide) ha6_1 ha7_1 (by omega) (by omega) hsh1 hhi1 (by omega) hlo1 hD_lt with ⟨s2, sh2, hr2, hpc2, hm2, ha6_2, ha7_2, hhi2, hlo2, hsh2, hfr2⟩
    rcases step_ud_norm_bit regions s2 420 4 36 sh2 D (Prog.f_420 s2 hpc2) Prog.f_421 Prog.f_422 Prog.f_423 hpc2 (by decide) (by decide) ha6_2 ha7_2 (by omega) (by omega) hsh2 hhi2 (by omega) hlo2 hD_lt with ⟨s3, sh3, hr3, hpc3, hm3, ha6_3, ha7_3, hhi3, hlo3, hsh3, hfr3⟩
    rcases step_ud_norm_bit regions s3 424 2 34 sh3 D (Prog.f_424 s3 hpc3) Prog.f_425 Prog.f_426 Prog.f_427 hpc3 (by decide) (by decide) ha6_3 ha7_3 (by omega) (by omega) hsh3 hhi3 (by omega) hlo3 hD_lt with ⟨s4, sh4, hr4, hpc4, hm4, ha6_4, ha7_4, hhi4, hlo4, hsh4, hfr4⟩
    rcases step_ud_norm_bit regions s4 428 1 33 sh4 D (Prog.f_428 s4 hpc4) Prog.f_429 Prog.f_430 Prog.f_431 hpc4 (by decide) (by decide) ha6_4 ha7_4 (by omega) (by omega) hsh4 hhi4 (by omega) hlo4 hD_lt with ⟨s5, sh5, hr5, hpc5, hm5, ha6_5, ha7_5, hhi5, hlo5, hsh5, hfr5⟩
    rcases step_ud_norm_bit regions s5 432 1 32 sh5 D (Prog.f_432 s5 hpc5) Prog.f_433 Prog.f_434 Prog.f_435 hpc5 (by decide) (by decide) ha6_5 ha7_5 (by omega) (by omega) hsh5 hhi5 (by omega) hlo5 hD_lt with ⟨s6, sh6, hr6, hpc6, hm6, ha6_6, ha7_6, hhi6, hlo6, hsh6, hfr6⟩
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
  rcases step_srli (regions := regions) (Prog.f_399 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : (s1.getReg .x5).toNat = d1.toNat / 2 ^ 32 := by rw [hrd1 (by decide), srli_toNat, htp]; rfl
  by_cases h64 : s1.getReg .x5 ≠ 0#64
  · rcases step_bne_true (regions := regions) (Prog.f_400 s1 hpc1) hpc1 (by rw [getReg_x0]; exact h64) (target := 410) (by decide) with ⟨s2, hr2, hpc2, hm2, hfr2⟩
    rcases step_addi (regions := regions) (Prog.f_410 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_addi (regions := regions) (Prog.f_411 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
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
    rcases step_bne_false (regions := regions) (Prog.f_400 s1 hpc1) hpc1 (by rw [h64z, getReg_x0]) with ⟨s2, hr2, hpc2, hm2, hfr2⟩
    have htp_2 : s2.getReg .x4 = d1 := by rw [hfr2 .x4, hfr1 .x4 (by decide), htp]
    by_cases h32 : d1 ≠ 0#64
    · rcases step_bne_true (regions := regions) (Prog.f_401 s2 hpc2) hpc2 (by rw [htp_2, getReg_x0]; exact h32) (target := 405) (by decide) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
      rcases step_addi (regions := regions) (Prog.f_405 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
      rcases step_slli (regions := regions) (Prog.f_406 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
      rcases step_srli (regions := regions) (Prog.f_407 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
      rcases step_or (regions := regions) (Prog.f_408 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
      rcases step_jal (regions := regions) (Prog.f_409 s7 hpc7) hpc7 (target := 412) (by decide) with ⟨s8, hr8, hpc8, hm8, _, hfr8⟩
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
      rcases step_bne_false (regions := regions) (Prog.f_401 s2 hpc2) hpc2 (by rw [htp_2, h32z, getReg_x0]) with ⟨s3, hr3, hpc3, hm3, hfr3⟩
      rcases step_addi (regions := regions) (Prog.f_402 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
      rcases step_addi (regions := regions) (Prog.f_403 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
      rcases step_jal (regions := regions) (Prog.f_404 s5 hpc5) hpc5 (target := 412) (by decide) with ⟨s6, hr6, hpc6, hm6, _, hfr6⟩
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

private theorem spec_ud_align (regions : MemoryRegions) (s : State) (n0 n1 n2 n3 : Word)
    (hpc : s.pc = pcOf 436)
    (ha3 : s.getReg .x13 = n0) (ha4 : s.getReg .x14 = n1)
    (ha5 : s.getReg .x15 = n2) (ha1 : s.getReg .x11 = n3)
    (hN_lt : pack4 n0 n1 n2 n3 < 2 ^ 248) :
    ∃ (s' : State) (m : Nat), RunsWithin regions Prog.image s s' (if pack4 n0 n1 n2 n3 < 2 ^ 124 then 15 else 18) ∧
      s'.pc = pcOf 462 ∧ s'.mem = s.mem ∧
      m = (if pack4 n0 n1 n2 n3 < 2 ^ 124 then 4 else 8) ∧
      s'.getReg .x2 = BitVec.ofNat 64 m ∧
      s'.getReg .x5 = 0#64 ∧ s'.getReg .x6 = 0#64 ∧ s'.getReg .x7 = 0#64 ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        pack4 n0 n1 n2 n3 * 2 ^ (256 - 31 * m) ∧
      RegsEqExcept s s' [.x2, .x5, .x6, .x7, .x11, .x13, .x14, .x15] := by
  rcases step_or (regions := regions) (Prog.f_436 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_srli (regions := regions) (Prog.f_437 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_or (regions := regions) (Prog.f_438 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht0_3 : s3.getReg .x5 = (n3 ||| n2) ||| (n1 >>> 60) := by
    rw [hrd3 (by decide), hfr2 .x5 (by decide), hrd1 (by decide), ha1, ha5, hrd2 (by decide), hfr1 .x14 (by decide), ha4]; rfl
  have hiff124 : ((n3 ||| n2) ||| (n1 >>> 60) = 0#64) ↔ pack4 n0 n1 n2 n3 < 2 ^ 124 := by
    have hn0 := n0.isLt; have hn1 := n1.isLt; have hn2 := n2.isLt; have hn3 := n3.isLt
    constructor
    · intro hz
      have hor_z : ∀ x y : Word, x ||| y = 0#64 → x = 0#64 ∧ y = 0#64 := fun x y h => by
        constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i; have := congrArg (fun v => v.getLsbD i) h; simp at this ⊢; tauto)
      have ⟨h32, h1s⟩ := hor_z _ _ hz
      have ⟨h3w, h2w⟩ := hor_z _ _ h32
      have h1 : n3.toNat = 0 := by rw [h3w]; rfl
      have h2 : n2.toNat = 0 := by rw [h2w]; rfl
      have h3 : n1.toNat / 2 ^ 60 = 0 := by have := congrArg BitVec.toNat h1s; rw [srli_toNat] at this; exact this
      have h4 : n1.toNat < 2 ^ 60 := by
        by_contra hge; have := Nat.div_pos (Nat.le_of_not_lt hge) (by decide : 0 < 2 ^ 60); omega
      unfold pack4; omega
    · intro hlt
      unfold pack4 at hlt
      have h3 : n3.toNat = 0 := by omega
      have h2 : n2.toNat = 0 := by omega
      have h1 : n1.toNat < 2 ^ 60 := by omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_or, srli_toNat, h3, h2, Nat.div_eq_of_lt h1]; rfl
  by_cases hsmall : pack4 n0 n1 n2 n3 < 2 ^ 124
  · have ht0z : s3.getReg .x5 = 0#64 := by rw [ht0_3]; exact hiff124.mpr hsmall
    rcases step_bne_false (regions := regions) (Prog.f_439 s3 hpc3) hpc3 (by rw [ht0z, getReg_x0]) with ⟨s4, hr4, hpc4, hm4, hfr4⟩
    rcases step_slli (regions := regions) (Prog.f_440 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    rcases step_srli (regions := regions) (Prog.f_441 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    rcases step_or (regions := regions) (Prog.f_442 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    rcases step_slli (regions := regions) (Prog.f_443 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    rcases step_addi (regions := regions) (Prog.f_444 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
    rcases step_addi (regions := regions) (Prog.f_445 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
    rcases step_addi (regions := regions) (Prog.f_446 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
    rcases step_jal (regions := regions) (Prog.f_447 s11 hpc11) hpc11 (target := 459) (by decide) with ⟨s12, hr12, hpc12, hm12, _, hfr12⟩
    rcases step_addi (regions := regions) (Prog.f_459 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
    rcases step_addi (regions := regions) (Prog.f_460 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
    rcases step_addi (regions := regions) (Prog.f_461 s14 hpc14) hpc14 with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
    have ha3_f : s15.getReg .x13 = 0#64 := by rw [hfr15 .x13 (by decide), hfr14 .x13 (by decide), hfr13 .x13 (by decide), hfr12 .x13 (by decide), hfr11 .x13 (by decide), hrd10 (by decide), getReg_x0]; rfl
    have ha4_f : s15.getReg .x14 = 0#64 := by rw [hfr15 .x14 (by decide), hfr14 .x14 (by decide), hfr13 .x14 (by decide), hfr12 .x14 (by decide), hfr11 .x14 (by decide), hfr10 .x14 (by decide), hrd9 (by decide), getReg_x0]; rfl
    have ha5_f : s15.getReg .x15 = n0 <<< 4 := by
      rw [hfr15 .x15 (by decide), hfr14 .x15 (by decide), hfr13 .x15 (by decide), hfr12 .x15 (by decide), hfr11 .x15 (by decide), hfr10 .x15 (by decide), hfr9 .x15 (by decide), hrd8 (by decide),
          hfr7 .x13 (by decide), hfr6 .x13 (by decide), hfr5 .x13 (by decide), hfr4 .x13, hfr3 .x13 (by decide), hfr2 .x13 (by decide), hfr1 .x13 (by decide), ha3]; rfl
    have ha1_f : s15.getReg .x11 = (n1 <<< 4) ||| (n0 >>> 60) := by
      rw [hfr15 .x11 (by decide), hfr14 .x11 (by decide), hfr13 .x11 (by decide), hfr12 .x11 (by decide), hfr11 .x11 (by decide), hfr10 .x11 (by decide), hfr9 .x11 (by decide), hfr8 .x11 (by decide),
          hrd7 (by decide), hfr6 .x11 (by decide), hrd5 (by decide), hfr4 .x14, hfr3 .x14 (by decide), hfr2 .x14 (by decide), hfr1 .x14 (by decide), ha4,
          hrd6 (by decide), hfr5 .x13 (by decide), hfr4 .x13, hfr3 .x13 (by decide), hfr2 .x13 (by decide), hfr1 .x13 (by decide), ha3]; rfl
    have hpack : pack4 (s15.getReg .x13) (s15.getReg .x14) (s15.getReg .x15) (s15.getReg .x11) = pack4 n0 n1 n2 n3 * 2 ^ (256 - 31 * 4) := by
      rw [ha3_f, ha4_f, ha5_f, ha1_f]
      have hn0 := n0.isLt; have hn1 := n1.isLt
      have hsmall' := hsmall; unfold pack4 at hsmall'
      have hn2z : n2.toNat = 0 := by omega
      have hn3z : n3.toNat = 0 := by omega
      have hn1_60 : n1.toNat < 2 ^ 60 := by omega
      have h5 : (n0 <<< 4).toNat = (n0.toNat * 2 ^ 4) % 2 ^ 64 := by
        simpa using shl_or_toNat n0 0#64 4 (by omega) (by decide)
      have h1 : ((n1 <<< 4) ||| (n0 >>> 60)).toNat = n1.toNat * 2 ^ 4 + n0.toNat / 2 ^ 60 := by
        have hor := shl_or_toNat n1 (n0 >>> 60) 4 (by omega) (by rw [srli_toNat]; omega)
        rw [hor, srli_toNat, Nat.mod_eq_of_lt (by omega)]
      have hdecomp : (n0.toNat * 2 ^ 4) % 2 ^ 64 + 2 ^ 64 * (n0.toNat / 2 ^ 60) = 16 * n0.toNat := by
        have hdiv : (n0.toNat * 2 ^ 4) / 2 ^ 64 = n0.toNat / 2 ^ 60 := by
          rw [show (2 ^ 64 : Nat) = 2 ^ 60 * 2 ^ 4 by decide, Nat.mul_div_mul_right _ _ (by decide)]
        rw [← hdiv, Nat.mod_add_div]; omega
      unfold pack4; rw [h5, h1, hn2z, hn3z]
      have h0 : (0#64 : Word).toNat = 0 := rfl
      rw [h0, show 256 - 31 * 4 = 132 by rfl]
      have h128_16 : (2 ^ 128 : Nat) * 16 = 2 ^ 132 := by decide
      have h192_16 : (2 ^ 192 : Nat) * 16 = 2 ^ 64 * 2 ^ 132 := by decide
      linarith
    refine ⟨s15, 4, ?_, hpc15, (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))))),
      by rw [if_pos hsmall],
      by rw [hfr15 .x2 (by decide), hfr14 .x2 (by decide), hfr13 .x2 (by decide), hfr12 .x2 (by decide), hrd11 (by decide), getReg_x0]; rfl,
      by rw [hfr15 .x5 (by decide), hfr14 .x5 (by decide), hrd13 (by decide), getReg_x0]; rfl,
      by rw [hfr15 .x6 (by decide), hrd14 (by decide), getReg_x0]; rfl,
      by rw [hrd15 (by decide), getReg_x0]; rfl,
      hpack, ?_⟩
    · rw [if_pos hsmall]; exact RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14) hr15) (by omega)
    · intro r hr
      by_cases hr0 : r = .x0
      · subst hr0; rfl
      · have hne2 : r ≠ .x2 := fun h => hr (by simp [h])
        have hne5 : r ≠ .x5 := fun h => hr (by simp [h])
        have hne6 : r ≠ .x6 := fun h => hr (by simp [h])
        have hne7 : r ≠ .x7 := fun h => hr (by simp [h])
        have hne11 : r ≠ .x11 := fun h => hr (by simp [h])
        have hne13 : r ≠ .x13 := fun h => hr (by simp [h])
        have hne14 : r ≠ .x14 := fun h => hr (by simp [h])
        have hne15 : r ≠ .x15 := fun h => hr (by simp [h])
        rw [hfr15 r (by simp [hne7]), hfr14 r (by simp [hne6]), hfr13 r (by simp [hne5]), hfr12 r (by simp [hr0]),
            hfr11 r (by simp [hne2]), hfr10 r (by simp [hne13]), hfr9 r (by simp [hne14]), hfr8 r (by simp [hne15]),
            hfr7 r (by simp [hne11]), hfr6 r (by simp [hne5]), hfr5 r (by simp [hne11]), hfr4 r,
            hfr3 r (by simp [hne5]), hfr2 r (by simp [hne6]), hfr1 r (by simp [hne5])]
  · have ht0nz : s3.getReg .x5 ≠ 0#64 := by rw [ht0_3]; intro hz; exact hsmall (hiff124.mp hz)
    rcases step_bne_true (regions := regions) (Prog.f_439 s3 hpc3) hpc3 (by rw [getReg_x0]; exact ht0nz) (target := 448) (by decide) with ⟨s4, hr4, hpc4, hm4, hfr4⟩
    rcases step_slli (regions := regions) (Prog.f_448 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    rcases step_srli (regions := regions) (Prog.f_449 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    rcases step_or (regions := regions) (Prog.f_450 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    rcases step_slli (regions := regions) (Prog.f_451 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    rcases step_srli (regions := regions) (Prog.f_452 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
    rcases step_or (regions := regions) (Prog.f_453 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
    rcases step_slli (regions := regions) (Prog.f_454 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
    rcases step_srli (regions := regions) (Prog.f_455 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
    rcases step_or (regions := regions) (Prog.f_456 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
    rcases step_slli (regions := regions) (Prog.f_457 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
    rcases step_addi (regions := regions) (Prog.f_458 s14 hpc14) hpc14 with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
    rcases step_addi (regions := regions) (Prog.f_459 s15 hpc15) hpc15 with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
    rcases step_addi (regions := regions) (Prog.f_460 s16 hpc16) hpc16 with ⟨s17, hr17, hpc17, hm17, hrd17, hfr17⟩
    rcases step_addi (regions := regions) (Prog.f_461 s17 hpc17) hpc17 with ⟨s18, hr18, hpc18, hm18, hrd18, hfr18⟩
    have ha1_f : s18.getReg .x11 = (n3 <<< 8) ||| (n2 >>> 56) := by
      rw [hfr18 .x11 (by decide), hfr17 .x11 (by decide), hfr16 .x11 (by decide), hfr15 .x11 (by decide), hfr14 .x11 (by decide),
          hfr13 .x11 (by decide), hfr12 .x11 (by decide), hfr11 .x11 (by decide), hfr10 .x11 (by decide), hfr9 .x11 (by decide), hfr8 .x11 (by decide),
          hrd7 (by decide), hfr6 .x11 (by decide), hrd5 (by decide), hfr4 .x11, hfr3 .x11 (by decide), hfr2 .x11 (by decide), hfr1 .x11 (by decide), ha1,
          hrd6 (by decide), hfr5 .x15 (by decide), hfr4 .x15, hfr3 .x15 (by decide), hfr2 .x15 (by decide), hfr1 .x15 (by decide), ha5]; rfl
    have ha5_f : s18.getReg .x15 = (n2 <<< 8) ||| (n1 >>> 56) := by
      rw [hfr18 .x15 (by decide), hfr17 .x15 (by decide), hfr16 .x15 (by decide), hfr15 .x15 (by decide), hfr14 .x15 (by decide),
          hfr13 .x15 (by decide), hfr12 .x15 (by decide), hfr11 .x15 (by decide),
          hrd10 (by decide), hfr9 .x15 (by decide), hrd8 (by decide), hfr7 .x15 (by decide), hfr6 .x15 (by decide), hfr5 .x15 (by decide),
          hfr4 .x15, hfr3 .x15 (by decide), hfr2 .x15 (by decide), hfr1 .x15 (by decide), ha5,
          hrd9 (by decide), hfr8 .x14 (by decide), hfr7 .x14 (by decide), hfr6 .x14 (by decide), hfr5 .x14 (by decide),
          hfr4 .x14, hfr3 .x14 (by decide), hfr2 .x14 (by decide), hfr1 .x14 (by decide), ha4]; rfl
    have ha4_f : s18.getReg .x14 = (n1 <<< 8) ||| (n0 >>> 56) := by
      rw [hfr18 .x14 (by decide), hfr17 .x14 (by decide), hfr16 .x14 (by decide), hfr15 .x14 (by decide), hfr14 .x14 (by decide),
          hrd13 (by decide), hfr12 .x14 (by decide), hrd11 (by decide), hfr10 .x14 (by decide), hfr9 .x14 (by decide), hfr8 .x14 (by decide),
          hfr7 .x14 (by decide), hfr6 .x14 (by decide), hfr5 .x14 (by decide), hfr4 .x14, hfr3 .x14 (by decide), hfr2 .x14 (by decide), hfr1 .x14 (by decide), ha4,
          hrd12 (by decide), hfr11 .x13 (by decide), hfr10 .x13 (by decide), hfr9 .x13 (by decide), hfr8 .x13 (by decide),
          hfr7 .x13 (by decide), hfr6 .x13 (by decide), hfr5 .x13 (by decide), hfr4 .x13, hfr3 .x13 (by decide), hfr2 .x13 (by decide), hfr1 .x13 (by decide), ha3]; rfl
    have ha3_f : s18.getReg .x13 = (n0 <<< 8) ||| 0#64 := by
      rw [BitVec.or_zero, hfr18 .x13 (by decide), hfr17 .x13 (by decide), hfr16 .x13 (by decide), hfr15 .x13 (by decide),
          hrd14 (by decide), hfr13 .x13 (by decide), hfr12 .x13 (by decide), hfr11 .x13 (by decide), hfr10 .x13 (by decide), hfr9 .x13 (by decide), hfr8 .x13 (by decide),
          hfr7 .x13 (by decide), hfr6 .x13 (by decide), hfr5 .x13 (by decide), hfr4 .x13, hfr3 .x13 (by decide), hfr2 .x13 (by decide), hfr1 .x13 (by decide), ha3]; rfl
    have hpack : pack4 (s18.getReg .x13) (s18.getReg .x14) (s18.getReg .x15) (s18.getReg .x11) = pack4 n0 n1 n2 n3 * 2 ^ (256 - 31 * 8) := by
      rw [ha3_f, ha4_f, ha5_f, ha1_f]
      have hsh := pack4_shl_k n0 n1 n2 n3 0#64 8 (by omega) (by omega) (by decide)
      dsimp only at hsh
      rw [show 64 - 8 = 56 by rfl] at hsh
      rw [hsh, show (0#64 : Word).toNat = 0 by rfl, Nat.add_zero, Nat.mod_eq_of_lt (by omega), mul_comm]
    refine ⟨s18, 8, ?_, hpc18, (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))))),
      by rw [if_neg hsmall],
      by rw [hfr18 .x2 (by decide), hfr17 .x2 (by decide), hfr16 .x2 (by decide), hrd15 (by decide), getReg_x0]; rfl,
      by rw [hfr18 .x5 (by decide), hfr17 .x5 (by decide), hrd16 (by decide), getReg_x0]; rfl,
      by rw [hfr18 .x6 (by decide), hrd17 (by decide), getReg_x0]; rfl,
      by rw [hrd18 (by decide), getReg_x0]; rfl,
      hpack, ?_⟩
    · rw [if_neg hsmall]; exact RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) hr8) hr9) hr10) hr11) hr12) hr13) hr14) hr15) hr16) hr17) hr18) (by omega)
    · intro r hr
      have hne2 : r ≠ .x2 := fun h => hr (by simp [h])
      have hne5 : r ≠ .x5 := fun h => hr (by simp [h])
      have hne6 : r ≠ .x6 := fun h => hr (by simp [h])
      have hne7 : r ≠ .x7 := fun h => hr (by simp [h])
      have hne11 : r ≠ .x11 := fun h => hr (by simp [h])
      have hne13 : r ≠ .x13 := fun h => hr (by simp [h])
      have hne14 : r ≠ .x14 := fun h => hr (by simp [h])
      have hne15 : r ≠ .x15 := fun h => hr (by simp [h])
      rw [hfr18 r (by simp [hne7]), hfr17 r (by simp [hne6]), hfr16 r (by simp [hne5]), hfr15 r (by simp [hne2]),
          hfr14 r (by simp [hne13]), hfr13 r (by simp [hne14]), hfr12 r (by simp [hne5]), hfr11 r (by simp [hne14]),
          hfr10 r (by simp [hne15]), hfr9 r (by simp [hne5]), hfr8 r (by simp [hne15]), hfr7 r (by simp [hne11]),
          hfr6 r (by simp [hne5]), hfr5 r (by simp [hne11]), hfr4 r, hfr3 r (by simp [hne5]), hfr2 r (by simp [hne6]), hfr1 r (by simp [hne5])]

private theorem step_ud_shift (regions : MemoryRegions) (s : State)
    (r0 r1 r2 q0 q1 q2 q3 : Word) (R Q_acc N_rem rem m : Nat)
    (hpc : s.pc = pcOf 462)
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
      s'.pc = pcOf 481 ∧ s'.mem = s.mem ∧
      pack3 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) = 2 ^ 31 * R + c ∧
      c < 2 ^ 31 ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        2 ^ 31 * Q_acc + N_rem' * 2 ^ (256 - 31 * (rem - 1)) ∧
      s'.getReg .x13 = q0 <<< 31 ∧
      RegsEqExcept s s' [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x28] := by
  intro c N_rem'
  rcases step_slli (regions := regions) (Prog.f_462 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (r2 <<< 31)
  have hval_1 : s_1.getReg .x7 = w_1 := by rw [hrd_1 (by decide), ht2]; rfl
  have h_t1_1 : s_1.getReg .x6 = r1 := by rw [hfr_1 .x6 (by decide), ht1]
  rcases step_srli (regions := regions) (Prog.f_463 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (r1 >>> 33)
  have hval_2 : s_2.getReg .x28 = w_2 := by rw [hrd_2 (by decide), h_t1_1]; rfl
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_t2_2 : s_2.getReg .x7 = w_1 := by rw [hfr_2 .x7 (by decide), hval_1]
  rcases step_or (regions := regions) (Prog.f_464 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w_1 ||| w_2)
  have hval_3 : s_3.getReg .x7 = w_3 := by rw [hrd_3 (by decide), h_t2_2, hval_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_t1_3 : s_3.getReg .x6 = r1 := by rw [hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), h_t1_1]
  rcases step_slli (regions := regions) (Prog.f_465 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (r1 <<< 31)
  have hval_4 : s_4.getReg .x6 = w_4 := by rw [hrd_4 (by decide), h_t1_3]; rfl
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_t0_4 : s_4.getReg .x5 = r0 := by rw [hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0]
  rcases step_srli (regions := regions) (Prog.f_466 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (r0 >>> 33)
  have hval_5 : s_5.getReg .x28 = w_5 := by rw [hrd_5 (by decide), h_t0_4]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have h_t1_5 : s_5.getReg .x6 = w_4 := by rw [hfr_5 .x6 (by decide), hval_4]
  rcases step_or (regions := regions) (Prog.f_467 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (w_4 ||| w_5)
  have hval_6 : s_6.getReg .x6 = w_6 := by rw [hrd_6 (by decide), h_t1_5, hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_t0_6 : s_6.getReg .x5 = r0 := by rw [hfr_6 .x5 (by decide), hfr_5 .x5 (by decide), h_t0_4]
  rcases step_slli (regions := regions) (Prog.f_468 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (r0 <<< 31)
  have hval_7 : s_7.getReg .x5 = w_7 := by rw [hrd_7 (by decide), h_t0_6]; rfl
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_a1_7 : s_7.getReg .x11 = q3 := by rw [hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_srli (regions := regions) (Prog.f_469 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (q3 >>> 33)
  have hval_8 : s_8.getReg .x28 = w_8 := by rw [hrd_8 (by decide), h_a1_7]; rfl
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_t0_8 : s_8.getReg .x5 = w_7 := by rw [hfr_8 .x5 (by decide), hval_7]
  rcases step_or (regions := regions) (Prog.f_470 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_7 ||| w_8)
  have hval_9 : s_9.getReg .x5 = w_9 := by rw [hrd_9 (by decide), h_t0_8, hval_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_a1_9 : s_9.getReg .x11 = q3 := by rw [hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), h_a1_7]
  rcases step_slli (regions := regions) (Prog.f_471 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (q3 <<< 31)
  have hval_10 : s_10.getReg .x11 = w_10 := by rw [hrd_10 (by decide), h_a1_9]; rfl
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_a5_10 : s_10.getReg .x15 = q2 := by rw [hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_srli (regions := regions) (Prog.f_472 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (q2 >>> 33)
  have hval_11 : s_11.getReg .x28 = w_11 := by rw [hrd_11 (by decide), h_a5_10]; rfl
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_a1_11 : s_11.getReg .x11 = w_10 := by rw [hfr_11 .x11 (by decide), hval_10]
  rcases step_or (regions := regions) (Prog.f_473 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_10 ||| w_11)
  have hval_12 : s_12.getReg .x11 = w_12 := by rw [hrd_12 (by decide), h_a1_11, hval_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have h_a5_12 : s_12.getReg .x15 = q2 := by rw [hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), h_a5_10]
  rcases step_slli (regions := regions) (Prog.f_474 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (q2 <<< 31)
  have hval_13 : s_13.getReg .x15 = w_13 := by rw [hrd_13 (by decide), h_a5_12]; rfl
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have h_a4_13 : s_13.getReg .x14 = q1 := by rw [hfr_13 .x14 (by decide), hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hfr_9 .x14 (by decide), hfr_8 .x14 (by decide), hfr_7 .x14 (by decide), hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), ha4]
  rcases step_srli (regions := regions) (Prog.f_475 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (q1 >>> 33)
  have hval_14 : s_14.getReg .x28 = w_14 := by rw [hrd_14 (by decide), h_a4_13]; rfl
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have h_a5_14 : s_14.getReg .x15 = w_13 := by rw [hfr_14 .x15 (by decide), hval_13]
  rcases step_or (regions := regions) (Prog.f_476 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_13 ||| w_14)
  have hval_15 : s_15.getReg .x15 = w_15 := by rw [hrd_15 (by decide), h_a5_14, hval_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have h_a4_15 : s_15.getReg .x14 = q1 := by rw [hfr_15 .x14 (by decide), hfr_14 .x14 (by decide), h_a4_13]
  rcases step_slli (regions := regions) (Prog.f_477 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (q1 <<< 31)
  have hval_16 : s_16.getReg .x14 = w_16 := by rw [hrd_16 (by decide), h_a4_15]; rfl
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have h_a3_16 : s_16.getReg .x13 = q0 := by rw [hfr_16 .x13 (by decide), hfr_15 .x13 (by decide), hfr_14 .x13 (by decide), hfr_13 .x13 (by decide), hfr_12 .x13 (by decide), hfr_11 .x13 (by decide), hfr_10 .x13 (by decide), hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  rcases step_srli (regions := regions) (Prog.f_478 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (q0 >>> 33)
  have hval_17 : s_17.getReg .x28 = w_17 := by rw [hrd_17 (by decide), h_a3_16]; rfl
  have hrun_17 := RunsWithin.thenDo hrun_16 hr_17
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have h_a4_17 : s_17.getReg .x14 = w_16 := by rw [hfr_17 .x14 (by decide), hval_16]
  rcases step_or (regions := regions) (Prog.f_479 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_16 ||| w_17)
  have hval_18 : s_18.getReg .x14 = w_18 := by rw [hrd_18 (by decide), h_a4_17, hval_17]
  have hrun_18 := RunsWithin.thenDo hrun_17 hr_18
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have h_a3_18 : s_18.getReg .x13 = q0 := by rw [hfr_18 .x13 (by decide), hfr_17 .x13 (by decide), h_a3_16]
  rcases step_slli (regions := regions) (Prog.f_480 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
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
    (hpc : s.pc = pcOf 481)
    (ht0 : s.getReg .x5 = r0) (ht1 : s.getReg .x6 = r1) (ht2 : s.getReg .x7 = r2)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 sh)
    (ha7 : (s.getReg .x17).toNat = D / 2 ^ sh)
    (hD1 : 1 ≤ D) (hR_lt : pack3 r0 r1 r2 < 2 ^ 31 * D) (hsh96 : sh ≤ 96)
    (hs : (sh = 0 ∧ D < 2 ^ 32) ∨ (2 ^ 31 ≤ D / 2 ^ sh ∧ D / 2 ^ sh < 2 ^ 32)) :
    ∃ s', RunsWithin regions Prog.image s s' 22 ∧
      s'.pc = pcOf 500 ∧ s'.mem = s.mem ∧
      (s'.getReg .x28).toNat = min (2 ^ 31 - 1) ((pack3 r0 r1 r2 / 2 ^ sh) / (D / 2 ^ sh)) ∧
      RegsEqExcept s s' [.x12, .x28, .x29, .x30] := by
  let R := pack3 r0 r1 r2
  have hrad := radix31_div_step (R := R) (D := D) (s := sh) hD1 hR_lt hs
  have hdhi_pos : 0 < D / 2 ^ sh := hrad.1
  have hrhi_lt64 : R / 2 ^ sh < 2 ^ 64 := hrad.2.1
  have hsh_int : (BitVec.ofNat 64 sh).toInt = (sh : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hphaseA : ∃ sq, RunsWithin regions Prog.image s sq 13 ∧
      sq.pc = pcOf 494 ∧ sq.mem = s.mem ∧
      (sq.getReg .x28).toNat = R / 2 ^ sh ∧
      RegsEqExcept s sq [.x12, .x28, .x29, .x30] := by
    rcases step_addi (regions := regions) (Prog.f_481 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    rcases step_addi (regions := regions) (Prog.f_482 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_addi (regions := regions) (Prog.f_483 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_addi (regions := regions) (Prog.f_484 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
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
        sa.pc = pcOf 489 →
        sa.getReg .x28 = lo → sa.getReg .x30 = hi →
        sa.getReg .x29 = BitVec.ofNat 64 sh' → sa.getReg .x12 = 64#64 →
        sh' < 64 → pack2 lo hi / 2 ^ sh' = R / 2 ^ sh →
        ∃ sb, RunsWithin regions Prog.image sa sb 5 ∧
          sb.pc = pcOf 494 ∧ sb.mem = sa.mem ∧
          (sb.getReg .x28).toNat = R / 2 ^ sh ∧
          RegsEqExcept sa sb [.x12, .x28, .x30] := by
      intro sa lo hi sh' hpca ht3a ht5a ht4a ha2a hsh' hdiv
      by_cases h0 : sh' = 0
      · rcases step_beq_true (regions := regions) (Prog.f_489 sa hpca) hpca
          (by rw [ht4a, h0, getReg_x0]) (target := 494) (by decide) with ⟨sb, hrb, hpcb, hmb, hfrb⟩
        have hlo_eq : lo.toNat = R / 2 ^ sh := by
          unfold pack2 at hdiv; simp only [h0, pow_zero, Nat.div_one] at hdiv
          have hlo_lt := lo.isLt; omega
        exact ⟨sb, RunsWithin.mono hrb (by omega), hpcb, hmb, by rw [hfrb .x28, ht3a, hlo_eq], fun r _ => hfrb r⟩
      · rcases step_beq_false (regions := regions) (Prog.f_489 sa hpca) hpca
          (by rw [ht4a, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) h0) with ⟨sb1, hrb1, hpcb1, hmb1, hfrb1⟩
        rcases step_srl (regions := regions) (Prog.f_490 sb1 hpcb1) hpcb1 with ⟨sb2, hrb2, hpcb2, hmb2, hrdb2, hfrb2⟩
        rcases step_sub (regions := regions) (Prog.f_491 sb2 hpcb2) hpcb2 with ⟨sb3, hrb3, hpcb3, hmb3, hrdb3, hfrb3⟩
        rcases step_sll (regions := regions) (Prog.f_492 sb3 hpcb3) hpcb3 with ⟨sb4, hrb4, hpcb4, hmb4, hrdb4, hfrb4⟩
        rcases step_or (regions := regions) (Prog.f_493 sb4 hpcb4) hpcb4 with ⟨sb5, hrb5, hpcb5, hmb5, hrdb5, hfrb5⟩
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
      rcases step_blt_true (regions := regions) (Prog.f_485 s4 hpc4) hpc4 hslt (target := 489) (by decide) with ⟨s5, hr5, hpc5, hm5, hfr5⟩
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
      rcases step_blt_false (regions := regions) (Prog.f_485 s4 hpc4) hpc4 hslt with ⟨s5, hr5, hpc5, hm5, hfr5⟩
      rcases step_addi (regions := regions) (Prog.f_486 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
      rcases step_addi (regions := regions) (Prog.f_487 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
      rcases step_sub (regions := regions) (Prog.f_488 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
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
  rcases step_divu (regions := regions) (Prog.f_494 sq hpcq) hpcq with ⟨d1, hrd1, hpcd1, hmd1, hrdd1, hfrd1⟩
  have ha7_q : (sq.getReg .x17).toNat = D / 2 ^ sh := by rw [hfrq .x17 (by decide), ha7]
  have hq0_nat : (d1.getReg .x28).toNat = (R / 2 ^ sh) / (D / 2 ^ sh) := by
    rw [hrdd1 (by decide), rv64_divu_toNat _ _ (by omega), ht3q, ha7_q]
  rcases step_srli (regions := regions) (Prog.f_495 d1 hpcd1) hpcd1 with ⟨d2, hrd2, hpcd2, hmd2, hrdd2, hfrd2⟩
  have ht4_d2 : (d2.getReg .x29).toNat = ((R / 2 ^ sh) / (D / 2 ^ sh)) / 2 ^ 31 := by
    rw [hrdd2 (by decide), srli_toNat, hq0_nat]; rfl
  by_cases hfit : (R / 2 ^ sh) / (D / 2 ^ sh) < 2 ^ 31
  · have ht4z : d2.getReg .x29 = 0#64 := BitVec.eq_of_toNat_eq (by rw [ht4_d2, Nat.div_eq_of_lt hfit]; rfl)
    rcases step_beq_true (regions := regions) (Prog.f_496 d2 hpcd2) hpcd2 (by rw [ht4z, getReg_x0])
      (target := 500) (by decide) with ⟨d3, hrd3, hpcd3, hmd3, hfrd3⟩
    refine ⟨d3, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrq hrd1) hrd2) hrd3) (by omega), hpcd3, hmd3.trans (hmd2.trans (hmd1.trans hmq)),
      by rw [hfrd3 .x28, hfrd2 .x28 (by decide), hq0_nat]; dsimp [R] at hfit ⊢; omega, ?_⟩
    intro r hr
    have h28 : r ≠ .x28 := fun h => hr (by simp [h])
    have h29 : r ≠ .x29 := fun h => hr (by simp [h])
    rw [hfrd3 r, hfrd2 r (by simp [h29]), hfrd1 r (by simp [h28]), hfrq r hr]
  · have ht4nz : d2.getReg .x29 ≠ 0#64 := by
      intro hz; have h0 : ((R / 2 ^ sh) / (D / 2 ^ sh)) / 2 ^ 31 = 0 := by rw [← ht4_d2, hz]; rfl
      have := Nat.div_pos (show 2 ^ 31 ≤ (R / 2 ^ sh) / (D / 2 ^ sh) by omega) (by decide : 0 < 2 ^ 31); omega
    rcases step_beq_false (regions := regions) (Prog.f_496 d2 hpcd2) hpcd2 (by rw [getReg_x0]; exact ht4nz) with ⟨d3, hrd3, hpcd3, hmd3, hfrd3⟩
    rcases step_addi (regions := regions) (Prog.f_497 d3 hpcd3) hpcd3 with ⟨d4, hrd4, hpcd4, hmd4, hrdd4, hfrd4⟩
    rcases step_slli (regions := regions) (Prog.f_498 d4 hpcd4) hpcd4 with ⟨d5, hrd5, hpcd5, hmd5, hrdd5, hfrd5⟩
    rcases step_addi (regions := regions) (Prog.f_499 d5 hpcd5) hpcd5 with ⟨d6, hrd6, hpcd6, hmd6, hrdd6, hfrd6⟩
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
    (hpc : s.pc = pcOf 500)
    (ht0 : s.getReg .x5 = r0) (ht1 : s.getReg .x6 = r1) (ht2 : s.getReg .x7 = r2)
    (ht3 : s.getReg .x28 = qhat) (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hD1 : 1 ≤ pack2 d0 d1) (hR_lt : pack3 r0 r1 r2 < 2 ^ 31 * pack2 d0 d1)
    (hs : (sh = 0 ∧ pack2 d0 d1 < 2 ^ 32) ∨ (2 ^ 31 ≤ pack2 d0 d1 / 2 ^ sh ∧ pack2 d0 d1 / 2 ^ sh < 2 ^ 32))
    (hqhat : qhat.toNat = min (2 ^ 31 - 1) ((pack3 r0 r1 r2 / 2 ^ sh) / (pack2 d0 d1 / 2 ^ sh))) :
    ∃ s', RunsWithin regions Prog.image s s' 34 ∧
      s'.pc = pcOf 530 ∧ s'.mem = s.mem ∧
      (s'.getReg .x28).toNat = pack3 r0 r1 r2 / pack2 d0 d1 ∧
      pack3 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) = pack3 r0 r1 r2 % pack2 d0 d1 ∧
      RegsEqExcept s s' [.x5, .x6, .x7, .x12, .x28, .x29, .x30, .x31] := by
  let R := pack3 r0 r1 r2
  let D := pack2 d0 d1
  have hD_lt : D < 2 ^ 128 := pack2_lt d0 d1
  have hrad := radix31_div_step (R := R) (D := D) (s := sh) hD1 hR_lt hs
  have hqhat_lt : qhat.toNat < 2 ^ 31 := by rw [hqhat]; omega
  rcases step_mul (regions := regions) (Prog.f_500 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (qhat * d0)
  have hval_1 : s_1.getReg .x29 = w_1 := by rw [hrd_1 (by decide), ht3, hgp]
  have h_t3_1 : s_1.getReg .x28 = qhat := by rw [hfr_1 .x28 (by decide), ht3]
  have h_gp_1 : s_1.getReg .x3 = d0 := by rw [hfr_1 .x3 (by decide), hgp]
  rcases step_mulhu (regions := regions) (Prog.f_501 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (rv64_mulhu qhat d0)
  have hval_2 : s_2.getReg .x30 = w_2 := by rw [hrd_2 (by decide), h_t3_1, h_gp_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_t3_2 : s_2.getReg .x28 = qhat := by rw [hfr_2 .x28 (by decide), h_t3_1]
  have h_tp_2 : s_2.getReg .x4 = d1 := by rw [hfr_2 .x4 (by decide), hfr_1 .x4 (by decide), htp]
  rcases step_mul (regions := regions) (Prog.f_502 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (qhat * d1)
  have hval_3 : s_3.getReg .x12 = w_3 := by rw [hrd_3 (by decide), h_t3_2, h_tp_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_t3_3 : s_3.getReg .x28 = qhat := by rw [hfr_3 .x28 (by decide), h_t3_2]
  have h_tp_3 : s_3.getReg .x4 = d1 := by rw [hfr_3 .x4 (by decide), h_tp_2]
  rcases step_mulhu (regions := regions) (Prog.f_503 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (rv64_mulhu qhat d1)
  have hval_4 : s_4.getReg .x31 = w_4 := by rw [hrd_4 (by decide), h_t3_3, h_tp_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_t5_4 : s_4.getReg .x30 = w_2 := by rw [hfr_4 .x30 (by decide), hfr_3 .x30 (by decide), hval_2]
  have h_a2_4 : s_4.getReg .x12 = w_3 := by rw [hfr_4 .x12 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_504 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (w_2 + w_3)
  have hval_5 : s_5.getReg .x30 = w_5 := by rw [hrd_5 (by decide), h_t5_4, h_a2_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have h_a2_5 : s_5.getReg .x12 = w_3 := by rw [hfr_5 .x12 (by decide), h_a2_4]
  rcases step_sltu (regions := regions) (Prog.f_505 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (if BitVec.ult w_5 w_3 then 1#64 else 0#64)
  have hval_6 : s_6.getReg .x12 = w_6 := by rw [hrd_6 (by decide), hval_5, h_a2_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_t6_6 : s_6.getReg .x31 = w_4 := by rw [hfr_6 .x31 (by decide), hfr_5 .x31 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_506 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_4 + w_6)
  have hval_7 : s_7.getReg .x31 = w_7 := by rw [hrd_7 (by decide), h_t6_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_t0_7 : s_7.getReg .x5 = r0 := by rw [hfr_7 .x5 (by decide), hfr_6 .x5 (by decide), hfr_5 .x5 (by decide), hfr_4 .x5 (by decide), hfr_3 .x5 (by decide), hfr_2 .x5 (by decide), hfr_1 .x5 (by decide), ht0]
  have h_t4_7 : s_7.getReg .x29 = w_1 := by rw [hfr_7 .x29 (by decide), hfr_6 .x29 (by decide), hfr_5 .x29 (by decide), hfr_4 .x29 (by decide), hfr_3 .x29 (by decide), hfr_2 .x29 (by decide), hval_1]
  rcases step_sltu (regions := regions) (Prog.f_507 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult r0 w_1 then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x12 = w_8 := by rw [hrd_8 (by decide), h_t0_7, h_t4_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_t0_8 : s_8.getReg .x5 = r0 := by rw [hfr_8 .x5 (by decide), h_t0_7]
  have h_t4_8 : s_8.getReg .x29 = w_1 := by rw [hfr_8 .x29 (by decide), h_t4_7]
  rcases step_sub (regions := regions) (Prog.f_508 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (r0 - w_1)
  have hval_9 : s_9.getReg .x5 = w_9 := by rw [hrd_9 (by decide), h_t0_8, h_t4_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_t1_9 : s_9.getReg .x6 = r1 := by rw [hfr_9 .x6 (by decide), hfr_8 .x6 (by decide), hfr_7 .x6 (by decide), hfr_6 .x6 (by decide), hfr_5 .x6 (by decide), hfr_4 .x6 (by decide), hfr_3 .x6 (by decide), hfr_2 .x6 (by decide), hfr_1 .x6 (by decide), ht1]
  have h_t5_9 : s_9.getReg .x30 = w_5 := by rw [hfr_9 .x30 (by decide), hfr_8 .x30 (by decide), hfr_7 .x30 (by decide), hfr_6 .x30 (by decide), hval_5]
  rcases step_sub (regions := regions) (Prog.f_509 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (r1 - w_5)
  have hval_10 : s_10.getReg .x29 = w_10 := by rw [hrd_10 (by decide), h_t1_9, h_t5_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_t1_10 : s_10.getReg .x6 = r1 := by rw [hfr_10 .x6 (by decide), h_t1_9]
  have h_t5_10 : s_10.getReg .x30 = w_5 := by rw [hfr_10 .x30 (by decide), h_t5_9]
  rcases step_sltu (regions := regions) (Prog.f_510 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (if BitVec.ult r1 w_5 then 1#64 else 0#64)
  have hval_11 : s_11.getReg .x30 = w_11 := by rw [hrd_11 (by decide), h_t1_10, h_t5_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_t4_11 : s_11.getReg .x29 = w_10 := by rw [hfr_11 .x29 (by decide), hval_10]
  have h_a2_11 : s_11.getReg .x12 = w_8 := by rw [hfr_11 .x12 (by decide), hfr_10 .x12 (by decide), hfr_9 .x12 (by decide), hval_8]
  rcases step_sub (regions := regions) (Prog.f_511 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (w_10 - w_8)
  have hval_12 : s_12.getReg .x6 = w_12 := by rw [hrd_12 (by decide), h_t4_11, h_a2_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have h_t4_12 : s_12.getReg .x29 = w_10 := by rw [hfr_12 .x29 (by decide), h_t4_11]
  have h_a2_12 : s_12.getReg .x12 = w_8 := by rw [hfr_12 .x12 (by decide), h_a2_11]
  rcases step_sltu (regions := regions) (Prog.f_512 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (if BitVec.ult w_10 w_8 then 1#64 else 0#64)
  have hval_13 : s_13.getReg .x12 = w_13 := by rw [hrd_13 (by decide), h_t4_12, h_a2_12]
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have h_t5_13 : s_13.getReg .x30 = w_11 := by rw [hfr_13 .x30 (by decide), hfr_12 .x30 (by decide), hval_11]
  rcases step_or (regions := regions) (Prog.f_513 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (w_11 ||| w_13)
  have hval_14 : s_14.getReg .x12 = w_14 := by rw [hrd_14 (by decide), h_t5_13, hval_13]
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have h_t2_14 : s_14.getReg .x7 = r2 := by rw [hfr_14 .x7 (by decide), hfr_13 .x7 (by decide), hfr_12 .x7 (by decide), hfr_11 .x7 (by decide), hfr_10 .x7 (by decide), hfr_9 .x7 (by decide), hfr_8 .x7 (by decide), hfr_7 .x7 (by decide), hfr_6 .x7 (by decide), hfr_5 .x7 (by decide), hfr_4 .x7 (by decide), hfr_3 .x7 (by decide), hfr_2 .x7 (by decide), hfr_1 .x7 (by decide), ht2]
  have h_t6_14 : s_14.getReg .x31 = w_7 := by rw [hfr_14 .x31 (by decide), hfr_13 .x31 (by decide), hfr_12 .x31 (by decide), hfr_11 .x31 (by decide), hfr_10 .x31 (by decide), hfr_9 .x31 (by decide), hfr_8 .x31 (by decide), hval_7]
  rcases step_sub (regions := regions) (Prog.f_514 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (r2 - w_7)
  have hval_15 : s_15.getReg .x29 = w_15 := by rw [hrd_15 (by decide), h_t2_14, h_t6_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have h_t2_15 : s_15.getReg .x7 = r2 := by rw [hfr_15 .x7 (by decide), h_t2_14]
  have h_t6_15 : s_15.getReg .x31 = w_7 := by rw [hfr_15 .x31 (by decide), h_t6_14]
  rcases step_sltu (regions := regions) (Prog.f_515 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (if BitVec.ult r2 w_7 then 1#64 else 0#64)
  have hval_16 : s_16.getReg .x30 = w_16 := by rw [hrd_16 (by decide), h_t2_15, h_t6_15]
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have h_t4_16 : s_16.getReg .x29 = w_15 := by rw [hfr_16 .x29 (by decide), hval_15]
  have h_a2_16 : s_16.getReg .x12 = w_14 := by rw [hfr_16 .x12 (by decide), hfr_15 .x12 (by decide), hval_14]
  rcases step_sub (regions := regions) (Prog.f_516 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (w_15 - w_14)
  have hval_17 : s_17.getReg .x7 = w_17 := by rw [hrd_17 (by decide), h_t4_16, h_a2_16]
  have hrun_17 := RunsWithin.thenDo hrun_16 hr_17
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have h_t4_17 : s_17.getReg .x29 = w_15 := by rw [hfr_17 .x29 (by decide), h_t4_16]
  have h_a2_17 : s_17.getReg .x12 = w_14 := by rw [hfr_17 .x12 (by decide), h_a2_16]
  rcases step_sltu (regions := regions) (Prog.f_517 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (if BitVec.ult w_15 w_14 then 1#64 else 0#64)
  have hval_18 : s_18.getReg .x12 = w_18 := by rw [hrd_18 (by decide), h_t4_17, h_a2_17]
  have hrun_18 := RunsWithin.thenDo hrun_17 hr_18
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have h_t5_18 : s_18.getReg .x30 = w_16 := by rw [hfr_18 .x30 (by decide), hfr_17 .x30 (by decide), hval_16]
  rcases step_or (regions := regions) (Prog.f_518 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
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
  · rcases step_beq_true (regions := regions) (Prog.f_519 s_19 hpc_19) hpc_19
      (by rw [hval_19, hbout, getReg_x0]) (target := 530) (by decide) with ⟨sb, hrb, hpcb, hmb, hfrb⟩
    have hbz : w_19.toNat = 0 := by rw [hbout]; rfl
    have hnotlt : ¬(R < qhat.toNat * D) := by rw [hbz] at hsub_eq; omega
    have hq_eq : qhat.toNat = R / D := by
      have h1 := hrad.2.2.1; rw [← hqhat, if_neg hnotlt] at h1; exact h1
    have hr_eq : pack3 w_9 w_12 w_17 = R % D := by
      have h2 := hrad.2.2.2; rw [← hqhat, if_neg hnotlt] at h2; rw [hbz] at hsub_eq; omega
    exact ⟨sb, RunsWithin.mono (RunsWithin.thenDo hrun_19 hrb) (by omega), hpcb, hmb.trans hmem_19,
      by rw [hfrb .x28, h_t3_19, hq_eq], by rw [hfrb .x5, hfrb .x6, hfrb .x7, h_t0_19, h_t1_19, h_t2_19, hr_eq],
      fun reg hreg => (hfrb reg).trans (hfr_mp reg hreg)⟩
  · rcases step_beq_false (regions := regions) (Prog.f_519 s_19 hpc_19) hpc_19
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
    rcases step_addi (regions := regions) (Prog.f_520 sf0 hpcsf0) hpcsf0 with ⟨s_fx_1, hr_fx_1, hpc_fx_1, hm_fx_1, hrd_fx_1, hfr_fx_1⟩
    let w_fx_1 : Word := (qhat + signExtend12 4095#12)
    have hval_fx_1 : s_fx_1.getReg .x28 = w_fx_1 := by rw [hrd_fx_1 (by decide), ht3_sf0]
    have h_fx_t0_1 : s_fx_1.getReg .x5 = w_9 := by rw [hfr_fx_1 .x5 (by decide), ht0_sf0]
    have h_fx_gp_1 : s_fx_1.getReg .x3 = d0 := by rw [hfr_fx_1 .x3 (by decide), hgp_sf0]
    rcases step_add (regions := regions) (Prog.f_521 s_fx_1 hpc_fx_1) hpc_fx_1 with ⟨s_fx_2, hr_fx_2, hpc_fx_2, hm_fx_2, hrd_fx_2, hfr_fx_2⟩
    let w_fx_2 : Word := (w_9 + d0)
    have hval_fx_2 : s_fx_2.getReg .x29 = w_fx_2 := by rw [hrd_fx_2 (by decide), h_fx_t0_1, h_fx_gp_1]
    have hrun_fx_2 := RunsWithin.thenDo hr_fx_1 hr_fx_2
    have hmem_fx_2 : s_fx_2.mem = sf0.mem := hm_fx_2.trans hm_fx_1
    have h_fx_t0_2 : s_fx_2.getReg .x5 = w_9 := by rw [hfr_fx_2 .x5 (by decide), h_fx_t0_1]
    rcases step_sltu (regions := regions) (Prog.f_522 s_fx_2 hpc_fx_2) hpc_fx_2 with ⟨s_fx_3, hr_fx_3, hpc_fx_3, hm_fx_3, hrd_fx_3, hfr_fx_3⟩
    let w_fx_3 : Word := (if BitVec.ult w_fx_2 w_9 then 1#64 else 0#64)
    have hval_fx_3 : s_fx_3.getReg .x12 = w_fx_3 := by rw [hrd_fx_3 (by decide), hval_fx_2, h_fx_t0_2]
    have hrun_fx_3 := RunsWithin.thenDo hrun_fx_2 hr_fx_3
    have hmem_fx_3 : s_fx_3.mem = sf0.mem := hm_fx_3.trans hmem_fx_2
    have h_fx_t4_3 : s_fx_3.getReg .x29 = w_fx_2 := by rw [hfr_fx_3 .x29 (by decide), hval_fx_2]
    rcases step_addi (regions := regions) (Prog.f_523 s_fx_3 hpc_fx_3) hpc_fx_3 with ⟨s_fx_4, hr_fx_4, hpc_fx_4, hm_fx_4, hrd_fx_4, hfr_fx_4⟩
    have hval_fx_4 : s_fx_4.getReg .x5 = w_fx_2 := by rw [hrd_fx_4 (by decide), h_fx_t4_3, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hrun_fx_4 := RunsWithin.thenDo hrun_fx_3 hr_fx_4
    have hmem_fx_4 : s_fx_4.mem = sf0.mem := hm_fx_4.trans hmem_fx_3
    have h_fx_t1_4 : s_fx_4.getReg .x6 = w_12 := by rw [hfr_fx_4 .x6 (by decide), hfr_fx_3 .x6 (by decide), hfr_fx_2 .x6 (by decide), hfr_fx_1 .x6 (by decide), ht1_sf0]
    have h_fx_tp_4 : s_fx_4.getReg .x4 = d1 := by rw [hfr_fx_4 .x4 (by decide), hfr_fx_3 .x4 (by decide), hfr_fx_2 .x4 (by decide), hfr_fx_1 .x4 (by decide), htp_sf0]
    rcases step_add (regions := regions) (Prog.f_524 s_fx_4 hpc_fx_4) hpc_fx_4 with ⟨s_fx_5, hr_fx_5, hpc_fx_5, hm_fx_5, hrd_fx_5, hfr_fx_5⟩
    let w_fx_5 : Word := (w_12 + d1)
    have hval_fx_5 : s_fx_5.getReg .x29 = w_fx_5 := by rw [hrd_fx_5 (by decide), h_fx_t1_4, h_fx_tp_4]
    have hrun_fx_5 := RunsWithin.thenDo hrun_fx_4 hr_fx_5
    have hmem_fx_5 : s_fx_5.mem = sf0.mem := hm_fx_5.trans hmem_fx_4
    have h_fx_t1_5 : s_fx_5.getReg .x6 = w_12 := by rw [hfr_fx_5 .x6 (by decide), h_fx_t1_4]
    rcases step_sltu (regions := regions) (Prog.f_525 s_fx_5 hpc_fx_5) hpc_fx_5 with ⟨s_fx_6, hr_fx_6, hpc_fx_6, hm_fx_6, hrd_fx_6, hfr_fx_6⟩
    let w_fx_6 : Word := (if BitVec.ult w_fx_5 w_12 then 1#64 else 0#64)
    have hval_fx_6 : s_fx_6.getReg .x30 = w_fx_6 := by rw [hrd_fx_6 (by decide), hval_fx_5, h_fx_t1_5]
    have hrun_fx_6 := RunsWithin.thenDo hrun_fx_5 hr_fx_6
    have hmem_fx_6 : s_fx_6.mem = sf0.mem := hm_fx_6.trans hmem_fx_5
    have h_fx_t4_6 : s_fx_6.getReg .x29 = w_fx_5 := by rw [hfr_fx_6 .x29 (by decide), hval_fx_5]
    have h_fx_a2_6 : s_fx_6.getReg .x12 = w_fx_3 := by rw [hfr_fx_6 .x12 (by decide), hfr_fx_5 .x12 (by decide), hfr_fx_4 .x12 (by decide), hval_fx_3]
    rcases step_add (regions := regions) (Prog.f_526 s_fx_6 hpc_fx_6) hpc_fx_6 with ⟨s_fx_7, hr_fx_7, hpc_fx_7, hm_fx_7, hrd_fx_7, hfr_fx_7⟩
    let w_fx_7 : Word := (w_fx_5 + w_fx_3)
    have hval_fx_7 : s_fx_7.getReg .x6 = w_fx_7 := by rw [hrd_fx_7 (by decide), h_fx_t4_6, h_fx_a2_6]
    have hrun_fx_7 := RunsWithin.thenDo hrun_fx_6 hr_fx_7
    have hmem_fx_7 : s_fx_7.mem = sf0.mem := hm_fx_7.trans hmem_fx_6
    have h_fx_t4_7 : s_fx_7.getReg .x29 = w_fx_5 := by rw [hfr_fx_7 .x29 (by decide), h_fx_t4_6]
    rcases step_sltu (regions := regions) (Prog.f_527 s_fx_7 hpc_fx_7) hpc_fx_7 with ⟨s_fx_8, hr_fx_8, hpc_fx_8, hm_fx_8, hrd_fx_8, hfr_fx_8⟩
    let w_fx_8 : Word := (if BitVec.ult w_fx_7 w_fx_5 then 1#64 else 0#64)
    have hval_fx_8 : s_fx_8.getReg .x12 = w_fx_8 := by rw [hrd_fx_8 (by decide), hval_fx_7, h_fx_t4_7]
    have hrun_fx_8 := RunsWithin.thenDo hrun_fx_7 hr_fx_8
    have hmem_fx_8 : s_fx_8.mem = sf0.mem := hm_fx_8.trans hmem_fx_7
    have h_fx_t2_8 : s_fx_8.getReg .x7 = w_17 := by rw [hfr_fx_8 .x7 (by decide), hfr_fx_7 .x7 (by decide), hfr_fx_6 .x7 (by decide), hfr_fx_5 .x7 (by decide), hfr_fx_4 .x7 (by decide), hfr_fx_3 .x7 (by decide), hfr_fx_2 .x7 (by decide), hfr_fx_1 .x7 (by decide), ht2_sf0]
    have h_fx_t5_8 : s_fx_8.getReg .x30 = w_fx_6 := by rw [hfr_fx_8 .x30 (by decide), hfr_fx_7 .x30 (by decide), hval_fx_6]
    rcases step_add (regions := regions) (Prog.f_528 s_fx_8 hpc_fx_8) hpc_fx_8 with ⟨s_fx_9, hr_fx_9, hpc_fx_9, hm_fx_9, hrd_fx_9, hfr_fx_9⟩
    let w_fx_9 : Word := (w_17 + w_fx_6)
    have hval_fx_9 : s_fx_9.getReg .x7 = w_fx_9 := by rw [hrd_fx_9 (by decide), h_fx_t2_8, h_fx_t5_8]
    have hrun_fx_9 := RunsWithin.thenDo hrun_fx_8 hr_fx_9
    have hmem_fx_9 : s_fx_9.mem = sf0.mem := hm_fx_9.trans hmem_fx_8
    have h_fx_a2_9 : s_fx_9.getReg .x12 = w_fx_8 := by rw [hfr_fx_9 .x12 (by decide), hval_fx_8]
    rcases step_add (regions := regions) (Prog.f_529 s_fx_9 hpc_fx_9) hpc_fx_9 with ⟨s_fx_10, hr_fx_10, hpc_fx_10, hm_fx_10, hrd_fx_10, hfr_fx_10⟩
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
      s.pc = pcOf 462 →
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
        sf.pc = pcOf 533 ∧ sf.mem = s.mem ∧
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
    rcases step_or (regions := regions) (Prog.f_530 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    rcases step_addi (regions := regions) (Prog.f_531 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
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
      rcases step_bne_false (regions := regions) (Prog.f_532 s5 hpc5) hpc5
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
      rcases step_bne_true (regions := regions) (Prog.f_532 s5 hpc5) hpc5
        (by rw [hsp_5, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by decide) (by omega))
        (target := 462) (by decide) with ⟨s6, hr6, hpc6, hm6, hfr6⟩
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

theorem spec_udiv248_r31 (regions : MemoryRegions) (s : State) (n0 n1 n2 n3 d0 d1 : Word) (retIdx : Nat)
    (hpc : s.pc = pcOf 399)
    (ha3 : s.getReg .x13 = n0) (ha4 : s.getReg .x14 = n1)
    (ha5 : s.getReg .x15 = n2) (ha1 : s.getReg .x11 = n3)
    (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hN_lt : pack4 n0 n1 n2 n3 < 2 ^ 248)
    (hD1 : 1 ≤ pack2 d0 d1) :
    ∃ s', RunsWithin regions Prog.image s s' (if pack4 n0 n1 n2 n3 < 2 ^ 124 then 364 else 683) ∧
      s'.pc = pcOf retIdx ∧ s'.mem = s.mem ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        pack4 n0 n1 n2 n3 / pack2 d0 d1 ∧
      pack3 (s'.getReg .x5) (s'.getReg .x6) (s'.getReg .x7) =
        pack4 n0 n1 n2 n3 % pack2 d0 d1 ∧
      PreservesUdKeep s s' := by
  rcases spec_ud_norm regions s d0 d1 hpc hgp htp hD1 with ⟨s1, sh, hr1, hpc1, hm1, ha6_1, ha7_1, hsh96, hs, hfr1⟩
  rcases spec_ud_align regions s1 n0 n1 n2 n3 hpc1
    ((hfr1 .x13 (by decide)).trans ha3) ((hfr1 .x14 (by decide)).trans ha4)
    ((hfr1 .x15 (by decide)).trans ha5) ((hfr1 .x11 (by decide)).trans ha1) hN_lt
    with ⟨s2, m, hr2, hpc2, hm2, hm_eq, hsp2, ht0_2, ht1_2, ht2_2, hpack2, hfr2⟩
  have hm_bounds : 1 ≤ m ∧ m ≤ 8 := by rw [hm_eq]; split_ifs <;> omega
  have hN_m : pack4 n0 n1 n2 n3 < 2 ^ (31 * m) := by
    rw [hm_eq]; split_ifs with h124
    · exact h124
    · exact hN_lt
  rcases spec_ud_loop regions d0 d1 sh m hD1 hsh96 hm_bounds.2 hs m s2 0 0 (pack4 n0 n1 n2 n3)
    hm_bounds.1 le_rfl hpc2 hsp2
    ((hfr2 .x3 (by decide)).trans ((hfr1 .x3 (by decide)).trans hgp))
    ((hfr2 .x4 (by decide)).trans ((hfr1 .x4 (by decide)).trans htp))
    ((hfr2 .x16 (by decide)).trans ha6_1)
    (by rw [hfr2 .x17 (by decide)]; exact ha7_1)
    (by rw [ht0_2, ht1_2, ht2_2]; rfl) (by omega) (by simp) hN_m
    (by simpa using hpack2)
    with ⟨s3, hr3, hpc3, hm3, hpack3, hR3, hpres3⟩
  have hpres12 : PreservesUdKeep s s2 := by
    intro r hr
    have h1 : r ∉ ([.x5, .x6, .x16, .x17] : List Reg) := by
      simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have h2 : r ∉ ([.x2, .x5, .x6, .x7, .x11, .x13, .x14, .x15] : List Reg) := by
      simp only [UdKeepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hfr2 r h2, hfr1 r h1]
  have hpres_all : PreservesUdKeep s s3 := hpres12.trans hpres3
  rcases step_jalr_ret (regions := regions) (Prog.f_533 s3 hpc3) hpc3
    ((hpres_all .x1 (by decide)).trans hra) hret with ⟨sf, hrf, hpcf, hmf, hfrf⟩
  have hrun : RunsWithin regions Prog.image s sf (if pack4 n0 n1 n2 n3 < 2 ^ 124 then 364 else 683) := by
    have hr := (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hrf)
    by_cases h124 : pack4 n0 n1 n2 n3 < 2 ^ 124
    · simp only [if_pos h124] at hm_eq hr ⊢; rw [hm_eq] at hr; exact RunsWithin.mono hr (by omega)
    · simp only [if_neg h124] at hm_eq hr ⊢; rw [hm_eq] at hr; exact RunsWithin.mono hr (by omega)
  exact ⟨sf, hrun, hpcf, hmf.trans (hm3.trans (hm2.trans hm1)),
    by rw [hfrf .x13, hfrf .x14, hfrf .x15, hfrf .x11, hpack3]; simp,
    by rw [hfrf .x5, hfrf .x6, hfrf .x7, hR3]; simp,
    hpres_all.of_all hfrf⟩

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
    (hpc : s.pc = pcOf 546)
    (ha3 : s.getReg .x13 = w0) (ha4 : s.getReg .x14 = w1)
    (ha5 : s.getReg .x15 = w2) (ha1 : s.getReg .x11 = w3) :
    ∃ s', RunsWithin regions Prog.image s s' 11 ∧
      s'.pc = pcOf 557 ∧ s'.mem = s.mem ∧
      BitVec.ofNat 256 (pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11)) =
        -(BitVec.ofNat 256 (pack4 w0 w1 w2 w3)) ∧
      RegsEqExcept s s' [.x5, .x11, .x13, .x14, .x15] := by
  rcases step_xori (regions := regions) (Prog.f_546 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (w0 ^^^ signExtend12 4095#12)
  have hval_1 : s_1.getReg .x13 = w_1 := by rw [hrd_1 (by decide), ha3]
  have h_a4_1 : s_1.getReg .x14 = w1 := by rw [hfr_1 .x14 (by decide), ha4]
  rcases step_xori (regions := regions) (Prog.f_547 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (w1 ^^^ signExtend12 4095#12)
  have hval_2 : s_2.getReg .x14 = w_2 := by rw [hrd_2 (by decide), h_a4_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_a5_2 : s_2.getReg .x15 = w2 := by rw [hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_xori (regions := regions) (Prog.f_548 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w2 ^^^ signExtend12 4095#12)
  have hval_3 : s_3.getReg .x15 = w_3 := by rw [hrd_3 (by decide), h_a5_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a1_3 : s_3.getReg .x11 = w3 := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_xori (regions := regions) (Prog.f_549 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (w3 ^^^ signExtend12 4095#12)
  have hval_4 : s_4.getReg .x11 = w_4 := by rw [hrd_4 (by decide), h_a1_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_a3_4 : s_4.getReg .x13 = w_1 := by rw [hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hval_1]
  rcases step_addi (regions := regions) (Prog.f_550 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (w_1 + signExtend12 1#12)
  have hval_5 : s_5.getReg .x13 = w_5 := by rw [hrd_5 (by decide), h_a3_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  rcases step_sltiu (regions := regions) (Prog.f_551 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (if BitVec.ult w_5 (signExtend12 1#12) then 1#64 else 0#64)
  have hval_6 : s_6.getReg .x5 = w_6 := by rw [hrd_6 (by decide), hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_a4_6 : s_6.getReg .x14 = w_2 := by rw [hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hval_2]
  rcases step_add (regions := regions) (Prog.f_552 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_2 + w_6)
  have hval_7 : s_7.getReg .x14 = w_7 := by rw [hrd_7 (by decide), h_a4_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_t0_7 : s_7.getReg .x5 = w_6 := by rw [hfr_7 .x5 (by decide), hval_6]
  rcases step_sltu (regions := regions) (Prog.f_553 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult w_7 w_6 then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x5 = w_8 := by rw [hrd_8 (by decide), hval_7, h_t0_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_a5_8 : s_8.getReg .x15 = w_3 := by rw [hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_554 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_3 + w_8)
  have hval_9 : s_9.getReg .x15 = w_9 := by rw [hrd_9 (by decide), h_a5_8, hval_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_t0_9 : s_9.getReg .x5 = w_8 := by rw [hfr_9 .x5 (by decide), hval_8]
  rcases step_sltu (regions := regions) (Prog.f_555 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (if BitVec.ult w_9 w_8 then 1#64 else 0#64)
  have hval_10 : s_10.getReg .x5 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t0_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_a1_10 : s_10.getReg .x11 = w_4 := by rw [hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_556 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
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
    (hpc : s.pc = pcOf 584)
    (ha3 : s.getReg .x13 = w0) (ha4 : s.getReg .x14 = w1)
    (ha5 : s.getReg .x15 = w2) (ha1 : s.getReg .x11 = w3) :
    ∃ s', RunsWithin regions Prog.image s s' 11 ∧
      s'.pc = pcOf 595 ∧ s'.mem = s.mem ∧
      BitVec.ofNat 256 (pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11)) =
        -(BitVec.ofNat 256 (pack4 w0 w1 w2 w3)) ∧
      RegsEqExcept s s' [.x6, .x11, .x13, .x14, .x15] := by
  rcases step_xori (regions := regions) (Prog.f_584 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (w0 ^^^ signExtend12 4095#12)
  have hval_1 : s_1.getReg .x13 = w_1 := by rw [hrd_1 (by decide), ha3]
  have h_a4_1 : s_1.getReg .x14 = w1 := by rw [hfr_1 .x14 (by decide), ha4]
  rcases step_xori (regions := regions) (Prog.f_585 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (w1 ^^^ signExtend12 4095#12)
  have hval_2 : s_2.getReg .x14 = w_2 := by rw [hrd_2 (by decide), h_a4_1]
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_a5_2 : s_2.getReg .x15 = w2 := by rw [hfr_2 .x15 (by decide), hfr_1 .x15 (by decide), ha5]
  rcases step_xori (regions := regions) (Prog.f_586 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w2 ^^^ signExtend12 4095#12)
  have hval_3 : s_3.getReg .x15 = w_3 := by rw [hrd_3 (by decide), h_a5_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a1_3 : s_3.getReg .x11 = w3 := by rw [hfr_3 .x11 (by decide), hfr_2 .x11 (by decide), hfr_1 .x11 (by decide), ha1]
  rcases step_xori (regions := regions) (Prog.f_587 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (w3 ^^^ signExtend12 4095#12)
  have hval_4 : s_4.getReg .x11 = w_4 := by rw [hrd_4 (by decide), h_a1_3]
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_a3_4 : s_4.getReg .x13 = w_1 := by rw [hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hval_1]
  rcases step_addi (regions := regions) (Prog.f_588 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (w_1 + signExtend12 1#12)
  have hval_5 : s_5.getReg .x13 = w_5 := by rw [hrd_5 (by decide), h_a3_4]
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  rcases step_sltiu (regions := regions) (Prog.f_589 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (if BitVec.ult w_5 (signExtend12 1#12) then 1#64 else 0#64)
  have hval_6 : s_6.getReg .x6 = w_6 := by rw [hrd_6 (by decide), hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_a4_6 : s_6.getReg .x14 = w_2 := by rw [hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hval_2]
  rcases step_add (regions := regions) (Prog.f_590 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (w_2 + w_6)
  have hval_7 : s_7.getReg .x14 = w_7 := by rw [hrd_7 (by decide), h_a4_6, hval_6]
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_t1_7 : s_7.getReg .x6 = w_6 := by rw [hfr_7 .x6 (by decide), hval_6]
  rcases step_sltu (regions := regions) (Prog.f_591 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (if BitVec.ult w_7 w_6 then 1#64 else 0#64)
  have hval_8 : s_8.getReg .x6 = w_8 := by rw [hrd_8 (by decide), hval_7, h_t1_7]
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_a5_8 : s_8.getReg .x15 = w_3 := by rw [hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hfr_6 .x15 (by decide), hfr_5 .x15 (by decide), hfr_4 .x15 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_592 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_3 + w_8)
  have hval_9 : s_9.getReg .x15 = w_9 := by rw [hrd_9 (by decide), h_a5_8, hval_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_t1_9 : s_9.getReg .x6 = w_8 := by rw [hfr_9 .x6 (by decide), hval_8]
  rcases step_sltu (regions := regions) (Prog.f_593 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (if BitVec.ult w_9 w_8 then 1#64 else 0#64)
  have hval_10 : s_10.getReg .x6 = w_10 := by rw [hrd_10 (by decide), hval_9, h_t1_9]
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_a1_10 : s_10.getReg .x11 = w_4 := by rw [hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hval_4]
  rcases step_add (regions := regions) (Prog.f_594 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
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
    (hpc : s.pc = pcOf 558)
    (ha3 : s.getReg .x13 = n0) (ha4 : s.getReg .x14 = n1)
    (ha5 : s.getReg .x15 = n2) (ha1 : s.getReg .x11 = n3)
    (hgp : s.getReg .x3 = d0) (htp : s.getReg .x4 = d1)
    (hN_bound : 2 * pack4 n0 n1 n2 n3 + pack2 d0 d1 < 2 ^ 256)
    (hD_bound : pack2 d0 d1 < 2 ^ 127) :
    ∃ s', RunsWithin regions Prog.image s s' 24 ∧
      s'.pc = pcOf 582 ∧ s'.mem = s.mem ∧
      pack4 (s'.getReg .x13) (s'.getReg .x14) (s'.getReg .x15) (s'.getReg .x11) =
        2 * pack4 n0 n1 n2 n3 + pack2 d0 d1 ∧
      pack2 (s'.getReg .x3) (s'.getReg .x4) = 2 * pack2 d0 d1 ∧
      RegsEqExcept s s' [.x3, .x4, .x5, .x6, .x7, .x11, .x13, .x14, .x15] := by
  rcases step_slli (regions := regions) (Prog.f_558 s hpc) hpc with ⟨s_1, hr_1, hpc_1, hm_1, hrd_1, hfr_1⟩
  let w_1 : Word := (n3 <<< 1)
  have hval_1 : s_1.getReg .x11 = w_1 := by rw [hrd_1 (by decide), ha1]; rfl
  have h_a5_1 : s_1.getReg .x15 = n2 := by rw [hfr_1 .x15 (by decide), ha5]
  rcases step_srli (regions := regions) (Prog.f_559 s_1 hpc_1) hpc_1 with ⟨s_2, hr_2, hpc_2, hm_2, hrd_2, hfr_2⟩
  let w_2 : Word := (n2 >>> 63)
  have hval_2 : s_2.getReg .x5 = w_2 := by rw [hrd_2 (by decide), h_a5_1]; rfl
  have hrun_2 := RunsWithin.thenDo hr_1 hr_2
  have hmem_2 : s_2.mem = s.mem := hm_2.trans hm_1
  have h_a1_2 : s_2.getReg .x11 = w_1 := by rw [hfr_2 .x11 (by decide), hval_1]
  rcases step_or (regions := regions) (Prog.f_560 s_2 hpc_2) hpc_2 with ⟨s_3, hr_3, hpc_3, hm_3, hrd_3, hfr_3⟩
  let w_3 : Word := (w_1 ||| w_2)
  have hval_3 : s_3.getReg .x11 = w_3 := by rw [hrd_3 (by decide), h_a1_2, hval_2]
  have hrun_3 := RunsWithin.thenDo hrun_2 hr_3
  have hmem_3 : s_3.mem = s.mem := hm_3.trans hmem_2
  have h_a5_3 : s_3.getReg .x15 = n2 := by rw [hfr_3 .x15 (by decide), hfr_2 .x15 (by decide), h_a5_1]
  rcases step_slli (regions := regions) (Prog.f_561 s_3 hpc_3) hpc_3 with ⟨s_4, hr_4, hpc_4, hm_4, hrd_4, hfr_4⟩
  let w_4 : Word := (n2 <<< 1)
  have hval_4 : s_4.getReg .x15 = w_4 := by rw [hrd_4 (by decide), h_a5_3]; rfl
  have hrun_4 := RunsWithin.thenDo hrun_3 hr_4
  have hmem_4 : s_4.mem = s.mem := hm_4.trans hmem_3
  have h_a4_4 : s_4.getReg .x14 = n1 := by rw [hfr_4 .x14 (by decide), hfr_3 .x14 (by decide), hfr_2 .x14 (by decide), hfr_1 .x14 (by decide), ha4]
  rcases step_srli (regions := regions) (Prog.f_562 s_4 hpc_4) hpc_4 with ⟨s_5, hr_5, hpc_5, hm_5, hrd_5, hfr_5⟩
  let w_5 : Word := (n1 >>> 63)
  have hval_5 : s_5.getReg .x5 = w_5 := by rw [hrd_5 (by decide), h_a4_4]; rfl
  have hrun_5 := RunsWithin.thenDo hrun_4 hr_5
  have hmem_5 : s_5.mem = s.mem := hm_5.trans hmem_4
  have h_a5_5 : s_5.getReg .x15 = w_4 := by rw [hfr_5 .x15 (by decide), hval_4]
  rcases step_or (regions := regions) (Prog.f_563 s_5 hpc_5) hpc_5 with ⟨s_6, hr_6, hpc_6, hm_6, hrd_6, hfr_6⟩
  let w_6 : Word := (w_4 ||| w_5)
  have hval_6 : s_6.getReg .x15 = w_6 := by rw [hrd_6 (by decide), h_a5_5, hval_5]
  have hrun_6 := RunsWithin.thenDo hrun_5 hr_6
  have hmem_6 : s_6.mem = s.mem := hm_6.trans hmem_5
  have h_a4_6 : s_6.getReg .x14 = n1 := by rw [hfr_6 .x14 (by decide), hfr_5 .x14 (by decide), h_a4_4]
  rcases step_slli (regions := regions) (Prog.f_564 s_6 hpc_6) hpc_6 with ⟨s_7, hr_7, hpc_7, hm_7, hrd_7, hfr_7⟩
  let w_7 : Word := (n1 <<< 1)
  have hval_7 : s_7.getReg .x14 = w_7 := by rw [hrd_7 (by decide), h_a4_6]; rfl
  have hrun_7 := RunsWithin.thenDo hrun_6 hr_7
  have hmem_7 : s_7.mem = s.mem := hm_7.trans hmem_6
  have h_a3_7 : s_7.getReg .x13 = n0 := by rw [hfr_7 .x13 (by decide), hfr_6 .x13 (by decide), hfr_5 .x13 (by decide), hfr_4 .x13 (by decide), hfr_3 .x13 (by decide), hfr_2 .x13 (by decide), hfr_1 .x13 (by decide), ha3]
  rcases step_srli (regions := regions) (Prog.f_565 s_7 hpc_7) hpc_7 with ⟨s_8, hr_8, hpc_8, hm_8, hrd_8, hfr_8⟩
  let w_8 : Word := (n0 >>> 63)
  have hval_8 : s_8.getReg .x5 = w_8 := by rw [hrd_8 (by decide), h_a3_7]; rfl
  have hrun_8 := RunsWithin.thenDo hrun_7 hr_8
  have hmem_8 : s_8.mem = s.mem := hm_8.trans hmem_7
  have h_a4_8 : s_8.getReg .x14 = w_7 := by rw [hfr_8 .x14 (by decide), hval_7]
  rcases step_or (regions := regions) (Prog.f_566 s_8 hpc_8) hpc_8 with ⟨s_9, hr_9, hpc_9, hm_9, hrd_9, hfr_9⟩
  let w_9 : Word := (w_7 ||| w_8)
  have hval_9 : s_9.getReg .x14 = w_9 := by rw [hrd_9 (by decide), h_a4_8, hval_8]
  have hrun_9 := RunsWithin.thenDo hrun_8 hr_9
  have hmem_9 : s_9.mem = s.mem := hm_9.trans hmem_8
  have h_a3_9 : s_9.getReg .x13 = n0 := by rw [hfr_9 .x13 (by decide), hfr_8 .x13 (by decide), h_a3_7]
  rcases step_slli (regions := regions) (Prog.f_567 s_9 hpc_9) hpc_9 with ⟨s_10, hr_10, hpc_10, hm_10, hrd_10, hfr_10⟩
  let w_10 : Word := (n0 <<< 1)
  have hval_10 : s_10.getReg .x13 = w_10 := by rw [hrd_10 (by decide), h_a3_9]; rfl
  have hrun_10 := RunsWithin.thenDo hrun_9 hr_10
  have hmem_10 : s_10.mem = s.mem := hm_10.trans hmem_9
  have h_gp_10 : s_10.getReg .x3 = d0 := by rw [hfr_10 .x3 (by decide), hfr_9 .x3 (by decide), hfr_8 .x3 (by decide), hfr_7 .x3 (by decide), hfr_6 .x3 (by decide), hfr_5 .x3 (by decide), hfr_4 .x3 (by decide), hfr_3 .x3 (by decide), hfr_2 .x3 (by decide), hfr_1 .x3 (by decide), hgp]
  rcases step_add (regions := regions) (Prog.f_568 s_10 hpc_10) hpc_10 with ⟨s_11, hr_11, hpc_11, hm_11, hrd_11, hfr_11⟩
  let w_11 : Word := (w_10 + d0)
  have hval_11 : s_11.getReg .x13 = w_11 := by rw [hrd_11 (by decide), hval_10, h_gp_10]
  have hrun_11 := RunsWithin.thenDo hrun_10 hr_11
  have hmem_11 : s_11.mem = s.mem := hm_11.trans hmem_10
  have h_gp_11 : s_11.getReg .x3 = d0 := by rw [hfr_11 .x3 (by decide), h_gp_10]
  rcases step_sltu (regions := regions) (Prog.f_569 s_11 hpc_11) hpc_11 with ⟨s_12, hr_12, hpc_12, hm_12, hrd_12, hfr_12⟩
  let w_12 : Word := (if BitVec.ult w_11 d0 then 1#64 else 0#64)
  have hval_12 : s_12.getReg .x5 = w_12 := by rw [hrd_12 (by decide), hval_11, h_gp_11]
  have hrun_12 := RunsWithin.thenDo hrun_11 hr_12
  have hmem_12 : s_12.mem = s.mem := hm_12.trans hmem_11
  have h_a4_12 : s_12.getReg .x14 = w_9 := by rw [hfr_12 .x14 (by decide), hfr_11 .x14 (by decide), hfr_10 .x14 (by decide), hval_9]
  have h_tp_12 : s_12.getReg .x4 = d1 := by rw [hfr_12 .x4 (by decide), hfr_11 .x4 (by decide), hfr_10 .x4 (by decide), hfr_9 .x4 (by decide), hfr_8 .x4 (by decide), hfr_7 .x4 (by decide), hfr_6 .x4 (by decide), hfr_5 .x4 (by decide), hfr_4 .x4 (by decide), hfr_3 .x4 (by decide), hfr_2 .x4 (by decide), hfr_1 .x4 (by decide), htp]
  rcases step_add (regions := regions) (Prog.f_570 s_12 hpc_12) hpc_12 with ⟨s_13, hr_13, hpc_13, hm_13, hrd_13, hfr_13⟩
  let w_13 : Word := (w_9 + d1)
  have hval_13 : s_13.getReg .x6 = w_13 := by rw [hrd_13 (by decide), h_a4_12, h_tp_12]
  have hrun_13 := RunsWithin.thenDo hrun_12 hr_13
  have hmem_13 : s_13.mem = s.mem := hm_13.trans hmem_12
  have h_a4_13 : s_13.getReg .x14 = w_9 := by rw [hfr_13 .x14 (by decide), h_a4_12]
  rcases step_sltu (regions := regions) (Prog.f_571 s_13 hpc_13) hpc_13 with ⟨s_14, hr_14, hpc_14, hm_14, hrd_14, hfr_14⟩
  let w_14 : Word := (if BitVec.ult w_13 w_9 then 1#64 else 0#64)
  have hval_14 : s_14.getReg .x7 = w_14 := by rw [hrd_14 (by decide), hval_13, h_a4_13]
  have hrun_14 := RunsWithin.thenDo hrun_13 hr_14
  have hmem_14 : s_14.mem = s.mem := hm_14.trans hmem_13
  have h_t1_14 : s_14.getReg .x6 = w_13 := by rw [hfr_14 .x6 (by decide), hval_13]
  have h_t0_14 : s_14.getReg .x5 = w_12 := by rw [hfr_14 .x5 (by decide), hfr_13 .x5 (by decide), hval_12]
  rcases step_add (regions := regions) (Prog.f_572 s_14 hpc_14) hpc_14 with ⟨s_15, hr_15, hpc_15, hm_15, hrd_15, hfr_15⟩
  let w_15 : Word := (w_13 + w_12)
  have hval_15 : s_15.getReg .x14 = w_15 := by rw [hrd_15 (by decide), h_t1_14, h_t0_14]
  have hrun_15 := RunsWithin.thenDo hrun_14 hr_15
  have hmem_15 : s_15.mem = s.mem := hm_15.trans hmem_14
  have h_t1_15 : s_15.getReg .x6 = w_13 := by rw [hfr_15 .x6 (by decide), h_t1_14]
  rcases step_sltu (regions := regions) (Prog.f_573 s_15 hpc_15) hpc_15 with ⟨s_16, hr_16, hpc_16, hm_16, hrd_16, hfr_16⟩
  let w_16 : Word := (if BitVec.ult w_15 w_13 then 1#64 else 0#64)
  have hval_16 : s_16.getReg .x5 = w_16 := by rw [hrd_16 (by decide), hval_15, h_t1_15]
  have hrun_16 := RunsWithin.thenDo hrun_15 hr_16
  have hmem_16 : s_16.mem = s.mem := hm_16.trans hmem_15
  have h_t2_16 : s_16.getReg .x7 = w_14 := by rw [hfr_16 .x7 (by decide), hfr_15 .x7 (by decide), hval_14]
  rcases step_add (regions := regions) (Prog.f_574 s_16 hpc_16) hpc_16 with ⟨s_17, hr_17, hpc_17, hm_17, hrd_17, hfr_17⟩
  let w_17 : Word := (w_16 + w_14)
  have hval_17 : s_17.getReg .x5 = w_17 := by rw [hrd_17 (by decide), hval_16, h_t2_16]
  have hrun_17 := RunsWithin.thenDo hrun_16 hr_17
  have hmem_17 : s_17.mem = s.mem := hm_17.trans hmem_16
  have h_a5_17 : s_17.getReg .x15 = w_6 := by rw [hfr_17 .x15 (by decide), hfr_16 .x15 (by decide), hfr_15 .x15 (by decide), hfr_14 .x15 (by decide), hfr_13 .x15 (by decide), hfr_12 .x15 (by decide), hfr_11 .x15 (by decide), hfr_10 .x15 (by decide), hfr_9 .x15 (by decide), hfr_8 .x15 (by decide), hfr_7 .x15 (by decide), hval_6]
  rcases step_add (regions := regions) (Prog.f_575 s_17 hpc_17) hpc_17 with ⟨s_18, hr_18, hpc_18, hm_18, hrd_18, hfr_18⟩
  let w_18 : Word := (w_6 + w_17)
  have hval_18 : s_18.getReg .x15 = w_18 := by rw [hrd_18 (by decide), h_a5_17, hval_17]
  have hrun_18 := RunsWithin.thenDo hrun_17 hr_18
  have hmem_18 : s_18.mem = s.mem := hm_18.trans hmem_17
  have h_t0_18 : s_18.getReg .x5 = w_17 := by rw [hfr_18 .x5 (by decide), hval_17]
  rcases step_sltu (regions := regions) (Prog.f_576 s_18 hpc_18) hpc_18 with ⟨s_19, hr_19, hpc_19, hm_19, hrd_19, hfr_19⟩
  let w_19 : Word := (if BitVec.ult w_18 w_17 then 1#64 else 0#64)
  have hval_19 : s_19.getReg .x5 = w_19 := by rw [hrd_19 (by decide), hval_18, h_t0_18]
  have hrun_19 := RunsWithin.thenDo hrun_18 hr_19
  have hmem_19 : s_19.mem = s.mem := hm_19.trans hmem_18
  have h_a1_19 : s_19.getReg .x11 = w_3 := by rw [hfr_19 .x11 (by decide), hfr_18 .x11 (by decide), hfr_17 .x11 (by decide), hfr_16 .x11 (by decide), hfr_15 .x11 (by decide), hfr_14 .x11 (by decide), hfr_13 .x11 (by decide), hfr_12 .x11 (by decide), hfr_11 .x11 (by decide), hfr_10 .x11 (by decide), hfr_9 .x11 (by decide), hfr_8 .x11 (by decide), hfr_7 .x11 (by decide), hfr_6 .x11 (by decide), hfr_5 .x11 (by decide), hfr_4 .x11 (by decide), hval_3]
  rcases step_add (regions := regions) (Prog.f_577 s_19 hpc_19) hpc_19 with ⟨s_20, hr_20, hpc_20, hm_20, hrd_20, hfr_20⟩
  let w_20 : Word := (w_3 + w_19)
  have hval_20 : s_20.getReg .x11 = w_20 := by rw [hrd_20 (by decide), h_a1_19, hval_19]
  have hrun_20 := RunsWithin.thenDo hrun_19 hr_20
  have hmem_20 : s_20.mem = s.mem := hm_20.trans hmem_19
  have h_tp_20 : s_20.getReg .x4 = d1 := by rw [hfr_20 .x4 (by decide), hfr_19 .x4 (by decide), hfr_18 .x4 (by decide), hfr_17 .x4 (by decide), hfr_16 .x4 (by decide), hfr_15 .x4 (by decide), hfr_14 .x4 (by decide), hfr_13 .x4 (by decide), h_tp_12]
  rcases step_slli (regions := regions) (Prog.f_578 s_20 hpc_20) hpc_20 with ⟨s_21, hr_21, hpc_21, hm_21, hrd_21, hfr_21⟩
  let w_21 : Word := (d1 <<< 1)
  have hval_21 : s_21.getReg .x4 = w_21 := by rw [hrd_21 (by decide), h_tp_20]; rfl
  have hrun_21 := RunsWithin.thenDo hrun_20 hr_21
  have hmem_21 : s_21.mem = s.mem := hm_21.trans hmem_20
  have h_gp_21 : s_21.getReg .x3 = d0 := by rw [hfr_21 .x3 (by decide), hfr_20 .x3 (by decide), hfr_19 .x3 (by decide), hfr_18 .x3 (by decide), hfr_17 .x3 (by decide), hfr_16 .x3 (by decide), hfr_15 .x3 (by decide), hfr_14 .x3 (by decide), hfr_13 .x3 (by decide), hfr_12 .x3 (by decide), h_gp_11]
  rcases step_srli (regions := regions) (Prog.f_579 s_21 hpc_21) hpc_21 with ⟨s_22, hr_22, hpc_22, hm_22, hrd_22, hfr_22⟩
  let w_22 : Word := (d0 >>> 63)
  have hval_22 : s_22.getReg .x5 = w_22 := by rw [hrd_22 (by decide), h_gp_21]; rfl
  have hrun_22 := RunsWithin.thenDo hrun_21 hr_22
  have hmem_22 : s_22.mem = s.mem := hm_22.trans hmem_21
  have h_tp_22 : s_22.getReg .x4 = w_21 := by rw [hfr_22 .x4 (by decide), hval_21]
  rcases step_or (regions := regions) (Prog.f_580 s_22 hpc_22) hpc_22 with ⟨s_23, hr_23, hpc_23, hm_23, hrd_23, hfr_23⟩
  let w_23 : Word := (w_21 ||| w_22)
  have hval_23 : s_23.getReg .x4 = w_23 := by rw [hrd_23 (by decide), h_tp_22, hval_22]
  have hrun_23 := RunsWithin.thenDo hrun_22 hr_23
  have hmem_23 : s_23.mem = s.mem := hm_23.trans hmem_22
  have h_gp_23 : s_23.getReg .x3 = d0 := by rw [hfr_23 .x3 (by decide), hfr_22 .x3 (by decide), h_gp_21]
  rcases step_slli (regions := regions) (Prog.f_581 s_23 hpc_23) hpc_23 with ⟨s_24, hr_24, hpc_24, hm_24, hrd_24, hfr_24⟩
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
    (hpc : s.pc = pcOf 537)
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
    ∃ s', RunsWithin regions Prog.image s s' ((if N_eff < 2 ^ 124 then 364 else 683) + (if isRound then 68 else 44)) ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = q_val ∧
      s'.getReg .x10 = BitVec.ofInt 64 q_val ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesS09 s s' := by
  intro q_val N_eff
  have hdst_lt := hdst.hlt
  let x0 := s.getMem (BitVec.ofNat 64 x)
  let x1 := s.getMem (BitVec.ofNat 64 (x + 8))
  let x2 := s.getMem (BitVec.ofNat 64 (x + 16))
  let x3 := s.getMem (BitVec.ofNat 64 (x + 24))
  let y0 := s.getMem (BitVec.ofNat 64 y)
  let y1 := s.getMem (BitVec.ofNat 64 (y + 8))
  rcases step_addi (regions := regions) (Prog.f_537 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ha1_1 : s1.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr1 .x11 (by decide), ha1]
  rcases step_ld (Prog.f_538 s1 hpc1) hpc1 (by rw [ha1_1, bv64_add_zero]; exact hx.acc0.1) (by rw [ha1_1, bv64_add_zero]; exact hx.acc0.2 false) with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ha1_2 : s2.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr2 .x11 (by decide), ha1_1]
  rcases step_ld (Prog.f_539 s2 hpc2) hpc2 (by rw [ha1_2, bv64_add_off x 8 _ rfl]; exact hx.acc8.1) (by rw [ha1_2, bv64_add_off x 8 _ rfl]; exact hx.acc8.2 false) with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ha1_3 : s3.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr3 .x11 (by decide), ha1_2]
  rcases step_ld (Prog.f_540 s3 hpc3) hpc3 (by rw [ha1_3, bv64_add_off x 16 _ rfl]; exact hx.acc16.1) (by rw [ha1_3, bv64_add_off x 16 _ rfl]; exact hx.acc16.2 false) with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ha1_4 : s4.getReg .x11 = BitVec.ofNat 64 x := by rw [hfr4 .x11 (by decide), ha1_3]
  rcases step_ld (Prog.f_541 s4 hpc4) hpc4 (by rw [ha1_4, bv64_add_off x 24 _ rfl]; exact hx.acc24.1) (by rw [ha1_4, bv64_add_off x 24 _ rfl]; exact hx.acc24.2 false) with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
  have ha2_5 : s5.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr5 .x12 (by decide), hfr4 .x12 (by decide), hfr3 .x12 (by decide), hfr2 .x12 (by decide), hfr1 .x12 (by decide), ha2]
  rcases step_ld (Prog.f_542 s5 hpc5) hpc5 (by rw [ha2_5, bv64_add_zero]; exact hy.acc0.1) (by rw [ha2_5, bv64_add_zero]; exact hy.acc0.2 false) with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have ha2_6 : s6.getReg .x12 = BitVec.ofNat 64 y := by rw [hfr6 .x12 (by decide), ha2_5]
  rcases step_ld (Prog.f_543 s6 hpc6) hpc6 (by rw [ha2_6, bv64_add_off y 8 _ rfl]; exact hy.acc8.1) (by rw [ha2_6, bv64_add_off y 8 _ rfl]; exact hy.acc8.2 false) with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  rcases step_slt (regions := regions) (Prog.f_544 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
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
      sa.pc = pcOf 557 ∧ sa.mem = s.mem ∧
      pack4 (sa.getReg .x13) (sa.getReg .x14) (sa.getReg .x15) (sa.getReg .x11) = (read256Int s x).natAbs ∧
      sa.getReg .x3 = y0 ∧ sa.getReg .x4 = y1 ∧
      sa.getReg .x10 = BitVec.ofNat 64 dst ∧
      sa.getReg .x26 = (if read256Int s x < 0 then 1#64 else 0#64) ∧
      sa.getReg .x27 = pcOf retIdx ∧
      sa.getReg .x31 = (if isRound then 1#64 else 0#64) ∧
      PreservesS09 s sa := by
    have hx_abs_lt : (read256Int s x).natAbs < 2 ^ 248 := by cases isRound <;> simp only [Bool.false_eq_true, ↓reduceIte] at hN_bound <;> omega
    by_cases hneg : read256Int s x < 0
    · rcases step_beq_false (regions := regions) (Prog.f_545 s8 hpc8) hpc8 (by rw [hs10_8, if_pos hneg, getReg_x0]; decide) with ⟨sa0, hra0, hpca0, hma0, hfra0⟩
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
    · rcases step_beq_true (regions := regions) (Prog.f_545 s8 hpc8) hpc8 (by rw [hs10_8, if_neg hneg, getReg_x0]) (target := 557) (by decide) with ⟨sa1, hra1, hpca1, hma1, hfra1⟩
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
      sc.pc = pcOf 582 ∧ sc.mem = s.mem ∧
      pack4 (sc.getReg .x13) (sc.getReg .x14) (sc.getReg .x15) (sc.getReg .x11) = N_eff ∧
      pack2 (sc.getReg .x3) (sc.getReg .x4) = (if isRound then 2 * (read256Int s y).toNat else (read256Int s y).toNat) ∧
      sc.getReg .x10 = BitVec.ofNat 64 dst ∧
      sc.getReg .x26 = (if read256Int s x < 0 then 1#64 else 0#64) ∧
      sc.getReg .x27 = pcOf retIdx ∧
      PreservesS09 s sc := by
    cases isRound with
    | false =>
      rcases step_beq_true (regions := regions) (Prog.f_557 sa hpca) hpca (by rw [ht6_sa, getReg_x0]; rfl) (target := 582) (by decide) with ⟨sc, hrc, hpcc, hmc, hfrc⟩
      exact ⟨sc, hrc, hpcc, hmc.trans hma,
        by rw [hfrc .x13, hfrc .x14, hfrc .x15, hfrc .x11]; exact hpack_sa,
        by rw [hfrc .x3, hfrc .x4, hgp_sa, htp_sa]; exact hy_pack,
        (hfrc .x10).trans ha0_sa, (hfrc .x26).trans hs10_sa, (hfrc .x27).trans hs11_sa, hpsa.of_all hfrc⟩
    | true =>
      rcases step_beq_false (regions := regions) (Prog.f_557 sa hpca) hpca (by rw [ht6_sa, getReg_x0]; decide) with ⟨sc0, hrc0, hpcc0, hmc0, hfrc0⟩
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
  rcases step_jal (regions := regions) (Prog.f_582 sc hpcc) hpcc (target := 399) (by decide) with ⟨su0, hru0, hpcu0, hmu0, hrdu0, hfru0⟩
  have hD_pos : 1 ≤ pack2 (su0.getReg .x3) (su0.getReg .x4) := by
    rw [hfru0 .x3 (by decide), hfru0 .x4 (by decide), hD_sc]; split_ifs <;> omega
  have hpack_su0 : pack4 (su0.getReg .x13) (su0.getReg .x14) (su0.getReg .x15) (su0.getReg .x11) = N_eff := by
    rw [hfru0 .x13 (by decide), hfru0 .x14 (by decide), hfru0 .x15 (by decide), hfru0 .x11 (by decide)]; exact hpack_sc
  rcases spec_udiv248_r31 regions su0 (su0.getReg .x13) (su0.getReg .x14) (su0.getReg .x15) (su0.getReg .x11)
    (su0.getReg .x3) (su0.getReg .x4) 583 hpcu0 rfl rfl rfl rfl rfl rfl (hrdu0 (by decide)) (by decide)
    (by rw [hpack_su0]; exact hN_bound) hD_pos
    with ⟨su1, hru1, hpcu1, hmu1, hQ_su1, _, hpres_u1⟩
  rw [hpack_su0] at hru1 hQ_su1
  have hD_su0 : pack2 (su0.getReg .x3) (su0.getReg .x4) = if isRound then 2 * (read256Int s y).toNat else (read256Int s y).toNat := by
    rw [hfru0 .x3 (by decide), hfru0 .x4 (by decide)]; exact hD_sc
  rw [hD_su0] at hQ_su1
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
      sn.pc = pcOf 595 ∧ sn.mem = s.mem ∧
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
    · rcases step_beq_false (regions := regions) (Prog.f_583 su1 hpcu1) hpcu1 (by rw [hs10_u1, if_pos hneg, getReg_x0]; decide) with ⟨sn0, hrn0, hpcn0, hmn0, hfrn0⟩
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
    · rcases step_beq_true (regions := regions) (Prog.f_583 su1 hpcu1) hpcu1 (by rw [hs10_u1, if_neg hneg, getReg_x0]) (target := 595) (by decide) with ⟨sn1, hrn1, hpcn1, hmn1, hfrn1⟩
      have hbv_eq : BitVec.ofNat 256 (pack4 (sn1.getReg .x13) (sn1.getReg .x14) (sn1.getReg .x15) (sn1.getReg .x11)) = BitVec.ofInt 256 q_val := by
        rw [hfrn1 .x13, hfrn1 .x14, hfrn1 .x15, hfrn1 .x11, hq_nat_abs.1]
        conv_rhs => rw [hq_nat_abs.2.2.2 hneg]
        rw [BitVec.ofInt_natCast]
      exact ⟨sn1, RunsWithin.mono hrn1 (by omega), hpcn1, hmn1.trans hmu1', hbv_eq, (hfrn1 .x10).trans ha0_u1, (hfrn1 .x27).trans hs11_u1, hpsu1.of_all hfrn1⟩
  rcases hneg_phase with ⟨sn, hr_neg, hpcn, hmn, hbv_sn, ha0_sn, hs11_sn, hpsn⟩
  rcases step_sd (Prog.f_595 sn hpcn) hpcn (by rw [ha0_sn, bv64_add_zero]; exact hdst.acc0.1) (by rw [ha0_sn, bv64_add_zero]; exact hdst.acc0.2 true) with ⟨st1, hrst1, hpcst1, hmst1, hmost1, hfrst1⟩
  rcases step_sd (Prog.f_596 st1 hpcst1) hpcst1 (by rw [hfrst1 .x10, ha0_sn, bv64_add_off dst 8 _ rfl]; exact hdst.acc8.1) (by rw [hfrst1 .x10, ha0_sn, bv64_add_off dst 8 _ rfl]; exact hdst.acc8.2 true) with ⟨st2, hrst2, hpcst2, hmst2, hmost2, hfrst2⟩
  rcases step_sd (Prog.f_597 st2 hpcst2) hpcst2 (by rw [hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 16 _ rfl]; exact hdst.acc16.1) (by rw [hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 16 _ rfl]; exact hdst.acc16.2 true) with ⟨st3, hrst3, hpcst3, hmst3, hmost3, hfrst3⟩
  rcases step_sd (Prog.f_598 st3 hpcst3) hpcst3 (by rw [hfrst3 .x10, hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 24 _ rfl]; exact hdst.acc24.1) (by rw [hfrst3 .x10, hfrst2 .x10, hfrst1 .x10, ha0_sn, bv64_add_off dst 24 _ rfl]; exact hdst.acc24.2 true) with ⟨st4, hrst4, hpcst4, hmst4, hmost4, hfrst4⟩
  rcases step_addi (regions := regions) (Prog.f_599 st4 hpcst4) hpcst4 with ⟨st5, hrst5, hpcst5, hmst5, hrdst5, hfrst5⟩
  rcases step_jalr_reg (regions := regions) (Prog.f_600 st5 hpcst5) hpcst5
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
  have hrun_all : RunsWithin regions Prog.image s sf ((if N_eff < 2 ^ 124 then 364 else 683) + (if isRound then 68 else 44)) := by
    have h := (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hrun8 hra_p) hr_prep) hru0) hru1) hr_neg) hrst1) hrst2) hrst3) hrst4) hrst5) hrf)
    cases isRound <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; split_ifs at h ⊢ <;> exact RunsWithin.mono h (by omega))
  exact ⟨sf, hrun_all, hpcf, hint_sf, ha0_sf, hmout, hps_all⟩

theorem spec_i256_div_exact (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 534)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hy_pos : 1 ≤ read256Int s y) (hy_lt : read256Int s y < 2 ^ 128)
    (hx_lt : (read256Int s x).natAbs < 2 ^ 248) :
    ∃ s', RunsWithin regions Prog.image s s' (if (read256Int s x).natAbs < 2 ^ 124 then 410 else 729) ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = Int.tdiv (read256Int s x) (read256Int s y) ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesS09 s s' := by
  rcases step_addi (regions := regions) (Prog.f_534 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_jal (regions := regions) (Prog.f_535 s1 hpc1) hpc1 (target := 537) (by decide) with ⟨s2, hr2, hpc2, hm2, _, hfr2⟩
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
  split_ifs at h ⊢ <;> exact RunsWithin.mono h (by omega)

theorem spec_i256_round_div (regions : MemoryRegions) (s : State) (dst x y retIdx : Nat)
    (hpc : s.pc = pcOf 536)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 dst)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 x)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 y)
    (hra : s.getReg .x1 = pcOf retIdx)
    (hret : 0x1000 + 4 * retIdx < 2 ^ 64)
    (hdst : ScratchSlot regions dst) (hx : ScratchSlot regions x) (hy : ScratchSlot regions y)
    (hy_pos : 1 ≤ read256Int s y) (hy_lt : read256Int s y < 2 ^ 127)
    (hN_bound : 2 * (read256Int s x).natAbs + (read256Int s y).toNat < 2 ^ 248) :
    ∃ s', RunsWithin regions Prog.image s s' (if 2 * (read256Int s x).natAbs + (read256Int s y).toNat < 2 ^ 124 then 433 else 752) ∧
      s'.pc = pcOf retIdx ∧
      read256Int s' dst = roundDivSym (read256Int s x) (read256Int s y) ∧
      s'.getReg .x10 = BitVec.ofInt 64 (roundDivSym (read256Int s x) (read256Int s y)) ∧
      MemEqOutside s s' dst (dst + 32) ∧
      PreservesS09 s s' := by
  rcases step_addi (regions := regions) (Prog.f_536 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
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
  split_ifs at h ⊢ <;> exact RunsWithin.mono h (by omega)

end HermiteSVP.Dim4
