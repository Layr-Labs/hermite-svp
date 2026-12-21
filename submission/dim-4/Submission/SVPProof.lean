import Submission.LLLProof
import Submission.Hermite4

/-!
# Dedicated 4D Exact SVP Enumeration, Output Copy, and End-to-End Certificate Proof

Opaque-state RV64IM verification of:
- `GuardedRuns.steps_le_cycles` & `RunsWithin.halt_at_ecall`
- Stage 5: Exact 147-candidate 4D SVP enumeration (`291..415`, `≤ 20000` cycles)
- Stage 6: Output copy & HALT (`416..426`, `≤ 50` cycles)
- End-to-end deterministic solver theorem `run` (`W = 95,000,000`, `S = 39,104`, `γ = 98411623 / 82753981`)
-/

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64 Starter

/-! ## Execution Halting & 64-Bit Signed Arithmetic Helpers -/

theorem instructionCycles_pos (i : Instruction) : 1 ≤ instructionCycles i := by
  cases i with
  | base op => cases op <;> simp [instructionCycles]
  | word op _ _ _ => cases op <;> simp [instructionCycles]
  | sraiw _ _ _ => simp [instructionCycles]

theorem execute_unfinished_steps_le_cycles (image : Image) (regions : Option MemoryRegions) (n : Nat) :
    ∀ s : State, (execute image n s regions).exit = .unfinished → n ≤ (execute image n s regions).cycles := by
  induction n with
  | zero => intro s _; simp [execute]
  | succ m ih =>
    intro s h
    unfold execute at h ⊢
    rcases hfetch : fetch image s with _ | instr
    · simp [hfetch, fetchFault] at h; split_ifs at h <;> cases h
    · by_cases hec : instr = .base .ECALL
      · subst hec; simp [hfetch, haltResult] at h; split_ifs at h <;> cases h
      · have hmatch : ∀ {α : Type} (a b : α) (f : Instruction → α),
            (match some instr with | none => a | some (.base .ECALL) => b | some i => f i) = f instr := by
          intro α a b f; cases instr with
          | base op => cases op with | ECALL => exact absurd rfl hec | _ => rfl
          | word _ _ _ _ => rfl
          | sraiw _ _ _ => rfl
        simp only [hfetch, hmatch] at h ⊢
        rcases hmem : instructionMemoryAllowed regions image s instr with _ | _
        · simp [hmem] at h
        · simp only [hmem] at h ⊢
          rcases hord : ordinaryStep s instr with _ | next
          · simp [hord] at h
          · simp only [hord, Execution.charge] at h ⊢
            have h1 := ih next h; have h2 := instructionCycles_pos instr; omega

theorem GuardedRuns.steps_le_cycles {regions : MemoryRegions} {image : Image}
    {start finish : State} {steps cycles : Nat}
    (h : GuardedRuns regions image start finish steps cycles) : steps ≤ cycles := by
  have h0 := h 0
  simp only [Nat.add_zero, execute, Execution.charge] at h0
  have hex : (execute image steps start (some regions)).exit = .unfinished := by rw [h0]
  have hle := execute_unfinished_steps_le_cycles image (some regions) steps start hex
  rw [h0] at hle
  simpa using hle

theorem RunsWithin.halt_at_ecall {regions : MemoryRegions} {s_start s_end : State} {maxC W : Nat}
    (hrun : RunsWithin regions Prog.image s_start s_end maxC)
    (hW : maxC + 1 ≤ W)
    (hpc : s_end.pc = pcOf 426)
    (ht0 : s_end.getReg .x5 = 1#64)
    (ha0 : s_end.getReg .x10 = 0#64) :
    let res := execute Prog.image W s_start (some regions)
    res.exit = .success ∧ res.state = s_end ∧ res.cycles ≤ W := by
  rcases hrun with ⟨steps, cycles, hcyc, hguard⟩
  have hsc : steps ≤ cycles := GuardedRuns.steps_le_cycles hguard
  have hextra : W = steps + ((W - steps - 1) + 1) := by omega
  have hhalt := hguard.halt_success (Prog.f_426 s_end hpc) ht0 ha0 (W - steps - 1)
  dsimp only
  rw [hextra, hhalt]
  dsimp only
  exact ⟨rfl, rfl, by omega⟩

theorem bv64_slt_ofInt_iff (a b : Int)
    (ha1 : -(2 ^ 63) ≤ a) (ha2 : a < 2 ^ 63) (hb1 : -(2 ^ 63) ≤ b) (hb2 : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide, bitvec64_ofInt_toInt_eq ha1 ha2, bitvec64_ofInt_toInt_eq hb1 hb2]

theorem bv64_ofInt_shl1 (a : Int) :
    BitVec.ofInt 64 a <<< (1#6).toNat = BitVec.ofInt 64 (2 * a) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toNat_ofNat]
  change (BitVec.ofInt 64 a <<< 1).toInt = _
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = BitVec.ofInt 64 2 by decide,
      ← BitVec.ofInt_mul, mul_comm]

theorem bv64_ofInt_neg (a : Int) :
    (0#64 : Word) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  rw [BitVec.zero_sub, ← BitVec.ofInt_neg]

theorem bv64_ofInt_add_one (a : Int) :
    BitVec.ofInt 64 a + signExtend12 (1#12) = BitVec.ofInt 64 (a + 1) := by
  rw [show signExtend12 (1#12) = BitVec.ofInt 64 1 by decide, ← BitVec.ofInt_add]

theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← Int.sub_eq_add_neg]

theorem rv64_div_ofInt {a b : Int}
    (ha1 : -(2 ^ 63) < a) (ha2 : a < 2 ^ 63) (hb1 : 0 < b) (hb2 : b < 2 ^ 63) :
    rv64_div (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (a.tdiv b) := by
  unfold rv64_div
  have hb_ne : (BitVec.ofInt 64 b == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h; have := congrArg BitVec.toInt h
    rw [bitvec64_ofInt_toInt_eq (by omega) hb2] at this; simp at this; omega
  rw [hb_ne]; dsimp
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv, bitvec64_ofInt_toInt_eq (by omega) ha2, bitvec64_ofInt_toInt_eq (by omega) hb2,
      BitVec.toInt_ofInt]

theorem svp_tdiv_eq_roundDivSym {a d : Int} (hd : 0 < d) :
    (if a < 0 then 2 * a - d else 2 * a + d).tdiv (2 * d) = roundDivSym a d := by
  unfold roundDivSym
  by_cases ha : a < 0
  · simp only [ha, ↓reduceIte]
    have hnum : 2 * a - d = -((2 * a.natAbs + d.natAbs : Nat) : Int) := by
      push_cast; rw [abs_of_neg ha, abs_of_pos hd]; omega
    have hden : 2 * d = ((2 * d.natAbs : Nat) : Int) := by
      push_cast; rw [abs_of_pos hd]
    rw [hnum, hden, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by positivity),
        if_neg (by omega : ¬(0 ≤ a))]
    exact congrArg Neg.neg (Int.natCast_ediv _ _).symm
  · simp only [ha, ↓reduceIte]
    have hnum : 2 * a + d = ((2 * a.natAbs + d.natAbs : Nat) : Int) := by
      push_cast; rw [abs_of_nonneg (by omega), abs_of_pos hd]
    have hden : 2 * d = ((2 * d.natAbs : Nat) : Int) := by
      push_cast; rw [abs_of_pos hd]
    rw [hnum, hden, Int.tdiv_eq_ediv_of_nonneg (by positivity),
        if_pos (by omega : 0 ≤ a)]
    exact (Int.natCast_ediv _ _).symm

/-- `roundDivSym` minimizes `normSq4 (w + z * B 0)` over all `z : Int`. -/
theorem svp_roundDivSym_min_z0 (B : Mat4) (hd0 : 0 < normSq4 (B 0)) (w : Vec4) (z : Int) :
    let z0 := roundDivSym (-dot4 w (B 0)) (normSq4 (B 0))
    normSq4 (fun r => w r + z0 * B 0 r) ≤ normSq4 (fun r => w r + z * B 0 r) := by
  intro z0
  set A : Int := normSq4 (B 0)
  set R : Int := dot4 w (B 0) + z0 * A
  have hR : |2 * R| ≤ A := by
    have hspec := roundDivSym_spec (a := -dot4 w (B 0)) (b := A) hd0
    have heq : 2 * (-dot4 w (B 0) - z0 * A) = -(2 * R) := by dsimp [R]; ring
    rw [heq, abs_neg] at hspec; exact hspec
  have hdiff : normSq4 (fun r => w r + z * B 0 r) - normSq4 (fun r => w r + z0 * B 0 r) =
      (z - z0) ^ 2 * A + 2 * (z - z0) * R := by
    dsimp only [A, R]; unfold normSq4 dot4; ring
  set d : Int := z - z0
  have hle : -(d ^ 2 * A) ≤ 2 * d * R := by
    have h1 : |2 * d * R| ≤ |d| * A := by
      have : |2 * d * R| = |d| * |2 * R| := by rw [← abs_mul]; congr 1; ring
      rw [this]; exact mul_le_mul_of_nonneg_left hR (abs_nonneg d)
    have h2 : |d| ≤ d ^ 2 := by
      rw [← sq_abs d]
      rcases eq_or_lt_of_le (abs_nonneg d) with h0 | hpos
      · rw [← h0]; simp
      · nlinarith
    have h3 : |d| * A ≤ d ^ 2 * A := mul_le_mul_of_nonneg_right h2 (le_of_lt hd0)
    exact (abs_le.mp (le_trans h1 h3)).1
  linarith

/-- Best candidate vector stored at `OFF_BEST` (`s0 + 1536..1560`). -/
def BestInMem (s : State) (s0 : Nat) (best : Vec4) : Prop :=
  ∀ r : Fin 4, s.getMem (BitVec.ofNat 64 (s0 + 1536 + 8 * r.val)) = BitVec.ofInt 64 (best r)

theorem bestInMem_of_memEqOutside {regions : MemoryRegions} {s1 s2 : State} {s0 lo hi : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hv : BestInMem s1 s0 v)
    (hmo : MemEqOutside s1 s2 lo hi) (hdisj : hi ≤ s0 + 1536 ∨ s0 + 1568 ≤ lo) :
    BestInMem s2 s0 v := by
  intro r
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hto : (BitVec.ofNat 64 (s0 + 1536 + 8 * r.val)).toNat = s0 + 1536 + 8 * r.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]
  rw [hmo _ (by rw [hto]; omega)]; exact hv r

/-! ## Stage 5: Exact 4D SVP Enumeration (`291..415`) -/

/-- SVP initialization (`291..315`, ≤ 30 cycles): copies `B 0` to `OFF_BEST`, sets `s7 = s8 = ‖B 0‖²`,
`s9 = z3_max`, `s10 = z2_max`. -/
private theorem spec_svp_init {regions : MemoryRegions} {s : State} {s0 k outBase : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf Prog.L_lll_done)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 30 ∧
      s'.pc = pcOf 315 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x23 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) ∧
      s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) ∧
      BasisInMem s' s0 B ∧
      BestInMem s' s0 (B 0) ∧
      MemEqOutside s s' (s0 + 1536) (s0 + 1568) := by
  change s.pc = pcOf 291 at hpc
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot_b0 := bSlot hlay (j := 0) (by decide)
  have hslot_best := tmpSlot hlay (off := 1536) (by decide) (by decide)
  have hne_best : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b →
      BitVec.ofNat 64 (s0 + 1536 + a) ≠ BitVec.ofNat 64 (s0 + 1536 + b) := by
    intro a b ha hb hab h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  have hne_b0_best : ∀ a b : Nat, a ≤ 24 → b ≤ 24 →
      BitVec.ofNat 64 (s0 + a) ≠ BitVec.ofNat 64 (s0 + 1536 + b) := by
    intro a b ha hb h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  -- 291..293: row 0
  rcases step_ld (Prog.f_291 s hpc) hpc (by rw [hs0, bv64_add_zero]; exact hslot_b0.acc0.1)
    (by rw [hs0, bv64_add_zero]; exact hslot_b0.acc0.2 false) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht0_1 : s1.getReg .x5 = BitVec.ofInt 64 (B 0 0) := by rw [hrd1 (by decide), hs0, bv64_add_zero]; exact hB 0 0
  rcases step_sd (Prog.f_292 s1 hpc1) hpc1 (by rw [hfr1 .x8 (by decide), hs0, bv64_add_off s0 1536 _ rfl]; exact hslot_best.acc0.1)
    (by rw [hfr1 .x8 (by decide), hs0, bv64_add_off s0 1536 _ rfl]; exact hslot_best.acc0.2 true)
    with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
  rw [hfr1 .x8 (by decide), hs0, bv64_add_off s0 1536 _ rfl, ht0_1] at hm2_eq
  rw [hfr1 .x8 (by decide), hs0, bv64_add_off s0 1536 _ rfl] at hm2_ne
  rcases step_mul (regions := regions) (Prog.f_293 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have hs8_3 : s3.getReg .x24 = BitVec.ofInt 64 (B 0 0 * B 0 0) := by rw [hrd3 (by decide), hreg2, ht0_1, bv64_ofInt_mul]
  have hs0_3 : s3.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfr3 .x8 (by decide), hreg2, hfr1 .x8 (by decide), hs0]
  -- 294..297: row 1
  rcases step_ld (Prog.f_294 s3 hpc3) hpc3 (by rw [hs0_3, bv64_add_off s0 8 _ rfl]; exact hslot_b0.acc8.1)
    (by rw [hs0_3, bv64_add_off s0 8 _ rfl]; exact hslot_b0.acc8.2 false) with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ht0_4 : s4.getReg .x5 = BitVec.ofInt 64 (B 0 1) := by
    rw [hrd4 (by decide), hs0_3, bv64_add_off s0 8 _ rfl]; simp only [MachineState.getMem, hm3]
    change s2.getMem _ = _; rw [hm2_ne _ (by simpa using hne_b0_best 8 0 (by omega) (by omega))]
    simp only [MachineState.getMem, hm1]; exact hB 0 1
  rcases step_sd (Prog.f_295 s4 hpc4) hpc4 (by rw [hfr4 .x8 (by decide), hs0_3, bv64_add_off s0 1544 _ rfl]; exact hslot_best.acc8.1)
    (by rw [hfr4 .x8 (by decide), hs0_3, bv64_add_off s0 1544 _ rfl]; exact hslot_best.acc8.2 true)
    with ⟨s5, hr5, hpc5, hm5_eq, hm5_ne, hreg5⟩
  rw [hfr4 .x8 (by decide), hs0_3, bv64_add_off s0 1544 _ rfl, ht0_4] at hm5_eq
  rw [hfr4 .x8 (by decide), hs0_3, bv64_add_off s0 1544 _ rfl] at hm5_ne
  rcases step_mul (regions := regions) (Prog.f_296 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  have ht1_6 : s6.getReg .x6 = BitVec.ofInt 64 (B 0 1 * B 0 1) := by rw [hrd6 (by decide), hreg5, ht0_4, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_297 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  have hs8_7 : s7.getReg .x24 = BitVec.ofInt 64 (B 0 0 * B 0 0 + B 0 1 * B 0 1) := by
    rw [hrd7 (by decide), hfr6 .x24 (by decide), hreg5, hfr4 .x24 (by decide), hs8_3, ht1_6, bv64_ofInt_add]
  have hs0_7 : s7.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr7 .x8 (by decide), hfr6 .x8 (by decide), hreg5, hfr4 .x8 (by decide), hs0_3]
  -- 298..301: row 2
  rcases step_ld (Prog.f_298 s7 hpc7) hpc7 (by rw [hs0_7, bv64_add_off s0 16 _ rfl]; exact hslot_b0.acc16.1)
    (by rw [hs0_7, bv64_add_off s0 16 _ rfl]; exact hslot_b0.acc16.2 false) with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  have ht0_8 : s8.getReg .x5 = BitVec.ofInt 64 (B 0 2) := by
    rw [hrd8 (by decide), hs0_7, bv64_add_off s0 16 _ rfl]; simp only [MachineState.getMem, hm7, hm6]
    change s5.getMem _ = _; rw [hm5_ne _ (hne_b0_best 16 8 (by omega) (by omega))]
    simp only [MachineState.getMem, hm4, hm3]; change s2.getMem _ = _
    rw [hm2_ne _ (by simpa using hne_b0_best 16 0 (by omega) (by omega))]; simp only [MachineState.getMem, hm1]; exact hB 0 2
  rcases step_sd (Prog.f_299 s8 hpc8) hpc8 (by rw [hfr8 .x8 (by decide), hs0_7, bv64_add_off s0 1552 _ rfl]; exact hslot_best.acc16.1)
    (by rw [hfr8 .x8 (by decide), hs0_7, bv64_add_off s0 1552 _ rfl]; exact hslot_best.acc16.2 true)
    with ⟨s9, hr9, hpc9, hm9_eq, hm9_ne, hreg9⟩
  rw [hfr8 .x8 (by decide), hs0_7, bv64_add_off s0 1552 _ rfl, ht0_8] at hm9_eq
  rw [hfr8 .x8 (by decide), hs0_7, bv64_add_off s0 1552 _ rfl] at hm9_ne
  rcases step_mul (regions := regions) (Prog.f_300 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
  have ht1_10 : s10.getReg .x6 = BitVec.ofInt 64 (B 0 2 * B 0 2) := by rw [hrd10 (by decide), hreg9, ht0_8, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_301 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
  have hs8_11 : s11.getReg .x24 = BitVec.ofInt 64 (B 0 0 * B 0 0 + B 0 1 * B 0 1 + B 0 2 * B 0 2) := by
    rw [hrd11 (by decide), hfr10 .x24 (by decide), hreg9, hfr8 .x24 (by decide), hs8_7, ht1_10, bv64_ofInt_add]
  have hs0_11 : s11.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr11 .x8 (by decide), hfr10 .x8 (by decide), hreg9, hfr8 .x8 (by decide), hs0_7]
  -- 302..306: row 3 + s7 = s8
  rcases step_ld (Prog.f_302 s11 hpc11) hpc11 (by rw [hs0_11, bv64_add_off s0 24 _ rfl]; exact hslot_b0.acc24.1)
    (by rw [hs0_11, bv64_add_off s0 24 _ rfl]; exact hslot_b0.acc24.2 false) with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
  have ht0_12 : s12.getReg .x5 = BitVec.ofInt 64 (B 0 3) := by
    rw [hrd12 (by decide), hs0_11, bv64_add_off s0 24 _ rfl]; simp only [MachineState.getMem, hm11, hm10]
    change s9.getMem _ = _; rw [hm9_ne _ (hne_b0_best 24 16 (by omega) (by omega))]
    simp only [MachineState.getMem, hm8, hm7, hm6]; change s5.getMem _ = _
    rw [hm5_ne _ (hne_b0_best 24 8 (by omega) (by omega))]; simp only [MachineState.getMem, hm4, hm3]; change s2.getMem _ = _
    rw [hm2_ne _ (by simpa using hne_b0_best 24 0 (by omega) (by omega))]; simp only [MachineState.getMem, hm1]; exact hB 0 3
  rcases step_sd (Prog.f_303 s12 hpc12) hpc12 (by rw [hfr12 .x8 (by decide), hs0_11, bv64_add_off s0 1560 _ rfl]; exact hslot_best.acc24.1)
    (by rw [hfr12 .x8 (by decide), hs0_11, bv64_add_off s0 1560 _ rfl]; exact hslot_best.acc24.2 true)
    with ⟨s13, hr13, hpc13, hm13_eq, hm13_ne, hreg13⟩
  rw [hfr12 .x8 (by decide), hs0_11, bv64_add_off s0 1560 _ rfl, ht0_12] at hm13_eq
  rw [hfr12 .x8 (by decide), hs0_11, bv64_add_off s0 1560 _ rfl] at hm13_ne
  rcases step_mul (regions := regions) (Prog.f_304 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
  have ht1_14 : s14.getReg .x6 = BitVec.ofInt 64 (B 0 3 * B 0 3) := by rw [hrd14 (by decide), hreg13, ht0_12, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_305 s14 hpc14) hpc14 with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
  have hs8_15 : s15.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) := by
    rw [hrd15 (by decide), hfr14 .x24 (by decide), hreg13, hfr12 .x24 (by decide), hs8_11, ht1_14, bv64_ofInt_add]
    unfold normSq4 dot4; congr 1
  rcases step_addi (regions := regions) (Prog.f_306 s15 hpc15) hpc15 with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
  have hs7_16 : s16.getReg .x23 = BitVec.ofInt 64 (normSq4 (B 0)) := by
    rw [hrd16 (by decide), hs8_15, show signExtend12 (0#12) = 0#64 by decide, BitVec.add_zero]
  have hs8_16 : s16.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) := by rw [hfr16 .x24 (by decide), hs8_15]
  have hkeep16 : ∀ r, r ∈ [.x8, .x9, .x18] → s16.getReg r = s.getReg r := by
    intro r hr
    have h23 : r ∉ [.x23] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl <;> decide
    have h24 : r ∉ [.x24] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl <;> decide
    have h6 : r ∉ [.x6] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl <;> decide
    have h5 : r ∉ [.x5] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl <;> decide
    rw [hfr16 r h23, hfr15 r h24, hfr14 r h6, hreg13, hfr12 r h5, hfr11 r h24, hfr10 r h6, hreg9,
        hfr8 r h5, hfr7 r h24, hfr6 r h6, hreg5, hfr4 r h5, hfr3 r h24, hreg2, hfr1 r h5]
  have hmo16 : MemEqOutside s s16 (s0 + 1536) (s0 + 1568) := by
    intro a ha
    have hna : ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (s0 + 1536 + d) := by
      intro d hd h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
    simp only [MachineState.getMem, hm16, hm15, hm14]; change s13.getMem a = _
    rw [hm13_ne a (hna 24 (by omega))]; simp only [MachineState.getMem, hm12, hm11, hm10]; change s9.getMem a = _
    rw [hm9_ne a (hna 16 (by omega))]; simp only [MachineState.getMem, hm8, hm7, hm6]; change s5.getMem a = _
    rw [hm5_ne a (hna 8 (by omega))]; simp only [MachineState.getMem, hm4, hm3]; change s2.getMem a = _
    rw [hm2_ne a (by simpa using hna 0 (by omega))]; simp only [MachineState.getMem, hm1]
  have hbest16 : BestInMem s16 s0 (B 0) := by
    intro r; simp only [MachineState.getMem, hm16, hm15, hm14]; change s13.getMem _ = _
    fin_cases r <;> dsimp
    · rw [hm13_ne _ (by simpa using hne_best 0 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm12, hm11, hm10]; change s9.getMem _ = _
      rw [hm9_ne _ (by simpa using hne_best 0 16 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm8, hm7, hm6]; change s5.getMem _ = _
      rw [hm5_ne _ (by simpa using hne_best 0 8 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm4, hm3]; exact hm2_eq
    · rw [hm13_ne _ (hne_best 8 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm12, hm11, hm10]; change s9.getMem _ = _
      rw [hm9_ne _ (hne_best 8 16 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm8, hm7, hm6]; exact hm5_eq
    · rw [hm13_ne _ (hne_best 16 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hm12, hm11, hm10]; exact hm9_eq
    · exact hm13_eq
  -- 307..310: s9 = if k = 4 then 2 else 0
  rcases step_addi (regions := regions) (Prog.f_307 s16 hpc16) hpc16 with ⟨s17, hr17, hpc17, hm17, hrd17, hfr17⟩
  have hs9_17 : s17.getReg .x25 = BitVec.ofInt 64 0 := by rw [hrd17 (by decide), getReg_x0]; rfl
  rcases step_addi (regions := regions) (Prog.f_308 s17 hpc17) hpc17 with ⟨s18, hr18, hpc18, hm18, hrd18, hfr18⟩
  have ht0_18 : s18.getReg .x5 = BitVec.ofNat 64 4 := by rw [hrd18 (by decide), getReg_x0]; rfl
  have hs1_18 : s18.getReg .x9 = BitVec.ofNat 64 k := by
    rw [hfr18 .x9 (by decide), hfr17 .x9 (by decide), hkeep16 .x9 (by decide), hs1]
  have h311 : ∃ s19, RunsWithin regions Prog.image s18 s19 2 ∧ s19.pc = pcOf 311 ∧ s19.mem = s18.mem ∧
      (∀ r, r ∈ [.x8, .x9, .x18, .x23, .x24] → s19.getReg r = s18.getReg r) ∧
      s19.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) := by
    by_cases hk_eq : k = 4
    · rcases step_bne_false (regions := regions) (Prog.f_309 s18 hpc18) hpc18 (by rw [hs1_18, ht0_18, hk_eq])
        with ⟨s18b, hr18b, hpc18b, hm18b, hreg18b⟩
      rcases step_addi (regions := regions) (Prog.f_310 s18b hpc18b) hpc18b
        with ⟨s19, hr19, hpc19, hm19, hrd19, hfr19⟩
      exact ⟨s19, (hr18b.thenDo hr19).mono (by decide), hpc19, hm19.trans hm18b,
        fun r hr => by
          have h25 : r ∉ [.x25] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hfr19 r h25, hreg18b],
        by simp only [hk_eq, ↓reduceIte]; rw [hrd19 (by decide), getReg_x0]; rfl⟩
    · have hne4 : s18.getReg .x9 ≠ s18.getReg .x5 := by
        rw [hs1_18, ht0_18]; intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
      rcases step_bne_true (regions := regions) (target := 311) (Prog.f_309 s18 hpc18) hpc18 hne4 (by decide)
        with ⟨s19, hr19, hpc19, hm19, hreg19⟩
      exact ⟨s19, hr19.mono (by decide), hpc19, hm19, fun r _ => hreg19 r,
        by simp only [hk_eq, ↓reduceIte]; rw [hreg19, hfr18 .x25 (by decide), hs9_17]⟩
  rcases h311 with ⟨s19, hr19, hpc19, hm19, hkeep19, hs9_19⟩
  -- 311..314: s10 = if 3 ≤ k then 3 else 0
  rcases step_addi (regions := regions) (Prog.f_311 s19 hpc19) hpc19 with ⟨s20, hr20, hpc20, hm20, hrd20, hfr20⟩
  have hs10_20 : s20.getReg .x26 = BitVec.ofInt 64 0 := by rw [hrd20 (by decide), getReg_x0]; rfl
  rcases step_addi (regions := regions) (Prog.f_312 s20 hpc20) hpc20 with ⟨s21, hr21, hpc21, hm21, hrd21, hfr21⟩
  have ht0_21 : s21.getReg .x5 = BitVec.ofNat 64 3 := by rw [hrd21 (by decide), getReg_x0]; rfl
  have hs1_21 : s21.getReg .x9 = BitVec.ofNat 64 k := by
    rw [hfr21 .x9 (by decide), hfr20 .x9 (by decide), hkeep19 .x9 (by decide), hs1_18]
  have h315 : ∃ sf, RunsWithin regions Prog.image s21 sf 2 ∧ sf.pc = pcOf 315 ∧ sf.mem = s21.mem ∧
      (∀ r, r ∈ [.x8, .x9, .x18, .x23, .x24, .x25] → sf.getReg r = s21.getReg r) ∧
      sf.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) := by
    by_cases hk3 : 3 ≤ k
    · have hge3 : BitVec.slt (s21.getReg .x9) (s21.getReg .x5) = false := by
        rw [hs1_21, ht0_21, bv64_slt_ofNat_iff k 3 (by omega) (by decide)]; simp [show ¬(k < 3) by omega]
      rcases step_blt_false (regions := regions) (Prog.f_313 s21 hpc21) hpc21 hge3
        with ⟨s21b, hr21b, hpc21b, hm21b, hreg21b⟩
      rcases step_addi (regions := regions) (Prog.f_314 s21b hpc21b) hpc21b
        with ⟨sf, hrf, hpcf, hmf, hrdf, hfrf⟩
      exact ⟨sf, (hr21b.thenDo hrf).mono (by decide), hpcf, hmf.trans hm21b,
        fun r hr => by
          have h26 : r ∉ [.x26] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          rw [hfrf r h26, hreg21b],
        by simp only [hk3, ↓reduceIte]; rw [hrdf (by decide), getReg_x0]; rfl⟩
    · have hlt3 : BitVec.slt (s21.getReg .x9) (s21.getReg .x5) = true := by
        rw [hs1_21, ht0_21, bv64_slt_ofNat_iff k 3 (by omega) (by decide)]; simp [show k < 3 by omega]
      rcases step_blt_true (regions := regions) (target := 315) (Prog.f_313 s21 hpc21) hpc21 hlt3 (by decide)
        with ⟨sf, hrf, hpcf, hmf, hregf⟩
      exact ⟨sf, hrf.mono (by decide), hpcf, hmf, fun r _ => hregf r,
        by simp only [hk3, ↓reduceIte]; rw [hregf, hfr21 .x26 (by decide), hs10_20]⟩
  rcases h315 with ⟨sf, hrf, hpcf, hmf, hkeepf, hs10_f⟩
  have hmf_16 : sf.mem = s16.mem := hmf.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17))))
  have hrun : RunsWithin regions Prog.image s sf 30 :=
    (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7 |>.thenDo hr8
      |>.thenDo hr9 |>.thenDo hr10 |>.thenDo hr11 |>.thenDo hr12 |>.thenDo hr13 |>.thenDo hr14
      |>.thenDo hr15 |>.thenDo hr16 |>.thenDo hr17 |>.thenDo hr18 |>.thenDo hr19 |>.thenDo hr20
      |>.thenDo hr21 |>.thenDo hrf).mono (by decide)
  exact ⟨sf, hrun, hpcf,
    by rw [hkeepf .x8 (by decide), hfr21 .x8 (by decide), hfr20 .x8 (by decide), hkeep19 .x8 (by decide), hfr18 .x8 (by decide), hfr17 .x8 (by decide), hkeep16 .x8 (by decide), hs0],
    by rw [hkeepf .x9 (by decide), hs1_21],
    by rw [hkeepf .x18 (by decide), hfr21 .x18 (by decide), hfr20 .x18 (by decide), hkeep19 .x18 (by decide), hfr18 .x18 (by decide), hfr17 .x18 (by decide), hkeep16 .x18 (by decide), hs2],
    by rw [hkeepf .x23 (by decide), hfr21 .x23 (by decide), hfr20 .x23 (by decide), hkeep19 .x23 (by decide), hfr18 .x23 (by decide), hfr17 .x23 (by decide), hs7_16],
    by rw [hkeepf .x24 (by decide), hfr21 .x24 (by decide), hfr20 .x24 (by decide), hkeep19 .x24 (by decide), hfr18 .x24 (by decide), hfr17 .x24 (by decide), hs8_16],
    by rw [hkeepf .x25 (by decide), hfr21 .x25 (by decide), hfr20 .x25 (by decide), hs9_19],
    hs10_f,
    basisInMem_of_memEqOutside hlay hB (hmo16.trans (MemEqOutside.of_eq hmf_16 _ _)) (by omega),
    fun r => by simp only [MachineState.getMem, hmf_16]; exact hbest16 r,
    hmo16.trans (MemEqOutside.of_eq hmf_16 _ _)⟩

/-- Compute `w = z1*B1 + z2*B2 + z3*B3` into `OFF_W` and `dot4 w (B 0)` in `t6` (`321..370`, ≤ 65 cycles). -/
private theorem step_svp_w {regions : MemoryRegions} {s1 : State}
    {s0 : Nat} {B : Mat4} {z3 z2 z1 : Int}
    (hlay : ValidScratch regions s0)
    (hpc1 : s1.pc = pcOf 321)
    (hs0 : s1.getReg .x8 = BitVec.ofNat 64 s0)
    (hs4 : s1.getReg .x20 = BitVec.ofInt 64 z3)
    (hs5 : s1.getReg .x21 = BitVec.ofInt 64 z2)
    (hs6 : s1.getReg .x22 = BitVec.ofInt 64 z1)
    (hB : BasisInMem s1 s0 B) :
    let w : Vec4 := fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r
    ∃ s', RunsWithin regions Prog.image s1 s' 65 ∧
      s'.pc = pcOf 370 ∧
      PreservesSRegs s1 s' ∧
      s'.getReg .x31 = BitVec.ofInt 64 (dot4 w (B 0)) ∧
      BasisInMem s' s0 B ∧
      (∀ r : Fin 4, s'.getMem (BitVec.ofNat 64 (s0 + 1568 + 8 * r.val)) = BitVec.ofInt 64 (w r)) ∧
      MemEqOutside s1 s' (s0 + 1568) (s0 + 1600) := by
  intro w
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot_w := tmpSlot hlay (off := 1568) (by decide) (by decide)
  rcases step_addi (regions := regions) (Prog.f_321 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht6_2 : s2.getReg .x31 = BitVec.ofInt 64 0 := by rw [hrd2 (by decide), getReg_x0]; rfl
  have hsregs2 : PreservesSRegs s1 s2 := (PreservesSRegs.refl s1).step hfr2 (by decide)
  have hs0_2 : s2.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs2 .x8 (by decide), hs0]
  have hs4_2 : s2.getReg .x20 = BitVec.ofInt 64 z3 := by rw [hsregs2 .x20 (by decide), hs4]
  have hs5_2 : s2.getReg .x21 = BitVec.ofInt 64 z2 := by rw [hsregs2 .x21 (by decide), hs5]
  have hs6_2 : s2.getReg .x22 = BitVec.ofInt 64 z1 := by rw [hsregs2 .x22 (by decide), hs6]
  have hB_2 : BasisInMem s2 s0 B := fun c r => by simp only [MachineState.getMem, hm2]; exact hB c r
  have hne_bw : ∀ c r : Nat, c < 4 → r < 4 → ∀ off, 1568 ≤ off → off ≤ 1592 →
      BitVec.ofNat 64 (s0 + 32 * c + 8 * r) ≠ BitVec.ofNat 64 (s0 + off) := by
    intro c r hc hr off ho1 ho2 h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  have hne_ww : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b →
      BitVec.ofNat 64 (s0 + 1568 + a) ≠ BitVec.ofNat 64 (s0 + 1568 + b) := by
    intro a b ha hb hab h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
        Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
  -- w row 0 (insns 322..333)
  rcases step_ld (Prog.f_322 s2 hpc2) hpc2
    (by rw [hs0_2, bv64_add_off s0 32 _ rfl]; exact (bSlot hlay (j := 1) (by decide)).acc0.1)
    (by rw [hs0_2, bv64_add_off s0 32 _ rfl]; exact (bSlot hlay (j := 1) (by decide)).acc0.2 false)
    with ⟨wr0_1, hrw0_1, hpcw0_1, hmw0_1, hrdw0_1, hfrw0_1⟩
  have ht0_w0a : wr0_1.getReg .x5 = BitVec.ofInt 64 (B 1 0) := by
    rw [hrdw0_1 (by decide), hs0_2, bv64_add_off s0 32 _ rfl]; exact hB_2 1 0
  rcases step_mul (regions := regions) (Prog.f_323 wr0_1 hpcw0_1) hpcw0_1
    with ⟨wr0_2, hrw0_2, hpcw0_2, hmw0_2, hrdw0_2, hfrw0_2⟩
  have ht1_w0a : wr0_2.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 0) := by
    rw [hrdw0_2 (by decide), hfrw0_1 .x22 (by decide), hs6_2, ht0_w0a, bv64_ofInt_mul]
  rcases step_ld (Prog.f_324 wr0_2 hpcw0_2) hpcw0_2
    (by rw [hfrw0_2 .x8 (by decide), hfrw0_1 .x8 (by decide), hs0_2, bv64_add_off s0 64 _ rfl]; exact (bSlot hlay (j := 2) (by decide)).acc0.1)
    (by rw [hfrw0_2 .x8 (by decide), hfrw0_1 .x8 (by decide), hs0_2, bv64_add_off s0 64 _ rfl]; exact (bSlot hlay (j := 2) (by decide)).acc0.2 false)
    with ⟨wr0_3, hrw0_3, hpcw0_3, hmw0_3, hrdw0_3, hfrw0_3⟩
  have ht0_w0b : wr0_3.getReg .x5 = BitVec.ofInt 64 (B 2 0) := by
    rw [hrdw0_3 (by decide), hfrw0_2 .x8 (by decide), hfrw0_1 .x8 (by decide), hs0_2, bv64_add_off s0 64 _ rfl]
    simp only [MachineState.getMem, hmw0_2, hmw0_1]; exact hB_2 2 0
  rcases step_mul (regions := regions) (Prog.f_325 wr0_3 hpcw0_3) hpcw0_3
    with ⟨wr0_4, hrw0_4, hpcw0_4, hmw0_4, hrdw0_4, hfrw0_4⟩
  have ht2_w0a : wr0_4.getReg .x7 = BitVec.ofInt 64 (z2 * B 2 0) := by
    rw [hrdw0_4 (by decide), hfrw0_3 .x21 (by decide), hfrw0_2 .x21 (by decide), hfrw0_1 .x21 (by decide), hs5_2, ht0_w0b, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_326 wr0_4 hpcw0_4) hpcw0_4
    with ⟨wr0_5, hrw0_5, hpcw0_5, hmw0_5, hrdw0_5, hfrw0_5⟩
  have ht1_w0b : wr0_5.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 0 + z2 * B 2 0) := by
    rw [hrdw0_5 (by decide), hfrw0_4 .x6 (by decide), hfrw0_3 .x6 (by decide), ht1_w0a, ht2_w0a, bv64_ofInt_add]
  have hs0_w05 : wr0_5.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfrw0_5 .x8 (by decide), hfrw0_4 .x8 (by decide), hfrw0_3 .x8 (by decide), hfrw0_2 .x8 (by decide), hfrw0_1 .x8 (by decide), hs0_2]
  rcases step_ld (Prog.f_327 wr0_5 hpcw0_5) hpcw0_5
    (by rw [hs0_w05, bv64_add_off s0 96 _ rfl]; exact (bSlot hlay (j := 3) (by decide)).acc0.1)
    (by rw [hs0_w05, bv64_add_off s0 96 _ rfl]; exact (bSlot hlay (j := 3) (by decide)).acc0.2 false)
    with ⟨wr0_6, hrw0_6, hpcw0_6, hmw0_6, hrdw0_6, hfrw0_6⟩
  have hmw0_50 : wr0_5.mem = s2.mem := hmw0_5.trans (hmw0_4.trans (hmw0_3.trans (hmw0_2.trans hmw0_1)))
  have ht0_w0c : wr0_6.getReg .x5 = BitVec.ofInt 64 (B 3 0) := by
    rw [hrdw0_6 (by decide), hs0_w05, bv64_add_off s0 96 _ rfl]
    simp only [MachineState.getMem, hmw0_50]; exact hB_2 3 0
  rcases step_mul (regions := regions) (Prog.f_328 wr0_6 hpcw0_6) hpcw0_6
    with ⟨wr0_7, hrw0_7, hpcw0_7, hmw0_7, hrdw0_7, hfrw0_7⟩
  have ht2_w0b : wr0_7.getReg .x7 = BitVec.ofInt 64 (z3 * B 3 0) := by
    rw [hrdw0_7 (by decide), hfrw0_6 .x20 (by decide), hfrw0_5 .x20 (by decide), hfrw0_4 .x20 (by decide),
        hfrw0_3 .x20 (by decide), hfrw0_2 .x20 (by decide), hfrw0_1 .x20 (by decide), hs4_2, ht0_w0c, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_329 wr0_7 hpcw0_7) hpcw0_7
    with ⟨wr0_8, hrw0_8, hpcw0_8, hmw0_8, hrdw0_8, hfrw0_8⟩
  have ht1_w0c : wr0_8.getReg .x6 = BitVec.ofInt 64 (w 0) := by
    rw [hrdw0_8 (by decide), hfrw0_7 .x6 (by decide), hfrw0_6 .x6 (by decide), ht1_w0b, ht2_w0b, bv64_ofInt_add]
  have hs0_w08 : wr0_8.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfrw0_8 .x8 (by decide), hfrw0_7 .x8 (by decide), hfrw0_6 .x8 (by decide), hs0_w05]
  rcases step_sd (Prog.f_330 wr0_8 hpcw0_8) hpcw0_8
    (by rw [hs0_w08, bv64_add_off s0 1568 _ rfl]; exact (hslot_w.acc0).1)
    (by rw [hs0_w08, bv64_add_off s0 1568 _ rfl]; exact (hslot_w.acc0).2 true)
    with ⟨wr0_9, hrw0_9, hpcw0_9, hmw0_eq, hmw0_ne, hregw0_9⟩
  rw [hs0_w08, bv64_add_off s0 1568 _ rfl, ht1_w0c] at hmw0_eq
  rw [hs0_w08, bv64_add_off s0 1568 _ rfl] at hmw0_ne
  have hmw0_80 : wr0_8.mem = s2.mem := hmw0_8.trans (hmw0_7.trans (hmw0_6.trans hmw0_50))
  have hB_w09 : BasisInMem wr0_9 s0 B := by
    intro c row; rw [hmw0_ne _ (hne_bw c.val row.val c.isLt row.isLt 1568 (by decide) (by decide))]; simp only [MachineState.getMem, hmw0_80]; exact hB_2 c row
  rcases step_ld (Prog.f_331 wr0_9 hpcw0_9) hpcw0_9
    (by rw [hregw0_9, hs0_w08, bv64_add_zero]; exact (bSlot hlay (j := 0) (by decide)).acc0.1)
    (by rw [hregw0_9, hs0_w08, bv64_add_zero]; exact (bSlot hlay (j := 0) (by decide)).acc0.2 false)
    with ⟨wr0_10, hrw0_10, hpcw0_10, hmw0_10, hrdw0_10, hfrw0_10⟩
  have ht0_w0d : wr0_10.getReg .x5 = BitVec.ofInt 64 (B 0 0) := by
    rw [hrdw0_10 (by decide), hregw0_9, hs0_w08, bv64_add_zero]; exact hB_w09 0 0
  rcases step_mul (regions := regions) (Prog.f_332 wr0_10 hpcw0_10) hpcw0_10
    with ⟨wr0_11, hrw0_11, hpcw0_11, hmw0_11, hrdw0_11, hfrw0_11⟩
  have ht2_w0c : wr0_11.getReg .x7 = BitVec.ofInt 64 (w 0 * B 0 0) := by
    rw [hrdw0_11 (by decide), hfrw0_10 .x6 (by decide), hregw0_9, ht1_w0c, ht0_w0d, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_333 wr0_11 hpcw0_11) hpcw0_11
    with ⟨wr0_12, hrw0_12, hpcw0_12, hmw0_12, hrdw0_12, hfrw0_12⟩
  have hmw0_12_9 : wr0_12.mem = wr0_9.mem := hmw0_12.trans (hmw0_11.trans hmw0_10)
  have hB_w0 : BasisInMem wr0_12 s0 B := fun c row => by simp only [MachineState.getMem, hmw0_12_9]; exact hB_w09 c row
  have hsregs_w0 : PreservesSRegs s2 wr0_12 :=
    ((((PreservesSRegs.refl s2).step hfrw0_1 (by decide) |>.step hfrw0_2 (by decide)
      |>.step hfrw0_3 (by decide) |>.step hfrw0_4 (by decide) |>.step hfrw0_5 (by decide)
      |>.step hfrw0_6 (by decide) |>.step hfrw0_7 (by decide) |>.step hfrw0_8 (by decide)).of_all hregw0_9)
      |>.step hfrw0_10 (by decide) |>.step hfrw0_11 (by decide) |>.step hfrw0_12 (by decide))
  have hs0_w0 : wr0_12.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_w0 .x8 (by decide), hs0_2]
  have hs4_w0 : wr0_12.getReg .x20 = BitVec.ofInt 64 z3 := by rw [hsregs_w0 .x20 (by decide), hs4_2]
  have hs5_w0 : wr0_12.getReg .x21 = BitVec.ofInt 64 z2 := by rw [hsregs_w0 .x21 (by decide), hs5_2]
  have hs6_w0 : wr0_12.getReg .x22 = BitVec.ofInt 64 z1 := by rw [hsregs_w0 .x22 (by decide), hs6_2]
  have ht6_w0 : wr0_12.getReg .x31 = BitVec.ofInt 64 (w 0 * B 0 0) := by
    rw [hrdw0_12 (by decide), hfrw0_11 .x31 (by decide), hfrw0_10 .x31 (by decide), hregw0_9,
        hfrw0_8 .x31 (by decide), hfrw0_7 .x31 (by decide), hfrw0_6 .x31 (by decide),
        hfrw0_5 .x31 (by decide), hfrw0_4 .x31 (by decide), hfrw0_3 .x31 (by decide),
        hfrw0_2 .x31 (by decide), hfrw0_1 .x31 (by decide), ht6_2, ht2_w0c, bv64_ofInt_add]
    congr 1; ring
  -- w row 1 (insns 334..345)
  rcases step_ld (Prog.f_334 wr0_12 hpcw0_12) hpcw0_12
    (by rw [hs0_w0, bv64_add_off s0 40 _ rfl]; exact (bSlot hlay (j := 1) (by decide)).acc8.1)
    (by rw [hs0_w0, bv64_add_off s0 40 _ rfl]; exact (bSlot hlay (j := 1) (by decide)).acc8.2 false)
    with ⟨wr1_1, hrw1_1, hpcw1_1, hmw1_1, hrdw1_1, hfrw1_1⟩
  have ht0_w1a : wr1_1.getReg .x5 = BitVec.ofInt 64 (B 1 1) := by
    rw [hrdw1_1 (by decide), hs0_w0, bv64_add_off s0 40 _ rfl]; exact hB_w0 1 1
  rcases step_mul (regions := regions) (Prog.f_335 wr1_1 hpcw1_1) hpcw1_1
    with ⟨wr1_2, hrw1_2, hpcw1_2, hmw1_2, hrdw1_2, hfrw1_2⟩
  have ht1_w1a : wr1_2.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 1) := by
    rw [hrdw1_2 (by decide), hfrw1_1 .x22 (by decide), hs6_w0, ht0_w1a, bv64_ofInt_mul]
  rcases step_ld (Prog.f_336 wr1_2 hpcw1_2) hpcw1_2
    (by rw [hfrw1_2 .x8 (by decide), hfrw1_1 .x8 (by decide), hs0_w0, bv64_add_off s0 72 _ rfl]; exact (bSlot hlay (j := 2) (by decide)).acc8.1)
    (by rw [hfrw1_2 .x8 (by decide), hfrw1_1 .x8 (by decide), hs0_w0, bv64_add_off s0 72 _ rfl]; exact (bSlot hlay (j := 2) (by decide)).acc8.2 false)
    with ⟨wr1_3, hrw1_3, hpcw1_3, hmw1_3, hrdw1_3, hfrw1_3⟩
  have ht0_w1b : wr1_3.getReg .x5 = BitVec.ofInt 64 (B 2 1) := by
    rw [hrdw1_3 (by decide), hfrw1_2 .x8 (by decide), hfrw1_1 .x8 (by decide), hs0_w0, bv64_add_off s0 72 _ rfl]
    simp only [MachineState.getMem, hmw1_2, hmw1_1]; exact hB_w0 2 1
  rcases step_mul (regions := regions) (Prog.f_337 wr1_3 hpcw1_3) hpcw1_3
    with ⟨wr1_4, hrw1_4, hpcw1_4, hmw1_4, hrdw1_4, hfrw1_4⟩
  have ht2_w1a : wr1_4.getReg .x7 = BitVec.ofInt 64 (z2 * B 2 1) := by
    rw [hrdw1_4 (by decide), hfrw1_3 .x21 (by decide), hfrw1_2 .x21 (by decide), hfrw1_1 .x21 (by decide), hs5_w0, ht0_w1b, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_338 wr1_4 hpcw1_4) hpcw1_4
    with ⟨wr1_5, hrw1_5, hpcw1_5, hmw1_5, hrdw1_5, hfrw1_5⟩
  have ht1_w1b : wr1_5.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 1 + z2 * B 2 1) := by
    rw [hrdw1_5 (by decide), hfrw1_4 .x6 (by decide), hfrw1_3 .x6 (by decide), ht1_w1a, ht2_w1a, bv64_ofInt_add]
  have hs0_w15 : wr1_5.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfrw1_5 .x8 (by decide), hfrw1_4 .x8 (by decide), hfrw1_3 .x8 (by decide), hfrw1_2 .x8 (by decide), hfrw1_1 .x8 (by decide), hs0_w0]
  rcases step_ld (Prog.f_339 wr1_5 hpcw1_5) hpcw1_5
    (by rw [hs0_w15, bv64_add_off s0 104 _ rfl]; exact (bSlot hlay (j := 3) (by decide)).acc8.1)
    (by rw [hs0_w15, bv64_add_off s0 104 _ rfl]; exact (bSlot hlay (j := 3) (by decide)).acc8.2 false)
    with ⟨wr1_6, hrw1_6, hpcw1_6, hmw1_6, hrdw1_6, hfrw1_6⟩
  have hmw1_50 : wr1_5.mem = wr0_12.mem := hmw1_5.trans (hmw1_4.trans (hmw1_3.trans (hmw1_2.trans hmw1_1)))
  have ht0_w1c : wr1_6.getReg .x5 = BitVec.ofInt 64 (B 3 1) := by
    rw [hrdw1_6 (by decide), hs0_w15, bv64_add_off s0 104 _ rfl]
    simp only [MachineState.getMem, hmw1_50]; exact hB_w0 3 1
  rcases step_mul (regions := regions) (Prog.f_340 wr1_6 hpcw1_6) hpcw1_6
    with ⟨wr1_7, hrw1_7, hpcw1_7, hmw1_7, hrdw1_7, hfrw1_7⟩
  have ht2_w1b : wr1_7.getReg .x7 = BitVec.ofInt 64 (z3 * B 3 1) := by
    rw [hrdw1_7 (by decide), hfrw1_6 .x20 (by decide), hfrw1_5 .x20 (by decide), hfrw1_4 .x20 (by decide),
        hfrw1_3 .x20 (by decide), hfrw1_2 .x20 (by decide), hfrw1_1 .x20 (by decide), hs4_w0, ht0_w1c, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_341 wr1_7 hpcw1_7) hpcw1_7
    with ⟨wr1_8, hrw1_8, hpcw1_8, hmw1_8, hrdw1_8, hfrw1_8⟩
  have ht1_w1c : wr1_8.getReg .x6 = BitVec.ofInt 64 (w 1) := by
    rw [hrdw1_8 (by decide), hfrw1_7 .x6 (by decide), hfrw1_6 .x6 (by decide), ht1_w1b, ht2_w1b, bv64_ofInt_add]
  have hs0_w18 : wr1_8.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfrw1_8 .x8 (by decide), hfrw1_7 .x8 (by decide), hfrw1_6 .x8 (by decide), hs0_w15]
  rcases step_sd (Prog.f_342 wr1_8 hpcw1_8) hpcw1_8
    (by rw [hs0_w18, bv64_add_off s0 1576 _ rfl]; exact (hslot_w.acc8).1)
    (by rw [hs0_w18, bv64_add_off s0 1576 _ rfl]; exact (hslot_w.acc8).2 true)
    with ⟨wr1_9, hrw1_9, hpcw1_9, hmw1_eq, hmw1_ne, hregw1_9⟩
  rw [hs0_w18, bv64_add_off s0 1576 _ rfl, ht1_w1c] at hmw1_eq
  rw [hs0_w18, bv64_add_off s0 1576 _ rfl] at hmw1_ne
  have hmw1_80 : wr1_8.mem = wr0_12.mem := hmw1_8.trans (hmw1_7.trans (hmw1_6.trans hmw1_50))
  have hB_w19 : BasisInMem wr1_9 s0 B := by
    intro c row; rw [hmw1_ne _ (hne_bw c.val row.val c.isLt row.isLt 1576 (by decide) (by decide))]; simp only [MachineState.getMem, hmw1_80]; exact hB_w0 c row
  rcases step_ld (Prog.f_343 wr1_9 hpcw1_9) hpcw1_9
    (by rw [hregw1_9, hs0_w18, bv64_add_off s0 8 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc8.1)
    (by rw [hregw1_9, hs0_w18, bv64_add_off s0 8 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc8.2 false)
    with ⟨wr1_10, hrw1_10, hpcw1_10, hmw1_10, hrdw1_10, hfrw1_10⟩
  have ht0_w1d : wr1_10.getReg .x5 = BitVec.ofInt 64 (B 0 1) := by
    rw [hrdw1_10 (by decide), hregw1_9, hs0_w18, bv64_add_off s0 8 _ rfl]; exact hB_w19 0 1
  rcases step_mul (regions := regions) (Prog.f_344 wr1_10 hpcw1_10) hpcw1_10
    with ⟨wr1_11, hrw1_11, hpcw1_11, hmw1_11, hrdw1_11, hfrw1_11⟩
  have ht2_w1c : wr1_11.getReg .x7 = BitVec.ofInt 64 (w 1 * B 0 1) := by
    rw [hrdw1_11 (by decide), hfrw1_10 .x6 (by decide), hregw1_9, ht1_w1c, ht0_w1d, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_345 wr1_11 hpcw1_11) hpcw1_11
    with ⟨wr1_12, hrw1_12, hpcw1_12, hmw1_12, hrdw1_12, hfrw1_12⟩
  have hmw1_12_9 : wr1_12.mem = wr1_9.mem := hmw1_12.trans (hmw1_11.trans hmw1_10)
  have hB_w1 : BasisInMem wr1_12 s0 B := fun c row => by simp only [MachineState.getMem, hmw1_12_9]; exact hB_w19 c row
  have hsregs_w1 : PreservesSRegs wr0_12 wr1_12 :=
    ((((PreservesSRegs.refl wr0_12).step hfrw1_1 (by decide) |>.step hfrw1_2 (by decide)
      |>.step hfrw1_3 (by decide) |>.step hfrw1_4 (by decide) |>.step hfrw1_5 (by decide)
      |>.step hfrw1_6 (by decide) |>.step hfrw1_7 (by decide) |>.step hfrw1_8 (by decide)).of_all hregw1_9)
      |>.step hfrw1_10 (by decide) |>.step hfrw1_11 (by decide) |>.step hfrw1_12 (by decide))
  have hs0_w1 : wr1_12.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_w1 .x8 (by decide), hs0_w0]
  have hs4_w1 : wr1_12.getReg .x20 = BitVec.ofInt 64 z3 := by rw [hsregs_w1 .x20 (by decide), hs4_w0]
  have hs5_w1 : wr1_12.getReg .x21 = BitVec.ofInt 64 z2 := by rw [hsregs_w1 .x21 (by decide), hs5_w0]
  have hs6_w1 : wr1_12.getReg .x22 = BitVec.ofInt 64 z1 := by rw [hsregs_w1 .x22 (by decide), hs6_w0]
  have ht6_w1 : wr1_12.getReg .x31 = BitVec.ofInt 64 (w 0 * B 0 0 + w 1 * B 0 1) := by
    rw [hrdw1_12 (by decide), hfrw1_11 .x31 (by decide), hfrw1_10 .x31 (by decide), hregw1_9,
        hfrw1_8 .x31 (by decide), hfrw1_7 .x31 (by decide), hfrw1_6 .x31 (by decide),
        hfrw1_5 .x31 (by decide), hfrw1_4 .x31 (by decide), hfrw1_3 .x31 (by decide),
        hfrw1_2 .x31 (by decide), hfrw1_1 .x31 (by decide), ht6_w0, ht2_w1c, bv64_ofInt_add]
    
  -- w row 2 (insns 346..357)
  rcases step_ld (Prog.f_346 wr1_12 hpcw1_12) hpcw1_12
    (by rw [hs0_w1, bv64_add_off s0 48 _ rfl]; exact (bSlot hlay (j := 1) (by decide)).acc16.1)
    (by rw [hs0_w1, bv64_add_off s0 48 _ rfl]; exact (bSlot hlay (j := 1) (by decide)).acc16.2 false)
    with ⟨wr2_1, hrw2_1, hpcw2_1, hmw2_1, hrdw2_1, hfrw2_1⟩
  have ht0_w2a : wr2_1.getReg .x5 = BitVec.ofInt 64 (B 1 2) := by
    rw [hrdw2_1 (by decide), hs0_w1, bv64_add_off s0 48 _ rfl]; exact hB_w1 1 2
  rcases step_mul (regions := regions) (Prog.f_347 wr2_1 hpcw2_1) hpcw2_1
    with ⟨wr2_2, hrw2_2, hpcw2_2, hmw2_2, hrdw2_2, hfrw2_2⟩
  have ht1_w2a : wr2_2.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 2) := by
    rw [hrdw2_2 (by decide), hfrw2_1 .x22 (by decide), hs6_w1, ht0_w2a, bv64_ofInt_mul]
  rcases step_ld (Prog.f_348 wr2_2 hpcw2_2) hpcw2_2
    (by rw [hfrw2_2 .x8 (by decide), hfrw2_1 .x8 (by decide), hs0_w1, bv64_add_off s0 80 _ rfl]; exact (bSlot hlay (j := 2) (by decide)).acc16.1)
    (by rw [hfrw2_2 .x8 (by decide), hfrw2_1 .x8 (by decide), hs0_w1, bv64_add_off s0 80 _ rfl]; exact (bSlot hlay (j := 2) (by decide)).acc16.2 false)
    with ⟨wr2_3, hrw2_3, hpcw2_3, hmw2_3, hrdw2_3, hfrw2_3⟩
  have ht0_w2b : wr2_3.getReg .x5 = BitVec.ofInt 64 (B 2 2) := by
    rw [hrdw2_3 (by decide), hfrw2_2 .x8 (by decide), hfrw2_1 .x8 (by decide), hs0_w1, bv64_add_off s0 80 _ rfl]
    simp only [MachineState.getMem, hmw2_2, hmw2_1]; exact hB_w1 2 2
  rcases step_mul (regions := regions) (Prog.f_349 wr2_3 hpcw2_3) hpcw2_3
    with ⟨wr2_4, hrw2_4, hpcw2_4, hmw2_4, hrdw2_4, hfrw2_4⟩
  have ht2_w2a : wr2_4.getReg .x7 = BitVec.ofInt 64 (z2 * B 2 2) := by
    rw [hrdw2_4 (by decide), hfrw2_3 .x21 (by decide), hfrw2_2 .x21 (by decide), hfrw2_1 .x21 (by decide), hs5_w1, ht0_w2b, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_350 wr2_4 hpcw2_4) hpcw2_4
    with ⟨wr2_5, hrw2_5, hpcw2_5, hmw2_5, hrdw2_5, hfrw2_5⟩
  have ht1_w2b : wr2_5.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 2 + z2 * B 2 2) := by
    rw [hrdw2_5 (by decide), hfrw2_4 .x6 (by decide), hfrw2_3 .x6 (by decide), ht1_w2a, ht2_w2a, bv64_ofInt_add]
  have hs0_w25 : wr2_5.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfrw2_5 .x8 (by decide), hfrw2_4 .x8 (by decide), hfrw2_3 .x8 (by decide), hfrw2_2 .x8 (by decide), hfrw2_1 .x8 (by decide), hs0_w1]
  rcases step_ld (Prog.f_351 wr2_5 hpcw2_5) hpcw2_5
    (by rw [hs0_w25, bv64_add_off s0 112 _ rfl]; exact (bSlot hlay (j := 3) (by decide)).acc16.1)
    (by rw [hs0_w25, bv64_add_off s0 112 _ rfl]; exact (bSlot hlay (j := 3) (by decide)).acc16.2 false)
    with ⟨wr2_6, hrw2_6, hpcw2_6, hmw2_6, hrdw2_6, hfrw2_6⟩
  have hmw2_50 : wr2_5.mem = wr1_12.mem := hmw2_5.trans (hmw2_4.trans (hmw2_3.trans (hmw2_2.trans hmw2_1)))
  have ht0_w2c : wr2_6.getReg .x5 = BitVec.ofInt 64 (B 3 2) := by
    rw [hrdw2_6 (by decide), hs0_w25, bv64_add_off s0 112 _ rfl]
    simp only [MachineState.getMem, hmw2_50]; exact hB_w1 3 2
  rcases step_mul (regions := regions) (Prog.f_352 wr2_6 hpcw2_6) hpcw2_6
    with ⟨wr2_7, hrw2_7, hpcw2_7, hmw2_7, hrdw2_7, hfrw2_7⟩
  have ht2_w2b : wr2_7.getReg .x7 = BitVec.ofInt 64 (z3 * B 3 2) := by
    rw [hrdw2_7 (by decide), hfrw2_6 .x20 (by decide), hfrw2_5 .x20 (by decide), hfrw2_4 .x20 (by decide),
        hfrw2_3 .x20 (by decide), hfrw2_2 .x20 (by decide), hfrw2_1 .x20 (by decide), hs4_w1, ht0_w2c, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_353 wr2_7 hpcw2_7) hpcw2_7
    with ⟨wr2_8, hrw2_8, hpcw2_8, hmw2_8, hrdw2_8, hfrw2_8⟩
  have ht1_w2c : wr2_8.getReg .x6 = BitVec.ofInt 64 (w 2) := by
    rw [hrdw2_8 (by decide), hfrw2_7 .x6 (by decide), hfrw2_6 .x6 (by decide), ht1_w2b, ht2_w2b, bv64_ofInt_add]
  have hs0_w28 : wr2_8.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfrw2_8 .x8 (by decide), hfrw2_7 .x8 (by decide), hfrw2_6 .x8 (by decide), hs0_w25]
  rcases step_sd (Prog.f_354 wr2_8 hpcw2_8) hpcw2_8
    (by rw [hs0_w28, bv64_add_off s0 1584 _ rfl]; exact (hslot_w.acc16).1)
    (by rw [hs0_w28, bv64_add_off s0 1584 _ rfl]; exact (hslot_w.acc16).2 true)
    with ⟨wr2_9, hrw2_9, hpcw2_9, hmw2_eq, hmw2_ne, hregw2_9⟩
  rw [hs0_w28, bv64_add_off s0 1584 _ rfl, ht1_w2c] at hmw2_eq
  rw [hs0_w28, bv64_add_off s0 1584 _ rfl] at hmw2_ne
  have hmw2_80 : wr2_8.mem = wr1_12.mem := hmw2_8.trans (hmw2_7.trans (hmw2_6.trans hmw2_50))
  have hB_w29 : BasisInMem wr2_9 s0 B := by
    intro c row; rw [hmw2_ne _ (hne_bw c.val row.val c.isLt row.isLt 1584 (by decide) (by decide))]; simp only [MachineState.getMem, hmw2_80]; exact hB_w1 c row
  rcases step_ld (Prog.f_355 wr2_9 hpcw2_9) hpcw2_9
    (by rw [hregw2_9, hs0_w28, bv64_add_off s0 16 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc16.1)
    (by rw [hregw2_9, hs0_w28, bv64_add_off s0 16 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc16.2 false)
    with ⟨wr2_10, hrw2_10, hpcw2_10, hmw2_10, hrdw2_10, hfrw2_10⟩
  have ht0_w2d : wr2_10.getReg .x5 = BitVec.ofInt 64 (B 0 2) := by
    rw [hrdw2_10 (by decide), hregw2_9, hs0_w28, bv64_add_off s0 16 _ rfl]; exact hB_w29 0 2
  rcases step_mul (regions := regions) (Prog.f_356 wr2_10 hpcw2_10) hpcw2_10
    with ⟨wr2_11, hrw2_11, hpcw2_11, hmw2_11, hrdw2_11, hfrw2_11⟩
  have ht2_w2c : wr2_11.getReg .x7 = BitVec.ofInt 64 (w 2 * B 0 2) := by
    rw [hrdw2_11 (by decide), hfrw2_10 .x6 (by decide), hregw2_9, ht1_w2c, ht0_w2d, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_357 wr2_11 hpcw2_11) hpcw2_11
    with ⟨wr2_12, hrw2_12, hpcw2_12, hmw2_12, hrdw2_12, hfrw2_12⟩
  have hmw2_12_9 : wr2_12.mem = wr2_9.mem := hmw2_12.trans (hmw2_11.trans hmw2_10)
  have hB_w2 : BasisInMem wr2_12 s0 B := fun c row => by simp only [MachineState.getMem, hmw2_12_9]; exact hB_w29 c row
  have hsregs_w2 : PreservesSRegs wr1_12 wr2_12 :=
    ((((PreservesSRegs.refl wr1_12).step hfrw2_1 (by decide) |>.step hfrw2_2 (by decide)
      |>.step hfrw2_3 (by decide) |>.step hfrw2_4 (by decide) |>.step hfrw2_5 (by decide)
      |>.step hfrw2_6 (by decide) |>.step hfrw2_7 (by decide) |>.step hfrw2_8 (by decide)).of_all hregw2_9)
      |>.step hfrw2_10 (by decide) |>.step hfrw2_11 (by decide) |>.step hfrw2_12 (by decide))
  have hs0_w2 : wr2_12.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_w2 .x8 (by decide), hs0_w1]
  have hs4_w2 : wr2_12.getReg .x20 = BitVec.ofInt 64 z3 := by rw [hsregs_w2 .x20 (by decide), hs4_w1]
  have hs5_w2 : wr2_12.getReg .x21 = BitVec.ofInt 64 z2 := by rw [hsregs_w2 .x21 (by decide), hs5_w1]
  have hs6_w2 : wr2_12.getReg .x22 = BitVec.ofInt 64 z1 := by rw [hsregs_w2 .x22 (by decide), hs6_w1]
  have ht6_w2 : wr2_12.getReg .x31 = BitVec.ofInt 64 (w 0 * B 0 0 + w 1 * B 0 1 + w 2 * B 0 2) := by
    rw [hrdw2_12 (by decide), hfrw2_11 .x31 (by decide), hfrw2_10 .x31 (by decide), hregw2_9,
        hfrw2_8 .x31 (by decide), hfrw2_7 .x31 (by decide), hfrw2_6 .x31 (by decide),
        hfrw2_5 .x31 (by decide), hfrw2_4 .x31 (by decide), hfrw2_3 .x31 (by decide),
        hfrw2_2 .x31 (by decide), hfrw2_1 .x31 (by decide), ht6_w1, ht2_w2c, bv64_ofInt_add]
    
  -- w row 3 (insns 358..369)
  rcases step_ld (Prog.f_358 wr2_12 hpcw2_12) hpcw2_12
    (by rw [hs0_w2, bv64_add_off s0 56 _ rfl]; exact (bSlot hlay (j := 1) (by decide)).acc24.1)
    (by rw [hs0_w2, bv64_add_off s0 56 _ rfl]; exact (bSlot hlay (j := 1) (by decide)).acc24.2 false)
    with ⟨wr3_1, hrw3_1, hpcw3_1, hmw3_1, hrdw3_1, hfrw3_1⟩
  have ht0_w3a : wr3_1.getReg .x5 = BitVec.ofInt 64 (B 1 3) := by
    rw [hrdw3_1 (by decide), hs0_w2, bv64_add_off s0 56 _ rfl]; exact hB_w2 1 3
  rcases step_mul (regions := regions) (Prog.f_359 wr3_1 hpcw3_1) hpcw3_1
    with ⟨wr3_2, hrw3_2, hpcw3_2, hmw3_2, hrdw3_2, hfrw3_2⟩
  have ht1_w3a : wr3_2.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 3) := by
    rw [hrdw3_2 (by decide), hfrw3_1 .x22 (by decide), hs6_w2, ht0_w3a, bv64_ofInt_mul]
  rcases step_ld (Prog.f_360 wr3_2 hpcw3_2) hpcw3_2
    (by rw [hfrw3_2 .x8 (by decide), hfrw3_1 .x8 (by decide), hs0_w2, bv64_add_off s0 88 _ rfl]; exact (bSlot hlay (j := 2) (by decide)).acc24.1)
    (by rw [hfrw3_2 .x8 (by decide), hfrw3_1 .x8 (by decide), hs0_w2, bv64_add_off s0 88 _ rfl]; exact (bSlot hlay (j := 2) (by decide)).acc24.2 false)
    with ⟨wr3_3, hrw3_3, hpcw3_3, hmw3_3, hrdw3_3, hfrw3_3⟩
  have ht0_w3b : wr3_3.getReg .x5 = BitVec.ofInt 64 (B 2 3) := by
    rw [hrdw3_3 (by decide), hfrw3_2 .x8 (by decide), hfrw3_1 .x8 (by decide), hs0_w2, bv64_add_off s0 88 _ rfl]
    simp only [MachineState.getMem, hmw3_2, hmw3_1]; exact hB_w2 2 3
  rcases step_mul (regions := regions) (Prog.f_361 wr3_3 hpcw3_3) hpcw3_3
    with ⟨wr3_4, hrw3_4, hpcw3_4, hmw3_4, hrdw3_4, hfrw3_4⟩
  have ht2_w3a : wr3_4.getReg .x7 = BitVec.ofInt 64 (z2 * B 2 3) := by
    rw [hrdw3_4 (by decide), hfrw3_3 .x21 (by decide), hfrw3_2 .x21 (by decide), hfrw3_1 .x21 (by decide), hs5_w2, ht0_w3b, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_362 wr3_4 hpcw3_4) hpcw3_4
    with ⟨wr3_5, hrw3_5, hpcw3_5, hmw3_5, hrdw3_5, hfrw3_5⟩
  have ht1_w3b : wr3_5.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 3 + z2 * B 2 3) := by
    rw [hrdw3_5 (by decide), hfrw3_4 .x6 (by decide), hfrw3_3 .x6 (by decide), ht1_w3a, ht2_w3a, bv64_ofInt_add]
  have hs0_w35 : wr3_5.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfrw3_5 .x8 (by decide), hfrw3_4 .x8 (by decide), hfrw3_3 .x8 (by decide), hfrw3_2 .x8 (by decide), hfrw3_1 .x8 (by decide), hs0_w2]
  rcases step_ld (Prog.f_363 wr3_5 hpcw3_5) hpcw3_5
    (by rw [hs0_w35, bv64_add_off s0 120 _ rfl]; exact (bSlot hlay (j := 3) (by decide)).acc24.1)
    (by rw [hs0_w35, bv64_add_off s0 120 _ rfl]; exact (bSlot hlay (j := 3) (by decide)).acc24.2 false)
    with ⟨wr3_6, hrw3_6, hpcw3_6, hmw3_6, hrdw3_6, hfrw3_6⟩
  have hmw3_50 : wr3_5.mem = wr2_12.mem := hmw3_5.trans (hmw3_4.trans (hmw3_3.trans (hmw3_2.trans hmw3_1)))
  have ht0_w3c : wr3_6.getReg .x5 = BitVec.ofInt 64 (B 3 3) := by
    rw [hrdw3_6 (by decide), hs0_w35, bv64_add_off s0 120 _ rfl]
    simp only [MachineState.getMem, hmw3_50]; exact hB_w2 3 3
  rcases step_mul (regions := regions) (Prog.f_364 wr3_6 hpcw3_6) hpcw3_6
    with ⟨wr3_7, hrw3_7, hpcw3_7, hmw3_7, hrdw3_7, hfrw3_7⟩
  have ht2_w3b : wr3_7.getReg .x7 = BitVec.ofInt 64 (z3 * B 3 3) := by
    rw [hrdw3_7 (by decide), hfrw3_6 .x20 (by decide), hfrw3_5 .x20 (by decide), hfrw3_4 .x20 (by decide),
        hfrw3_3 .x20 (by decide), hfrw3_2 .x20 (by decide), hfrw3_1 .x20 (by decide), hs4_w2, ht0_w3c, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_365 wr3_7 hpcw3_7) hpcw3_7
    with ⟨wr3_8, hrw3_8, hpcw3_8, hmw3_8, hrdw3_8, hfrw3_8⟩
  have ht1_w3c : wr3_8.getReg .x6 = BitVec.ofInt 64 (w 3) := by
    rw [hrdw3_8 (by decide), hfrw3_7 .x6 (by decide), hfrw3_6 .x6 (by decide), ht1_w3b, ht2_w3b, bv64_ofInt_add]
  have hs0_w38 : wr3_8.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfrw3_8 .x8 (by decide), hfrw3_7 .x8 (by decide), hfrw3_6 .x8 (by decide), hs0_w35]
  rcases step_sd (Prog.f_366 wr3_8 hpcw3_8) hpcw3_8
    (by rw [hs0_w38, bv64_add_off s0 1592 _ rfl]; exact (hslot_w.acc24).1)
    (by rw [hs0_w38, bv64_add_off s0 1592 _ rfl]; exact (hslot_w.acc24).2 true)
    with ⟨wr3_9, hrw3_9, hpcw3_9, hmw3_eq, hmw3_ne, hregw3_9⟩
  rw [hs0_w38, bv64_add_off s0 1592 _ rfl, ht1_w3c] at hmw3_eq
  rw [hs0_w38, bv64_add_off s0 1592 _ rfl] at hmw3_ne
  have hmw3_80 : wr3_8.mem = wr2_12.mem := hmw3_8.trans (hmw3_7.trans (hmw3_6.trans hmw3_50))
  have hB_w39 : BasisInMem wr3_9 s0 B := by
    intro c row; rw [hmw3_ne _ (hne_bw c.val row.val c.isLt row.isLt 1592 (by decide) (by decide))]; simp only [MachineState.getMem, hmw3_80]; exact hB_w2 c row
  rcases step_ld (Prog.f_367 wr3_9 hpcw3_9) hpcw3_9
    (by rw [hregw3_9, hs0_w38, bv64_add_off s0 24 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc24.1)
    (by rw [hregw3_9, hs0_w38, bv64_add_off s0 24 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc24.2 false)
    with ⟨wr3_10, hrw3_10, hpcw3_10, hmw3_10, hrdw3_10, hfrw3_10⟩
  have ht0_w3d : wr3_10.getReg .x5 = BitVec.ofInt 64 (B 0 3) := by
    rw [hrdw3_10 (by decide), hregw3_9, hs0_w38, bv64_add_off s0 24 _ rfl]; exact hB_w39 0 3
  rcases step_mul (regions := regions) (Prog.f_368 wr3_10 hpcw3_10) hpcw3_10
    with ⟨wr3_11, hrw3_11, hpcw3_11, hmw3_11, hrdw3_11, hfrw3_11⟩
  have ht2_w3c : wr3_11.getReg .x7 = BitVec.ofInt 64 (w 3 * B 0 3) := by
    rw [hrdw3_11 (by decide), hfrw3_10 .x6 (by decide), hregw3_9, ht1_w3c, ht0_w3d, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_369 wr3_11 hpcw3_11) hpcw3_11
    with ⟨wr3_12, hrw3_12, hpcw3_12, hmw3_12, hrdw3_12, hfrw3_12⟩
  have hmw3_12_9 : wr3_12.mem = wr3_9.mem := hmw3_12.trans (hmw3_11.trans hmw3_10)
  have hB_w3 : BasisInMem wr3_12 s0 B := fun c row => by simp only [MachineState.getMem, hmw3_12_9]; exact hB_w39 c row
  have hsregs_w3 : PreservesSRegs wr2_12 wr3_12 :=
    ((((PreservesSRegs.refl wr2_12).step hfrw3_1 (by decide) |>.step hfrw3_2 (by decide)
      |>.step hfrw3_3 (by decide) |>.step hfrw3_4 (by decide) |>.step hfrw3_5 (by decide)
      |>.step hfrw3_6 (by decide) |>.step hfrw3_7 (by decide) |>.step hfrw3_8 (by decide)).of_all hregw3_9)
      |>.step hfrw3_10 (by decide) |>.step hfrw3_11 (by decide) |>.step hfrw3_12 (by decide))
  have hs0_w3 : wr3_12.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_w3 .x8 (by decide), hs0_w2]
  have hs4_w3 : wr3_12.getReg .x20 = BitVec.ofInt 64 z3 := by rw [hsregs_w3 .x20 (by decide), hs4_w2]
  have hs5_w3 : wr3_12.getReg .x21 = BitVec.ofInt 64 z2 := by rw [hsregs_w3 .x21 (by decide), hs5_w2]
  have hs6_w3 : wr3_12.getReg .x22 = BitVec.ofInt 64 z1 := by rw [hsregs_w3 .x22 (by decide), hs6_w2]
  have ht6_w3 : wr3_12.getReg .x31 = BitVec.ofInt 64 (dot4 w (B 0)) := by
    rw [hrdw3_12 (by decide), hfrw3_11 .x31 (by decide), hfrw3_10 .x31 (by decide), hregw3_9,
        hfrw3_8 .x31 (by decide), hfrw3_7 .x31 (by decide), hfrw3_6 .x31 (by decide),
        hfrw3_5 .x31 (by decide), hfrw3_4 .x31 (by decide), hfrw3_3 .x31 (by decide),
        hfrw3_2 .x31 (by decide), hfrw3_1 .x31 (by decide), ht6_w2, ht2_w3c, bv64_ofInt_add]
    unfold dot4; congr 1
  have hsregs_w : PreservesSRegs s1 wr3_12 :=
    (((hsregs2.trans hsregs_w0).trans hsregs_w1).trans hsregs_w2).trans hsregs_w3
  have hw_mem : ∀ r : Fin 4, wr3_12.getMem (BitVec.ofNat 64 (s0 + 1568 + 8 * r.val)) = BitVec.ofInt 64 (w r) := by
    intro r; simp only [MachineState.getMem, hmw3_12_9]; change wr3_9.getMem _ = _
    fin_cases r <;> dsimp
    · rw [hmw3_ne _ (by simpa using hne_ww 0 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw3_80, hmw2_12_9]; change wr2_9.getMem _ = _
      rw [hmw2_ne _ (by simpa using hne_ww 0 16 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw2_80, hmw1_12_9]; change wr1_9.getMem _ = _
      rw [hmw1_ne _ (by simpa using hne_ww 0 8 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw1_80, hmw0_12_9]; exact hmw0_eq
    · rw [hmw3_ne _ (hne_ww 8 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw3_80, hmw2_12_9]; change wr2_9.getMem _ = _
      rw [hmw2_ne _ (hne_ww 8 16 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw2_80, hmw1_12_9]; exact hmw1_eq
    · rw [hmw3_ne _ (hne_ww 16 24 (by omega) (by omega) (by omega))]
      simp only [MachineState.getMem, hmw3_80, hmw2_12_9]; exact hmw2_eq
    · exact hmw3_eq
  have hmo_w : MemEqOutside s1 wr3_12 (s0 + 1568) (s0 + 1600) := by
    intro a ha
    have hna : ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (s0 + 1568 + d) := by
      intro d hd h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
    simp only [MachineState.getMem, hmw3_12_9]; change wr3_9.getMem a = _
    rw [hmw3_ne a (hna 24 (by omega))]; simp only [MachineState.getMem, hmw3_80, hmw2_12_9]; change wr2_9.getMem a = _
    rw [hmw2_ne a (hna 16 (by omega))]; simp only [MachineState.getMem, hmw2_80, hmw1_12_9]; change wr1_9.getMem a = _
    rw [hmw1_ne a (hna 8 (by omega))]; simp only [MachineState.getMem, hmw1_80, hmw0_12_9]; change wr0_9.getMem a = _
    rw [hmw0_ne a (by simpa using hna 0 (by omega))]; simp only [MachineState.getMem, hmw0_80, hm2]
  have hrun : RunsWithin regions Prog.image s1 wr3_12 65 :=
    (hr2
      |>.thenDo hrw0_1 |>.thenDo hrw0_2 |>.thenDo hrw0_3 |>.thenDo hrw0_4 |>.thenDo hrw0_5 |>.thenDo hrw0_6
      |>.thenDo hrw0_7 |>.thenDo hrw0_8 |>.thenDo hrw0_9 |>.thenDo hrw0_10 |>.thenDo hrw0_11 |>.thenDo hrw0_12
      |>.thenDo hrw1_1 |>.thenDo hrw1_2 |>.thenDo hrw1_3 |>.thenDo hrw1_4 |>.thenDo hrw1_5 |>.thenDo hrw1_6
      |>.thenDo hrw1_7 |>.thenDo hrw1_8 |>.thenDo hrw1_9 |>.thenDo hrw1_10 |>.thenDo hrw1_11 |>.thenDo hrw1_12
      |>.thenDo hrw2_1 |>.thenDo hrw2_2 |>.thenDo hrw2_3 |>.thenDo hrw2_4 |>.thenDo hrw2_5 |>.thenDo hrw2_6
      |>.thenDo hrw2_7 |>.thenDo hrw2_8 |>.thenDo hrw2_9 |>.thenDo hrw2_10 |>.thenDo hrw2_11 |>.thenDo hrw2_12
      |>.thenDo hrw3_1 |>.thenDo hrw3_2 |>.thenDo hrw3_3 |>.thenDo hrw3_4 |>.thenDo hrw3_5 |>.thenDo hrw3_6
      |>.thenDo hrw3_7 |>.thenDo hrw3_8 |>.thenDo hrw3_9 |>.thenDo hrw3_10 |>.thenDo hrw3_11 |>.thenDo hrw3_12).mono (by decide)
  exact ⟨wr3_12, hrun, hpcw3_12, hsregs_w, ht6_w3, hB_w3, hw_mem, hmo_w⟩

/-- Compute `v = w + z0 * B 0` into `a0..a3` and `normSq4 v` into `t6` (`378..401`, ≤ 32 cycles). -/
private theorem step_svp_v {regions : MemoryRegions} {s : State}
    {s0 : Nat} {B : Mat4} {w : Vec4} {z0 : Int}
    (hlay : ValidScratch regions s0)
    (hpc : s.pc = pcOf 378)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (ht5 : s.getReg .x30 = BitVec.ofInt 64 z0)
    (hB : BasisInMem s s0 B)
    (hw_mem : ∀ r : Fin 4, s.getMem (BitVec.ofNat 64 (s0 + 1568 + 8 * r.val)) = BitVec.ofInt 64 (w r)) :
    let v : Vec4 := fun r => w r + z0 * B 0 r
    ∃ s', RunsWithin regions Prog.image s s' 32 ∧
      s'.pc = pcOf 401 ∧
      s'.mem = s.mem ∧
      PreservesSRegs s s' ∧
      s'.getReg .x10 = BitVec.ofInt 64 (v 0) ∧
      s'.getReg .x11 = BitVec.ofInt 64 (v 1) ∧
      s'.getReg .x12 = BitVec.ofInt 64 (v 2) ∧
      s'.getReg .x13 = BitVec.ofInt 64 (v 3) ∧
      s'.getReg .x31 = BitVec.ofInt 64 (normSq4 v) := by
  intro v
  have hslot_w := tmpSlot hlay (off := 1568) (by decide) (by decide)
  -- v row 0 (insns 378..382)
  rcases step_ld (Prog.f_378 s hpc) hpc
    (by rw [hs0, bv64_add_off s0 1568 _ rfl]; exact (hslot_w.acc0).1)
    (by rw [hs0, bv64_add_off s0 1568 _ rfl]; exact (hslot_w.acc0).2 false)
    with ⟨vr0_1, hrv0_1, hpcv0_1, hmv0_1, hrdv0_1, hfrv0_1⟩
  have ht0_v0 : vr0_1.getReg .x5 = BitVec.ofInt 64 (w 0) := by
    rw [hrdv0_1 (by decide), hs0, bv64_add_off s0 1568 _ rfl]; exact hw_mem 0
  rcases step_ld (Prog.f_379 vr0_1 hpcv0_1) hpcv0_1
    (by rw [hfrv0_1 .x8 (by decide), hs0, bv64_add_zero]; exact (bSlot hlay (j := 0) (by decide)).acc0.1)
    (by rw [hfrv0_1 .x8 (by decide), hs0, bv64_add_zero]; exact (bSlot hlay (j := 0) (by decide)).acc0.2 false)
    with ⟨vr0_2, hrv0_2, hpcv0_2, hmv0_2, hrdv0_2, hfrv0_2⟩
  have ht1_v0a : vr0_2.getReg .x6 = BitVec.ofInt 64 (B 0 0) := by
    rw [hrdv0_2 (by decide), hfrv0_1 .x8 (by decide), hs0, bv64_add_zero]
    simp only [MachineState.getMem, hmv0_1]; exact hB 0 0
  rcases step_mul (regions := regions) (Prog.f_380 vr0_2 hpcv0_2) hpcv0_2
    with ⟨vr0_3, hrv0_3, hpcv0_3, hmv0_3, hrdv0_3, hfrv0_3⟩
  have ht1_v0b : vr0_3.getReg .x6 = BitVec.ofInt 64 (z0 * B 0 0) := by
    rw [hrdv0_3 (by decide), hfrv0_2 .x30 (by decide), hfrv0_1 .x30 (by decide), ht5, ht1_v0a, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_381 vr0_3 hpcv0_3) hpcv0_3
    with ⟨vr0_4, hrv0_4, hpcv0_4, hmv0_4, hrdv0_4, hfrv0_4⟩
  have ha0_v0 : vr0_4.getReg .x10 = BitVec.ofInt 64 (v 0) := by
    rw [hrdv0_4 (by decide), hfrv0_3 .x5 (by decide), hfrv0_2 .x5 (by decide), ht0_v0, ht1_v0b, bv64_ofInt_add]
  rcases step_mul (regions := regions) (Prog.f_382 vr0_4 hpcv0_4) hpcv0_4
    with ⟨vr0_end, hrv0_5, hpcv0_end, hmv0_5, hrdv0_5, hfrv0_5⟩
  have hmv0_s : vr0_end.mem = s.mem := hmv0_5.trans (hmv0_4.trans (hmv0_3.trans (hmv0_2.trans hmv0_1)))
  have hsregs_v0 : PreservesSRegs s vr0_end :=
    ((PreservesSRegs.refl s).step hfrv0_1 (by decide) |>.step hfrv0_2 (by decide)
      |>.step hfrv0_3 (by decide) |>.step hfrv0_4 (by decide) |>.step hfrv0_5 (by decide))
  have hs0_v0 : vr0_end.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_v0 .x8 (by decide), hs0]
  have ht5_v0 : vr0_end.getReg .x30 = BitVec.ofInt 64 z0 := by
    rw [hfrv0_5 .x30 (by decide), hfrv0_4 .x30 (by decide), hfrv0_3 .x30 (by decide), hfrv0_2 .x30 (by decide), hfrv0_1 .x30 (by decide), ht5]
  have ha0_v0e : vr0_end.getReg .x10 = BitVec.ofInt 64 (v 0) := by rw [hfrv0_5 .x10 (by decide), ha0_v0]
  have ht6_v0 : vr0_end.getReg .x31 = BitVec.ofInt 64 (v 0 * v 0) := by
    rw [hrdv0_5 (by decide), ha0_v0, bv64_ofInt_mul]
  -- v row 1 (insns 383..388)
  rcases step_ld (Prog.f_383 vr0_end hpcv0_end) hpcv0_end
    (by rw [hs0_v0, bv64_add_off s0 1576 _ rfl]; exact (hslot_w.acc8).1)
    (by rw [hs0_v0, bv64_add_off s0 1576 _ rfl]; exact (hslot_w.acc8).2 false)
    with ⟨vr1_1, hrv1_1, hpcv1_1, hmv1_1, hrdv1_1, hfrv1_1⟩
  have ht0_v1 : vr1_1.getReg .x5 = BitVec.ofInt 64 (w 1) := by
    rw [hrdv1_1 (by decide), hs0_v0, bv64_add_off s0 1576 _ rfl]; simp only [MachineState.getMem, hmv0_s]; exact hw_mem 1
  rcases step_ld (Prog.f_384 vr1_1 hpcv1_1) hpcv1_1
    (by rw [hfrv1_1 .x8 (by decide), hs0_v0, bv64_add_off s0 8 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc8.1)
    (by rw [hfrv1_1 .x8 (by decide), hs0_v0, bv64_add_off s0 8 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc8.2 false)
    with ⟨vr1_2, hrv1_2, hpcv1_2, hmv1_2, hrdv1_2, hfrv1_2⟩
  have ht1_v1a : vr1_2.getReg .x6 = BitVec.ofInt 64 (B 0 1) := by
    rw [hrdv1_2 (by decide), hfrv1_1 .x8 (by decide), hs0_v0, bv64_add_off s0 8 _ rfl]
    simp only [MachineState.getMem, hmv1_1, hmv0_s]; exact hB 0 1
  rcases step_mul (regions := regions) (Prog.f_385 vr1_2 hpcv1_2) hpcv1_2
    with ⟨vr1_3, hrv1_3, hpcv1_3, hmv1_3, hrdv1_3, hfrv1_3⟩
  have ht1_v1b : vr1_3.getReg .x6 = BitVec.ofInt 64 (z0 * B 0 1) := by
    rw [hrdv1_3 (by decide), hfrv1_2 .x30 (by decide), hfrv1_1 .x30 (by decide), ht5_v0, ht1_v1a, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_386 vr1_3 hpcv1_3) hpcv1_3
    with ⟨vr1_4, hrv1_4, hpcv1_4, hmv1_4, hrdv1_4, hfrv1_4⟩
  have ha1_v1 : vr1_4.getReg .x11 = BitVec.ofInt 64 (v 1) := by
    rw [hrdv1_4 (by decide), hfrv1_3 .x5 (by decide), hfrv1_2 .x5 (by decide), ht0_v1, ht1_v1b, bv64_ofInt_add]
  rcases step_mul (regions := regions) (Prog.f_387 vr1_4 hpcv1_4) hpcv1_4
    with ⟨vr1_5, hrv1_5, hpcv1_5, hmv1_5, hrdv1_5, hfrv1_5⟩
  have ht2_v1 : vr1_5.getReg .x7 = BitVec.ofInt 64 (v 1 * v 1) := by
    rw [hrdv1_5 (by decide), ha1_v1, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_388 vr1_5 hpcv1_5) hpcv1_5
    with ⟨vr1_end, hrv1_6, hpcv1_end, hmv1_6, hrdv1_6, hfrv1_6⟩
  have hmv1_s : vr1_end.mem = s.mem := hmv1_6.trans (hmv1_5.trans (hmv1_4.trans (hmv1_3.trans (hmv1_2.trans (hmv1_1.trans hmv0_s)))))
  have hsregs_v1 : PreservesSRegs vr0_end vr1_end :=
    ((PreservesSRegs.refl vr0_end).step hfrv1_1 (by decide) |>.step hfrv1_2 (by decide)
      |>.step hfrv1_3 (by decide) |>.step hfrv1_4 (by decide) |>.step hfrv1_5 (by decide) |>.step hfrv1_6 (by decide))
  have hs0_v1 : vr1_end.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_v1 .x8 (by decide), hs0_v0]
  have ht5_v1 : vr1_end.getReg .x30 = BitVec.ofInt 64 z0 := by
    rw [hfrv1_6 .x30 (by decide), hfrv1_5 .x30 (by decide), hfrv1_4 .x30 (by decide),
        hfrv1_3 .x30 (by decide), hfrv1_2 .x30 (by decide), hfrv1_1 .x30 (by decide), ht5_v0]
  have ha0_v1e : vr1_end.getReg .x10 = BitVec.ofInt 64 (v 0) := by
    rw [hfrv1_6 .x10 (by decide), hfrv1_5 .x10 (by decide), hfrv1_4 .x10 (by decide),
        hfrv1_3 .x10 (by decide), hfrv1_2 .x10 (by decide), hfrv1_1 .x10 (by decide), ha0_v0e]
  have ha1_v1e : vr1_end.getReg .x11 = BitVec.ofInt 64 (v 1) := by
    rw [hfrv1_6 .x11 (by decide), hfrv1_5 .x11 (by decide), ha1_v1]
  have ht6_v1 : vr1_end.getReg .x31 = BitVec.ofInt 64 (v 0 * v 0 + v 1 * v 1) := by
    rw [hrdv1_6 (by decide), hfrv1_5 .x31 (by decide), hfrv1_4 .x31 (by decide), hfrv1_3 .x31 (by decide),
        hfrv1_2 .x31 (by decide), hfrv1_1 .x31 (by decide), ht6_v0, ht2_v1, bv64_ofInt_add]
    
  -- v row 2 (insns 389..394)
  rcases step_ld (Prog.f_389 vr1_end hpcv1_end) hpcv1_end
    (by rw [hs0_v1, bv64_add_off s0 1584 _ rfl]; exact (hslot_w.acc16).1)
    (by rw [hs0_v1, bv64_add_off s0 1584 _ rfl]; exact (hslot_w.acc16).2 false)
    with ⟨vr2_1, hrv2_1, hpcv2_1, hmv2_1, hrdv2_1, hfrv2_1⟩
  have ht0_v2 : vr2_1.getReg .x5 = BitVec.ofInt 64 (w 2) := by
    rw [hrdv2_1 (by decide), hs0_v1, bv64_add_off s0 1584 _ rfl]; simp only [MachineState.getMem, hmv1_s]; exact hw_mem 2
  rcases step_ld (Prog.f_390 vr2_1 hpcv2_1) hpcv2_1
    (by rw [hfrv2_1 .x8 (by decide), hs0_v1, bv64_add_off s0 16 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc16.1)
    (by rw [hfrv2_1 .x8 (by decide), hs0_v1, bv64_add_off s0 16 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc16.2 false)
    with ⟨vr2_2, hrv2_2, hpcv2_2, hmv2_2, hrdv2_2, hfrv2_2⟩
  have ht1_v2a : vr2_2.getReg .x6 = BitVec.ofInt 64 (B 0 2) := by
    rw [hrdv2_2 (by decide), hfrv2_1 .x8 (by decide), hs0_v1, bv64_add_off s0 16 _ rfl]
    simp only [MachineState.getMem, hmv2_1, hmv1_s]; exact hB 0 2
  rcases step_mul (regions := regions) (Prog.f_391 vr2_2 hpcv2_2) hpcv2_2
    with ⟨vr2_3, hrv2_3, hpcv2_3, hmv2_3, hrdv2_3, hfrv2_3⟩
  have ht1_v2b : vr2_3.getReg .x6 = BitVec.ofInt 64 (z0 * B 0 2) := by
    rw [hrdv2_3 (by decide), hfrv2_2 .x30 (by decide), hfrv2_1 .x30 (by decide), ht5_v1, ht1_v2a, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_392 vr2_3 hpcv2_3) hpcv2_3
    with ⟨vr2_4, hrv2_4, hpcv2_4, hmv2_4, hrdv2_4, hfrv2_4⟩
  have ha2_v2 : vr2_4.getReg .x12 = BitVec.ofInt 64 (v 2) := by
    rw [hrdv2_4 (by decide), hfrv2_3 .x5 (by decide), hfrv2_2 .x5 (by decide), ht0_v2, ht1_v2b, bv64_ofInt_add]
  rcases step_mul (regions := regions) (Prog.f_393 vr2_4 hpcv2_4) hpcv2_4
    with ⟨vr2_5, hrv2_5, hpcv2_5, hmv2_5, hrdv2_5, hfrv2_5⟩
  have ht2_v2 : vr2_5.getReg .x7 = BitVec.ofInt 64 (v 2 * v 2) := by
    rw [hrdv2_5 (by decide), ha2_v2, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_394 vr2_5 hpcv2_5) hpcv2_5
    with ⟨vr2_end, hrv2_6, hpcv2_end, hmv2_6, hrdv2_6, hfrv2_6⟩
  have hmv2_s : vr2_end.mem = s.mem := hmv2_6.trans (hmv2_5.trans (hmv2_4.trans (hmv2_3.trans (hmv2_2.trans (hmv2_1.trans hmv1_s)))))
  have hsregs_v2 : PreservesSRegs vr1_end vr2_end :=
    ((PreservesSRegs.refl vr1_end).step hfrv2_1 (by decide) |>.step hfrv2_2 (by decide)
      |>.step hfrv2_3 (by decide) |>.step hfrv2_4 (by decide) |>.step hfrv2_5 (by decide) |>.step hfrv2_6 (by decide))
  have hs0_v2 : vr2_end.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_v2 .x8 (by decide), hs0_v1]
  have ht5_v2 : vr2_end.getReg .x30 = BitVec.ofInt 64 z0 := by
    rw [hfrv2_6 .x30 (by decide), hfrv2_5 .x30 (by decide), hfrv2_4 .x30 (by decide),
        hfrv2_3 .x30 (by decide), hfrv2_2 .x30 (by decide), hfrv2_1 .x30 (by decide), ht5_v1]
  have ha0_v2e : vr2_end.getReg .x10 = BitVec.ofInt 64 (v 0) := by
    rw [hfrv2_6 .x10 (by decide), hfrv2_5 .x10 (by decide), hfrv2_4 .x10 (by decide),
        hfrv2_3 .x10 (by decide), hfrv2_2 .x10 (by decide), hfrv2_1 .x10 (by decide), ha0_v1e]
  have ha1_v2e : vr2_end.getReg .x11 = BitVec.ofInt 64 (v 1) := by
    rw [hfrv2_6 .x11 (by decide), hfrv2_5 .x11 (by decide), hfrv2_4 .x11 (by decide),
        hfrv2_3 .x11 (by decide), hfrv2_2 .x11 (by decide), hfrv2_1 .x11 (by decide), ha1_v1e]
  have ha2_v2e : vr2_end.getReg .x12 = BitVec.ofInt 64 (v 2) := by
    rw [hfrv2_6 .x12 (by decide), hfrv2_5 .x12 (by decide), ha2_v2]
  have ht6_v2 : vr2_end.getReg .x31 = BitVec.ofInt 64 (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by
    rw [hrdv2_6 (by decide), hfrv2_5 .x31 (by decide), hfrv2_4 .x31 (by decide), hfrv2_3 .x31 (by decide),
        hfrv2_2 .x31 (by decide), hfrv2_1 .x31 (by decide), ht6_v1, ht2_v2, bv64_ofInt_add]
    
  -- v row 3 (insns 395..400)
  rcases step_ld (Prog.f_395 vr2_end hpcv2_end) hpcv2_end
    (by rw [hs0_v2, bv64_add_off s0 1592 _ rfl]; exact (hslot_w.acc24).1)
    (by rw [hs0_v2, bv64_add_off s0 1592 _ rfl]; exact (hslot_w.acc24).2 false)
    with ⟨vr3_1, hrv3_1, hpcv3_1, hmv3_1, hrdv3_1, hfrv3_1⟩
  have ht0_v3 : vr3_1.getReg .x5 = BitVec.ofInt 64 (w 3) := by
    rw [hrdv3_1 (by decide), hs0_v2, bv64_add_off s0 1592 _ rfl]; simp only [MachineState.getMem, hmv2_s]; exact hw_mem 3
  rcases step_ld (Prog.f_396 vr3_1 hpcv3_1) hpcv3_1
    (by rw [hfrv3_1 .x8 (by decide), hs0_v2, bv64_add_off s0 24 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc24.1)
    (by rw [hfrv3_1 .x8 (by decide), hs0_v2, bv64_add_off s0 24 _ rfl]; exact (bSlot hlay (j := 0) (by decide)).acc24.2 false)
    with ⟨vr3_2, hrv3_2, hpcv3_2, hmv3_2, hrdv3_2, hfrv3_2⟩
  have ht1_v3a : vr3_2.getReg .x6 = BitVec.ofInt 64 (B 0 3) := by
    rw [hrdv3_2 (by decide), hfrv3_1 .x8 (by decide), hs0_v2, bv64_add_off s0 24 _ rfl]
    simp only [MachineState.getMem, hmv3_1, hmv2_s]; exact hB 0 3
  rcases step_mul (regions := regions) (Prog.f_397 vr3_2 hpcv3_2) hpcv3_2
    with ⟨vr3_3, hrv3_3, hpcv3_3, hmv3_3, hrdv3_3, hfrv3_3⟩
  have ht1_v3b : vr3_3.getReg .x6 = BitVec.ofInt 64 (z0 * B 0 3) := by
    rw [hrdv3_3 (by decide), hfrv3_2 .x30 (by decide), hfrv3_1 .x30 (by decide), ht5_v2, ht1_v3a, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_398 vr3_3 hpcv3_3) hpcv3_3
    with ⟨vr3_4, hrv3_4, hpcv3_4, hmv3_4, hrdv3_4, hfrv3_4⟩
  have ha3_v3 : vr3_4.getReg .x13 = BitVec.ofInt 64 (v 3) := by
    rw [hrdv3_4 (by decide), hfrv3_3 .x5 (by decide), hfrv3_2 .x5 (by decide), ht0_v3, ht1_v3b, bv64_ofInt_add]
  rcases step_mul (regions := regions) (Prog.f_399 vr3_4 hpcv3_4) hpcv3_4
    with ⟨vr3_5, hrv3_5, hpcv3_5, hmv3_5, hrdv3_5, hfrv3_5⟩
  have ht2_v3 : vr3_5.getReg .x7 = BitVec.ofInt 64 (v 3 * v 3) := by
    rw [hrdv3_5 (by decide), ha3_v3, bv64_ofInt_mul]
  rcases step_add (regions := regions) (Prog.f_400 vr3_5 hpcv3_5) hpcv3_5
    with ⟨vr3_end, hrv3_6, hpcv3_end, hmv3_6, hrdv3_6, hfrv3_6⟩
  have hmv3_s : vr3_end.mem = s.mem := hmv3_6.trans (hmv3_5.trans (hmv3_4.trans (hmv3_3.trans (hmv3_2.trans (hmv3_1.trans hmv2_s)))))
  have hsregs_v3 : PreservesSRegs vr2_end vr3_end :=
    ((PreservesSRegs.refl vr2_end).step hfrv3_1 (by decide) |>.step hfrv3_2 (by decide)
      |>.step hfrv3_3 (by decide) |>.step hfrv3_4 (by decide) |>.step hfrv3_5 (by decide) |>.step hfrv3_6 (by decide))
  have hs0_v3 : vr3_end.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_v3 .x8 (by decide), hs0_v2]
  have ht5_v3 : vr3_end.getReg .x30 = BitVec.ofInt 64 z0 := by
    rw [hfrv3_6 .x30 (by decide), hfrv3_5 .x30 (by decide), hfrv3_4 .x30 (by decide),
        hfrv3_3 .x30 (by decide), hfrv3_2 .x30 (by decide), hfrv3_1 .x30 (by decide), ht5_v2]
  have ha0_v3e : vr3_end.getReg .x10 = BitVec.ofInt 64 (v 0) := by
    rw [hfrv3_6 .x10 (by decide), hfrv3_5 .x10 (by decide), hfrv3_4 .x10 (by decide),
        hfrv3_3 .x10 (by decide), hfrv3_2 .x10 (by decide), hfrv3_1 .x10 (by decide), ha0_v2e]
  have ha1_v3e : vr3_end.getReg .x11 = BitVec.ofInt 64 (v 1) := by
    rw [hfrv3_6 .x11 (by decide), hfrv3_5 .x11 (by decide), hfrv3_4 .x11 (by decide),
        hfrv3_3 .x11 (by decide), hfrv3_2 .x11 (by decide), hfrv3_1 .x11 (by decide), ha1_v2e]
  have ha2_v3e : vr3_end.getReg .x12 = BitVec.ofInt 64 (v 2) := by
    rw [hfrv3_6 .x12 (by decide), hfrv3_5 .x12 (by decide), hfrv3_4 .x12 (by decide),
        hfrv3_3 .x12 (by decide), hfrv3_2 .x12 (by decide), hfrv3_1 .x12 (by decide), ha2_v2e]
  have ha3_v3e : vr3_end.getReg .x13 = BitVec.ofInt 64 (v 3) := by
    rw [hfrv3_6 .x13 (by decide), hfrv3_5 .x13 (by decide), ha3_v3]
  have ht6_v3 : vr3_end.getReg .x31 = BitVec.ofInt 64 (normSq4 v) := by
    rw [hrdv3_6 (by decide), hfrv3_5 .x31 (by decide), hfrv3_4 .x31 (by decide), hfrv3_3 .x31 (by decide),
        hfrv3_2 .x31 (by decide), hfrv3_1 .x31 (by decide), ht6_v2, ht2_v3, bv64_ofInt_add]
    unfold normSq4 dot4; congr 1
  have hsregs_v : PreservesSRegs s vr3_end :=
    ((hsregs_v0.trans hsregs_v1).trans hsregs_v2).trans hsregs_v3
  have hrun : RunsWithin regions Prog.image s vr3_end 32 :=
    (hrv0_1.thenDo hrv0_2 |>.thenDo hrv0_3 |>.thenDo hrv0_4 |>.thenDo hrv0_5
      |>.thenDo hrv1_1 |>.thenDo hrv1_2 |>.thenDo hrv1_3 |>.thenDo hrv1_4 |>.thenDo hrv1_5 |>.thenDo hrv1_6
      |>.thenDo hrv2_1 |>.thenDo hrv2_2 |>.thenDo hrv2_3 |>.thenDo hrv2_4 |>.thenDo hrv2_5 |>.thenDo hrv2_6
      |>.thenDo hrv3_1 |>.thenDo hrv3_2 |>.thenDo hrv3_3 |>.thenDo hrv3_4 |>.thenDo hrv3_5 |>.thenDo hrv3_6).mono (by decide)
  exact ⟨vr3_end, hrun, hpcv3_end, hmv3_s, hsregs_v, ha0_v3e, ha1_v3e, ha2_v3e, ha3_v3e, ht6_v3⟩

/-- Conditionally update `OFF_BEST` and `s7` if `normSq4 v < normSq4 best` (`401..407`, ≤ 6 cycles). -/
private theorem step_svp_update {regions : MemoryRegions} {s : State}
    {s0 : Nat} {v best : Vec4}
    (hlay : ValidScratch regions s0)
    (hv_nn : 0 ≤ normSq4 v) (hv_le : normSq4 v ≤ 2 ^ 46)
    (hb_nn : 0 ≤ normSq4 best) (hb_le : normSq4 best ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 401)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs7 : s.getReg .x23 = BitVec.ofInt 64 (normSq4 best))
    (ha0 : s.getReg .x10 = BitVec.ofInt 64 (v 0)) (ha1 : s.getReg .x11 = BitVec.ofInt 64 (v 1))
    (ha2 : s.getReg .x12 = BitVec.ofInt 64 (v 2)) (ha3 : s.getReg .x13 = BitVec.ofInt 64 (v 3))
    (ht6 : s.getReg .x31 = BitVec.ofInt 64 (normSq4 v))
    (hBest : BestInMem s s0 best) :
    let best' := if normSq4 v < normSq4 best then v else best
    ∃ s', RunsWithin regions Prog.image s s' 6 ∧
      s'.pc = pcOf 407 ∧
      (∀ r, r ∈ [.x8, .x9, .x18, .x20, .x21, .x22, .x24, .x25, .x26] → s'.getReg r = s.getReg r) ∧
      s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
      BestInMem s' s0 best' ∧
      MemEqOutside s s' (s0 + 1536) (s0 + 1568) := by
  intro best'
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot_best := tmpSlot hlay (off := 1536) (by decide) (by decide)
  by_cases hlt_best : normSq4 v < normSq4 best
  · have hbp : best' = v := if_pos hlt_best
    have hslt : BitVec.slt (s.getReg .x31) (s.getReg .x23) = true := by
      rw [ht6, hs7, bv64_slt_ofInt_iff (normSq4 v) (normSq4 best) (by omega) (by omega) (by omega) (by omega)]
      simp [hlt_best]
    rcases step_bge_false (regions := regions) (Prog.f_401 s hpc) hpc hslt
      with ⟨su0, hru0, hpcu0, hmu0, hregu0⟩
    rcases step_addi (regions := regions) (Prog.f_402 su0 hpcu0) hpcu0
      with ⟨su1, hru1, hpcu1, hmu1, hrdu1, hfru1⟩
    have hs7_u1 : su1.getReg .x23 = BitVec.ofInt 64 (normSq4 v) := by
      rw [hrdu1 (by decide), hregu0, ht6, show signExtend12 (0#12) = 0#64 by decide, BitVec.add_zero]
    have hs0_u1 : su1.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfru1 .x8 (by decide), hregu0, hs0]
    rcases step_sd (Prog.f_403 su1 hpcu1) hpcu1 (by rw [hs0_u1, bv64_add_off s0 1536 _ rfl]; exact hslot_best.acc0.1)
      (by rw [hs0_u1, bv64_add_off s0 1536 _ rfl]; exact hslot_best.acc0.2 true)
      with ⟨su2, hru2, hpcu2, hmu2_eq, hmu2_ne, hregu2⟩
    rw [hs0_u1, bv64_add_off s0 1536 _ rfl, hfru1 .x10 (by decide), hregu0, ha0] at hmu2_eq
    rw [hs0_u1, bv64_add_off s0 1536 _ rfl] at hmu2_ne
    rcases step_sd (Prog.f_404 su2 hpcu2) hpcu2 (by rw [hregu2, hs0_u1, bv64_add_off s0 1544 _ rfl]; exact hslot_best.acc8.1)
      (by rw [hregu2, hs0_u1, bv64_add_off s0 1544 _ rfl]; exact hslot_best.acc8.2 true)
      with ⟨su3, hru3, hpcu3, hmu3_eq, hmu3_ne, hregu3⟩
    rw [hregu2, hs0_u1, bv64_add_off s0 1544 _ rfl, hregu2, hfru1 .x11 (by decide), hregu0, ha1] at hmu3_eq
    rw [hregu2, hs0_u1, bv64_add_off s0 1544 _ rfl] at hmu3_ne
    rcases step_sd (Prog.f_405 su3 hpcu3) hpcu3 (by rw [hregu3, hregu2, hs0_u1, bv64_add_off s0 1552 _ rfl]; exact hslot_best.acc16.1)
      (by rw [hregu3, hregu2, hs0_u1, bv64_add_off s0 1552 _ rfl]; exact hslot_best.acc16.2 true)
      with ⟨su4, hru4, hpcu4, hmu4_eq, hmu4_ne, hregu4⟩
    rw [hregu3, hregu2, hs0_u1, bv64_add_off s0 1552 _ rfl, hregu3, hregu2, hfru1 .x12 (by decide), hregu0, ha2] at hmu4_eq
    rw [hregu3, hregu2, hs0_u1, bv64_add_off s0 1552 _ rfl] at hmu4_ne
    rcases step_sd (Prog.f_406 su4 hpcu4) hpcu4 (by rw [hregu4, hregu3, hregu2, hs0_u1, bv64_add_off s0 1560 _ rfl]; exact hslot_best.acc24.1)
      (by rw [hregu4, hregu3, hregu2, hs0_u1, bv64_add_off s0 1560 _ rfl]; exact hslot_best.acc24.2 true)
      with ⟨su5, hru5, hpcu5, hmu5_eq, hmu5_ne, hregu5⟩
    rw [hregu4, hregu3, hregu2, hs0_u1, bv64_add_off s0 1560 _ rfl, hregu4, hregu3, hregu2, hfru1 .x13 (by decide), hregu0, ha3] at hmu5_eq
    rw [hregu4, hregu3, hregu2, hs0_u1, bv64_add_off s0 1560 _ rfl] at hmu5_ne
    have hne_best : ∀ a b : Nat, a ≤ 24 → b ≤ 24 → a ≠ b →
        BitVec.ofNat 64 (s0 + 1536 + a) ≠ BitVec.ofNat 64 (s0 + 1536 + b) := by
      intro a b ha hb hab h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega),
          Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at this; omega
    have hmo_u : MemEqOutside s su5 (s0 + 1536) (s0 + 1568) := by
      intro a ha
      have hna : ∀ d, d ≤ 24 → a ≠ BitVec.ofNat 64 (s0 + 1536 + d) := by
        intro d hd h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
      rw [hmu5_ne a (hna 24 (by decide)), hmu4_ne a (hna 16 (by decide)), hmu3_ne a (hna 8 (by decide)),
          hmu2_ne a (by simpa using hna 0 (by decide))]; simp only [MachineState.getMem, hmu1, hmu0]
    refine ⟨su5, (hru0.thenDo hru1 |>.thenDo hru2 |>.thenDo hru3 |>.thenDo hru4 |>.thenDo hru5).mono (by decide),
      hpcu5, fun r hr => by
        have h23 : r ∉ [.x23] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        rw [hregu5, hregu4, hregu3, hregu2, hfru1 r h23, hregu0],
      by rw [hbp, hregu5, hregu4, hregu3, hregu2, hs7_u1], ?_, hmo_u⟩
    rw [hbp]; intro r; fin_cases r <;> dsimp
    · rw [hmu5_ne _ (hne_best 0 24 (by decide) (by decide) (by decide)),
          hmu4_ne _ (hne_best 0 16 (by decide) (by decide) (by decide)),
          hmu3_ne _ (hne_best 0 8 (by decide) (by decide) (by decide)), hmu2_eq]
    · rw [hmu5_ne _ (hne_best 8 24 (by decide) (by decide) (by decide)),
          hmu4_ne _ (hne_best 8 16 (by decide) (by decide) (by decide)), hmu3_eq]
    · rw [hmu5_ne _ (hne_best 16 24 (by decide) (by decide) (by decide)), hmu4_eq]
    · exact hmu5_eq
  · have hbp : best' = best := if_neg hlt_best
    have hsge : BitVec.slt (s.getReg .x31) (s.getReg .x23) = false := by
      rw [ht6, hs7, bv64_slt_ofInt_iff (normSq4 v) (normSq4 best) (by omega) (by omega) (by omega) (by omega)]
      simp [hlt_best]
    rcases step_bge_true (regions := regions) (target := 407) (Prog.f_401 s hpc) hpc hsge (by decide)
      with ⟨sf, hrf, hpcf, hmf, hregf⟩
    refine ⟨sf, hrf.mono (by decide), hpcf, fun r _ => hregf r,
      by rw [hbp, hregf, hs7], by rw [hbp]; intro r; simp only [MachineState.getMem, hmf]; exact hBest r,
      MemEqOutside.of_eq hmf _ _⟩

/-- Single SVP candidate evaluation (`318..407`, ≤ 120 cycles). -/
private theorem step_svp_cand {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4} {best : Vec4}
    {z3 z2 z1 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 ≤ (if k = 4 then 2 else 0))
    (hz2_lo : -(if 3 ≤ k then 3 else 0) ≤ z2) (hz2_hi : z2 ≤ (if 3 ≤ k then 3 else 0))
    (hz1_lo : -3 ≤ z1) (hz1_hi : z1 ≤ 3)
    (hbest_le0 : normSq4 best ≤ normSq4 (B 0))
    (hbest_ne : best ≠ 0) (hbest_lat : InLattice basis (extractVec hk4 best))
    (hbest_pad : ∀ r : Fin 4, k ≤ r.val → best r = 0)
    (hpc : s.pc = pcOf 318)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs4 : s.getReg .x20 = BitVec.ofInt 64 z3) (hs5 : s.getReg .x21 = BitVec.ofInt 64 z2)
    (hs6 : s.getReg .x22 = BitVec.ofInt 64 z1)
    (hs7 : s.getReg .x23 = BitVec.ofInt 64 (normSq4 best))
    (hs8 : s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)))
    (hs9 : s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0))
    (hs10 : s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0))
    (hB : BasisInMem s s0 B) (hBest : BestInMem s s0 best) :
    ∃ s' best', RunsWithin regions Prog.image s s' 120 ∧
      s'.pc = pcOf 407 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x20 = BitVec.ofInt 64 z3 ∧ s'.getReg .x21 = BitVec.ofInt 64 z2 ∧
      s'.getReg .x22 = BitVec.ofInt 64 z1 ∧
      s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
      s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) ∧
      s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) ∧
      BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
      normSq4 best' ≤ normSq4 best ∧
      ((z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) → normSq4 best' ≤ normSq4 (svpCand B z1 z2 z3)) ∧
      best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
      MemEqOutside s s' (s0 + 1536) (s0 + 1600) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hslot_best := tmpSlot hlay (off := 1536) (by decide) (by decide)
  -- 318..319: t0 = (s4 | s5) | s6
  rcases step_or (regions := regions) (Prog.f_318 s hpc) hpc with ⟨s0a, hr0a, hpc0a, hm0a, hrd0a, hfr0a⟩
  rcases step_or (regions := regions) (Prog.f_319 s0a hpc0a) hpc0a with ⟨s0b, hr0b, hpc0b, hm0b, hrd0b, hfr0b⟩
  have ht0_0b : s0b.getReg .x5 = (BitVec.ofInt 64 z3 ||| BitVec.ofInt 64 z2) ||| BitVec.ofInt 64 z1 := by
    rw [hrd0b (by decide), hrd0a (by decide), hs4, hs5, hfr0a .x22 (by decide), hs6]
  have hkeep0b : PreservesSRegs s s0b :=
    (PreservesSRegs.refl s).step hfr0a (by decide) |>.step hfr0b (by decide)
  have hm0b_0 : s0b.mem = s.mem := hm0b.trans hm0a
  by_cases h000 : z1 = 0 ∧ z2 = 0 ∧ z3 = 0
  · rcases h000 with ⟨hz1, hz2, hz3⟩
    have ht0_z : s0b.getReg .x5 = s0b.getReg .x0 := by
      rw [ht0_0b, hz1, hz2, hz3, getReg_x0]; decide
    rcases step_beq_true (regions := regions) (target := 407) (Prog.f_320 s0b hpc0b) hpc0b ht0_z (by decide)
      with ⟨sf, hrf, hpcf, hmf, hregf⟩
    exact ⟨sf, best, (hr0a.thenDo hr0b |>.thenDo hrf).mono (by decide), hpcf,
      by rw [hregf, hkeep0b .x8 (by decide), hs0], by rw [hregf, hkeep0b .x9 (by decide), hs1],
      by rw [hregf, hkeep0b .x18 (by decide), hs2], by rw [hregf, hkeep0b .x20 (by decide), hs4],
      by rw [hregf, hkeep0b .x21 (by decide), hs5], by rw [hregf, hkeep0b .x22 (by decide), hs6],
      by rw [hregf, hkeep0b .x23 (by decide), hs7], by rw [hregf, hkeep0b .x24 (by decide), hs8],
      by rw [hregf, hkeep0b .x25 (by decide), hs9], by rw [hregf, hkeep0b .x26 (by decide), hs10],
      fun c r => by simp only [MachineState.getMem, hmf, hm0b_0]; exact hB c r,
      fun r => by simp only [MachineState.getMem, hmf, hm0b_0]; exact hBest r,
      le_rfl, fun h => by exfalso; rcases h with h | h | h <;> contradiction,
      hbest_ne, hbest_lat, hbest_pad, MemEqOutside.of_eq (hmf.trans hm0b_0) _ _⟩
  · have hnz : z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0 := by tauto
    have ht0_nz : s0b.getReg .x5 ≠ s0b.getReg .x0 := by
      rw [ht0_0b, getReg_x0]
      intro h
      rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff] at h
      have hz3_0 : z3 = 0 := (bv64_ofInt_eq_zero_iff (by split_ifs at hz3_hi <;> omega) (by split_ifs at hz3_hi <;> omega)).mp h.1.1
      have hz2_0 : z2 = 0 := (bv64_ofInt_eq_zero_iff (by split_ifs at hz2_lo <;> omega) (by split_ifs at hz2_hi <;> omega)).mp h.1.2
      have hz1_0 : z1 = 0 := (bv64_ofInt_eq_zero_iff (by omega) (by omega)).mp h.2
      exact h000 ⟨hz1_0, hz2_0, hz3_0⟩
    rcases step_beq_false (regions := regions) (Prog.f_320 s0b hpc0b) hpc0b ht0_nz
      with ⟨s1, hr1, hpc1, hm1, hreg1⟩
    have hsregs1 : PreservesSRegs s s1 := hkeep0b.of_all hreg1
    have hm1_0 : s1.mem = s.mem := hm1.trans hm0b_0
    let w : Vec4 := fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r
    rcases step_svp_w hlay hpc1
      (by rw [hsregs1 .x8 (by decide), hs0]) (by rw [hsregs1 .x20 (by decide), hs4])
      (by rw [hsregs1 .x21 (by decide), hs5]) (by rw [hsregs1 .x22 (by decide), hs6])
      (fun c r => by simp only [MachineState.getMem, hm1_0]; exact hB c r)
      with ⟨wr3_12, hr_w, hpcw3_12, hsregs_w_1, ht6_w3, hB_w3, hw_mem, hmo_w1⟩
    have hsregs_w : PreservesSRegs s wr3_12 := hsregs1.trans hsregs_w_1
    have hmo_w : MemEqOutside s wr3_12 (s0 + 1568) (s0 + 1600) :=
      (MemEqOutside.of_eq hm1_0 _ _).trans hmo_w1
    -- Bounds on normSq4 (B c), dot4 w (B 0), normSq4 w
    have hBnorm_all : ∀ c : Fin 4, normSq4 (B c) ≤ 2 ^ 37 := by
      intro c
      by_cases hc : c.val < k
      · exact hBnorm c hc
      · have h0 : B c = 0 := funext fun r => hzero c (by omega) r
        rw [h0]; unfold normSq4 dot4; decide
    have hd0_pos : 0 < normSq4 (B 0) := barD_pos (by omega) hk4 B hpad hdet 1 (by omega)
    have hd0_le : normSq4 (B 0) ≤ 2 ^ 37 := hBnorm_all 0
    have hdot_w_abs : |dot4 w (B 0)| ≤ 2 ^ 40 := by
      have hdecomp : dot4 w (B 0) = z1 * dot4 (B 1) (B 0) + z2 * dot4 (B 2) (B 0) + z3 * dot4 (B 3) (B 0) := by
        unfold w dot4; ring
      have hd1 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm_all 1) (hBnorm_all 0)
      have hd2 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm_all 2) (hBnorm_all 0)
      have hd3 := dot4_abs_le (by decide : (0 : Int) ≤ 2 ^ 37) (hBnorm_all 3) (hBnorm_all 0)
      have hz2_abs : |z2| ≤ 3 := by rw [abs_le]; split_ifs at hz2_lo hz2_hi <;> omega
      have hz3_abs : |z3| ≤ 2 := by rw [abs_le]; split_ifs at hz3_hi <;> omega
      have hz1_abs : |z1| ≤ 3 := by rw [abs_le]; omega
      rw [hdecomp]
      have htri : |z1 * dot4 (B 1) (B 0) + z2 * dot4 (B 2) (B 0) + z3 * dot4 (B 3) (B 0)| ≤
          |z1| * |dot4 (B 1) (B 0)| + |z2| * |dot4 (B 2) (B 0)| + |z3| * |dot4 (B 3) (B 0)| := by
        calc _ ≤ |z1 * dot4 (B 1) (B 0) + z2 * dot4 (B 2) (B 0)| + |z3 * dot4 (B 3) (B 0)| := abs_add_le _ _
          _ ≤ |z1 * dot4 (B 1) (B 0)| + |z2 * dot4 (B 2) (B 0)| + |z3 * dot4 (B 3) (B 0)| := by
                linarith [abs_add_le (z1 * dot4 (B 1) (B 0)) (z2 * dot4 (B 2) (B 0))]
          _ = _ := by rw [abs_mul, abs_mul, abs_mul]
      have m1 : |z1| * |dot4 (B 1) (B 0)| ≤ 3 * 2 ^ 37 := mul_le_mul hz1_abs hd1 (abs_nonneg _) (by decide)
      have m2 : |z2| * |dot4 (B 2) (B 0)| ≤ 3 * 2 ^ 37 := mul_le_mul hz2_abs hd2 (abs_nonneg _) (by decide)
      have m3 : |z3| * |dot4 (B 3) (B 0)| ≤ 2 * 2 ^ 37 := mul_le_mul hz3_abs hd3 (abs_nonneg _) (by decide)
      linarith
    have hw_norm_le : normSq4 w ≤ 2 ^ 46 := by
      have hcoord : ∀ r : Fin 4, (B 1 r) ^ 2 ≤ 2 ^ 37 ∧ (B 2 r) ^ 2 ≤ 2 ^ 37 ∧ (B 3 r) ^ 2 ≤ 2 ^ 37 := by
        intro r
        have hle : ∀ c : Fin 4, (B c r) ^ 2 ≤ normSq4 (B c) := by
          intro c; unfold normSq4 dot4
          fin_cases r <;> dsimp <;> nlinarith [sq_nonneg (B c 0), sq_nonneg (B c 1), sq_nonneg (B c 2), sq_nonneg (B c 3)]
        exact ⟨le_trans (hle 1) (hBnorm_all 1), le_trans (hle 2) (hBnorm_all 2), le_trans (hle 3) (hBnorm_all 3)⟩
      have hcs : ∀ a b c : Int, (z1 * a + z2 * b + z3 * c) ^ 2 ≤ 24 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        intro a b c
        have hz2_abs : z2 ^ 2 ≤ 9 := by
          have : |z2| ≤ 3 := by rw [abs_le]; split_ifs at hz2_lo hz2_hi <;> omega
          nlinarith [sq_abs z2, abs_nonneg z2]
        have hz3_abs : z3 ^ 2 ≤ 4 := by
          have : |z3| ≤ 2 := by rw [abs_le]; split_ifs at hz3_hi <;> omega
          nlinarith [sq_abs z3, abs_nonneg z3]
        have hz1_abs : z1 ^ 2 ≤ 9 := by
          have : |z1| ≤ 3 := by rw [abs_le]; omega
          nlinarith [sq_abs z1, abs_nonneg z1]
        have h1 : (z1 * a + z2 * b + z3 * c) ^ 2 ≤ (z1 ^ 2 + z2 ^ 2 + z3 ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2) := by
          nlinarith [sq_nonneg (z1 * b - z2 * a), sq_nonneg (z1 * c - z3 * a), sq_nonneg (z2 * c - z3 * b)]
        have hnn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
        nlinarith
      have hrow : ∀ r : Fin 4, (w r) ^ 2 ≤ 24 * (3 * 2 ^ 37) := by
        intro r; rcases hcoord r with ⟨h1, h2, h3⟩
        have := hcs (B 1 r) (B 2 r) (B 3 r); change (w r) ^ 2 ≤ _ at this; linarith
      have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
      unfold normSq4 dot4
      have hmul : 4 * (24 * (3 * (2 ^ 37 : Int))) ≤ 2 ^ 46 := by decide
      linarith
    -- 370..377: compute z0 = roundDivSym (-dot4 w (B 0)) (normSq4 (B 0)) in t5 (.x30)
    let a := -dot4 w (B 0)
    let d := normSq4 (B 0)
    let z0 := roundDivSym a d
    rcases step_sub (regions := regions) (Prog.f_370 wr3_12 hpcw3_12) hpcw3_12 with ⟨sd1, hrd1, hpcd1, hmd1, hrdd1, hfrd1⟩
    have ht6_d1 : sd1.getReg .x31 = BitVec.ofInt 64 a := by
      rw [hrdd1 (by decide), getReg_x0, ht6_w3, bv64_ofInt_neg]
    rcases step_slli (regions := regions) (Prog.f_371 sd1 hpcd1) hpcd1 with ⟨sd2, hrd2, hpcd2, hmd2, hrdd2, hfrd2⟩
    have ht5_d2 : sd2.getReg .x30 = BitVec.ofInt 64 (2 * a) := by
      rw [hrdd2 (by decide), ht6_d1, bv64_ofInt_shl1]
    rcases step_slli (regions := regions) (Prog.f_372 sd2 hpcd2) hpcd2 with ⟨sd3, hrd3, hpcd3, hmd3, hrdd3, hfrd3⟩
    have ht4_d3 : sd3.getReg .x29 = BitVec.ofInt 64 (2 * d) := by
      rw [hrdd3 (by decide), hfrd2 .x24 (by decide), hfrd1 .x24 (by decide), hsregs_w .x24 (by decide), hs8, bv64_ofInt_shl1]
    have ht6_d3 : sd3.getReg .x31 = BitVec.ofInt 64 a := by
      rw [hfrd3 .x31 (by decide), hfrd2 .x31 (by decide), ht6_d1]
    have ht5_d3 : sd3.getReg .x30 = BitVec.ofInt 64 (2 * a) := by rw [hfrd3 .x30 (by decide), ht5_d2]
    have hs8_d3 : sd3.getReg .x24 = BitVec.ofInt 64 d := by
      rw [hfrd3 .x24 (by decide), hfrd2 .x24 (by decide), hfrd1 .x24 (by decide), hsregs_w .x24 (by decide), hs8]
    have hto377 : ∃ sd4, RunsWithin regions Prog.image sd3 sd4 3 ∧ sd4.pc = pcOf 377 ∧ sd4.mem = sd3.mem ∧
        PreservesSRegs sd3 sd4 ∧
        sd4.getReg .x29 = BitVec.ofInt 64 (2 * d) ∧
        sd4.getReg .x30 = BitVec.ofInt 64 (if a < 0 then 2 * a - d else 2 * a + d) := by
      by_cases ha_neg : a < 0
      · have hlt : BitVec.slt (sd3.getReg .x31) (sd3.getReg .x0) = true := by
          rw [ht6_d3, getReg_x0, show (0#64 : Word) = BitVec.ofInt 64 0 from rfl,
              bv64_slt_ofInt_iff a 0 (by rw [abs_le] at hdot_w_abs; dsimp [a]; omega)
                (by rw [abs_le] at hdot_w_abs; dsimp [a]; omega) (by decide) (by decide)]
          simp [ha_neg]
        rcases step_blt_true (regions := regions) (target := 376) (Prog.f_373 sd3 hpcd3) hpcd3 hlt (by decide)
          with ⟨sd3b, hrd3b, hpcd3b, hmd3b, hregd3b⟩
        rcases step_sub (regions := regions) (Prog.f_376 sd3b hpcd3b) hpcd3b
          with ⟨sd4, hrd4, hpcd4, hmd4, hrdd4, hfrd4⟩
        exact ⟨sd4, (hrd3b.thenDo hrd4).mono (by decide), hpcd4, hmd4.trans hmd3b,
          ((PreservesSRegs.refl sd3).of_all hregd3b).step hfrd4 (by decide),
          by rw [hfrd4 .x29 (by decide), hregd3b, ht4_d3],
          by simp only [ha_neg, ↓reduceIte]; rw [hrdd4 (by decide), hregd3b, ht5_d3, hregd3b, hs8_d3, bv64_ofInt_sub]⟩
      · have hge : BitVec.slt (sd3.getReg .x31) (sd3.getReg .x0) = false := by
          rw [ht6_d3, getReg_x0, show (0#64 : Word) = BitVec.ofInt 64 0 from rfl,
              bv64_slt_ofInt_iff a 0 (by rw [abs_le] at hdot_w_abs; dsimp [a]; omega)
                (by rw [abs_le] at hdot_w_abs; dsimp [a]; omega) (by decide) (by decide)]
          simp [ha_neg]
        rcases step_blt_false (regions := regions) (Prog.f_373 sd3 hpcd3) hpcd3 hge
          with ⟨sd3b, hrd3b, hpcd3b, hmd3b, hregd3b⟩
        rcases step_add (regions := regions) (Prog.f_374 sd3b hpcd3b) hpcd3b
          with ⟨sd3c, hrd3c, hpcd3c, hmd3c, hrdd3c, hfrd3c⟩
        rcases step_jal (regions := regions) (Prog.f_375 sd3c hpcd3c) hpcd3c
          (by decide : pcOf 375 + signExtend21 _ = pcOf 377)
          with ⟨sd4, hrd4, hpcd4, hmd4, _, hfrd4⟩
        exact ⟨sd4, (hrd3b.thenDo hrd3c |>.thenDo hrd4).mono (by decide), hpcd4, hmd4.trans (hmd3c.trans hmd3b),
          (((PreservesSRegs.refl sd3).of_all hregd3b).step hfrd3c (by decide)).step hfrd4 (by decide),
          by rw [hfrd4 .x29 (by decide), hfrd3c .x29 (by decide), hregd3b, ht4_d3],
          by simp only [ha_neg, ↓reduceIte]; rw [hfrd4 .x30 (by decide), hrdd3c (by decide), hregd3b, ht5_d3, hregd3b, hs8_d3, bv64_ofInt_add]⟩
    rcases hto377 with ⟨sd4, hrd4, hpcd4, hmd4, hsregs_d4, ht4_d4, ht5_d4⟩
    rcases step_div (regions := regions) (Prog.f_377 sd4 hpcd4) hpcd4 with ⟨sdiv, hr_div, hpc_div, hm_div, hrd_div, hfr_div⟩
    have ht5_div : sdiv.getReg .x30 = BitVec.ofInt 64 z0 := by
      rw [hrd_div (by decide), ht5_d4, ht4_d4,
          rv64_div_ofInt (by rw [abs_le] at hdot_w_abs; dsimp [a, d]; split_ifs <;> omega)
            (by rw [abs_le] at hdot_w_abs; dsimp [a, d]; split_ifs <;> omega)
            (by dsimp [d]; omega) (by dsimp [d]; omega),
          svp_tdiv_eq_roundDivSym hd0_pos]
    have hm_div_w : sdiv.mem = wr3_12.mem := hm_div.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1)))
    have hsregs_div : PreservesSRegs s sdiv :=
      hsregs_w.trans (((((PreservesSRegs.refl wr3_12).step hfrd1 (by decide) |>.step hfrd2 (by decide)
        |>.step hfrd3 (by decide)).trans hsregs_d4).step hfr_div (by decide)))
    have hs0_div : sdiv.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_div .x8 (by decide), hs0]
    -- 378..400: compute v = w + z0 * B 0 and normSq4 v in t6
    let v : Vec4 := fun r => w r + z0 * B 0 r
    rcases step_svp_v hlay hpc_div hs0_div ht5_div
      (fun c r => by simp only [MachineState.getMem, hm_div_w]; exact hB_w3 c r)
      (fun r => by simp only [MachineState.getMem, hm_div_w]; exact hw_mem r)
      with ⟨vr3_end, hr_v, hpcv3_end, hmv3_div, hsregs_v_div, ha0_v3e, ha1_v3e, ha2_v3e, ha3_v3e, ht6_v3⟩
    have hsregs_v : PreservesSRegs s vr3_end := hsregs_div.trans hsregs_v_div
    have hs0_v3 : vr3_end.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hsregs_v .x8 (by decide), hs0]
    have hmo_v : MemEqOutside s vr3_end (s0 + 1568) (s0 + 1600) :=
      hmo_w.trans (MemEqOutside.of_eq (hmv3_div.trans hm_div_w) _ _)
    have hrun_401 : RunsWithin regions Prog.image s vr3_end 114 :=
      (hr0a.thenDo hr0b |>.thenDo hr1 |>.thenDo hr_w
        |>.thenDo hrd1 |>.thenDo hrd2 |>.thenDo hrd3 |>.thenDo hrd4 |>.thenDo hr_div |>.thenDo hr_v).mono (by decide)
    -- Mathematical properties of v
    have hcomm_w0 : dot4 (B 0) w = dot4 w (B 0) := by unfold dot4; ring
    have hv_le_cand : normSq4 v ≤ normSq4 (svpCand B z1 z2 z3) :=
      svp_roundDivSym_min_z0 B hd0_pos w (-roundDiv (dot4 w (B 0)) (normSq4 (B 0)))
    have hv_le_w : normSq4 v ≤ normSq4 w := by
      have h0 := svp_roundDivSym_min_z0 B hd0_pos w 0
      simpa [v, z0, a, d] using h0
    have hv_nn : 0 ≤ normSq4 v := normSq4_nonneg v
    have hv_le_46 : normSq4 v ≤ 2 ^ 46 := le_trans hv_le_w hw_norm_le
    have hbest_nn : 0 ≤ normSq4 best := normSq4_nonneg best
    have hbest_le_37 : normSq4 best ≤ 2 ^ 37 := le_trans hbest_le0 hd0_le
    -- Prove v ≠ 0, InLattice, padded
    let coeff : Fin 4 → Int := ![z0, z1, z2, z3]
    have hcoeff_zero : ∀ j : Fin 4, k ≤ j.val → coeff j = 0 := by
      intro j hj
      fin_cases j <;> dsimp [coeff] at hj ⊢
      · omega
      · omega
      · split_ifs at hz2_lo hz2_hi <;> omega
      · split_ifs at hz3_hi <;> omega
    have hv_eq_lc : v = linComb4 B coeff := by
      ext r; simp [v, w, linComb4, coeff]; ring
    have hv_pad : ∀ r : Fin 4, k ≤ r.val → v r = 0 := by
      intro r hr; rw [hv_eq_lc]; exact linComb4_padded B hpad coeff hcoeff_zero r hr
    have hv_lat : InLattice basis (extractVec hk4 v) := by
      rw [hv_eq_lc]; exact linComb4_inLattice hk4 basis B hlat coeff hcoeff_zero
    have hv_ne : v ≠ 0 := by
      intro h0
      let c_k : Fin k → Int := fun j => coeff ⟨j.val, by omega⟩
      have hBc : (extractBasis hk4 B).mulVec c_k = 0 := by
        ext r
        have hr0 := congrFun h0 ⟨r.val, by omega⟩
        rw [hv_eq_lc] at hr0
        simp only [Matrix.mulVec, dotProduct, extractBasis, Matrix.of_apply, c_k, Pi.zero_apply]
        have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk_cases with rfl | rfl | rfl
        · have h2 := hcoeff_zero 2 (by decide); have h3 := hcoeff_zero 3 (by decide)
          simp only [Fin.sum_univ_two, linComb4, Pi.zero_apply] at hr0 ⊢
          rw [h2, h3] at hr0; dsimp [coeff] at hr0 ⊢; linarith
        · have h3 := hcoeff_zero 3 (by decide)
          simp only [Fin.sum_univ_three, linComb4, Pi.zero_apply] at hr0 ⊢
          rw [h3] at hr0; dsimp [coeff] at hr0 ⊢; linarith
        · simp only [Fin.sum_univ_four, linComb4, Pi.zero_apply] at hr0 ⊢; dsimp [coeff] at hr0 ⊢; linarith
      have hzero_ck : ∀ j : Fin k, c_k j = 0 := by
        intro j
        have h1 := congrFun (congrArg (extractBasis hk4 B).adjugate.mulVec hBc) j
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        have h2 : (extractBasis hk4 B).det = 0 ∨ c_k j = 0 := by simpa using h1
        rcases h2 with hd | hc
        · exact absurd hd hdet
        · exact hc
      rcases hnz with h1 | h2 | h3
      · exact h1 (by simpa [c_k, coeff] using hzero_ck ⟨1, by omega⟩)
      · by_cases hk3 : 3 ≤ k
        · exact h2 (by simpa [c_k, coeff] using hzero_ck ⟨2, by omega⟩)
        · exact h2 (by split_ifs at hz2_lo hz2_hi <;> omega)
      · by_cases hk4' : k = 4
        · exact h3 (by simpa [c_k, coeff] using hzero_ck ⟨3, by omega⟩)
        · exact h3 (by split_ifs at hz3_hi <;> omega)
    -- 401..407: conditional update via step_svp_update
    have hs7_v3 : vr3_end.getReg .x23 = BitVec.ofInt 64 (normSq4 best) := by rw [hsregs_v .x23 (by decide), hs7]
    have hBest_v3 : BestInMem vr3_end s0 best := bestInMem_of_memEqOutside hlay hBest hmo_v (Or.inr le_rfl)
    rcases step_svp_update hlay hv_nn hv_le_46 hbest_nn hbest_le_37 hpcv3_end hs0_v3 hs7_v3
      ha0_v3e ha1_v3e ha2_v3e ha3_v3e ht6_v3 hBest_v3
      with ⟨sf, hr_u, hpcf, hkeep_u, hs7_f, hBest_f, hmo_u⟩
    have hmo_tot : MemEqOutside s sf (s0 + 1536) (s0 + 1600) :=
      (hmo_v.widen (by omega) le_rfl).trans (hmo_u.widen le_rfl (by omega))
    let best' := if normSq4 v < normSq4 best then v else best
    refine ⟨sf, best', (hrun_401.thenDo hr_u).mono (by decide), hpcf,
      by rw [hkeep_u .x8 (by decide), hs0_v3],
      by rw [hkeep_u .x9 (by decide), hsregs_v .x9 (by decide), hs1],
      by rw [hkeep_u .x18 (by decide), hsregs_v .x18 (by decide), hs2],
      by rw [hkeep_u .x20 (by decide), hsregs_v .x20 (by decide), hs4],
      by rw [hkeep_u .x21 (by decide), hsregs_v .x21 (by decide), hs5],
      by rw [hkeep_u .x22 (by decide), hsregs_v .x22 (by decide), hs6],
      hs7_f,
      by rw [hkeep_u .x24 (by decide), hsregs_v .x24 (by decide), hs8],
      by rw [hkeep_u .x25 (by decide), hsregs_v .x25 (by decide), hs9],
      by rw [hkeep_u .x26 (by decide), hsregs_v .x26 (by decide), hs10],
      basisInMem_of_memEqOutside hlay hB hmo_tot (by omega), hBest_f,
      by dsimp [best']; split_ifs <;> omega,
      fun _ => by dsimp [best']; split_ifs <;> linarith,
      by dsimp [best']; split_ifs; exacts [hv_ne, hbest_ne],
      by dsimp [best']; split_ifs; exacts [hv_lat, hbest_lat],
      by dsimp [best']; split_ifs; exacts [hv_pad, hbest_pad],
      hmo_tot⟩

/-- Inner `z1` loop (`318 -> 410`, `z1` from `4 - rem` to `3`). -/
private theorem svp_z1_loop {regions : MemoryRegions}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4} {z3 z2 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 ≤ (if k = 4 then 2 else 0))
    (hz2_lo : -(if 3 ≤ k then 3 else 0) ≤ z2) (hz2_hi : z2 ≤ (if 3 ≤ k then 3 else 0))
    (rem : Nat) :
    ∀ {s : State} {best : Vec4} (z1 : Int),
      z1 + (rem : Int) = 4 → 1 ≤ rem → -3 ≤ z1 →
      normSq4 best ≤ normSq4 (B 0) → best ≠ 0 →
      InLattice basis (extractVec hk4 best) → (∀ r : Fin 4, k ≤ r.val → best r = 0) →
      s.pc = pcOf 318 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 → s.getReg .x21 = BitVec.ofInt 64 z2 →
      s.getReg .x22 = BitVec.ofInt 64 z1 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) →
      BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (124 * rem) ∧
        s'.pc = pcOf 410 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x20 = BitVec.ofInt 64 z3 ∧ s'.getReg .x21 = BitVec.ofInt 64 z2 ∧
        s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
        s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
        s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) ∧
        s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) ∧
        BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z1' : Int, z1 ≤ z1' → z1' ≤ 3 → (z1' ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) →
          normSq4 best' ≤ normSq4 (svpCand B z1' z2 z3)) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 1536) (s0 + 1600) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z1 hzr _ hz1_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hB hBest
    rcases step_svp_cand hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo hz3_hi hz2_lo hz2_hi hz1_lo (by omega)
      hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hB hBest
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs5_1, hs6_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    -- 407: addi s6, s6, 1; 408: addi t0, zero, 3; 409: bge t0, s6, 318
    rcases step_addi (regions := regions) (Prog.f_407 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hs6_2 : s2.getReg .x22 = BitVec.ofInt 64 (z1 + 1) := by rw [hrd2 (by decide), hs6_1, bv64_ofInt_add_one]
    rcases step_addi (regions := regions) (Prog.f_408 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht0_3 : s3.getReg .x5 = BitVec.ofInt 64 3 := by rw [hrd3 (by decide), getReg_x0]; rfl
    have hs6_3 : s3.getReg .x22 = BitVec.ofInt 64 (z1 + 1) := by rw [hfr3 .x22 (by decide), hs6_2]
    have hkeep3 : ∀ r, r ∈ [.x8, .x9, .x18, .x20, .x21, .x23, .x24, .x25, .x26] → s3.getReg r = s1.getReg r := by
      intro r hr
      have h5 : r ∉ [.x5] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have h22 : r ∉ [.x22] := by simp at hr ⊢; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rw [hfr3 r h5, hfr2 r h22]
    cases rr with
    | zero =>
      have hz3 : z1 = 3 := by omega
      have hlt : BitVec.slt (s3.getReg .x5) (s3.getReg .x22) = true := by
        rw [ht0_3, hs6_3, bv64_slt_ofInt_iff 3 (z1 + 1) (by decide) (by decide) (by omega) (by omega)]; simp [hz3]
      rcases step_bge_false (regions := regions) (Prog.f_409 s3 hpc3) hpc3 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf_1 : sf.mem = s1.mem := hmf.trans (hm3.trans hm2)
      refine ⟨sf, b1, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hrf).mono (by decide), hpcf,
        by rw [hregf, hkeep3 .x8 (by decide), hs0_1], by rw [hregf, hkeep3 .x9 (by decide), hs1_1],
        by rw [hregf, hkeep3 .x18 (by decide), hs2_1], by rw [hregf, hkeep3 .x20 (by decide), hs4_1],
        by rw [hregf, hkeep3 .x21 (by decide), hs5_1], by rw [hregf, hkeep3 .x23 (by decide), hs7_1],
        by rw [hregf, hkeep3 .x24 (by decide), hs8_1], by rw [hregf, hkeep3 .x25 (by decide), hs9_1],
        by rw [hregf, hkeep3 .x26 (by decide), hs10_1],
        fun c r => by simp only [MachineState.getMem, hmf_1]; exact hB1 c r,
        fun r => by simp only [MachineState.getMem, hmf_1]; exact hBest1 r,
        hble1, fun z1' h1 h2 hnz => by
          have : z1' = z1 := by omega
          subst this; exact hcand1 hnz,
        hne1, hlat1, hpad1, hmo1.trans (MemEqOutside.of_eq hmf_1 _ _)⟩
    | succ rr' =>
      have hge : BitVec.slt (s3.getReg .x5) (s3.getReg .x22) = false := by
        rw [ht0_3, hs6_3, bv64_slt_ofInt_iff 3 (z1 + 1) (by decide) (by decide) (by omega) (by omega)]
        simp [show ¬(3 < z1 + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 318) (Prog.f_409 s3 hpc3) hpc3 hge (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
      rcases ih (z1 + 1) (by omega) (by omega) (by omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc4
        (by rw [hreg4, hkeep3 .x8 (by decide), hs0_1]) (by rw [hreg4, hkeep3 .x9 (by decide), hs1_1])
        (by rw [hreg4, hkeep3 .x18 (by decide), hs2_1]) (by rw [hreg4, hkeep3 .x20 (by decide), hs4_1])
        (by rw [hreg4, hkeep3 .x21 (by decide), hs5_1]) (by rw [hreg4, hs6_3])
        (by rw [hreg4, hkeep3 .x23 (by decide), hs7_1]) (by rw [hreg4, hkeep3 .x24 (by decide), hs8_1])
        (by rw [hreg4, hkeep3 .x25 (by decide), hs9_1]) (by rw [hreg4, hkeep3 .x26 (by decide), hs10_1])
        (fun c r => by simp only [MachineState.getMem, hm4_1]; exact hB1 c r)
        (fun r => by simp only [MachineState.getMem, hm4_1]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hs4f, hs5f, hs7f, hs8f, hs9f, hs10f, hBf, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, ((hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4).thenDo hrf).mono (by omega), hpcf,
        hs0f, hs1f, hs2f, hs4f, hs5f, hs7f, hs8f, hs9f, hs10f, hBf, hBestf, le_trans hblef hble1,
        fun z1' h1 h2 hnz => by
          by_cases heq : z1' = z1
          · subst heq; exact le_trans hblef (hcand1 hnz)
          · exact hcandf z1' (by omega) h2 hnz,
        hnef, hlatf, hpadf, (hmo1.trans (MemEqOutside.of_eq hm4_1 _ _)).trans hmof⟩

/-- Middle `z2` loop (`317 -> 412`). -/
private theorem svp_z2_loop {regions : MemoryRegions}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4} {z3 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 ≤ (if k = 4 then 2 else 0))
    (rem : Nat) :
    ∀ {s : State} {best : Vec4} (z2 : Int),
      z2 + (rem : Int) = (if 3 ≤ k then 3 else 0) + 1 → 1 ≤ rem → -(if 3 ≤ k then 3 else 0) ≤ z2 →
      normSq4 best ≤ normSq4 (B 0) → best ≠ 0 →
      InLattice basis (extractVec hk4 best) → (∀ r : Fin 4, k ≤ r.val → best r = 0) →
      s.pc = pcOf 317 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 → s.getReg .x21 = BitVec.ofInt 64 z2 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) →
      BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (875 * rem) ∧
        s'.pc = pcOf 412 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x20 = BitVec.ofInt 64 z3 ∧
        s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
        s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
        s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) ∧
        s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) ∧
        BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z2' z1' : Int, z2 ≤ z2' → z2' ≤ (if 3 ≤ k then 3 else 0) → -3 ≤ z1' → z1' ≤ 3 →
          (z1' ≠ 0 ∨ z2' ≠ 0 ∨ z3 ≠ 0) → normSq4 best' ≤ normSq4 (svpCand B z1' z2' z3)) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 1536) (s0 + 1600) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z2 hzr _ hz2_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs7 hs8 hs9 hs10 hB hBest
    -- 317: addi s6, zero, -3
    rcases step_addi (regions := regions) (Prog.f_317 s hpc) hpc with ⟨s0a, hr0a, hpc0a, hm0a, hrd0a, hfr0a⟩
    have hs6_0a : s0a.getReg .x22 = BitVec.ofInt 64 (-3) := by rw [hrd0a (by decide), getReg_x0]; decide
    rcases svp_z1_loop hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo hz3_hi hz2_lo (by split_ifs at hzr ⊢ <;> omega)
      7 (-3) (by decide) (by decide) le_rfl hble hne hlat_b hpad_b hpc0a
      (by rw [hfr0a .x8 (by decide), hs0]) (by rw [hfr0a .x9 (by decide), hs1])
      (by rw [hfr0a .x18 (by decide), hs2]) (by rw [hfr0a .x20 (by decide), hs4])
      (by rw [hfr0a .x21 (by decide), hs5]) hs6_0a
      (by rw [hfr0a .x23 (by decide), hs7]) (by rw [hfr0a .x24 (by decide), hs8])
      (by rw [hfr0a .x25 (by decide), hs9]) (by rw [hfr0a .x26 (by decide), hs10])
      (fun c r => by simp only [MachineState.getMem, hm0a]; exact hB c r)
      (fun r => by simp only [MachineState.getMem, hm0a]; exact hBest r)
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs5_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    -- 410: addi s5, s5, 1; 411: bge s10, s5, 317
    rcases step_addi (regions := regions) (Prog.f_410 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hs5_2 : s2.getReg .x21 = BitVec.ofInt 64 (z2 + 1) := by rw [hrd2 (by decide), hs5_1, bv64_ofInt_add_one]
    have hs10_2 : s2.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) := by rw [hfr2 .x26 (by decide), hs10_1]
    cases rr with
    | zero =>
      have hlt : BitVec.slt (s2.getReg .x26) (s2.getReg .x21) = true := by
        rw [hs10_2, hs5_2, bv64_slt_ofInt_iff _ (z2 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by split_ifs at hz2_lo <;> omega) (by split_ifs at hzr <;> omega)]
        simp [show (if 3 ≤ k then (3 : Int) else 0) < z2 + 1 by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_false (regions := regions) (Prog.f_411 s2 hpc2) hpc2 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf_1 : sf.mem = s1.mem := hmf.trans hm2
      refine ⟨sf, b1, (hr0a.thenDo hr1 |>.thenDo hr2 |>.thenDo hrf).mono (by decide), hpcf,
        by rw [hregf, hfr2 .x8 (by decide), hs0_1], by rw [hregf, hfr2 .x9 (by decide), hs1_1],
        by rw [hregf, hfr2 .x18 (by decide), hs2_1], by rw [hregf, hfr2 .x20 (by decide), hs4_1],
        by rw [hregf, hfr2 .x23 (by decide), hs7_1], by rw [hregf, hfr2 .x24 (by decide), hs8_1],
        by rw [hregf, hfr2 .x25 (by decide), hs9_1], by rw [hregf, hs10_2],
        fun c r => by simp only [MachineState.getMem, hmf_1]; exact hB1 c r,
        fun r => by simp only [MachineState.getMem, hmf_1]; exact hBest1 r,
        hble1, fun z2' z1' h1 h2 h3 h4 hnz => by
          have : z2' = z2 := by split_ifs at hzr h2 <;> omega
          subst this; exact hcand1 z1' h3 h4 hnz,
        hne1, hlat1, hpad1, ((MemEqOutside.of_eq hm0a _ _).trans hmo1).trans (MemEqOutside.of_eq hmf_1 _ _)⟩
    | succ rr' =>
      have hge : BitVec.slt (s2.getReg .x26) (s2.getReg .x21) = false := by
        rw [hs10_2, hs5_2, bv64_slt_ofInt_iff _ (z2 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by split_ifs at hz2_lo <;> omega) (by split_ifs at hzr <;> omega)]
        simp [show ¬((if 3 ≤ k then (3 : Int) else 0) < z2 + 1) by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_true (regions := regions) (target := 317) (Prog.f_411 s2 hpc2) hpc2 hge (by decide)
        with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hm3_1 : s3.mem = s1.mem := hm3.trans hm2
      rcases ih (z2 + 1) (by omega) (by omega) (by split_ifs at hz2_lo ⊢ <;> omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc3
        (by rw [hreg3, hfr2 .x8 (by decide), hs0_1]) (by rw [hreg3, hfr2 .x9 (by decide), hs1_1])
        (by rw [hreg3, hfr2 .x18 (by decide), hs2_1]) (by rw [hreg3, hfr2 .x20 (by decide), hs4_1]) (by rw [hreg3, hs5_2])
        (by rw [hreg3, hfr2 .x23 (by decide), hs7_1]) (by rw [hreg3, hfr2 .x24 (by decide), hs8_1])
        (by rw [hreg3, hfr2 .x25 (by decide), hs9_1]) (by rw [hreg3, hs10_2])
        (fun c r => by simp only [MachineState.getMem, hm3_1]; exact hB1 c r)
        (fun r => by simp only [MachineState.getMem, hm3_1]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hs4f, hs7f, hs8f, hs9f, hs10f, hBf, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, ((hr0a.thenDo hr1 |>.thenDo hr2 |>.thenDo hr3).thenDo hrf).mono (by omega), hpcf,
        hs0f, hs1f, hs2f, hs4f, hs7f, hs8f, hs9f, hs10f, hBf, hBestf, le_trans hblef hble1,
        fun z2' z1' h1 h2 h3 h4 hnz => by
          by_cases heq : z2' = z2
          · subst heq; exact le_trans hblef (hcand1 z1' h3 h4 hnz)
          · exact hcandf z2' z1' (by omega) h2 h3 h4 hnz,
        hnef, hlatf, hpadf, (((MemEqOutside.of_eq hm0a _ _).trans hmo1).trans (MemEqOutside.of_eq hm3_1 _ _)).trans hmof⟩

/-- Outer `z3` loop (`316 -> 414`). -/
private theorem svp_z3_loop {regions : MemoryRegions}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (rem : Nat) :
    ∀ {s : State} {best : Vec4} (z3 : Int),
      z3 + (rem : Int) = (if k = 4 then 2 else 0) + 1 → 1 ≤ rem → 0 ≤ z3 →
      normSq4 best ≤ normSq4 (B 0) → best ≠ 0 →
      InLattice basis (extractVec hk4 best) → (∀ r : Fin 4, k ≤ r.val → best r = 0) →
      s.pc = pcOf 316 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 3 else 0) →
      BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (6200 * rem) ∧
        s'.pc = pcOf 414 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z3' z2' z1' : Int, z3 ≤ z3' → z3' ≤ (if k = 4 then 2 else 0) →
          -(if 3 ≤ k then 3 else 0) ≤ z2' → z2' ≤ (if 3 ≤ k then 3 else 0) →
          -3 ≤ z1' → z1' ≤ 3 → (z1' ≠ 0 ∨ z2' ≠ 0 ∨ z3' ≠ 0) →
          normSq4 best' ≤ normSq4 (svpCand B z1' z2' z3')) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 1536) (s0 + 1600) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z3 hzr _ hz3_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs7 hs8 hs9 hs10 hB hBest
    -- 316: sub s5, zero, s10
    rcases step_sub (regions := regions) (Prog.f_316 s hpc) hpc with ⟨s0a, hr0a, hpc0a, hm0a, hrd0a, hfr0a⟩
    have hs5_0a : s0a.getReg .x21 = BitVec.ofInt 64 (-(if 3 ≤ k then 3 else 0)) := by
      rw [hrd0a (by decide), getReg_x0, hs10, bv64_ofInt_neg]
    rcases svp_z2_loop hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo (by split_ifs at hzr ⊢ <;> omega)
      (if 3 ≤ k then 7 else 1) (-(if 3 ≤ k then 3 else 0)) (by split_ifs <;> decide) (by split_ifs <;> decide) le_rfl
      hble hne hlat_b hpad_b hpc0a
      (by rw [hfr0a .x8 (by decide), hs0]) (by rw [hfr0a .x9 (by decide), hs1])
      (by rw [hfr0a .x18 (by decide), hs2]) (by rw [hfr0a .x20 (by decide), hs4]) hs5_0a
      (by rw [hfr0a .x23 (by decide), hs7]) (by rw [hfr0a .x24 (by decide), hs8])
      (by rw [hfr0a .x25 (by decide), hs9]) (by rw [hfr0a .x26 (by decide), hs10])
      (fun c r => by simp only [MachineState.getMem, hm0a]; exact hB c r)
      (fun r => by simp only [MachineState.getMem, hm0a]; exact hBest r)
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    -- 412: addi s4, s4, 1; 413: bge s9, s4, 316
    rcases step_addi (regions := regions) (Prog.f_412 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hs4_2 : s2.getReg .x20 = BitVec.ofInt 64 (z3 + 1) := by rw [hrd2 (by decide), hs4_1, bv64_ofInt_add_one]
    have hs9_2 : s2.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 2 else 0) := by rw [hfr2 .x25 (by decide), hs9_1]
    cases rr with
    | zero =>
      have hlt : BitVec.slt (s2.getReg .x25) (s2.getReg .x20) = true := by
        rw [hs9_2, hs4_2, bv64_slt_ofInt_iff _ (z3 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by omega) (by split_ifs at hzr <;> omega)]
        simp [show (if k = 4 then (2 : Int) else 0) < z3 + 1 by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_false (regions := regions) (Prog.f_413 s2 hpc2) hpc2 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf_1 : sf.mem = s1.mem := hmf.trans hm2
      refine ⟨sf, b1, (hr0a.thenDo hr1 |>.thenDo hr2 |>.thenDo hrf).mono (by split_ifs <;> decide), hpcf,
        by rw [hregf, hfr2 .x8 (by decide), hs0_1], by rw [hregf, hfr2 .x9 (by decide), hs1_1],
        by rw [hregf, hfr2 .x18 (by decide), hs2_1],
        fun r => by simp only [MachineState.getMem, hmf_1]; exact hBest1 r,
        hble1, fun z3' z2' z1' h1 h2 h3 h4 h5 h6 hnz => by
          have : z3' = z3 := by split_ifs at hzr h2 <;> omega
          subst this; exact hcand1 z2' z1' h3 h4 h5 h6 hnz,
        hne1, hlat1, hpad1, ((MemEqOutside.of_eq hm0a _ _).trans hmo1).trans (MemEqOutside.of_eq hmf_1 _ _)⟩
    | succ rr' =>
      have hge : BitVec.slt (s2.getReg .x25) (s2.getReg .x20) = false := by
        rw [hs9_2, hs4_2, bv64_slt_ofInt_iff _ (z3 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by omega) (by split_ifs at hzr <;> omega)]
        simp [show ¬((if k = 4 then (2 : Int) else 0) < z3 + 1) by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_true (regions := regions) (target := 316) (Prog.f_413 s2 hpc2) hpc2 hge (by decide)
        with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hm3_1 : s3.mem = s1.mem := hm3.trans hm2
      rcases ih (z3 + 1) (by omega) (by omega) (by omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc3
        (by rw [hreg3, hfr2 .x8 (by decide), hs0_1]) (by rw [hreg3, hfr2 .x9 (by decide), hs1_1])
        (by rw [hreg3, hfr2 .x18 (by decide), hs2_1]) (by rw [hreg3, hs4_2])
        (by rw [hreg3, hfr2 .x23 (by decide), hs7_1]) (by rw [hreg3, hfr2 .x24 (by decide), hs8_1])
        (by rw [hreg3, hs9_2]) (by rw [hreg3, hfr2 .x26 (by decide), hs10_1])
        (fun c r => by simp only [MachineState.getMem, hm3_1]; exact hB1 c r)
        (fun r => by simp only [MachineState.getMem, hm3_1]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, ((hr0a.thenDo hr1 |>.thenDo hr2 |>.thenDo hr3).thenDo hrf).mono (by split_ifs <;> omega), hpcf,
        hs0f, hs1f, hs2f, hBestf, le_trans hblef hble1,
        fun z3' z2' z1' h1 h2 h3 h4 h5 h6 hnz => by
          by_cases heq : z3' = z3
          · subst heq; exact le_trans hblef (hcand1 z2' z1' h3 h4 h5 h6 hnz)
          · exact hcandf z3' z2' z1' (by omega) h2 h3 h4 h5 h6 hnz,
        hnef, hlatf, hpadf, (((MemEqOutside.of_eq hm0a _ _).trans hmo1).trans (MemEqOutside.of_eq hm3_1 _ _)).trans hmof⟩

/-- Stage 5 full theorem (`291 -> 417`, ≤ 20000 cycles): returns exact shortest lattice vector in `OFF_BEST`. -/
theorem spec_svp_full {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2) (hbdet : basis.det ≠ 0)
    (hlll : IsLLLPrefix k B)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf Prog.L_lll_done)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hB : BasisInMem s s0 B) :
    ∃ s' best, RunsWithin regions Prog.image s s' 20000 ∧
      s'.pc = pcOf Prog.L_write_ptr_out ∧
      s'.getReg .x5 = BitVec.ofNat 64 (s0 + 1536) ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      BestInMem s' s0 best ∧
      normSq4 best ≤ 2 ^ 37 ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN basis (extractVec hk4 best) ∧
      MemEqOutside s s' (s0 + 1536) (s0 + 1600) := by
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by intro h; rw [h] at hdet; exact hbdet (by nlinarith)
  have hd0_pos : 0 < normSq4 (B 0) := barD_pos (by omega) hk4 B hpad hdet_ne 1 (by omega)
  have hB0_ne : B 0 ≠ 0 := fun h => by rw [h] at hd0_pos; simp [normSq4, dot4] at hd0_pos
  have hB0_lat : InLattice basis (extractVec hk4 (B 0)) := hlat ⟨0, by omega⟩
  have hB0_pad : ∀ r : Fin 4, k ≤ r.val → B 0 r = 0 := fun r hr => hpad 0 r (by omega) hr
  rcases spec_svp_init hlay hk2 hk4 hpc hs0 hs1 hs2 hB
    with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs7_1, hs8_1, hs9_1, hs10_1, hB1, hBest1, hmo1⟩
  -- 315: addi s4, zero, 0
  rcases step_addi (regions := regions) (Prog.f_315 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hs4_2 : s2.getReg .x20 = BitVec.ofInt 64 0 := by rw [hrd2 (by decide), getReg_x0]; rfl
  rcases svp_z3_loop hlay hk2 hk4 hlat hpad hzero hdet_ne hBnorm (if k = 4 then 3 else 1)
    0 (by split_ifs <;> decide) (by split_ifs <;> decide) le_rfl le_rfl hB0_ne hB0_lat hB0_pad hpc2
    (by rw [hfr2 .x8 (by decide), hs0_1]) (by rw [hfr2 .x9 (by decide), hs1_1])
    (by rw [hfr2 .x18 (by decide), hs2_1]) hs4_2
    (by rw [hfr2 .x23 (by decide), hs7_1]) (by rw [hfr2 .x24 (by decide), hs8_1])
    (by rw [hfr2 .x25 (by decide), hs9_1]) (by rw [hfr2 .x26 (by decide), hs10_1])
    (fun c r => by simp only [MachineState.getMem, hm2]; exact hB1 c r)
    (fun r => by simp only [MachineState.getMem, hm2]; exact hBest1 r)
    with ⟨s3, best, hr3, hpc3, hs0_3, hs1_3, hs2_3, hBest3, hble3, henum, hne3, hlat3, hpad3, hmo3⟩
  -- 414: addi t0, s0, 1536; 415: jal zero, 417
  rcases step_addi (regions := regions) (Prog.f_414 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have ht0_4 : s4.getReg .x5 = BitVec.ofNat 64 (s0 + 1536) := by rw [hrd4 (by decide), hs0_3, bv64_add_off s0 1536 _ rfl]
  rcases step_jal (regions := regions) (Prog.f_415 s4 hpc4) hpc4
    (by decide : pcOf 415 + signExtend21 _ = pcOf Prog.L_write_ptr_out)
    with ⟨sf, hrf, hpcf, hmf, _, hfrf⟩
  have hmf_3 : sf.mem = s3.mem := hmf.trans hm4
  -- Prove optimality of extractVec hk4 best using svp_4d_optimal + hermiteShortVector_of_optimal!
  have hbest_vec_ne : extractVec hk4 best ≠ 0 := by
    intro h0; apply hne3; ext r
    by_cases hr : r.val < k
    · exact congrFun h0 ⟨r.val, hr⟩
    · exact hpad3 r (by omega)
  have hbest_opt : ∀ w : Vector k, w ≠ 0 → InLattice basis w → squaredNorm (extractVec hk4 best) ≤ squaredNorm w := by
    intro w hw_ne hw_lat
    -- Express w as an integer combination of columns of B!
    -- Since columns of B are in L(basis) and |det(extractBasis B)| = |det(basis)|, B = basis * U with |det U| = 1!
    have hU : ∃ U : Matrix (Fin k) (Fin k) Int, extractBasis hk4 B = basis * U := by
      choose coeff hcoeff using hlat
      refine ⟨Matrix.of fun i j => coeff j i, ?_⟩
      ext r c; simp only [extractBasis, Matrix.mul_apply, Matrix.of_apply]
      simpa [extractVec] using hcoeff c r
    rcases hU with ⟨U, hBU⟩
    have hUdet : U.det ^ 2 = 1 := by
      have h1 : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2 * U.det ^ 2 := by rw [hBU, Matrix.det_mul]; ring
      rw [hdet] at h1
      have hbd2 : basis.det ^ 2 ≠ 0 := pow_ne_zero 2 hbdet
      exact mul_left_cancel₀ hbd2 (by linarith)
    have hUdet_pm : U.det = 1 ∨ U.det = -1 := sq_eq_one_iff.mp hUdet
    rcases hw_lat with ⟨x, hx⟩
    let y : Fin k → Int := fun i => U.det * (U.adjugate.mulVec x i)
    have hw_By : ∀ r : Fin k, w r = (extractBasis hk4 B).mulVec y r := by
      intro r
      have h1 : U.mulVec y = x := by
        ext i
        have hmul : U * U.adjugate = U.det • (1 : Matrix (Fin k) (Fin k) Int) := Matrix.mul_adjugate U
        have h2 : U.mulVec (U.adjugate.mulVec x) = U.det • x := by
          rw [Matrix.mulVec_mulVec, hmul, Matrix.smul_mulVec, Matrix.one_mulVec]
        have h3 : U.mulVec y = U.det • (U.mulVec (U.adjugate.mulVec x)) := by
          ext j; simp only [Matrix.mulVec, dotProduct, y, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [h3, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, hUdet, one_mul]
      rw [hBU, ← Matrix.mulVec_mulVec, h1]
      simpa [Matrix.mulVec, dotProduct] using hx r
    let c4 : Fin 4 → Int := fun j => if hj : j.val < k then y ⟨j.val, hj⟩ else 0
    have hc4_zero : ∀ j : Fin 4, k ≤ j.val → c4 j = 0 := fun j hj => by simp [c4, show ¬(j.val < k) by omega]
    have hlc_eq : extractVec hk4 (linComb4 B c4) = w := by
      ext r; rw [hw_By r]; unfold extractVec linComb4
      simp only [Matrix.mulVec, dotProduct, extractBasis, Matrix.of_apply]
      have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · simp [Fin.sum_univ_two, c4, mul_comm]
      · simp [Fin.sum_univ_three, c4, mul_comm]
      · simp [Fin.sum_univ_four, c4, mul_comm]
    have hlc_ne : linComb4 B c4 ≠ 0 := by
      intro h0; apply hw_ne; rw [← hlc_eq, h0]; rfl
    have hopt := svp_4d_optimal hk2 hk4 B hpad hdet_ne hlll best hble3 henum c4 hc4_zero hlc_ne
    rw [← normSq4_extractVec hk4 best hpad3] at hopt
    rw [← normSq4_extractVec hk4 (linComb4 B c4) (linComb4_padded B hpad c4 hc4_zero), hlc_eq] at hopt
    exact hopt
  have hshort := hermiteShortVector_of_optimal (by omega) hk4 basis hbdet (extractVec hk4 best) hbest_vec_ne hlat3 hbest_opt
  exact ⟨sf, best, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hrf).mono (by split_ifs <;> decide),
    hpcf, by rw [hfrf .x5 (by decide), ht0_4], by rw [hfrf .x9 (by decide), hfr4 .x9 (by decide), hs1_3],
    by rw [hfrf .x18 (by decide), hfr4 .x18 (by decide), hs2_3],
    fun r => by simp only [MachineState.getMem, hmf_3]; exact hBest3 r,
    le_trans hble3 (hBnorm 0 (by omega)), hshort,
    ((hmo1.widen le_rfl (by omega)).trans ((MemEqOutside.of_eq hm2 _ _).trans hmo3)).trans (MemEqOutside.of_eq hmf_3 _ _)⟩

/-! ## Stage 6: Output Copy Loop & HALT (`417..426`) -/

private theorem out_copy_loop {regions : MemoryRegions} {s0 srcPtr outBase k : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hsrc_slot : ScratchSlot regions srcPtr)
    (hout_base : regions.output.1 = outBase) (hout_al : outBase % 8 = 0) (hout_sz : 8 * k ≤ regions.output.2)
    (hdisj : outBase + 8 * k ≤ s0) (hk4 : k ≤ 4) (rem : Nat) :
    ∀ {s : State} (i : Nat),
      i + rem = k → 1 ≤ rem →
      s.pc = pcOf 418 →
      s.getReg .x5 = BitVec.ofNat 64 (srcPtr + 8 * i) →
      s.getReg .x6 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (outBase + 8 * i) →
      (∀ r : Fin 4, r.val < k → s.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r)) →
      ∃ s', RunsWithin regions Prog.image s s' (6 * rem) ∧
        s'.pc = pcOf 424 ∧
        (∀ r : Fin k, i ≤ r.val → s'.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) ∧
        MemEqOutside s s' (outBase + 8 * i) (outBase + 8 * k) := by
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  rcases hsrc_slot with ⟨s0', off', hlay', hsrc_eq, hoff_al, hoff_hi⟩
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rr ih =>
    intro s i hir _ hpc ht0 ht1 hs1 hs2 hv
    have hi_lt : i < k := by omega
    have hsrc_acc : accessValid (BitVec.ofNat 64 (srcPtr + 8 * i)) 8 = true ∧
        regions.permits Prog.image (BitVec.ofNat 64 (srcPtr + 8 * i)).toNat 8 false = true := by
      have h := scratch_access_ok (image := Prog.image) hlay' (off := off' + 8 * i) (by omega) (by omega)
      rw [hsrc_eq, show s0' + off' + 8 * i = s0' + (off' + 8 * i) by omega]; exact ⟨h.1, h.2 false⟩
    have hout_acc : accessValid (BitVec.ofNat 64 (outBase + 8 * i)) 8 = true ∧
        regions.permits Prog.image (BitVec.ofNat 64 (outBase + 8 * i)).toNat 8 true = true := by
      have hto : (BitVec.ofNat 64 (outBase + 8 * i)).toNat = outBase + 8 * i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]
      refine ⟨?_, ?_⟩
      · simp only [accessValid, rangeValid, MEMORY_BYTES, hto, Bool.and_eq_true, decide_eq_true_eq]
        unfold Prog.SCRATCH_BYTES at hs0_lt; omega
      · simp only [MemoryRegions.permits, regionContains, hout_base, hto, Bool.or_eq_true, decide_eq_true_eq]
        left; left; right; omega
    -- 418: ld t2, 0(t0)
    rcases step_ld (Prog.f_418 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact hsrc_acc.1)
      (by rw [ht0, bv64_add_zero]; exact hsrc_acc.2) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht2_1 : s1.getReg .x7 = BitVec.ofInt 64 (v ⟨i, by omega⟩) := by
      rw [hrd1 (by decide), ht0, bv64_add_zero]; exact hv ⟨i, by omega⟩ hi_lt
    -- 419: sd t2, 0(s2)
    rcases step_sd (Prog.f_419 s1 hpc1) hpc1 (by rw [hfr1 .x18 (by decide), hs2, bv64_add_zero]; exact hout_acc.1)
      (by rw [hfr1 .x18 (by decide), hs2, bv64_add_zero]; exact hout_acc.2)
      with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
    rw [hfr1 .x18 (by decide), hs2, bv64_add_zero, ht2_1] at hm2_eq
    rw [hfr1 .x18 (by decide), hs2, bv64_add_zero] at hm2_ne
    -- 420..422: t0 += 8, s2 += 8, t1 += 1
    rcases step_addi (regions := regions) (Prog.f_420 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht0_3 : s3.getReg .x5 = BitVec.ofNat 64 (srcPtr + 8 * (i + 1)) := by
      rw [hrd3 (by decide), hreg2, hfr1 .x5 (by decide), ht0, bv64_add_off _ 8 _ rfl]; congr 1
    rcases step_addi (regions := regions) (Prog.f_421 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hs2_4 : s4.getReg .x18 = BitVec.ofNat 64 (outBase + 8 * (i + 1)) := by
      rw [hrd4 (by decide), hfr3 .x18 (by decide), hreg2, hfr1 .x18 (by decide), hs2, bv64_add_off _ 8 _ rfl]; congr 1
    rcases step_addi (regions := regions) (Prog.f_422 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 (i + 1) := by
      rw [hrd5 (by decide), hfr4 .x6 (by decide), hfr3 .x6 (by decide), hreg2, hfr1 .x6 (by decide), ht1, bv64_add_one]
    have hs1_5 : s5.getReg .x9 = BitVec.ofNat 64 k := by
      rw [hfr5 .x9 (by decide), hfr4 .x9 (by decide), hfr3 .x9 (by decide), hreg2, hfr1 .x9 (by decide), hs1]
    have hm5_2 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
    have hmo5 : MemEqOutside s s5 (outBase + 8 * i) (outBase + 8 * (i + 1)) := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (outBase + 8 * i) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
      simp only [MachineState.getMem, hm5_2]; change s2.getMem a = _; rw [hm2_ne a hne]; simp only [MachineState.getMem, hm1]
    cases rr with
    | zero =>
      have hik : i + 1 = k := by omega
      have hge : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = false := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [hik]
      rcases step_blt_false (regions := regions) (Prog.f_423 s5 hpc5) hpc5 hge with ⟨sf, hrf, hpcf, hmf, _⟩
      refine ⟨sf, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hrf).mono (by decide), hpcf,
        fun r hr => by
          have hri : r.val = i := by omega
          simp only [MachineState.getMem, hmf, hm5_2, hri]; exact hm2_eq,
        (hmo5.widen le_rfl (by omega)).trans (MemEqOutside.of_eq hmf _ _)⟩
    | succ rr' =>
      have hlt_bv : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = true := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [show i + 1 < k by omega]
      rcases step_blt_true (regions := regions) (target := 418) (Prog.f_423 s5 hpc5) hpc5 hlt_bv (by decide)
        with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      have hmo6 : MemEqOutside s s6 (outBase + 8 * i) (outBase + 8 * (i + 1)) := hmo5.trans (MemEqOutside.of_eq hm6 _ _)
      have hv6 : ∀ r : Fin 4, r.val < k → s6.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r) := by
        intro r hr
        have hs0'eq : s0' = s0 := by have := hlay.1; have := hlay'.1; omega
        have hto : (BitVec.ofNat 64 (srcPtr + 8 * r.val)).toNat = srcPtr + 8 * r.val := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hsrc_eq, hs0'eq]; unfold Prog.SCRATCH_BYTES at hs0_lt hoff_hi; omega)]
        rw [hmo6 _ (by rw [hto]; right; omega)]; exact hv r hr
      rcases ih (i + 1) (by omega) (by omega) hpc6
        (by rw [hreg6, hfr5 .x5 (by decide), hfr4 .x5 (by decide), ht0_3])
        (by rw [hreg6, ht1_5]) (by rw [hreg6, hs1_5])
        (by rw [hreg6, hfr5 .x18 (by decide), hs2_4]) hv6
        with ⟨sf, hrf, hpcf, houtf, hmof⟩
      refine ⟨sf, ((hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6).thenDo hrf).mono (Nat.le_of_eq (by ring)),
        hpcf, fun r hr => by
          by_cases hri : r.val = i
          · have hreq : (⟨r.val, by omega⟩ : Fin 4) = ⟨i, by omega⟩ := Fin.ext hri
            rw [hreq, hri]
            have hto : (BitVec.ofNat 64 (outBase + 8 * i)).toNat = outBase + 8 * i := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]
            rw [hmof _ (by rw [hto]; left; omega)]; simp only [MachineState.getMem, hm6, hm5_2]; exact hm2_eq
          · exact houtf r (by omega),
        (hmo6.widen le_rfl (by omega)).trans (hmof.widen (by omega) le_rfl)⟩

theorem spec_write_out_halt {regions : MemoryRegions} {s : State} {s0 srcPtr outBase k : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hsrc_slot : ScratchSlot regions srcPtr)
    (hout_base : regions.output.1 = outBase) (hout_al : outBase % 8 = 0) (hout_sz : 8 * k ≤ regions.output.2)
    (hdisj : outBase + 8 * k ≤ s0) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf Prog.L_write_ptr_out)
    (ht0 : s.getReg .x5 = BitVec.ofNat 64 srcPtr)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hv : ∀ r : Fin 4, r.val < k → s.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r)) :
    ∃ s', RunsWithin regions Prog.image s s' 40 ∧
      s'.pc = pcOf 426 ∧
      s'.getReg .x5 = 1#64 ∧
      s'.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, s'.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) := by
  change s.pc = pcOf 417 at hpc
  rcases step_addi (regions := regions) (Prog.f_417 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht1_1 : s1.getReg .x6 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
  rcases out_copy_loop hlay hsrc_slot hout_base hout_al hout_sz hdisj hk4 k 0 (by omega) hk1 hpc1
    (by rw [hfr1 .x5 (by decide), ht0]; simp) ht1_1 (by rw [hfr1 .x9 (by decide), hs1])
    (by rw [hfr1 .x18 (by decide), hs2]; simp) (fun r hr => by simp only [MachineState.getMem, hm1]; exact hv r hr)
    with ⟨s2, hr2, hpc2, hout2, _⟩
  rcases step_addi (regions := regions) (Prog.f_424 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht0_3 : s3.getReg .x5 = 1#64 := by rw [hrd3 (by decide), getReg_x0]; rfl
  rcases step_addi (regions := regions) (Prog.f_425 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  exact ⟨s4, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4).mono (by omega), hpc4,
    by rw [hfr4 .x5 (by decide), ht0_3], by rw [hrd4 (by decide), getReg_x0]; rfl,
    fun r => by simp only [MachineState.getMem, hm4, hm3]; exact hout2 r (Nat.zero_le _)⟩

/-! ## End-to-End Deterministic Solver Theorem (`W = 95,000,000`, `S = 39,104`, `γ = 98411623/82753981`) -/

def SPACE_BOUND : Nat := 39104
def CYCLE_BOUND : Nat := 95000000

theorem run_exact_4d {p k : Nat} (basis : Basis k) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4)
    (input : RiscvDimensionInput p basis) :
    let res := execute Prog.image CYCLE_BOUND
      (riscvDimensionInitial p Prog.image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN)
      (some (dimensionRegions p k Prog.image SPACE_BOUND GAMMA_NUM GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN basis
        (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN res.state) ∧
      res.cycles ≤ CYCLE_BOUND := by
  have hk4 : k ≤ 4 := by omega
  have hiw : inputLimbs p = 1 := by interval_cases p <;> decide
  have how : outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := by interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p = 17 := by
    have hp1 : 0 < p := by omega
    interval_cases p <;> rfl
  have hbd : ∀ r c : Fin k, |basis r c| < 2 ^ 17 := fun r c => by
    have h := input.2 r c; rw [hbits] at h; rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have hbdet : basis.det ≠ 0 := input.1
  let regs := dimensionRegions p k Prog.image SPACE_BOUND GAMMA_NUM GAMMA_DEN
  let s_init := riscvDimensionInitial p Prog.image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN
  let outBase := riscvDimensionOutputBase p k
  let s0 := regs.scratch.1
  have hbyte : Prog.image.byteSize = 2856 := by rw [Prog.image_byteSize]; rfl
  have hkk : k * k ≤ 16 := by nlinarith
  have hreg_eq : regs =
      { input := (DIMENSION_INPUT_BASE, 8 * (1 + k * k))
        output := (DIMENSION_INPUT_BASE + 8 * (1 + k * k), 8 * k)
        scratch := (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * k,
          (SPACE_BOUND - (33 * 64 + 8 * (2856 + 8 * (1 + k * k) + 8 * k))) / 8) } := by
    simp [regs, dimensionRegions, fixedSpaceBits, WORD_BITS, inputBytes, outputBytes,
      riscvDimensionOutputBase, hiw, how, hbyte]
  have hs0_eq : s0 = DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * k := by simp [s0, hreg_eq]
  have hout_eq : outBase = DIMENSION_INPUT_BASE + 8 * (1 + k * k) := by
    simp [outBase, riscvDimensionOutputBase, inputBytes, hiw]
  have hlay : ValidScratch regs s0 := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change Prog.SCRATCH_BYTES ≤ regs.scratch.2; rw [hreg_eq]; dsimp [SPACE_BOUND, Prog.SCRATCH_BYTES]
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · change s0 % 8 = 0; rw [hs0_eq]; unfold DIMENSION_INPUT_BASE; omega
    · change s0 + Prog.SCRATCH_BYTES < 2 ^ 63; rw [hs0_eq]; unfold DIMENSION_INPUT_BASE Prog.SCRATCH_BYTES; omega
  have hin_mem : ∀ r c : Fin k, s_init.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + k * r.val + c.val))) =
      BitVec.ofInt 64 (basis r c) := by
    intro r c
    have hlimb := dimensionInitial_limb (by omega : p ≤ 1024) hkp Prog.image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN r c 0 (by omega)
    have hidx : (k * r.val + c.val) * inputLimbs p + 0 + 1 = 1 + k * r.val + c.val := by rw [hiw]; omega
    rw [hidx] at hlimb
    simpa [signedLimb] using hlimb
  have hzero_init : ∀ off : Nat, off < Prog.SCRATCH_BYTES →
      s_init.getMem (BitVec.ofNat 64 (s0 + off)) = 0#64 := by
    intro off hoff
    have hto : (BitVec.ofNat 64 (s0 + off)).toNat = s0 + off := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change s0 + off < 2 ^ 64; rw [hs0_eq]; unfold DIMENSION_INPUT_BASE Prog.SCRATCH_BYTES at *; omega)]
    change (if DIMENSION_INPUT_BASE ≤ (BitVec.ofNat 64 (s0 + off)).toNat ∧
        (BitVec.ofNat 64 (s0 + off)).toNat < riscvDimensionOutputBase p k then _
      else if dataBase Prog.image ≤ (BitVec.ofNat 64 (s0 + off)).toNat then _ else 0) = 0#64
    have hdb : dataBase Prog.image = MEMORY_BYTES := by decide
    rw [hto, hdb, if_neg (by change ¬(DIMENSION_INPUT_BASE ≤ s0 + off ∧ s0 + off < outBase); rw [hs0_eq, hout_eq]; omega),
        if_neg (by change ¬(MEMORY_BYTES ≤ s0 + off); rw [hs0_eq]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES Prog.SCRATCH_BYTES at *; omega)]
    rfl
  -- Stage 0: Prologue + Load (0..20)
  have hload_cases := spec_prologue_load (regions := regs) (s := s_init) (k := k)
    (inBase := DIMENSION_INPUT_BASE) (outBase := outBase) (s0 := s0)
    hk hk4 hlay (by simp [hreg_eq]) (by simp [hreg_eq])
    (by unfold DIMENSION_INPUT_BASE; decide) (by change DIMENSION_INPUT_BASE + 8 * (1 + k * k) ≤ s0; rw [hs0_eq]; omega)
    rfl
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg]; rw [show dimensionRegions p k Prog.image SPACE_BOUND GAMMA_NUM GAMMA_DEN = regs from rfl, hreg_eq, hout_eq])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg, s0, regs])
    hin_mem hzero_init
  -- Branch k = 1 vs 2 ≤ k ≤ 4 to produce final halted state s_fin with output vector v
  have hfin : ∃ s_fin v, RunsWithin regs Prog.image s_init s_fin (CYCLE_BOUND - 1) ∧
      s_fin.pc = pcOf 426 ∧ s_fin.getReg .x5 = 1#64 ∧ s_fin.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, s_fin.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) ∧
      normSq4 v ≤ 2 ^ 37 ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN basis (extractVec hk4 v) := by
    by_cases hk1 : k = 1
    · rcases hload_cases.1 hk1 with ⟨s_load, hr_load, hpc_l, hs0_l, hs1_l, hs2_l, hB_l, _⟩
      -- 416: addi t0, s0, 0
      rcases step_addi (regions := regs) (Prog.f_416 s_load hpc_l) hpc_l with ⟨s_p, hr_p, hpc_p, hm_p, hrd_p, hfr_p⟩
      have ht0_p : s_p.getReg .x5 = BitVec.ofNat 64 s0 := by rw [hrd_p (by decide), hs0_l, bv64_add_zero]
      rcases spec_write_out_halt (outBase := outBase) (v := embedBasis hk4 basis 0) hlay (bSlot hlay (j := 0) (by decide))
        (by simp [hreg_eq, hout_eq]) (by rw [hout_eq]; unfold DIMENSION_INPUT_BASE; omega) (by simp [hreg_eq]) (by rw [hs0_eq, hout_eq]) hk hk4 hpc_p ht0_p
        (by rw [hfr_p .x9 (by decide), hs1_l]) (by rw [hfr_p .x18 (by decide), hs2_l])
        (fun r _ => by simp only [MachineState.getMem, hm_p]; change s_load.getMem _ = _; simpa using hB_l 0 r)
        with ⟨s_end, hr_end, hpc_end, ht0_end, ha0_end, hout_end⟩
      have hv_norm : normSq4 (embedBasis hk4 basis 0) ≤ 2 ^ 37 := by
        subst hk1
        have h00 := hbd 0 0
        have hsq : (basis 0 0) ^ 2 ≤ (2 ^ 17) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt h00) 2
        unfold normSq4 dot4 embedBasis; simp; nlinarith [hsq]
      have hv_short : HermiteShortVector GAMMA_NUM GAMMA_DEN basis (extractVec hk4 (embedBasis hk4 basis 0)) := by
        subst hk1
        apply hermiteShortVector_of_optimal le_rfl (by decide) basis hbdet
        · intro h0; apply hbdet; rw [Matrix.det_fin_one]; exact congrFun h0 0
        · refine ⟨![1], fun r => by fin_cases r; simp [extractVec, embedBasis]⟩
        · intro w hw_ne hw_lat
          rcases hw_lat with ⟨c, hc⟩
          have hc0 : c 0 ≠ 0 := by
            intro h0; apply hw_ne; ext r; fin_cases r
            change w 0 = 0; rw [hc 0]; simp [h0]
          have hcsq : 1 ≤ (c 0) ^ 2 := by have := Int.one_le_abs hc0; nlinarith [sq_abs (c 0), abs_nonneg (c 0)]
          have hw0 : w 0 = basis 0 0 * c 0 := by rw [hc 0]; simp
          unfold squaredNorm extractVec embedBasis; simp [hw0]
          have : (basis 0 0 * c 0) ^ 2 = (basis 0 0) ^ 2 * (c 0) ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg (basis 0 0)]
      exact ⟨s_end, embedBasis hk4 basis 0, ((hr_load.thenDo hr_p).thenDo hr_end).mono (by decide),
        hpc_end, ht0_end, ha0_end, hout_end, hv_norm, hv_short⟩
    · have hk2 : 2 ≤ k := by omega
      rcases hload_cases.2 hk2 with ⟨s_load, hr_load, hpc_l, hs0_l, hs1_l, hs2_l, hs3_l, hB_l, hd0_l, _⟩
      rcases spec_lll_full hlay hk2 hk4 hbdet hbd hpc_l hs0_l hs1_l hs2_l hs3_l hB_l hd0_l
        with ⟨s_lll, B_lll, hr_lll, hpc_lll, hs0_lll, hs1_lll, hs2_lll, hB_lll, hlat_lll, hpad_lll, hzero_lll, hdet_lll, hlll_lll, hnorm_lll, _⟩
      rcases spec_svp_full hlay hk2 hk4 hlat_lll hpad_lll hzero_lll hdet_lll hbdet hlll_lll hnorm_lll
        hpc_lll hs0_lll hs1_lll hs2_lll hB_lll
        with ⟨s_svp, best, hr_svp, hpc_svp, ht0_svp, hs1_svp, hs2_svp, hBest_svp, hnorm_best, hshort_best, _⟩
      rcases spec_write_out_halt (outBase := outBase) (v := best) hlay (tmpSlot hlay (off := 1536) (by decide) (by decide))
        (by simp [hreg_eq, hout_eq]) (by rw [hout_eq]; unfold DIMENSION_INPUT_BASE; omega) (by simp [hreg_eq]) (by rw [hs0_eq, hout_eq]) hk hk4
        hpc_svp ht0_svp hs1_svp hs2_svp (fun r _ => hBest_svp r)
        with ⟨s_end, hr_end, hpc_end, ht0_end, ha0_end, hout_end⟩
      exact ⟨s_end, best, (((hr_load.thenDo hr_lll).thenDo hr_svp).thenDo hr_end).mono (by decide),
        hpc_end, ht0_end, ha0_end, hout_end, hnorm_best, hshort_best⟩
  rcases hfin with ⟨s_fin, v, hr_fin, hpc_fin, ht0_fin, ha0_fin, hout_fin, hv_norm, hv_short⟩
  have hhalt := hr_fin.halt_at_ecall (W := CYCLE_BOUND) (by decide) hpc_fin ht0_fin ha0_fin
  rcases hhalt with ⟨hex, hst, hcyc⟩
  refine ⟨hex, ?_, hcyc⟩
  have hout_eq_vec : riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN
      (execute Prog.image CYCLE_BOUND s_init (some regs)).state = extractVec hk4 v := by
    rw [hst]; funext i
    simp only [riscvDimensionOutput, how, decodeSigned, Nat.mul_one, Nat.add_zero]
    change (s_fin.getMem (BitVec.ofNat 64 (outBase + 8 * i.val))).toInt = v ⟨i.val, by omega⟩
    rw [hout_fin i]
    have hvi_sq : (v ⟨i.val, by omega⟩) ^ 2 ≤ 2 ^ 37 := by
      have hle : (v ⟨i.val, by omega⟩) ^ 2 ≤ normSq4 v := by
        unfold normSq4 dot4
        have hi4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
        rcases hi4 with h|h|h|h <;> simp [h] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      exact le_trans hle hv_norm
    have hvi_abs : |v ⟨i.val, by omega⟩| ≤ 2 ^ 19 :=
      abs_le_of_sq_le (by decide) (le_trans hvi_sq (by decide))
    rw [abs_le] at hvi_abs
    exact bitvec64_ofInt_toInt_eq (by omega) (by omega)
  rw [hout_eq_vec]
  exact hv_short

end HermiteSVP.Dim4
