import Submission.LLLProof
import Submission.Hermite4

/-!
# v3 Hyper-Fast Exact 4D SVP (Register-Resident Hoisted Enumeration) and End-to-End Certificate Proof

Opaque-state RV64IM verification (`W = 1202135`, `S = 32544`, `γ = GAMMA_NUM/GAMMA_DEN`).
-/

namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64 Starter

/-! ## Execution Halting & 64-Bit Signed Helpers -/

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
    (hpc : s_end.pc = pcOf 360)
    (ht0 : s_end.getReg .x5 = 1#64)
    (ha0 : s_end.getReg .x10 = 0#64) :
    let res := execute Prog.image W s_start (some regions)
    res.exit = .success ∧ res.state = s_end ∧ res.cycles ≤ W := by
  rcases hrun with ⟨steps, cycles, hcyc, hguard⟩
  have hsc : steps ≤ cycles := GuardedRuns.steps_le_cycles hguard
  have hextra : W = steps + ((W - steps - 1) + 1) := by omega
  have hhalt := hguard.halt_success (Prog.f_360 s_end hpc) ht0 ha0 (W - steps - 1)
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

theorem two_mul_dot4_le (a b : Int) (u v : Vec4) :
    2 * a * b * dot4 u v ≤ a ^ 2 * normSq4 u + b ^ 2 * normSq4 v := by
  unfold normSq4 dot4
  nlinarith [sq_nonneg (a * u 0 - b * v 0), sq_nonneg (a * u 1 - b * v 1),
             sq_nonneg (a * u 2 - b * v 2), sq_nonneg (a * u 3 - b * v 3)]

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
        ite_eq_right (by omega : ¬(0 ≤ a))]
    exact congrArg Neg.neg (Int.natCast_ediv _ _).symm
  · simp only [ha, ↓reduceIte]
    have hnum : 2 * a + d = ((2 * a.natAbs + d.natAbs : Nat) : Int) := by
      push_cast; rw [abs_of_nonneg (by omega), abs_of_pos hd]
    have hden : 2 * d = ((2 * d.natAbs : Nat) : Int) := by
      push_cast; rw [abs_of_pos hd]
    rw [hnum, hden, Int.tdiv_eq_ediv_of_nonneg (by positivity),
        ite_eq_left (by omega : 0 ≤ a)]
    exact (Int.natCast_ediv _ _).symm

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

def BestInMem (s : State) (s0 : Nat) (best : Vec4) : Prop :=
  ∀ r : Fin 4, s.getMem (BitVec.ofNat 64 (s0 + 128 + 8 * r.val)) = BitVec.ofInt 64 (best r)

def B01InRegs (s : State) (B : Mat4) : Prop :=
  s.getReg .x10 = BitVec.ofInt 64 (B 0 0) ∧ s.getReg .x11 = BitVec.ofInt 64 (B 0 1) ∧
  s.getReg .x12 = BitVec.ofInt 64 (B 0 2) ∧ s.getReg .x13 = BitVec.ofInt 64 (B 0 3) ∧
  s.getReg .x14 = BitVec.ofInt 64 (B 1 0) ∧ s.getReg .x15 = BitVec.ofInt 64 (B 1 1) ∧
  s.getReg .x16 = BitVec.ofInt 64 (B 1 2) ∧ s.getReg .x17 = BitVec.ofInt 64 (B 1 3)

def W23InRegs (s : State) (B : Mat4) (z2 z3 : Int) : Prop :=
  s.getReg .x3 = BitVec.ofInt 64 (z2 * B 2 0 + z3 * B 3 0) ∧
  s.getReg .x4 = BitVec.ofInt 64 (z2 * B 2 1 + z3 * B 3 1) ∧
  s.getReg .x19 = BitVec.ofInt 64 (z2 * B 2 2 + z3 * B 3 2) ∧
  s.getReg .x27 = BitVec.ofInt 64 (z2 * B 2 3 + z3 * B 3 3)

private theorem bestSlot {regions : MemoryRegions} {s0 : Nat} (hlay : ValidScratch regions s0) :
    ScratchSlot regions (s0 + 128) :=
  ⟨s0, 128, hlay, rfl, by decide, by unfold Prog.SCRATCH_BYTES; omega⟩

theorem bestInMem_of_memEqOutside {regions : MemoryRegions} {s1 s2 : State} {s0 lo hi : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hv : BestInMem s1 s0 v)
    (hmo : MemEqOutside s1 s2 lo hi) (hdisj : hi ≤ s0 + 128 ∨ s0 + 160 ≤ lo) :
    BestInMem s2 s0 v := by
  intro r
  have hs0_lt : s0 + Prog.SCRATCH_BYTES < 2 ^ 63 := hlay.2.2.2
  have hto : (BitVec.ofNat 64 (s0 + 128 + 8 * r.val)).toNat = s0 + 128 + 8 * r.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)]
  rw [hmo _ (by rw [hto]; omega)]; exact hv r

private theorem dot4_abs_le_avg (u v : Vec4) :
    2 * |dot4 u v| ≤ normSq4 u + normSq4 v := by
  have h : |2 * dot4 u v| ≤ normSq4 u + normSq4 v := by
    unfold normSq4 dot4; rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3),
                 sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2), sq_nonneg (u 3 + v 3)]
  rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at h
  exact h

/-! ## Stage 5 (v3): Register-Resident Hoisted Exact 4D SVP (`243..350`) -/

/-- SVP initialization (`243..270 -> 271`, `≤ 32` cycles):
copies `B 0` to `OFF_BEST` and `a0..a3`, computes `s7 = s8 = normSq4 (B 0)`,
loads `B 1` into `a4..a7`, sets `s9 = z3_max`, `s10 = z2_max`. -/
private theorem spec_svp_init {regions : MemoryRegions} {s : State} {s0 k outBase : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf 243)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 32 ∧
      s'.pc = pcOf 271 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x23 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
      s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
      B01InRegs s' B ∧ BasisInMem s' s0 B ∧ BestInMem s' s0 (B 0) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 160) := by
  have hsb0 := bSlot hlay (j := 0) (by decide)
  have hsb1 := bSlot hlay (j := 1) (by decide)
  have hsd := bestSlot hlay
  have hlt_s0 := hlay.2.2.2
  have hs0_lt : s0 + 160 < 2 ^ 64 := by unfold Prog.SCRATCH_BYTES at hlt_s0; omega
  -- 243..250: load B[0][0..3] into a0..a3 and store to OFF_BEST (s0+128..152)
  rcases step_ld (Prog.f_243 s hpc) hpc (by rw [hs0, bv64_add_zero]; simpa using hsb0.acc0.1) (by rw [hs0, bv64_add_zero]; simpa using hsb0.acc0.2 false) with ⟨s1, hr1, hpc1, hm1, hd1, hf1⟩
  have ha0_1 : s1.getReg .x10 = BitVec.ofInt 64 (B 0 0) := by rw [hd1 (by decide), hs0, bv64_add_zero]; simpa using hB 0 0
  rcases step_sd (Prog.f_244 s1 hpc1) hpc1 (by rw [hf1 .x8 (by decide), hs0, bv64_add_off _ 128 _ rfl]; exact hsd.acc0.1) (by rw [hf1 .x8 (by decide), hs0, bv64_add_off _ 128 _ rfl]; exact hsd.acc0.2 true) with ⟨s2, hr2, hpc2, hme2, hmn2, hf2⟩
  rw [hf1 .x8 (by decide), hs0, bv64_add_off _ 128 _ rfl, ha0_1] at hme2; rw [hf1 .x8 (by decide), hs0, bv64_add_off _ 128 _ rfl] at hmn2
  have hmo2 : MemEqOutside s s2 (s0 + 128) (s0 + 160) := (memEqOutside_of_mem_eq hm1).trans (memEqOutside_of_store hmn2 le_rfl (by omega) hs0_lt)
  have hs0_2 : s2.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hf2, hf1 .x8 (by decide), hs0]
  rcases step_ld (Prog.f_245 s2 hpc2) hpc2 (by rw [hs0_2, bv64_add_off _ 8 _ rfl]; simpa using hsb0.acc8.1) (by rw [hs0_2, bv64_add_off _ 8 _ rfl]; simpa using hsb0.acc8.2 false) with ⟨s3, hr3, hpc3, hm3, hd3, hf3⟩
  have ha1_3 : s3.getReg .x11 = BitVec.ofInt 64 (B 0 1) := by
    rw [hd3 (by decide), hs0_2, bv64_add_off _ 8 _ rfl, hmo2 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; simpa using hB 0 1
  rcases step_sd (Prog.f_246 s3 hpc3) hpc3 (by rw [hf3 .x8 (by decide), hs0_2, bv64_add_off _ 136 _ rfl]; exact hsd.acc8.1) (by rw [hf3 .x8 (by decide), hs0_2, bv64_add_off _ 136 _ rfl]; exact hsd.acc8.2 true) with ⟨s4, hr4, hpc4, hme4, hmn4, hf4⟩
  rw [hf3 .x8 (by decide), hs0_2, bv64_add_off _ 136 _ rfl, ha1_3] at hme4; rw [hf3 .x8 (by decide), hs0_2, bv64_add_off _ 136 _ rfl] at hmn4
  have hmo4 : MemEqOutside s s4 (s0 + 128) (s0 + 160) := hmo2.trans ((memEqOutside_of_mem_eq hm3).trans (memEqOutside_of_store hmn4 (by omega) (by omega) hs0_lt))
  have hs0_4 : s4.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hf4, hf3 .x8 (by decide), hs0_2]
  rcases step_ld (Prog.f_247 s4 hpc4) hpc4 (by rw [hs0_4, bv64_add_off _ 16 _ rfl]; simpa using hsb0.acc16.1) (by rw [hs0_4, bv64_add_off _ 16 _ rfl]; simpa using hsb0.acc16.2 false) with ⟨s5, hr5, hpc5, hm5, hd5, hf5⟩
  have ha2_5 : s5.getReg .x12 = BitVec.ofInt 64 (B 0 2) := by
    rw [hd5 (by decide), hs0_4, bv64_add_off _ 16 _ rfl, hmo4 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; simpa using hB 0 2
  rcases step_sd (Prog.f_248 s5 hpc5) hpc5 (by rw [hf5 .x8 (by decide), hs0_4, bv64_add_off _ 144 _ rfl]; exact hsd.acc16.1) (by rw [hf5 .x8 (by decide), hs0_4, bv64_add_off _ 144 _ rfl]; exact hsd.acc16.2 true) with ⟨s6, hr6, hpc6, hme6, hmn6, hf6⟩
  rw [hf5 .x8 (by decide), hs0_4, bv64_add_off _ 144 _ rfl, ha2_5] at hme6; rw [hf5 .x8 (by decide), hs0_4, bv64_add_off _ 144 _ rfl] at hmn6
  have hmo6 : MemEqOutside s s6 (s0 + 128) (s0 + 160) := hmo4.trans ((memEqOutside_of_mem_eq hm5).trans (memEqOutside_of_store hmn6 (by omega) (by omega) hs0_lt))
  have hs0_6 : s6.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hf6, hf5 .x8 (by decide), hs0_4]
  rcases step_ld (Prog.f_249 s6 hpc6) hpc6 (by rw [hs0_6, bv64_add_off _ 24 _ rfl]; simpa using hsb0.acc24.1) (by rw [hs0_6, bv64_add_off _ 24 _ rfl]; simpa using hsb0.acc24.2 false) with ⟨s7, hr7, hpc7, hm7, hd7, hf7⟩
  have ha3_7 : s7.getReg .x13 = BitVec.ofInt 64 (B 0 3) := by
    rw [hd7 (by decide), hs0_6, bv64_add_off _ 24 _ rfl, hmo6 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]; simpa using hB 0 3
  rcases step_sd (Prog.f_250 s7 hpc7) hpc7 (by rw [hf7 .x8 (by decide), hs0_6, bv64_add_off _ 152 _ rfl]; exact hsd.acc24.1) (by rw [hf7 .x8 (by decide), hs0_6, bv64_add_off _ 152 _ rfl]; exact hsd.acc24.2 true) with ⟨s8, hr8, hpc8, hme8, hmn8, hf8⟩
  rw [hf7 .x8 (by decide), hs0_6, bv64_add_off _ 152 _ rfl, ha3_7] at hme8; rw [hf7 .x8 (by decide), hs0_6, bv64_add_off _ 152 _ rfl] at hmn8
  have hmo8 : MemEqOutside s s8 (s0 + 128) (s0 + 160) := hmo6.trans ((memEqOutside_of_mem_eq hm7).trans (memEqOutside_of_store hmn8 (by omega) (by omega) hs0_lt))
  have hBest8 : BestInMem s8 s0 (B 0) := by
    intro r; fin_cases r
    · simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
      rw [hmn8 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm7,
          hmn6 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm5,
          hmn4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm3]; exact hme2
    · simp only [Fin.val_one, Nat.mul_one]
      rw [hmn8 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm7,
          hmn6 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm5]; exact hme4
    · simp only [Fin.val_two]
      rw [hmn8 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)), getMem_of_mem_eq hm7]; exact hme6
    · dsimp; exact hme8
  have ha0_8 : s8.getReg .x10 = BitVec.ofInt 64 (B 0 0) := by rw [hf8, hf7 .x10 (by decide), hf6, hf5 .x10 (by decide), hf4, hf3 .x10 (by decide), hf2, ha0_1]
  have ha1_8 : s8.getReg .x11 = BitVec.ofInt 64 (B 0 1) := by rw [hf8, hf7 .x11 (by decide), hf6, hf5 .x11 (by decide), hf4, ha1_3]
  have ha2_8 : s8.getReg .x12 = BitVec.ofInt 64 (B 0 2) := by rw [hf8, hf7 .x12 (by decide), hf6, ha2_5]
  have ha3_8 : s8.getReg .x13 = BitVec.ofInt 64 (B 0 3) := by rw [hf8, ha3_7]
  have hp8 : ∀ reg ∈ ([.x8, .x9, .x18] : List Reg), s8.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl <;> rw [hf8, hf7 _ (by decide), hf6, hf5 _ (by decide), hf4, hf3 _ (by decide), hf2, hf1 _ (by decide)]
  -- 251..258: s7 = s8 = normSq4(B 0) (12 cyc)
  rcases step_mul (regions := regions) (Prog.f_251 s8 hpc8) hpc8 with ⟨n1, hrn1, hpcn1, hmn1, hdn1, hfn1⟩
  rcases step_mul (regions := regions) (Prog.f_252 n1 hpcn1) hpcn1 with ⟨n2, hrn2, hpcn2, hmn2, hdn2, hfn2⟩
  rcases step_add (regions := regions) (Prog.f_253 n2 hpcn2) hpcn2 with ⟨n3, hrn3, hpcn3, hmn3, hdn3, hfn3⟩
  rcases step_mul (regions := regions) (Prog.f_254 n3 hpcn3) hpcn3 with ⟨n4, hrn4, hpcn4, hmn4, hdn4, hfn4⟩
  rcases step_add (regions := regions) (Prog.f_255 n4 hpcn4) hpcn4 with ⟨n5, hrn5, hpcn5, hmn5, hdn5, hfn5⟩
  rcases step_mul (regions := regions) (Prog.f_256 n5 hpcn5) hpcn5 with ⟨n6, hrn6, hpcn6, hmn6, hdn6, hfn6⟩
  rcases step_add (regions := regions) (Prog.f_257 n6 hpcn6) hpcn6 with ⟨n7, hrn7, hpcn7, hmn7, hdn7, hfn7⟩
  rcases step_addi (regions := regions) (Prog.f_258 n7 hpcn7) hpcn7 with ⟨n8, hrn8, hpcn8, hmn8, hdn8, hfn8⟩
  have hmn8_8 : n8.mem = s8.mem := hmn8.trans (hmn7.trans (hmn6.trans (hmn5.trans (hmn4.trans (hmn3.trans (hmn2.trans hmn1))))))
  have hpn8 : ∀ reg ∈ ([.x8, .x9, .x18, .x10, .x11, .x12, .x13] : List Reg), n8.getReg reg = s8.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [hfn8 _ (by decide), hfn7 _ (by decide), hfn6 _ (by decide), hfn5 _ (by decide), hfn4 _ (by decide), hfn3 _ (by decide), hfn2 _ (by decide), hfn1 _ (by decide)]
  have hs7_n7 : n7.getReg .x23 = BitVec.ofInt 64 (normSq4 (B 0)) := by
    rw [hdn7 (by decide), hfn6 .x23 (by decide), hdn5 (by decide), hfn4 .x23 (by decide), hdn3 (by decide), hfn2 .x23 (by decide),
        hdn1 (by decide), ha0_8, hdn2 (by decide), hfn1 .x11 (by decide), ha1_8,
        hdn4 (by decide), hfn3 .x12 (by decide), hfn2 .x12 (by decide), hfn1 .x12 (by decide), ha2_8,
        hdn6 (by decide), hfn5 .x13 (by decide), hfn4 .x13 (by decide), hfn3 .x13 (by decide), hfn2 .x13 (by decide), hfn1 .x13 (by decide), ha3_8]
    rw [bv64_ofInt_mul, bv64_ofInt_mul, bv64_ofInt_add, bv64_ofInt_mul, bv64_ofInt_add, bv64_ofInt_mul, bv64_ofInt_add]; rfl
  have hs7_n8 : n8.getReg .x23 = BitVec.ofInt 64 (normSq4 (B 0)) := by rw [hfn8 .x23 (by decide), hs7_n7]
  have hs8_n8 : n8.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) := by rw [hdn8 (by decide), hs7_n7]; simp [signExtend12]
  have hs0_n8 : n8.getReg .x8 = BitVec.ofNat 64 s0 := (hpn8 .x8 (by decide)).trans ((hp8 .x8 (by decide)).trans hs0)
  have hB_n8 : BasisInMem n8 s0 B := basisInMem_of_memEqOutside hlay hB (hmo8.trans (memEqOutside_of_mem_eq hmn8_8)) le_rfl
  -- 259..262: load B[1][0..3] into a4..a7 (4 cyc)
  rcases step_ld (Prog.f_259 n8 hpcn8) hpcn8 (by rw [hs0_n8, bv64_add_off _ 32 _ rfl]; simpa using hsb1.acc0.1) (by rw [hs0_n8, bv64_add_off _ 32 _ rfl]; simpa using hsb1.acc0.2 false) with ⟨l1, hrl1, hpcl1, hml1, hdl1, hfl1⟩
  rcases step_ld (Prog.f_260 l1 hpcl1) hpcl1 (by rw [hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 40 _ rfl]; simpa using hsb1.acc8.1) (by rw [hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 40 _ rfl]; simpa using hsb1.acc8.2 false) with ⟨l2, hrl2, hpcl2, hml2, hdl2, hfl2⟩
  rcases step_ld (Prog.f_261 l2 hpcl2) hpcl2 (by rw [hfl2 .x8 (by decide), hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 48 _ rfl]; simpa using hsb1.acc16.1) (by rw [hfl2 .x8 (by decide), hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 48 _ rfl]; simpa using hsb1.acc16.2 false) with ⟨l3, hrl3, hpcl3, hml3, hdl3, hfl3⟩
  rcases step_ld (Prog.f_262 l3 hpcl3) hpcl3 (by rw [hfl3 .x8 (by decide), hfl2 .x8 (by decide), hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 56 _ rfl]; simpa using hsb1.acc24.1) (by rw [hfl3 .x8 (by decide), hfl2 .x8 (by decide), hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 56 _ rfl]; simpa using hsb1.acc24.2 false) with ⟨l4, hrl4, hpcl4, hml4, hdl4, hfl4⟩
  have hml4_8 : l4.mem = s8.mem := hml4.trans (hml3.trans (hml2.trans (hml1.trans hmn8_8)))
  have hpl4 : ∀ reg ∈ ([.x8, .x9, .x18, .x10, .x11, .x12, .x13, .x23, .x24] : List Reg), l4.getReg reg = n8.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [hfl4 _ (by decide), hfl3 _ (by decide), hfl2 _ (by decide), hfl1 _ (by decide)]
  have hB01_l4 : B01InRegs l4 B :=
    ⟨(hpl4 .x10 (by decide)).trans ((hpn8 .x10 (by decide)).trans ha0_8),
     (hpl4 .x11 (by decide)).trans ((hpn8 .x11 (by decide)).trans ha1_8),
     (hpl4 .x12 (by decide)).trans ((hpn8 .x12 (by decide)).trans ha2_8),
     (hpl4 .x13 (by decide)).trans ((hpn8 .x13 (by decide)).trans ha3_8),
     by rw [hfl4 .x14 (by decide), hfl3 .x14 (by decide), hfl2 .x14 (by decide), hdl1 (by decide), hs0_n8, bv64_add_off _ 32 _ rfl]; simpa using hB_n8 1 0,
     by rw [hfl4 .x15 (by decide), hfl3 .x15 (by decide), hdl2 (by decide), hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 40 _ rfl, getMem_of_mem_eq hml1]; simpa using hB_n8 1 1,
     by rw [hfl4 .x16 (by decide), hdl3 (by decide), hfl2 .x8 (by decide), hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 48 _ rfl, getMem_of_mem_eq (hml2.trans hml1)]; simpa using hB_n8 1 2,
     by rw [hdl4 (by decide), hfl3 .x8 (by decide), hfl2 .x8 (by decide), hfl1 .x8 (by decide), hs0_n8, bv64_add_off _ 56 _ rfl, getMem_of_mem_eq (hml3.trans (hml2.trans hml1))]; simpa using hB_n8 1 3⟩
  -- 263..266 -> 267: s9 = if k = 4 then 7 else 0 (≤ 4 cyc)
  rcases step_addi (regions := regions) (Prog.f_263 l4 hpcl4) hpcl4 with ⟨z1, hrz1, hpcz1, hmz1, hdz1, hfz1⟩
  rcases step_addi (regions := regions) (Prog.f_264 z1 hpcz1) hpcz1 with ⟨z2, hrz2, hpcz2, hmz2, hdz2, hfz2⟩
  have hs1_z2 : z2.getReg .x9 = BitVec.ofNat 64 k := by rw [hfz2 .x9 (by decide), hfz1 .x9 (by decide), hpl4 .x9 (by decide), hpn8 .x9 (by decide), hp8 .x9 (by decide), hs1]
  have ht0_z2 : z2.getReg .x5 = BitVec.ofNat 64 4 := by rw [hdz2 (by decide), getReg_x0]; rfl
  have hz3_set : ∃ s9s, RunsWithin regions Prog.image l4 s9s 4 ∧ s9s.pc = pcOf 267 ∧ s9s.mem = l4.mem ∧
      s9s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
      RegsEqExcept l4 s9s [.x5, .x25] := by
    by_cases hk4e : k = 4
    · rcases step_bne_false (regions := regions) (Prog.f_265 z2 hpcz2) hpcz2 (by rw [hs1_z2, ht0_z2, hk4e]) with ⟨z3, hrz3, hpcz3, hmz3, hfz3⟩
      rcases step_addi (regions := regions) (Prog.f_266 z3 hpcz3) hpcz3 with ⟨z4, hrz4, hpcz4, hmz4, hdz4, hfz4⟩
      refine ⟨z4, (((hrz1.thenDo hrz2).thenDo hrz3).thenDo hrz4).mono (by decide), hpcz4, hmz4.trans (hmz3.trans (hmz2.trans hmz1)),
        by simp only [hk4e, ↓reduceIte]; rw [hdz4 (by decide), getReg_x0]; rfl, ?_⟩
      intro r hr; have h5 : r ≠ .x5 := fun h => hr (by simp [h]); have h25 : r ≠ .x25 := fun h => hr (by simp [h])
      rw [hfz4 r (by simp [h25]), hfz3, hfz2 r (by simp [h5]), hfz1 r (by simp [h25])]
    · have hne4 : z2.getReg .x9 ≠ z2.getReg .x5 := by rw [hs1_z2, ht0_z2]; exact bv64_ne_of_nat_ne (by omega) (by decide) hk4e
      rcases step_bne_true (regions := regions) (target := 267) (Prog.f_265 z2 hpcz2) hpcz2 hne4 (by decide) with ⟨z3, hrz3, hpcz3, hmz3, hfz3⟩
      refine ⟨z3, ((hrz1.thenDo hrz2).thenDo hrz3).mono (by decide), hpcz3, hmz3.trans (hmz2.trans hmz1),
        by simp only [hk4e, ↓reduceIte]; rw [hfz3, hfz2 .x25 (by decide), hdz1 (by decide), getReg_x0]; rfl, ?_⟩
      intro r hr; have h5 : r ≠ .x5 := fun h => hr (by simp [h]); have h25 : r ≠ .x25 := fun h => hr (by simp [h])
      rw [hfz3, hfz2 r (by simp [h5]), hfz1 r (by simp [h25])]
  rcases hz3_set with ⟨s9s, hr9s, hpc9s, hm9s, hs9_9s, hreg9s⟩
  -- 267..270 -> 271: s10 = if 3 ≤ k then 5 else 0 (≤ 4 cyc)
  rcases step_addi (regions := regions) (Prog.f_267 s9s hpc9s) hpc9s with ⟨y1, hry1, hpcy1, hmy1, hdy1, hfy1⟩
  rcases step_addi (regions := regions) (Prog.f_268 y1 hpcy1) hpcy1 with ⟨y2, hry2, hpcy2, hmy2, hdy2, hfy2⟩
  have hs1_y2 : y2.getReg .x9 = BitVec.ofNat 64 k := by rw [hfy2 .x9 (by decide), hfy1 .x9 (by decide), hreg9s .x9 (by decide), hpl4 .x9 (by decide), hpn8 .x9 (by decide), hp8 .x9 (by decide), hs1]
  have ht0_y2 : y2.getReg .x5 = BitVec.ofNat 64 3 := by rw [hdy2 (by decide), getReg_x0]; rfl
  have hz2_set : ∃ sf, RunsWithin regions Prog.image s9s sf 4 ∧ sf.pc = pcOf 271 ∧ sf.mem = s9s.mem ∧
      sf.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
      RegsEqExcept s9s sf [.x5, .x26] := by
    by_cases hk3 : 3 ≤ k
    · have hge3 : BitVec.slt (y2.getReg .x9) (y2.getReg .x5) = false := by
        rw [hs1_y2, ht0_y2, bv64_slt_ofNat_iff k 3 (by omega) (by decide)]; simp [show ¬(k < 3) by omega]
      rcases step_blt_false (regions := regions) (Prog.f_269 y2 hpcy2) hpcy2 hge3 with ⟨y3, hry3, hpcy3, hmy3, hfy3⟩
      rcases step_addi (regions := regions) (Prog.f_270 y3 hpcy3) hpcy3 with ⟨y4, hry4, hpcy4, hmy4, hdy4, hfy4⟩
      refine ⟨y4, (((hry1.thenDo hry2).thenDo hry3).thenDo hry4).mono (by decide), hpcy4, hmy4.trans (hmy3.trans (hmy2.trans hmy1)),
        by simp only [hk3, ↓reduceIte]; rw [hdy4 (by decide), getReg_x0]; rfl, ?_⟩
      intro r hr; have h5 : r ≠ .x5 := fun h => hr (by simp [h]); have h26 : r ≠ .x26 := fun h => hr (by simp [h])
      rw [hfy4 r (by simp [h26]), hfy3, hfy2 r (by simp [h5]), hfy1 r (by simp [h26])]
    · have hlt3 : BitVec.slt (y2.getReg .x9) (y2.getReg .x5) = true := by
        rw [hs1_y2, ht0_y2, bv64_slt_ofNat_iff k 3 (by omega) (by decide)]; simp [show k < 3 by omega]
      rcases step_blt_true (regions := regions) (target := 271) (Prog.f_269 y2 hpcy2) hpcy2 hlt3 (by decide) with ⟨y3, hry3, hpcy3, hmy3, hfy3⟩
      refine ⟨y3, ((hry1.thenDo hry2).thenDo hry3).mono (by decide), hpcy3, hmy3.trans (hmy2.trans hmy1),
        by simp only [hk3, ↓reduceIte]; rw [hfy3, hfy2 .x26 (by decide), hdy1 (by decide), getReg_x0]; rfl, ?_⟩
      intro r hr; have h5 : r ≠ .x5 := fun h => hr (by simp [h]); have h26 : r ≠ .x26 := fun h => hr (by simp [h])
      rw [hfy3, hfy2 r (by simp [h5]), hfy1 r (by simp [h26])]
  rcases hz2_set with ⟨sf, hry_all, hpcf, hmf, hs10_f, hregf⟩
  have hmf_8 : sf.mem = s8.mem := hmf.trans (hm9s.trans hml4_8)
  have hrun_a := (((((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hr5).thenDo hr6).thenDo hr7).thenDo hr8)
  have hrun_b := (((((((hrun_a.thenDo hrn1).thenDo hrn2).thenDo hrn3).thenDo hrn4).thenDo hrn5).thenDo hrn6).thenDo hrn7).thenDo hrn8
  have hrun_all : RunsWithin regions Prog.image s sf 32 :=
    RunsWithin.mono ((((((hrun_b.thenDo hrl1).thenDo hrl2).thenDo hrl3).thenDo hrl4).thenDo hr9s).thenDo hry_all) (by decide)
  have hpf_l4 : ∀ reg ∈ ([.x8, .x9, .x18, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24] : List Reg), sf.getReg reg = l4.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [hregf _ (by decide), hreg9s _ (by decide)]
  exact ⟨sf, hrun_all, hpcf,
    (hpf_l4 .x8 (by decide)).trans ((hpl4 .x8 (by decide)).trans ((hpn8 .x8 (by decide)).trans ((hp8 .x8 (by decide)).trans hs0))),
    (hpf_l4 .x9 (by decide)).trans ((hpl4 .x9 (by decide)).trans ((hpn8 .x9 (by decide)).trans ((hp8 .x9 (by decide)).trans hs1))),
    (hpf_l4 .x18 (by decide)).trans ((hpl4 .x18 (by decide)).trans ((hpn8 .x18 (by decide)).trans ((hp8 .x18 (by decide)).trans hs2))),
    (hpf_l4 .x23 (by decide)).trans ((hpl4 .x23 (by decide)).trans hs7_n8),
    (hpf_l4 .x24 (by decide)).trans ((hpl4 .x24 (by decide)).trans hs8_n8),
    (hregf .x25 (by decide)).trans hs9_9s, hs10_f,
    ⟨(hpf_l4 .x10 (by decide)).trans hB01_l4.1, (hpf_l4 .x11 (by decide)).trans hB01_l4.2.1,
     (hpf_l4 .x12 (by decide)).trans hB01_l4.2.2.1, (hpf_l4 .x13 (by decide)).trans hB01_l4.2.2.2.1,
     (hpf_l4 .x14 (by decide)).trans hB01_l4.2.2.2.2.1, (hpf_l4 .x15 (by decide)).trans hB01_l4.2.2.2.2.2.1,
     (hpf_l4 .x16 (by decide)).trans hB01_l4.2.2.2.2.2.2.1, (hpf_l4 .x17 (by decide)).trans hB01_l4.2.2.2.2.2.2.2⟩,
    basisInMem_of_memEqOutside hlay hB (hmo8.trans (memEqOutside_of_mem_eq hmf_8)) le_rfl,
    fun r => by rw [getMem_of_mem_eq hmf_8]; exact hBest8 r,
    hmo8.trans (memEqOutside_of_mem_eq hmf_8)⟩

/-- Compute `w23 = z2 * B[2] + z3 * B[3]` into `(gp, tp, s3, s11)` (`273..292 -> 293`, `28` cycles). -/
private theorem step_svp_w23 {regions : MemoryRegions} {s : State} {s0 : Nat} {B : Mat4} {z2 z3 : Int}
    (hlay : ValidScratch regions s0)
    (hpc : s.pc = pcOf 273)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0)
    (hs4 : s.getReg .x20 = BitVec.ofInt 64 z3)
    (hs5 : s.getReg .x21 = BitVec.ofInt 64 z2)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 28 ∧
      s'.pc = pcOf 293 ∧ s'.mem = s.mem ∧
      W23InRegs s' B z2 z3 ∧
      RegsEqExcept s s' [.x3, .x4, .x5, .x19, .x27] := by
  have hsb2 := bSlot hlay (j := 2) (by decide)
  have hsb3 := bSlot hlay (j := 3) (by decide)
  -- Row 0 (273..277): gp = s5*B[2][0] + s4*B[3][0]
  rcases step_ld (Prog.f_273 s hpc) hpc (by rw [hs0, bv64_add_off _ 64 _ rfl]; simpa using hsb2.acc0.1) (by rw [hs0, bv64_add_off _ 64 _ rfl]; simpa using hsb2.acc0.2 false) with ⟨a1, hra1, hpca1, hma1, hda1, hfa1⟩
  rcases step_mul (regions := regions) (Prog.f_274 a1 hpca1) hpca1 with ⟨a2, hra2, hpca2, hma2, hda2, hfa2⟩
  rcases step_ld (Prog.f_275 a2 hpca2) hpca2 (by rw [hfa2 .x8 (by decide), hfa1 .x8 (by decide), hs0, bv64_add_off _ 96 _ rfl]; simpa using hsb3.acc0.1) (by rw [hfa2 .x8 (by decide), hfa1 .x8 (by decide), hs0, bv64_add_off _ 96 _ rfl]; simpa using hsb3.acc0.2 false) with ⟨a3, hra3, hpca3, hma3, hda3, hfa3⟩
  rcases step_mul (regions := regions) (Prog.f_276 a3 hpca3) hpca3 with ⟨a4, hra4, hpca4, hma4, hda4, hfa4⟩
  rcases step_add (regions := regions) (Prog.f_277 a4 hpca4) hpca4 with ⟨u0, hru0, hpcu0, hmu0, hdu0, hfu0⟩
  have hmu0_0 : u0.mem = s.mem := hmu0.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
  have hgp_u0 : u0.getReg .x3 = BitVec.ofInt 64 (z2 * B 2 0 + z3 * B 3 0) := by
    rw [hdu0 (by decide), hfa4 .x3 (by decide), hfa3 .x3 (by decide), hda2 (by decide), hfa1 .x21 (by decide), hs5,
        hda1 (by decide), hs0, bv64_add_off _ 64 _ rfl, hda4 (by decide), hfa3 .x20 (by decide), hfa2 .x20 (by decide), hfa1 .x20 (by decide), hs4,
        hda3 (by decide), hfa2 .x8 (by decide), hfa1 .x8 (by decide), hs0, bv64_add_off _ 96 _ rfl, getMem_of_mem_eq (hma2.trans hma1)]
    have h1 : s.getMem (BitVec.ofNat 64 (s0 + 64)) = BitVec.ofInt 64 (B 2 0) := by simpa using hB 2 0
    have h2 : s.getMem (BitVec.ofNat 64 (s0 + 96)) = BitVec.ofInt 64 (B 3 0) := by simpa using hB 3 0
    rw [h1, h2, bv64_ofInt_mul, bv64_ofInt_mul, bv64_ofInt_add]
  have hs0_u0 : u0.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfu0 .x8 (by decide), hfa4 .x8 (by decide), hfa3 .x8 (by decide), hfa2 .x8 (by decide), hfa1 .x8 (by decide), hs0]
  have hs4_u0 : u0.getReg .x20 = BitVec.ofInt 64 z3 := by rw [hfu0 .x20 (by decide), hfa4 .x20 (by decide), hfa3 .x20 (by decide), hfa2 .x20 (by decide), hfa1 .x20 (by decide), hs4]
  have hs5_u0 : u0.getReg .x21 = BitVec.ofInt 64 z2 := by rw [hfu0 .x21 (by decide), hfa4 .x21 (by decide), hfa3 .x21 (by decide), hfa2 .x21 (by decide), hfa1 .x21 (by decide), hs5]
  -- Row 1 (278..282): tp = s5*B[2][1] + s4*B[3][1]
  rcases step_ld (Prog.f_278 u0 hpcu0) hpcu0 (by rw [hs0_u0, bv64_add_off _ 72 _ rfl]; simpa using hsb2.acc8.1) (by rw [hs0_u0, bv64_add_off _ 72 _ rfl]; simpa using hsb2.acc8.2 false) with ⟨b1, hrb1, hpcb1, hmb1, hdb1, hfb1⟩
  rcases step_mul (regions := regions) (Prog.f_279 b1 hpcb1) hpcb1 with ⟨b2, hrb2, hpcb2, hmb2, hdb2, hfb2⟩
  rcases step_ld (Prog.f_280 b2 hpcb2) hpcb2 (by rw [hfb2 .x8 (by decide), hfb1 .x8 (by decide), hs0_u0, bv64_add_off _ 104 _ rfl]; simpa using hsb3.acc8.1) (by rw [hfb2 .x8 (by decide), hfb1 .x8 (by decide), hs0_u0, bv64_add_off _ 104 _ rfl]; simpa using hsb3.acc8.2 false) with ⟨b3, hrb3, hpcb3, hmb3, hdb3, hfb3⟩
  rcases step_mul (regions := regions) (Prog.f_281 b3 hpcb3) hpcb3 with ⟨b4, hrb4, hpcb4, hmb4, hdb4, hfb4⟩
  rcases step_add (regions := regions) (Prog.f_282 b4 hpcb4) hpcb4 with ⟨u1, hru1, hpcu1, hmu1, hdu1, hfu1⟩
  have hmu1_0 : u1.mem = s.mem := hmu1.trans (hmb4.trans (hmb3.trans (hmb2.trans (hmb1.trans hmu0_0))))
  have htp_u1 : u1.getReg .x4 = BitVec.ofInt 64 (z2 * B 2 1 + z3 * B 3 1) := by
    rw [hdu1 (by decide), hfb4 .x4 (by decide), hfb3 .x4 (by decide), hdb2 (by decide), hfb1 .x21 (by decide), hs5_u0,
        hdb1 (by decide), hs0_u0, bv64_add_off _ 72 _ rfl, getMem_of_mem_eq hmu0_0,
        hdb4 (by decide), hfb3 .x20 (by decide), hfb2 .x20 (by decide), hfb1 .x20 (by decide), hs4_u0,
        hdb3 (by decide), hfb2 .x8 (by decide), hfb1 .x8 (by decide), hs0_u0, bv64_add_off _ 104 _ rfl, getMem_of_mem_eq (hmb2.trans (hmb1.trans hmu0_0))]
    have h1 : s.getMem (BitVec.ofNat 64 (s0 + 72)) = BitVec.ofInt 64 (B 2 1) := by simpa using hB 2 1
    have h2 : s.getMem (BitVec.ofNat 64 (s0 + 104)) = BitVec.ofInt 64 (B 3 1) := by simpa using hB 3 1
    rw [h1, h2, bv64_ofInt_mul, bv64_ofInt_mul, bv64_ofInt_add]
  have hs0_u1 : u1.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfu1 .x8 (by decide), hfb4 .x8 (by decide), hfb3 .x8 (by decide), hfb2 .x8 (by decide), hfb1 .x8 (by decide), hs0_u0]
  have hs4_u1 : u1.getReg .x20 = BitVec.ofInt 64 z3 := by rw [hfu1 .x20 (by decide), hfb4 .x20 (by decide), hfb3 .x20 (by decide), hfb2 .x20 (by decide), hfb1 .x20 (by decide), hs4_u0]
  have hs5_u1 : u1.getReg .x21 = BitVec.ofInt 64 z2 := by rw [hfu1 .x21 (by decide), hfb4 .x21 (by decide), hfb3 .x21 (by decide), hfb2 .x21 (by decide), hfb1 .x21 (by decide), hs5_u0]
  -- Row 2 (283..287): s3 = s5*B[2][2] + s4*B[3][2]
  rcases step_ld (Prog.f_283 u1 hpcu1) hpcu1 (by rw [hs0_u1, bv64_add_off _ 80 _ rfl]; simpa using hsb2.acc16.1) (by rw [hs0_u1, bv64_add_off _ 80 _ rfl]; simpa using hsb2.acc16.2 false) with ⟨c1, hrc1, hpcc1, hmc1, hdc1, hfc1⟩
  rcases step_mul (regions := regions) (Prog.f_284 c1 hpcc1) hpcc1 with ⟨c2, hrc2, hpcc2, hmc2, hdc2, hfc2⟩
  rcases step_ld (Prog.f_285 c2 hpcc2) hpcc2 (by rw [hfc2 .x8 (by decide), hfc1 .x8 (by decide), hs0_u1, bv64_add_off _ 112 _ rfl]; simpa using hsb3.acc16.1) (by rw [hfc2 .x8 (by decide), hfc1 .x8 (by decide), hs0_u1, bv64_add_off _ 112 _ rfl]; simpa using hsb3.acc16.2 false) with ⟨c3, hrc3, hpcc3, hmc3, hdc3, hfc3⟩
  rcases step_mul (regions := regions) (Prog.f_286 c3 hpcc3) hpcc3 with ⟨c4, hrc4, hpcc4, hmc4, hdc4, hfc4⟩
  rcases step_add (regions := regions) (Prog.f_287 c4 hpcc4) hpcc4 with ⟨u2, hru2, hpcu2, hmu2, hdu2, hfu2⟩
  have hmu2_0 : u2.mem = s.mem := hmu2.trans (hmc4.trans (hmc3.trans (hmc2.trans (hmc1.trans hmu1_0))))
  have hs3_u2 : u2.getReg .x19 = BitVec.ofInt 64 (z2 * B 2 2 + z3 * B 3 2) := by
    rw [hdu2 (by decide), hfc4 .x19 (by decide), hfc3 .x19 (by decide), hdc2 (by decide), hfc1 .x21 (by decide), hs5_u1,
        hdc1 (by decide), hs0_u1, bv64_add_off _ 80 _ rfl, getMem_of_mem_eq hmu1_0,
        hdc4 (by decide), hfc3 .x20 (by decide), hfc2 .x20 (by decide), hfc1 .x20 (by decide), hs4_u1,
        hdc3 (by decide), hfc2 .x8 (by decide), hfc1 .x8 (by decide), hs0_u1, bv64_add_off _ 112 _ rfl, getMem_of_mem_eq (hmc2.trans (hmc1.trans hmu1_0))]
    have h1 : s.getMem (BitVec.ofNat 64 (s0 + 80)) = BitVec.ofInt 64 (B 2 2) := by simpa using hB 2 2
    have h2 : s.getMem (BitVec.ofNat 64 (s0 + 112)) = BitVec.ofInt 64 (B 3 2) := by simpa using hB 3 2
    rw [h1, h2, bv64_ofInt_mul, bv64_ofInt_mul, bv64_ofInt_add]
  have hs0_u2 : u2.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfu2 .x8 (by decide), hfc4 .x8 (by decide), hfc3 .x8 (by decide), hfc2 .x8 (by decide), hfc1 .x8 (by decide), hs0_u1]
  have hs4_u2 : u2.getReg .x20 = BitVec.ofInt 64 z3 := by rw [hfu2 .x20 (by decide), hfc4 .x20 (by decide), hfc3 .x20 (by decide), hfc2 .x20 (by decide), hfc1 .x20 (by decide), hs4_u1]
  have hs5_u2 : u2.getReg .x21 = BitVec.ofInt 64 z2 := by rw [hfu2 .x21 (by decide), hfc4 .x21 (by decide), hfc3 .x21 (by decide), hfc2 .x21 (by decide), hfc1 .x21 (by decide), hs5_u1]
  -- Row 3 (288..292): s11 = s5*B[2][3] + s4*B[3][3]
  rcases step_ld (Prog.f_288 u2 hpcu2) hpcu2 (by rw [hs0_u2, bv64_add_off _ 88 _ rfl]; simpa using hsb2.acc24.1) (by rw [hs0_u2, bv64_add_off _ 88 _ rfl]; simpa using hsb2.acc24.2 false) with ⟨d1, hrd1, hpcd1, hmd1, hdd1, hfd1⟩
  rcases step_mul (regions := regions) (Prog.f_289 d1 hpcd1) hpcd1 with ⟨d2, hrd2, hpcd2, hmd2, hdd2, hfd2⟩
  rcases step_ld (Prog.f_290 d2 hpcd2) hpcd2 (by rw [hfd2 .x8 (by decide), hfd1 .x8 (by decide), hs0_u2, bv64_add_off _ 120 _ rfl]; simpa using hsb3.acc24.1) (by rw [hfd2 .x8 (by decide), hfd1 .x8 (by decide), hs0_u2, bv64_add_off _ 120 _ rfl]; simpa using hsb3.acc24.2 false) with ⟨d3, hrd3, hpcd3, hmd3, hdd3, hfd3⟩
  rcases step_mul (regions := regions) (Prog.f_291 d3 hpcd3) hpcd3 with ⟨d4, hrd4, hpcd4, hmd4, hdd4, hfd4⟩
  rcases step_add (regions := regions) (Prog.f_292 d4 hpcd4) hpcd4 with ⟨sf, hrf, hpcf, hmf, hdf, hff⟩
  have hmf_0 : sf.mem = s.mem := hmf.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmu2_0))))
  have hs11_sf : sf.getReg .x27 = BitVec.ofInt 64 (z2 * B 2 3 + z3 * B 3 3) := by
    rw [hdf (by decide), hfd4 .x27 (by decide), hfd3 .x27 (by decide), hdd2 (by decide), hfd1 .x21 (by decide), hs5_u2,
        hdd1 (by decide), hs0_u2, bv64_add_off _ 88 _ rfl, getMem_of_mem_eq hmu2_0,
        hdd4 (by decide), hfd3 .x20 (by decide), hfd2 .x20 (by decide), hfd1 .x20 (by decide), hs4_u2,
        hdd3 (by decide), hfd2 .x8 (by decide), hfd1 .x8 (by decide), hs0_u2, bv64_add_off _ 120 _ rfl, getMem_of_mem_eq (hmd2.trans (hmd1.trans hmu2_0))]
    have h1 : s.getMem (BitVec.ofNat 64 (s0 + 88)) = BitVec.ofInt 64 (B 2 3) := by simpa using hB 2 3
    have h2 : s.getMem (BitVec.ofNat 64 (s0 + 120)) = BitVec.ofInt 64 (B 3 3) := by simpa using hB 3 3
    rw [h1, h2, bv64_ofInt_mul, bv64_ofInt_mul, bv64_ofInt_add]
  have hrun_a := (((((((((hra1.thenDo hra2).thenDo hra3).thenDo hra4).thenDo hru0).thenDo hrb1).thenDo hrb2).thenDo hrb3).thenDo hrb4).thenDo hru1)
  have hrun_all : RunsWithin regions Prog.image s sf 28 :=
    RunsWithin.mono ((((((((((hrun_a.thenDo hrc1).thenDo hrc2).thenDo hrc3).thenDo hrc4).thenDo hru2).thenDo hrd1).thenDo hrd2).thenDo hrd3).thenDo hrd4).thenDo hrf) (by decide)
  refine ⟨sf, hrun_all, hpcf, hmf_0,
    ⟨by rw [hff .x3 (by decide), hfd4 .x3 (by decide), hfd3 .x3 (by decide), hfd2 .x3 (by decide), hfd1 .x3 (by decide),
            hfu2 .x3 (by decide), hfc4 .x3 (by decide), hfc3 .x3 (by decide), hfc2 .x3 (by decide), hfc1 .x3 (by decide),
            hfu1 .x3 (by decide), hfb4 .x3 (by decide), hfb3 .x3 (by decide), hfb2 .x3 (by decide), hfb1 .x3 (by decide), hgp_u0],
     by rw [hff .x4 (by decide), hfd4 .x4 (by decide), hfd3 .x4 (by decide), hfd2 .x4 (by decide), hfd1 .x4 (by decide),
            hfu2 .x4 (by decide), hfc4 .x4 (by decide), hfc3 .x4 (by decide), hfc2 .x4 (by decide), hfc1 .x4 (by decide), htp_u1],
     by rw [hff .x19 (by decide), hfd4 .x19 (by decide), hfd3 .x19 (by decide), hfd2 .x19 (by decide), hfd1 .x19 (by decide), hs3_u2],
     hs11_sf⟩, ?_⟩
  intro reg hreg
  have h3 : reg ≠ .x3 := fun h => hreg (by simp [h]); have h4 : reg ≠ .x4 := fun h => hreg (by simp [h])
  have h5 : reg ≠ .x5 := fun h => hreg (by simp [h]); have h19 : reg ≠ .x19 := fun h => hreg (by simp [h])
  have h27 : reg ≠ .x27 := fun h => hreg (by simp [h])
  rw [hff reg (by simp [h27]), hfd4 reg (by simp [h5]), hfd3 reg (by simp [h5]), hfd2 reg (by simp [h27]), hfd1 reg (by simp [h5]),
      hfu2 reg (by simp [h19]), hfc4 reg (by simp [h5]), hfc3 reg (by simp [h5]), hfc2 reg (by simp [h19]), hfc1 reg (by simp [h5]),
      hfu1 reg (by simp [h4]), hfb4 reg (by simp [h5]), hfb3 reg (by simp [h5]), hfb2 reg (by simp [h4]), hfb1 reg (by simp [h5]),
      hfu0 reg (by simp [h3]), hfa4 reg (by simp [h5]), hfa3 reg (by simp [h5]), hfa2 reg (by simp [h3]), hfa1 reg (by simp [h5])]

set_option maxHeartbeats 800000 in
/-- Single SVP candidate body (`294..340 -> 341`, `≤ 65` cycles): ZERO memory loads! -/
private theorem svp_cand_step {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    {best : Vec4} {z3 z2 z1 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 ≤ (if k = 4 then 7 else 0))
    (hz2_lo : -(if 3 ≤ k then 5 else 0) ≤ z2) (hz2_hi : z2 ≤ (if 3 ≤ k then 5 else 0))
    (hz1_lo : -7 ≤ z1) (hz1_hi : z1 ≤ 7)
    (hble : normSq4 best ≤ normSq4 (B 0)) (hbest_ne : best ≠ 0)
    (hbest_lat : InLattice basis (extractVec hk4 best))
    (hbest_pad : ∀ r : Fin 4, k ≤ r.val → best r = 0)
    (hpc : s.pc = pcOf 294)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs4 : s.getReg .x20 = BitVec.ofInt 64 z3) (hs5 : s.getReg .x21 = BitVec.ofInt 64 z2)
    (hs6 : s.getReg .x22 = BitVec.ofInt 64 z1)
    (hs7 : s.getReg .x23 = BitVec.ofInt 64 (normSq4 best))
    (hs8 : s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)))
    (hs9 : s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0))
    (hs10 : s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0))
    (hB01 : B01InRegs s B) (hW23 : W23InRegs s B z2 z3)
    (hB : BasisInMem s s0 B) (hBest : BestInMem s s0 best) :
    ∃ s' best', RunsWithin regions Prog.image s s' 65 ∧
      s'.pc = pcOf 341 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x20 = BitVec.ofInt 64 z3 ∧ s'.getReg .x21 = BitVec.ofInt 64 z2 ∧
      s'.getReg .x22 = BitVec.ofInt 64 z1 ∧
      s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
      s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
      s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
      B01InRegs s' B ∧ W23InRegs s' B z2 z3 ∧
      BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
      normSq4 best' ≤ normSq4 best ∧
      ((z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) → normSq4 best' ≤ normSq4 (svpCand B z1 z2 z3)) ∧
      best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧
      (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 160) := by
  have hd0_pos : 0 < normSq4 (B 0) := barD_pos (by omega) hk4 B hpad hdet 1 (by omega)
  have hd0_le : normSq4 (B 0) ≤ 2 ^ 37 := hBnorm 0 (by omega)
  have hnb_nn : 0 ≤ normSq4 best := normSq4_nonneg best
  -- 294..295: t0 = (s4 | s5) | s6
  rcases step_or (regions := regions) (Prog.f_294 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_or (regions := regions) (Prog.f_295 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hm20 : s2.mem = s.mem := hm2.trans hm1
  have ht0_2 : s2.getReg .x5 = (BitVec.ofInt 64 z3 ||| BitVec.ofInt 64 z2) ||| BitVec.ofInt 64 z1 := by
    rw [hrd2 (by decide), hrd1 (by decide), hs4, hs5, hfr1 .x22 (by decide), hs6]
  have hor_zero_iff : ((BitVec.ofInt 64 z3 ||| BitVec.ofInt 64 z2) ||| BitVec.ofInt 64 z1 = 0#64) ↔
      (z1 = 0 ∧ z2 = 0 ∧ z3 = 0) := by
    have hz1_0 : BitVec.ofInt 64 z1 = 0#64 ↔ z1 = 0 := bv64_ofInt_eq_zero_iff (by omega) (by omega)
    have hz2_0 : BitVec.ofInt 64 z2 = 0#64 ↔ z2 = 0 := bv64_ofInt_eq_zero_iff (by split_ifs at hz2_lo <;> omega) (by split_ifs at hz2_hi <;> omega)
    have hz3_0 : BitVec.ofInt 64 z3 = 0#64 ↔ z3 = 0 := bv64_ofInt_eq_zero_iff (by omega) (by split_ifs at hz3_hi <;> omega)
    have hbv : ∀ a b : Word, (a ||| b = 0#64) ↔ (a = 0#64 ∧ b = 0#64) := by
      intro a b; constructor
      · intro h
        have h1 : a = 0#64 := BitVec.eq_of_getLsbD_eq fun i _ => by
          have hi := congrArg (fun x : Word => x.getLsbD i) h
          simp [BitVec.getLsbD_or] at hi ⊢; exact hi.1
        have h2 : b = 0#64 := BitVec.eq_of_getLsbD_eq fun i _ => by
          have hi := congrArg (fun x : Word => x.getLsbD i) h
          simp [BitVec.getLsbD_or] at hi ⊢; exact hi.2
        exact ⟨h1, h2⟩
      · rintro ⟨rfl, rfl⟩; rfl
    rw [hbv, hbv, hz3_0, hz2_0, hz1_0]
    exact ⟨fun ⟨⟨h3, h2⟩, h1⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h3, h2⟩, h1⟩⟩
  by_cases hall0 : z1 = 0 ∧ z2 = 0 ∧ z3 = 0
  · rcases step_beq_true (regions := regions) (target := 341) (Prog.f_296 s2 hpc2) hpc2
      (by rw [ht0_2, getReg_x0, hor_zero_iff.mpr hall0]) (by decide) with ⟨sf, hrf, hpcf, hmf, hregf⟩
    have hmf0 : sf.mem = s.mem := hmf.trans hm20
    have hpf : ∀ reg : Reg, reg ≠ .x5 → sf.getReg reg = s.getReg reg := fun reg hne => by
      rw [hregf, hfr2 reg (by simp [hne]), hfr1 reg (by simp [hne])]
    exact ⟨sf, best, ((hr1.thenDo hr2).thenDo hrf).mono (by decide), hpcf,
      (hpf .x8 (by decide)).trans hs0, (hpf .x9 (by decide)).trans hs1, (hpf .x18 (by decide)).trans hs2,
      (hpf .x20 (by decide)).trans hs4, (hpf .x21 (by decide)).trans hs5, (hpf .x22 (by decide)).trans hs6,
      (hpf .x23 (by decide)).trans hs7, (hpf .x24 (by decide)).trans hs8, (hpf .x25 (by decide)).trans hs9,
      (hpf .x26 (by decide)).trans hs10,
      ⟨(hpf .x10 (by decide)).trans hB01.1, (hpf .x11 (by decide)).trans hB01.2.1,
       (hpf .x12 (by decide)).trans hB01.2.2.1, (hpf .x13 (by decide)).trans hB01.2.2.2.1,
       (hpf .x14 (by decide)).trans hB01.2.2.2.2.1, (hpf .x15 (by decide)).trans hB01.2.2.2.2.2.1,
       (hpf .x16 (by decide)).trans hB01.2.2.2.2.2.2.1, (hpf .x17 (by decide)).trans hB01.2.2.2.2.2.2.2⟩,
      ⟨(hpf .x3 (by decide)).trans hW23.1, (hpf .x4 (by decide)).trans hW23.2.1,
       (hpf .x19 (by decide)).trans hW23.2.2.1, (hpf .x27 (by decide)).trans hW23.2.2.2⟩,
      fun c r => by rw [getMem_of_mem_eq hmf0]; exact hB c r,
      fun r => by rw [getMem_of_mem_eq hmf0]; exact hBest r,
      le_rfl, fun hnz => by omega, hbest_ne, hbest_lat, hbest_pad, memEqOutside_of_mem_eq hmf0⟩
  · -- Non-zero (z1, z2, z3): straight-line register arithmetic (296..340 -> 341)!
    have hne0 : s2.getReg .x5 ≠ s2.getReg .x0 := by
      rw [ht0_2, getReg_x0]; intro h; exact hall0 (hor_zero_iff.mp h)
    rcases step_beq_false (regions := regions) (Prog.f_296 s2 hpc2) hpc2 hne0 with ⟨s3, hr3, hpc3, hm3, hreg3⟩
    have hm30 : s3.mem = s.mem := hm3.trans hm20
    have hp3 : ∀ reg : Reg, reg ≠ .x5 → s3.getReg reg = s.getReg reg := fun reg hne => by
      rw [hreg3, hfr2 reg (by simp [hne]), hfr1 reg (by simp [hne])]
    set w : Vec4 := fun r => z1 * B 1 r + (z2 * B 2 r + z3 * B 3 r)
    -- 297..311: compute t0..t3 = w[0..3] and t6 = dot4 w (B 0) (23 cyc)
    rcases step_mul (regions := regions) (Prog.f_297 s3 hpc3) hpc3 with ⟨p1, hrp1, hpcp1, hmp1, hdp1, hfp1⟩
    rcases step_add (regions := regions) (Prog.f_298 p1 hpcp1) hpcp1 with ⟨p2, hrp2, hpcp2, hmp2, hdp2, hfp2⟩
    rcases step_mul (regions := regions) (Prog.f_299 p2 hpcp2) hpcp2 with ⟨p3, hrp3, hpcp3, hmp3, hdp3, hfp3⟩
    rcases step_mul (regions := regions) (Prog.f_300 p3 hpcp3) hpcp3 with ⟨p4, hrp4, hpcp4, hmp4, hdp4, hfp4⟩
    rcases step_add (regions := regions) (Prog.f_301 p4 hpcp4) hpcp4 with ⟨p5, hrp5, hpcp5, hmp5, hdp5, hfp5⟩
    rcases step_mul (regions := regions) (Prog.f_302 p5 hpcp5) hpcp5 with ⟨p6, hrp6, hpcp6, hmp6, hdp6, hfp6⟩
    rcases step_add (regions := regions) (Prog.f_303 p6 hpcp6) hpcp6 with ⟨p7, hrp7, hpcp7, hmp7, hdp7, hfp7⟩
    rcases step_mul (regions := regions) (Prog.f_304 p7 hpcp7) hpcp7 with ⟨p8, hrp8, hpcp8, hmp8, hdp8, hfp8⟩
    rcases step_add (regions := regions) (Prog.f_305 p8 hpcp8) hpcp8 with ⟨p9, hrp9, hpcp9, hmp9, hdp9, hfp9⟩
    rcases step_mul (regions := regions) (Prog.f_306 p9 hpcp9) hpcp9 with ⟨p10, hrp10, hpcp10, hmp10, hdp10, hfp10⟩
    rcases step_add (regions := regions) (Prog.f_307 p10 hpcp10) hpcp10 with ⟨p11, hrp11, hpcp11, hmp11, hdp11, hfp11⟩
    rcases step_mul (regions := regions) (Prog.f_308 p11 hpcp11) hpcp11 with ⟨p12, hrp12, hpcp12, hmp12, hdp12, hfp12⟩
    rcases step_add (regions := regions) (Prog.f_309 p12 hpcp12) hpcp12 with ⟨p13, hrp13, hpcp13, hmp13, hdp13, hfp13⟩
    rcases step_mul (regions := regions) (Prog.f_310 p13 hpcp13) hpcp13 with ⟨p14, hrp14, hpcp14, hmp14, hdp14, hfp14⟩
    rcases step_add (regions := regions) (Prog.f_311 p14 hpcp14) hpcp14 with ⟨p15, hrp15, hpcp15, hmp15, hdp15, hfp15⟩
    have hmp15_0 : p15.mem = s.mem :=
      hmp15.trans (hmp14.trans (hmp13.trans (hmp12.trans (hmp11.trans (hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans (hmp1.trans hm30))))))))))))))
    have hpp15 : ∀ reg : Reg, reg ∉ ([.x5, .x6, .x7, .x28, .x29, .x31] : List Reg) → p15.getReg reg = s.getReg reg := by
      intro reg hreg
      have h5 : reg ≠ .x5 := fun h => hreg (by simp [h]); have h6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have h7 : reg ≠ .x7 := fun h => hreg (by simp [h]); have h28 : reg ≠ .x28 := fun h => hreg (by simp [h])
      have h29 : reg ≠ .x29 := fun h => hreg (by simp [h]); have h31 : reg ≠ .x31 := fun h => hreg (by simp [h])
      rw [hfp15 reg (by simp [h31]), hfp14 reg (by simp [h29]), hfp13 reg (by simp [h28]), hfp12 reg (by simp [h28]),
          hfp11 reg (by simp [h31]), hfp10 reg (by simp [h29]), hfp9 reg (by simp [h7]), hfp8 reg (by simp [h7]),
          hfp7 reg (by simp [h31]), hfp6 reg (by simp [h29]), hfp5 reg (by simp [h6]), hfp4 reg (by simp [h6]),
          hfp3 reg (by simp [h31]), hfp2 reg (by simp [h5]), hfp1 reg (by simp [h5]), hp3 reg h5]
    have ht0_p2 : p2.getReg .x5 = BitVec.ofInt 64 (w 0) := by
      rw [hdp2 (by decide), hdp1 (by decide), hp3 .x22 (by decide), hs6, hp3 .x14 (by decide), hB01.2.2.2.2.1,
          hfp1 .x3 (by decide), hp3 .x3 (by decide), hW23.1, bv64_ofInt_mul, bv64_ofInt_add]
    have ht1_p5 : p5.getReg .x6 = BitVec.ofInt 64 (w 1) := by
      rw [hdp5 (by decide), hdp4 (by decide), hfp3 .x22 (by decide), hfp2 .x22 (by decide), hfp1 .x22 (by decide), hp3 .x22 (by decide), hs6,
          hfp3 .x15 (by decide), hfp2 .x15 (by decide), hfp1 .x15 (by decide), hp3 .x15 (by decide), hB01.2.2.2.2.2.1,
          hfp4 .x4 (by decide), hfp3 .x4 (by decide), hfp2 .x4 (by decide), hfp1 .x4 (by decide), hp3 .x4 (by decide), hW23.2.1,
          bv64_ofInt_mul, bv64_ofInt_add]
    have ht2_p9 : p9.getReg .x7 = BitVec.ofInt 64 (w 2) := by
      rw [hdp9 (by decide), hdp8 (by decide),
          hfp7 .x22 (by decide), hfp6 .x22 (by decide), hfp5 .x22 (by decide), hfp4 .x22 (by decide), hfp3 .x22 (by decide), hfp2 .x22 (by decide), hfp1 .x22 (by decide), hp3 .x22 (by decide), hs6,
          hfp7 .x16 (by decide), hfp6 .x16 (by decide), hfp5 .x16 (by decide), hfp4 .x16 (by decide), hfp3 .x16 (by decide), hfp2 .x16 (by decide), hfp1 .x16 (by decide), hp3 .x16 (by decide), hB01.2.2.2.2.2.2.1,
          hfp8 .x19 (by decide), hfp7 .x19 (by decide), hfp6 .x19 (by decide), hfp5 .x19 (by decide), hfp4 .x19 (by decide), hfp3 .x19 (by decide), hfp2 .x19 (by decide), hfp1 .x19 (by decide), hp3 .x19 (by decide), hW23.2.2.1,
          bv64_ofInt_mul, bv64_ofInt_add]
    have ht3_p13 : p13.getReg .x28 = BitVec.ofInt 64 (w 3) := by
      rw [hdp13 (by decide), hdp12 (by decide),
          hfp11 .x22 (by decide), hfp10 .x22 (by decide), hfp9 .x22 (by decide), hfp8 .x22 (by decide), hfp7 .x22 (by decide), hfp6 .x22 (by decide), hfp5 .x22 (by decide), hfp4 .x22 (by decide), hfp3 .x22 (by decide), hfp2 .x22 (by decide), hfp1 .x22 (by decide), hp3 .x22 (by decide), hs6,
          hfp11 .x17 (by decide), hfp10 .x17 (by decide), hfp9 .x17 (by decide), hfp8 .x17 (by decide), hfp7 .x17 (by decide), hfp6 .x17 (by decide), hfp5 .x17 (by decide), hfp4 .x17 (by decide), hfp3 .x17 (by decide), hfp2 .x17 (by decide), hfp1 .x17 (by decide), hp3 .x17 (by decide), hB01.2.2.2.2.2.2.2,
          hfp12 .x27 (by decide), hfp11 .x27 (by decide), hfp10 .x27 (by decide), hfp9 .x27 (by decide), hfp8 .x27 (by decide), hfp7 .x27 (by decide), hfp6 .x27 (by decide), hfp5 .x27 (by decide), hfp4 .x27 (by decide), hfp3 .x27 (by decide), hfp2 .x27 (by decide), hfp1 .x27 (by decide), hp3 .x27 (by decide), hW23.2.2.2,
          bv64_ofInt_mul, bv64_ofInt_add]
    have ht0_p15 : p15.getReg .x5 = BitVec.ofInt 64 (w 0) := by
      rw [hfp15 .x5 (by decide), hfp14 .x5 (by decide), hfp13 .x5 (by decide), hfp12 .x5 (by decide), hfp11 .x5 (by decide), hfp10 .x5 (by decide),
          hfp9 .x5 (by decide), hfp8 .x5 (by decide), hfp7 .x5 (by decide), hfp6 .x5 (by decide), hfp5 .x5 (by decide), hfp4 .x5 (by decide), hfp3 .x5 (by decide), ht0_p2]
    have ht1_p15 : p15.getReg .x6 = BitVec.ofInt 64 (w 1) := by
      rw [hfp15 .x6 (by decide), hfp14 .x6 (by decide), hfp13 .x6 (by decide), hfp12 .x6 (by decide), hfp11 .x6 (by decide), hfp10 .x6 (by decide),
          hfp9 .x6 (by decide), hfp8 .x6 (by decide), hfp7 .x6 (by decide), hfp6 .x6 (by decide), ht1_p5]
    have ht2_p15 : p15.getReg .x7 = BitVec.ofInt 64 (w 2) := by
      rw [hfp15 .x7 (by decide), hfp14 .x7 (by decide), hfp13 .x7 (by decide), hfp12 .x7 (by decide), hfp11 .x7 (by decide), hfp10 .x7 (by decide), ht2_p9]
    have ht3_p15 : p15.getReg .x28 = BitVec.ofInt 64 (w 3) := by rw [hfp15 .x28 (by decide), hfp14 .x28 (by decide), ht3_p13]
    have ht6_p15 : p15.getReg .x31 = BitVec.ofInt 64 (dot4 w (B 0)) := by
      have ha0_p2 : p2.getReg .x10 = BitVec.ofInt 64 (B 0 0) := by rw [hfp2 .x10 (by decide), hfp1 .x10 (by decide), hp3 .x10 (by decide), hB01.1]
      have ha1_p5 : p5.getReg .x11 = BitVec.ofInt 64 (B 0 1) := by rw [hfp5 .x11 (by decide), hfp4 .x11 (by decide), hfp3 .x11 (by decide), hfp2 .x11 (by decide), hfp1 .x11 (by decide), hp3 .x11 (by decide), hB01.2.1]
      have ha2_p9 : p9.getReg .x12 = BitVec.ofInt 64 (B 0 2) := by rw [hfp9 .x12 (by decide), hfp8 .x12 (by decide), hfp7 .x12 (by decide), hfp6 .x12 (by decide), hfp5 .x12 (by decide), hfp4 .x12 (by decide), hfp3 .x12 (by decide), hfp2 .x12 (by decide), hfp1 .x12 (by decide), hp3 .x12 (by decide), hB01.2.2.1]
      have ha3_p13 : p13.getReg .x13 = BitVec.ofInt 64 (B 0 3) := by rw [hfp13 .x13 (by decide), hfp12 .x13 (by decide), hfp11 .x13 (by decide), hfp10 .x13 (by decide), hfp9 .x13 (by decide), hfp8 .x13 (by decide), hfp7 .x13 (by decide), hfp6 .x13 (by decide), hfp5 .x13 (by decide), hfp4 .x13 (by decide), hfp3 .x13 (by decide), hfp2 .x13 (by decide), hfp1 .x13 (by decide), hp3 .x13 (by decide), hB01.2.2.2.1]
      rw [hdp15 (by decide), hfp14 .x31 (by decide), hfp13 .x31 (by decide), hfp12 .x31 (by decide),
          hdp11 (by decide), hfp10 .x31 (by decide), hfp9 .x31 (by decide), hfp8 .x31 (by decide),
          hdp7 (by decide), hfp6 .x31 (by decide), hfp5 .x31 (by decide), hfp4 .x31 (by decide),
          hdp3 (by decide), ht0_p2, ha0_p2,
          hdp6 (by decide), ht1_p5, ha1_p5,
          hdp10 (by decide), ht2_p9, ha2_p9,
          hdp14 (by decide), ht3_p13, ha3_p13]
      rw [bv64_ofInt_mul, bv64_ofInt_mul, bv64_ofInt_add, bv64_ofInt_mul, bv64_ofInt_add, bv64_ofInt_mul, bv64_ofInt_add]; rfl
    have hrun_p15 : RunsWithin regions Prog.image s p15 26 := by
      have ha := (((((((((hr1.thenDo hr2).thenDo hr3).thenDo hrp1).thenDo hrp2).thenDo hrp3).thenDo hrp4).thenDo hrp5).thenDo hrp6).thenDo hrp7)
      exact RunsWithin.mono ((((((((ha.thenDo hrp8).thenDo hrp9).thenDo hrp10).thenDo hrp11).thenDo hrp12).thenDo hrp13).thenDo hrp14).thenDo hrp15) (by decide)
    -- Norm and dot bounds for overflow-free 64-bit roundDivSym
    have hnw_le : normSq4 w ≤ 9 * (49 * 2 ^ 37) := by
      have hB1 : normSq4 (B 1) ≤ 2 ^ 37 := hBnorm 1 (by omega)
      have hB2 : normSq4 (B 2) ≤ 2 ^ 37 := by
        by_cases hk3 : 3 ≤ k; exact hBnorm 2 (by omega)
        have hz : B 2 = 0 := funext fun r => hzero 2 (by omega) r; rw [hz]; simp [normSq4, dot4]
      have hB3 : normSq4 (B 3) ≤ 2 ^ 37 := by
        by_cases hk4e : k = 4; exact hBnorm 3 (by omega)
        have hz : B 3 = 0 := funext fun r => hzero 3 (by omega) r; rw [hz]; simp [normSq4, dot4]
      have h12 := dot4_abs_le_avg (B 1) (B 2); have h13 := dot4_abs_le_avg (B 1) (B 3); have h23 := dot4_abs_le_avg (B 2) (B 3)
      have hz1sq : z1 ^ 2 ≤ 49 := by nlinarith
      have hz2sq : z2 ^ 2 ≤ 49 := by split_ifs at hz2_lo hz2_hi <;> nlinarith
      have hz3sq : z3 ^ 2 ≤ 49 := by split_ifs at hz3_hi <;> nlinarith
      have hexp : normSq4 w = z1 ^ 2 * normSq4 (B 1) + z2 ^ 2 * normSq4 (B 2) + z3 ^ 2 * normSq4 (B 3) +
          2 * z1 * z2 * dot4 (B 1) (B 2) + 2 * z1 * z3 * dot4 (B 1) (B 3) + 2 * z2 * z3 * dot4 (B 2) (B 3) := by
        unfold w normSq4 dot4; ring
      have hc12 : 2 * z1 * z2 * dot4 (B 1) (B 2) ≤ z1 ^ 2 * normSq4 (B 1) + z2 ^ 2 * normSq4 (B 2) :=
        two_mul_dot4_le z1 z2 (B 1) (B 2)
      have hc13 : 2 * z1 * z3 * dot4 (B 1) (B 3) ≤ z1 ^ 2 * normSq4 (B 1) + z3 ^ 2 * normSq4 (B 3) :=
        two_mul_dot4_le z1 z3 (B 1) (B 3)
      have hc23 : 2 * z2 * z3 * dot4 (B 2) (B 3) ≤ z2 ^ 2 * normSq4 (B 2) + z3 ^ 2 * normSq4 (B 3) :=
        two_mul_dot4_le z2 z3 (B 2) (B 3)
      have hnn1 := normSq4_nonneg (B 1); have hnn2 := normSq4_nonneg (B 2); have hnn3 := normSq4_nonneg (B 3)
      have hb1 : z1 ^ 2 * normSq4 (B 1) ≤ 49 * 2 ^ 37 := by nlinarith
      have hb2 : z2 ^ 2 * normSq4 (B 2) ≤ 49 * 2 ^ 37 := by nlinarith
      have hb3 : z3 ^ 2 * normSq4 (B 3) ≤ 49 * 2 ^ 37 := by nlinarith
      linarith
    have hdot_abs : |dot4 w (B 0)| ≤ 300 * 2 ^ 37 := by
      have havg := dot4_abs_le_avg w (B 0); omega
    set a_val : Int := -dot4 w (B 0)
    set z0 : Int := roundDivSym a_val (normSq4 (B 0))
    -- 312..319: t5 = z0 (8 cyc)
    rcases step_sub (regions := regions) (Prog.f_312 p15 hpcp15) hpcp15 with ⟨d1, hrd1', hpcd1, hmd1, hdd1, hfd1⟩
    rcases step_slli (regions := regions) (Prog.f_313 d1 hpcd1) hpcd1 with ⟨d2, hrd2', hpcd2, hmd2, hdd2, hfd2⟩
    rcases step_slli (regions := regions) (Prog.f_314 d2 hpcd2) hpcd2 with ⟨d3, hrd3', hpcd3, hmd3, hdd3, hfd3⟩
    have hmd3_0 : d3.mem = s.mem := hmd3.trans (hmd2.trans (hmd1.trans hmp15_0))
    have ht6_d3 : d3.getReg .x31 = BitVec.ofInt 64 a_val := by
      rw [hfd3 .x31 (by decide), hfd2 .x31 (by decide), hdd1 (by decide), getReg_x0, ht6_p15, bv64_ofInt_neg]
    have ht5_d3 : d3.getReg .x30 = BitVec.ofInt 64 (2 * a_val) := by
      rw [hfd3 .x30 (by decide), hdd2 (by decide), hdd1 (by decide), getReg_x0, ht6_p15, bv64_ofInt_neg, bv64_ofInt_shl1]
    have ht4_d3 : d3.getReg .x29 = BitVec.ofInt 64 (2 * normSq4 (B 0)) := by
      rw [hdd3 (by decide), hfd2 .x24 (by decide), hfd1 .x24 (by decide), hpp15 .x24 (by decide), hs8, bv64_ofInt_shl1]
    have hs8_d3 : d3.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) := by
      rw [hfd3 .x24 (by decide), hfd2 .x24 (by decide), hfd1 .x24 (by decide), hpp15 .x24 (by decide), hs8]
    have hto319 : ∃ d4, RunsWithin regions Prog.image d3 d4 3 ∧ d4.pc = pcOf 319 ∧ d4.mem = d3.mem ∧
        d4.getReg .x30 = BitVec.ofInt 64 (if a_val < 0 then 2 * a_val - normSq4 (B 0) else 2 * a_val + normSq4 (B 0)) ∧
        RegsEqExcept d3 d4 [.x30] := by
      by_cases ha_neg : a_val < 0
      · have hlt : BitVec.slt (d3.getReg .x31) (d3.getReg .x0) = true := by
          rw [ht6_d3, getReg_x0, show (0#64 : Word) = BitVec.ofInt 64 0 from rfl,
              bv64_slt_ofInt_iff a_val 0 (by rw [abs_le] at hdot_abs; omega) (by rw [abs_le] at hdot_abs; omega) (by decide) (by decide)]
          simp [ha_neg]
        rcases step_blt_true (regions := regions) (target := 318) (Prog.f_315 d3 hpcd3) hpcd3 hlt (by decide) with ⟨x1, hrx1, hpcx1, hmx1, hfx1⟩
        rcases step_sub (regions := regions) (Prog.f_318 x1 hpcx1) hpcx1 with ⟨x2, hrx2, hpcx2, hmx2, hdx2, hfx2⟩
        exact ⟨x2, (hrx1.thenDo hrx2).mono (by decide), hpcx2, hmx2.trans hmx1,
          by simp only [ha_neg, ↓reduceIte]; rw [hdx2 (by decide), hfx1, ht5_d3, hfx1, hs8_d3, bv64_ofInt_sub],
          fun r hr => by rw [hfx2 r hr, hfx1]⟩
      · have hge : BitVec.slt (d3.getReg .x31) (d3.getReg .x0) = false := by
          rw [ht6_d3, getReg_x0, show (0#64 : Word) = BitVec.ofInt 64 0 from rfl,
              bv64_slt_ofInt_iff a_val 0 (by rw [abs_le] at hdot_abs; omega) (by rw [abs_le] at hdot_abs; omega) (by decide) (by decide)]
          simp [ha_neg]
        rcases step_blt_false (regions := regions) (Prog.f_315 d3 hpcd3) hpcd3 hge with ⟨x1, hrx1, hpcx1, hmx1, hfx1⟩
        rcases step_add (regions := regions) (Prog.f_316 x1 hpcx1) hpcx1 with ⟨x2, hrx2, hpcx2, hmx2, hdx2, hfx2⟩
        rcases step_jal (regions := regions) (target := 319) (Prog.f_317 x2 hpcx2) hpcx2 (by decide) with ⟨x3, hrx3, hpcx3, hmx3, _, hfx3⟩
        exact ⟨x3, ((hrx1.thenDo hrx2).thenDo hrx3).mono (by decide), hpcx3, hmx3.trans (hmx2.trans hmx1),
          by simp only [ha_neg, ↓reduceIte]; rw [hfx3 .x30 (by decide), hdx2 (by decide), hfx1, ht5_d3, hfx1, hs8_d3, bv64_ofInt_add],
          fun r hr => by
            by_cases h0 : r = .x0
            · subst h0; simp [getReg_x0]
            · rw [hfx3 r (by simp [h0]), hfx2 r hr, hfx1]⟩
    rcases hto319 with ⟨d4, hrd4', hpcd4, hmd4, ht5_d4, hfd4⟩
    rcases step_div (regions := regions) (Prog.f_319 d4 hpcd4) hpcd4 with ⟨d5, hrd5', hpcd5, hmd5, hdd5, hfd5⟩
    have hmd5_0 : d5.mem = s.mem := hmd5.trans (hmd4.trans hmd3_0)
    have ht5_d5 : d5.getReg .x30 = BitVec.ofInt 64 z0 := by
      rw [hdd5 (by decide), ht5_d4, hfd4 .x29 (by decide), ht4_d3,
          rv64_div_ofInt (by split_ifs <;> (rw [abs_le] at hdot_abs; omega))
                         (by split_ifs <;> (rw [abs_le] at hdot_abs; omega)) (by omega) (by omega),
          svp_tdiv_eq_roundDivSym hd0_pos]
    have hpd5 : ∀ reg : Reg, reg ∉ ([.x29, .x30, .x31] : List Reg) → d5.getReg reg = p15.getReg reg := by
      intro reg hreg
      have h29 : reg ≠ .x29 := fun h => hreg (by simp [h]); have h30 : reg ≠ .x30 := fun h => hreg (by simp [h])
      have h31 : reg ≠ .x31 := fun h => hreg (by simp [h])
      rw [hfd5 reg (by simp [h30]), hfd4 reg (by simp [h30]), hfd3 reg (by simp [h29]), hfd2 reg (by simp [h30]), hfd1 reg (by simp [h31])]
    -- 320..334: v = w + z0 * B 0 in t0..t3, normSq4(v) in t6 (23 cyc)
    set v : Vec4 := fun r => w r + z0 * B 0 r
    rcases step_mul (regions := regions) (Prog.f_320 d5 hpcd5) hpcd5 with ⟨q1, hrq1, hpcq1, hmq1, hdq1, hfq1⟩
    rcases step_add (regions := regions) (Prog.f_321 q1 hpcq1) hpcq1 with ⟨q2, hrq2, hpcq2, hmq2, hdq2, hfq2⟩
    rcases step_mul (regions := regions) (Prog.f_322 q2 hpcq2) hpcq2 with ⟨q3, hrq3, hpcq3, hmq3, hdq3, hfq3⟩
    rcases step_mul (regions := regions) (Prog.f_323 q3 hpcq3) hpcq3 with ⟨q4, hrq4, hpcq4, hmq4, hdq4, hfq4⟩
    rcases step_add (regions := regions) (Prog.f_324 q4 hpcq4) hpcq4 with ⟨q5, hrq5, hpcq5, hmq5, hdq5, hfq5⟩
    rcases step_mul (regions := regions) (Prog.f_325 q5 hpcq5) hpcq5 with ⟨q6, hrq6, hpcq6, hmq6, hdq6, hfq6⟩
    rcases step_add (regions := regions) (Prog.f_326 q6 hpcq6) hpcq6 with ⟨q7, hrq7, hpcq7, hmq7, hdq7, hfq7⟩
    rcases step_mul (regions := regions) (Prog.f_327 q7 hpcq7) hpcq7 with ⟨q8, hrq8, hpcq8, hmq8, hdq8, hfq8⟩
    rcases step_add (regions := regions) (Prog.f_328 q8 hpcq8) hpcq8 with ⟨q9, hrq9, hpcq9, hmq9, hdq9, hfq9⟩
    rcases step_mul (regions := regions) (Prog.f_329 q9 hpcq9) hpcq9 with ⟨q10, hrq10, hpcq10, hmq10, hdq10, hfq10⟩
    rcases step_add (regions := regions) (Prog.f_330 q10 hpcq10) hpcq10 with ⟨q11, hrq11, hpcq11, hmq11, hdq11, hfq11⟩
    rcases step_mul (regions := regions) (Prog.f_331 q11 hpcq11) hpcq11 with ⟨q12, hrq12, hpcq12, hmq12, hdq12, hfq12⟩
    rcases step_add (regions := regions) (Prog.f_332 q12 hpcq12) hpcq12 with ⟨q13, hrq13, hpcq13, hmq13, hdq13, hfq13⟩
    rcases step_mul (regions := regions) (Prog.f_333 q13 hpcq13) hpcq13 with ⟨q14, hrq14, hpcq14, hmq14, hdq14, hfq14⟩
    rcases step_add (regions := regions) (Prog.f_334 q14 hpcq14) hpcq14 with ⟨q15, hrq15, hpcq15, hmq15, hdq15, hfq15⟩
    have hmq15_0 : q15.mem = s.mem :=
      hmq15.trans (hmq14.trans (hmq13.trans (hmq12.trans (hmq11.trans (hmq10.trans (hmq9.trans (hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans (hmq1.trans hmd5_0))))))))))))))
    have hpq15 : ∀ reg : Reg, reg ∉ ([.x5, .x6, .x7, .x28, .x29, .x30, .x31] : List Reg) → q15.getReg reg = s.getReg reg := by
      intro reg hreg
      have h5 : reg ≠ .x5 := fun h => hreg (by simp [h]); have h6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have h7 : reg ≠ .x7 := fun h => hreg (by simp [h]); have h28 : reg ≠ .x28 := fun h => hreg (by simp [h])
      have h29 : reg ≠ .x29 := fun h => hreg (by simp [h]); have h30 : reg ≠ .x30 := fun h => hreg (by simp [h])
      have h31 : reg ≠ .x31 := fun h => hreg (by simp [h])
      rw [hfq15 reg (by simp [h31]), hfq14 reg (by simp [h29]), hfq13 reg (by simp [h28]), hfq12 reg (by simp [h29]),
          hfq11 reg (by simp [h31]), hfq10 reg (by simp [h29]), hfq9 reg (by simp [h7]), hfq8 reg (by simp [h29]),
          hfq7 reg (by simp [h31]), hfq6 reg (by simp [h29]), hfq5 reg (by simp [h6]), hfq4 reg (by simp [h29]),
          hfq3 reg (by simp [h31]), hfq2 reg (by simp [h5]), hfq1 reg (by simp [h29]),
          hpd5 reg (by simp [h29, h30, h31]), hpp15 reg (by simp [h5, h6, h7, h28, h29, h31])]
    have ht0_q2 : q2.getReg .x5 = BitVec.ofInt 64 (v 0) := by
      rw [hdq2 (by decide), hfq1 .x5 (by decide), hpd5 .x5 (by decide), ht0_p15,
          hdq1 (by decide), ht5_d5, hpd5 .x10 (by decide), hpp15 .x10 (by decide), hB01.1, bv64_ofInt_mul, bv64_ofInt_add]
    have ht1_q5 : q5.getReg .x6 = BitVec.ofInt 64 (v 1) := by
      rw [hdq5 (by decide), hfq4 .x6 (by decide), hfq3 .x6 (by decide), hfq2 .x6 (by decide), hfq1 .x6 (by decide), hpd5 .x6 (by decide), ht1_p15,
          hdq4 (by decide), hfq3 .x30 (by decide), hfq2 .x30 (by decide), hfq1 .x30 (by decide), ht5_d5,
          hfq3 .x11 (by decide), hfq2 .x11 (by decide), hfq1 .x11 (by decide), hpd5 .x11 (by decide), hpp15 .x11 (by decide), hB01.2.1,
          bv64_ofInt_mul, bv64_ofInt_add]
    have ht2_q9 : q9.getReg .x7 = BitVec.ofInt 64 (v 2) := by
      rw [hdq9 (by decide), hfq8 .x7 (by decide), hfq7 .x7 (by decide), hfq6 .x7 (by decide), hfq5 .x7 (by decide), hfq4 .x7 (by decide), hfq3 .x7 (by decide), hfq2 .x7 (by decide), hfq1 .x7 (by decide), hpd5 .x7 (by decide), ht2_p15,
          hdq8 (by decide), hfq7 .x30 (by decide), hfq6 .x30 (by decide), hfq5 .x30 (by decide), hfq4 .x30 (by decide), hfq3 .x30 (by decide), hfq2 .x30 (by decide), hfq1 .x30 (by decide), ht5_d5,
          hfq7 .x12 (by decide), hfq6 .x12 (by decide), hfq5 .x12 (by decide), hfq4 .x12 (by decide), hfq3 .x12 (by decide), hfq2 .x12 (by decide), hfq1 .x12 (by decide), hpd5 .x12 (by decide), hpp15 .x12 (by decide), hB01.2.2.1,
          bv64_ofInt_mul, bv64_ofInt_add]
    have ht3_q13 : q13.getReg .x28 = BitVec.ofInt 64 (v 3) := by
      rw [hdq13 (by decide), hfq12 .x28 (by decide), hfq11 .x28 (by decide), hfq10 .x28 (by decide), hfq9 .x28 (by decide), hfq8 .x28 (by decide), hfq7 .x28 (by decide), hfq6 .x28 (by decide), hfq5 .x28 (by decide), hfq4 .x28 (by decide), hfq3 .x28 (by decide), hfq2 .x28 (by decide), hfq1 .x28 (by decide), hpd5 .x28 (by decide), ht3_p15,
          hdq12 (by decide), hfq11 .x30 (by decide), hfq10 .x30 (by decide), hfq9 .x30 (by decide), hfq8 .x30 (by decide), hfq7 .x30 (by decide), hfq6 .x30 (by decide), hfq5 .x30 (by decide), hfq4 .x30 (by decide), hfq3 .x30 (by decide), hfq2 .x30 (by decide), hfq1 .x30 (by decide), ht5_d5,
          hfq11 .x13 (by decide), hfq10 .x13 (by decide), hfq9 .x13 (by decide), hfq8 .x13 (by decide), hfq7 .x13 (by decide), hfq6 .x13 (by decide), hfq5 .x13 (by decide), hfq4 .x13 (by decide), hfq3 .x13 (by decide), hfq2 .x13 (by decide), hfq1 .x13 (by decide), hpd5 .x13 (by decide), hpp15 .x13 (by decide), hB01.2.2.2.1,
          bv64_ofInt_mul, bv64_ofInt_add]
    have ht0_q15 : q15.getReg .x5 = BitVec.ofInt 64 (v 0) := by
      rw [hfq15 .x5 (by decide), hfq14 .x5 (by decide), hfq13 .x5 (by decide), hfq12 .x5 (by decide), hfq11 .x5 (by decide), hfq10 .x5 (by decide),
          hfq9 .x5 (by decide), hfq8 .x5 (by decide), hfq7 .x5 (by decide), hfq6 .x5 (by decide), hfq5 .x5 (by decide), hfq4 .x5 (by decide), hfq3 .x5 (by decide), ht0_q2]
    have ht1_q15 : q15.getReg .x6 = BitVec.ofInt 64 (v 1) := by
      rw [hfq15 .x6 (by decide), hfq14 .x6 (by decide), hfq13 .x6 (by decide), hfq12 .x6 (by decide), hfq11 .x6 (by decide), hfq10 .x6 (by decide),
          hfq9 .x6 (by decide), hfq8 .x6 (by decide), hfq7 .x6 (by decide), hfq6 .x6 (by decide), ht1_q5]
    have ht2_q15 : q15.getReg .x7 = BitVec.ofInt 64 (v 2) := by
      rw [hfq15 .x7 (by decide), hfq14 .x7 (by decide), hfq13 .x7 (by decide), hfq12 .x7 (by decide), hfq11 .x7 (by decide), hfq10 .x7 (by decide), ht2_q9]
    have ht3_q15 : q15.getReg .x28 = BitVec.ofInt 64 (v 3) := by rw [hfq15 .x28 (by decide), hfq14 .x28 (by decide), ht3_q13]
    have ht6_q15 : q15.getReg .x31 = BitVec.ofInt 64 (normSq4 v) := by
      rw [hdq15 (by decide), hfq14 .x31 (by decide), hfq13 .x31 (by decide), hfq12 .x31 (by decide),
          hdq11 (by decide), hfq10 .x31 (by decide), hfq9 .x31 (by decide), hfq8 .x31 (by decide),
          hdq7 (by decide), hfq6 .x31 (by decide), hfq5 .x31 (by decide), hfq4 .x31 (by decide),
          hdq3 (by decide), ht0_q2, hdq6 (by decide), ht1_q5, hdq10 (by decide), ht2_q9, hdq14 (by decide), ht3_q13]
      rw [bv64_ofInt_mul, bv64_ofInt_mul, bv64_ofInt_add, bv64_ofInt_mul, bv64_ofInt_add, bv64_ofInt_mul, bv64_ofInt_add]; rfl
    have hrun_q15 : RunsWithin regions Prog.image s q15 59 := by
      have ha := (((((hrun_p15.thenDo hrd1').thenDo hrd2').thenDo hrd3').thenDo hrd4').thenDo hrd5')
      have hb := ((((((((ha.thenDo hrq1).thenDo hrq2).thenDo hrq3).thenDo hrq4).thenDo hrq5).thenDo hrq6).thenDo hrq7).thenDo hrq8)
      exact RunsWithin.mono (((((((hb.thenDo hrq9).thenDo hrq10).thenDo hrq11).thenDo hrq12).thenDo hrq13).thenDo hrq14).thenDo hrq15) (by decide)
    have hnv_le_w : normSq4 v ≤ normSq4 w := by
      have hmin := svp_roundDivSym_min_z0 B hd0_pos w 0
      simpa [v, z0, a_val] using hmin
    have hnv_nn : 0 ≤ normSq4 v := normSq4_nonneg v
    have hnv_le_cand : normSq4 v ≤ normSq4 (svpCand B z1 z2 z3) := by
      unfold svpCand
      have hw_eq : (fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r) = w := by ext r; dsimp [w]; ring
      dsimp only
      rw [hw_eq]
      have hrhs : (fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r +
          -roundDiv (dot4 w (B 0)) (normSq4 (B 0)) * B 0 r) =
          (fun r => w r + -roundDiv (dot4 w (B 0)) (normSq4 (B 0)) * B 0 r) := by
        ext r; dsimp [w]; ring
      rw [hrhs]
      exact svp_roundDivSym_min_z0 B hd0_pos w (-roundDiv (dot4 w (B 0)) (normSq4 (B 0)))
    have hsd := bestSlot hlay
    have hlt_s0 := hlay.2.2.2
    have hs0_lt : s0 + 160 < 2 ^ 64 := by unfold Prog.SCRATCH_BYTES at hlt_s0; omega
    -- 335..340: compare normSq4 v < normSq4 best
    by_cases hlt_v : normSq4 v < normSq4 best
    · have hlt_bv : BitVec.slt (q15.getReg .x31) (q15.getReg .x23) = true := by
        rw [ht6_q15, hpq15 .x23 (by decide), hs7,
            bv64_slt_ofInt_iff (normSq4 v) (normSq4 best) (by omega) (by omega) (by omega) (by omega)]; simp [hlt_v]
      rcases step_bge_false (regions := regions) (Prog.f_335 q15 hpcq15) hpcq15 hlt_bv with ⟨u0, hru0, hpcu0, hmu0, hfu0⟩
      rcases step_addi (regions := regions) (Prog.f_336 u0 hpcu0) hpcu0 with ⟨u1, hru1, hpcu1, hmu1, hdu1, hfu1⟩
      have hs0_u1 : u1.getReg .x8 = BitVec.ofNat 64 s0 := by rw [hfu1 .x8 (by decide), hfu0, hpq15 .x8 (by decide), hs0]
      rcases step_sd (Prog.f_337 u1 hpcu1) hpcu1 (by rw [hs0_u1, bv64_add_off _ 128 _ rfl]; exact hsd.acc0.1) (by rw [hs0_u1, bv64_add_off _ 128 _ rfl]; exact hsd.acc0.2 true) with ⟨u2, hru2, hpcu2, hme2, hmn2, hfu2⟩
      rw [hs0_u1, bv64_add_off _ 128 _ rfl, hfu1 .x5 (by decide), hfu0, ht0_q15] at hme2; rw [hs0_u1, bv64_add_off _ 128 _ rfl] at hmn2
      rcases step_sd (Prog.f_338 u2 hpcu2) hpcu2 (by rw [hfu2, hs0_u1, bv64_add_off _ 136 _ rfl]; exact hsd.acc8.1) (by rw [hfu2, hs0_u1, bv64_add_off _ 136 _ rfl]; exact hsd.acc8.2 true) with ⟨u3, hru3, hpcu3, hme3, hmn3, hfu3⟩
      rw [hfu2, hs0_u1, bv64_add_off _ 136 _ rfl, hfu2, hfu1 .x6 (by decide), hfu0, ht1_q15] at hme3; rw [hfu2, hs0_u1, bv64_add_off _ 136 _ rfl] at hmn3
      rcases step_sd (Prog.f_339 u3 hpcu3) hpcu3 (by rw [hfu3, hfu2, hs0_u1, bv64_add_off _ 144 _ rfl]; exact hsd.acc16.1) (by rw [hfu3, hfu2, hs0_u1, bv64_add_off _ 144 _ rfl]; exact hsd.acc16.2 true) with ⟨u4, hru4, hpcu4, hme4, hmn4, hfu4⟩
      rw [hfu3, hfu2, hs0_u1, bv64_add_off _ 144 _ rfl, hfu3, hfu2, hfu1 .x7 (by decide), hfu0, ht2_q15] at hme4; rw [hfu3, hfu2, hs0_u1, bv64_add_off _ 144 _ rfl] at hmn4
      rcases step_sd (Prog.f_340 u4 hpcu4) hpcu4 (by rw [hfu4, hfu3, hfu2, hs0_u1, bv64_add_off _ 152 _ rfl]; exact hsd.acc24.1) (by rw [hfu4, hfu3, hfu2, hs0_u1, bv64_add_off _ 152 _ rfl]; exact hsd.acc24.2 true) with ⟨sf, hrf, hpcf, hme5, hmn5, hfu5⟩
      rw [hfu4, hfu3, hfu2, hs0_u1, bv64_add_off _ 152 _ rfl, hfu4, hfu3, hfu2, hfu1 .x28 (by decide), hfu0, ht3_q15] at hme5
      rw [hfu4, hfu3, hfu2, hs0_u1, bv64_add_off _ 152 _ rfl] at hmn5
      have hmo_all : MemEqOutside s sf (s0 + 128) (s0 + 160) :=
        (memEqOutside_of_mem_eq (hmu1.trans (hmu0.trans hmq15_0))).trans
          ((memEqOutside_of_store hmn2 le_rfl (by omega) hs0_lt).trans
          ((memEqOutside_of_store hmn3 (by omega) (by omega) hs0_lt).trans
          ((memEqOutside_of_store hmn4 (by omega) (by omega) hs0_lt).trans
          (memEqOutside_of_store hmn5 (by omega) (by omega) hs0_lt))))
      have hBest_sf : BestInMem sf s0 v := by
        intro r; fin_cases r
        · simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero]
          rw [hmn5 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
              hmn4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
              hmn3 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hme2
        · simp only [Fin.val_one, Nat.mul_one]
          rw [hmn5 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega)),
              hmn4 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hme3
        · simp only [Fin.val_two]
          rw [hmn5 _ (bv64_ne_of_nat_ne (by omega) (by omega) (by omega))]; exact hme4
        · dsimp; exact hme5
      let c4 : Fin 4 → Int := ![z0, z1, z2, z3]
      have hv_eq_lc : v = linComb4 B c4 := by ext r; simp [v, w, linComb4, c4]; ring
      have hc4_zero : ∀ j : Fin 4, k ≤ j.val → c4 j = 0 := by
        intro j hj; fin_cases j <;> dsimp at hj
        · omega
        · omega
        · have hk3 : ¬(3 ≤ k) := by omega
          simp [hk3] at hz2_lo hz2_hi
          change z2 = 0; omega
        · have hk4e : k ≠ 4 := by omega
          simp [hk4e] at hz3_hi
          change z3 = 0; omega
      have hv_pad : ∀ r : Fin 4, k ≤ r.val → v r = 0 := by rw [hv_eq_lc]; exact linComb4_padded B hpad c4 hc4_zero
      have hv_lat : InLattice basis (extractVec hk4 v) := by
        rw [hv_eq_lc]; exact linComb4_inLattice hk4 basis B hlat c4 hc4_zero
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hlc0 : linComb4 B c4 = 0 := by rw [← hv_eq_lc, hv0]
        let y : Fin k → Int := fun j => c4 ⟨j.val, by omega⟩
        have hBy : (extractBasis hk4 B).mulVec y = 0 := by
          ext r
          have hr := congrFun hlc0 ⟨r.val, by omega⟩
          simp only [Matrix.mulVec, dotProduct, extractBasis, Matrix.of_apply, y, Pi.zero_apply]
          unfold linComb4 at hr
          have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases hk_cases with rfl | rfl | rfl
          · have h2 := hc4_zero 2 (by decide); have h3 := hc4_zero 3 (by decide)
            simp [Fin.sum_univ_two, h2, h3] at hr ⊢; linarith
          · have h3 := hc4_zero 3 (by decide)
            simp [Fin.sum_univ_three, h3] at hr ⊢; linarith
          · simp [Fin.sum_univ_four] at hr ⊢; linarith
        have hy0 : y = 0 := by
          have h1 : (extractBasis hk4 B).adjugate.mulVec ((extractBasis hk4 B).mulVec y) = 0 := by rw [hBy, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul] at h1
          ext i; have hi := congrFun h1 i; simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          rcases mul_eq_zero.mp hi with h | h; exact absurd h hdet; exact h
        have hz10 : z1 = 0 := by simpa [y, c4] using congrFun hy0 ⟨1, by omega⟩
        have hz20 : z2 = 0 := by
          by_cases hk3 : 3 ≤ k; simpa [y, c4] using congrFun hy0 ⟨2, by omega⟩
          split_ifs at hz2_lo hz2_hi <;> omega
        have hz30 : z3 = 0 := by
          by_cases hk4e : k = 4; simpa [y, c4] using congrFun hy0 ⟨3, by omega⟩
          split_ifs at hz3_hi <;> omega
        exact hall0 ⟨hz10, hz20, hz30⟩
      have hpf : ∀ reg : Reg, reg ∉ ([.x5, .x6, .x7, .x23, .x28, .x29, .x30, .x31] : List Reg) → sf.getReg reg = s.getReg reg := by
        intro reg hreg
        have h23 : reg ≠ .x23 := fun h => hreg (by simp [h])
        have hnot7 : reg ∉ ([.x5, .x6, .x7, .x28, .x29, .x30, .x31] : List Reg) := by
          intro h; apply hreg
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
        rw [hfu5, hfu4, hfu3, hfu2, hfu1 reg (by simp [h23]), hfu0, hpq15 reg hnot7]
      exact ⟨sf, v, ((((((hrun_q15.thenDo hru0).thenDo hru1).thenDo hru2).thenDo hru3).thenDo hru4).thenDo hrf).mono (by decide), hpcf,
        (hpf .x8 (by decide)).trans hs0, (hpf .x9 (by decide)).trans hs1, (hpf .x18 (by decide)).trans hs2,
        (hpf .x20 (by decide)).trans hs4, (hpf .x21 (by decide)).trans hs5, (hpf .x22 (by decide)).trans hs6,
        by rw [hfu5, hfu4, hfu3, hfu2, hdu1 (by decide), hfu0, ht6_q15, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero],
        (hpf .x24 (by decide)).trans hs8, (hpf .x25 (by decide)).trans hs9, (hpf .x26 (by decide)).trans hs10,
        ⟨(hpf .x10 (by decide)).trans hB01.1, (hpf .x11 (by decide)).trans hB01.2.1,
         (hpf .x12 (by decide)).trans hB01.2.2.1, (hpf .x13 (by decide)).trans hB01.2.2.2.1,
         (hpf .x14 (by decide)).trans hB01.2.2.2.2.1, (hpf .x15 (by decide)).trans hB01.2.2.2.2.2.1,
         (hpf .x16 (by decide)).trans hB01.2.2.2.2.2.2.1, (hpf .x17 (by decide)).trans hB01.2.2.2.2.2.2.2⟩,
        ⟨(hpf .x3 (by decide)).trans hW23.1, (hpf .x4 (by decide)).trans hW23.2.1,
         (hpf .x19 (by decide)).trans hW23.2.2.1, (hpf .x27 (by decide)).trans hW23.2.2.2⟩,
        basisInMem_of_memEqOutside hlay hB hmo_all le_rfl, hBest_sf,
        le_of_lt hlt_v, fun _ => hnv_le_cand, hv_ne, hv_lat, hv_pad, hmo_all⟩
    · have hge_bv : BitVec.slt (q15.getReg .x31) (q15.getReg .x23) = false := by
        rw [ht6_q15, hpq15 .x23 (by decide), hs7,
            bv64_slt_ofInt_iff (normSq4 v) (normSq4 best) (by omega) (by omega) (by omega) (by omega)]; simp [hlt_v]
      rcases step_bge_true (regions := regions) (target := 341) (Prog.f_335 q15 hpcq15) hpcq15 hge_bv (by decide)
        with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf0 : sf.mem = s.mem := hmf.trans hmq15_0
      have hpf : ∀ reg : Reg, reg ∉ ([.x5, .x6, .x7, .x28, .x29, .x30, .x31] : List Reg) → sf.getReg reg = s.getReg reg :=
        fun reg hreg => (hregf reg).trans (hpq15 reg hreg)
      exact ⟨sf, best, (hrun_q15.thenDo hrf).mono (by decide), hpcf,
        (hpf .x8 (by decide)).trans hs0, (hpf .x9 (by decide)).trans hs1, (hpf .x18 (by decide)).trans hs2,
        (hpf .x20 (by decide)).trans hs4, (hpf .x21 (by decide)).trans hs5, (hpf .x22 (by decide)).trans hs6,
        (hpf .x23 (by decide)).trans hs7, (hpf .x24 (by decide)).trans hs8, (hpf .x25 (by decide)).trans hs9,
        (hpf .x26 (by decide)).trans hs10,
        ⟨(hpf .x10 (by decide)).trans hB01.1, (hpf .x11 (by decide)).trans hB01.2.1,
         (hpf .x12 (by decide)).trans hB01.2.2.1, (hpf .x13 (by decide)).trans hB01.2.2.2.1,
         (hpf .x14 (by decide)).trans hB01.2.2.2.2.1, (hpf .x15 (by decide)).trans hB01.2.2.2.2.2.1,
         (hpf .x16 (by decide)).trans hB01.2.2.2.2.2.2.1, (hpf .x17 (by decide)).trans hB01.2.2.2.2.2.2.2⟩,
        ⟨(hpf .x3 (by decide)).trans hW23.1, (hpf .x4 (by decide)).trans hW23.2.1,
         (hpf .x19 (by decide)).trans hW23.2.2.1, (hpf .x27 (by decide)).trans hW23.2.2.2⟩,
        fun c r => by rw [getMem_of_mem_eq hmf0]; exact hB c r,
        fun r => by rw [getMem_of_mem_eq hmf0]; exact hBest r,
        le_rfl, fun _ => le_trans (by omega) hnv_le_cand,
        hbest_ne, hbest_lat, hbest_pad, memEqOutside_of_mem_eq hmf0⟩

/-- Inner `z1` loop (`294..343 -> 344`, `68 * rem` cycles, `z1 ∈ -7..7`). -/
private theorem svp_z1_loop {regions : MemoryRegions}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    {z3 z2 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 ≤ (if k = 4 then 7 else 0))
    (hz2_lo : -(if 3 ≤ k then 5 else 0) ≤ z2) (hz2_hi : z2 ≤ (if 3 ≤ k then 5 else 0))
    (rem : Nat) :
    ∀ {s : State} {best : Vec4} (z1 : Int),
      z1 + (rem : Int) = 8 → 1 ≤ rem → -7 ≤ z1 →
      normSq4 best ≤ normSq4 (B 0) → best ≠ 0 →
      InLattice basis (extractVec hk4 best) → (∀ r : Fin 4, k ≤ r.val → best r = 0) →
      s.pc = pcOf 294 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 → s.getReg .x21 = BitVec.ofInt 64 z2 →
      s.getReg .x22 = BitVec.ofInt 64 z1 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) →
      B01InRegs s B → W23InRegs s B z2 z3 →
      BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (68 * rem) ∧
        s'.pc = pcOf 344 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x20 = BitVec.ofInt 64 z3 ∧ s'.getReg .x21 = BitVec.ofInt 64 z2 ∧
        s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
        s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
        s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
        s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
        B01InRegs s' B ∧ BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z1' : Int, z1 ≤ z1' → z1' ≤ 7 → (z1' ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) →
          normSq4 best' ≤ normSq4 (svpCand B z1' z2 z3)) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 128) (s0 + 160) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z1 hzr _ hz1_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hB01 hW23 hB hBest
    rcases svp_cand_step hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo hz3_hi hz2_lo hz2_hi hz1_lo (by omega)
      hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hB01 hW23 hB hBest
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs5_1, hs6_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB01_1, hW23_1, hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    rcases step_addi (regions := regions) (Prog.f_341 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_addi (regions := regions) (Prog.f_342 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have hm31 : s3.mem = s1.mem := hm3.trans hm2
    have hs6_3 : s3.getReg .x22 = BitVec.ofInt 64 (z1 + 1) := by rw [hfr3 .x22 (by decide), hrd2 (by decide), hs6_1, bv64_ofInt_add_one]
    have ht0_3 : s3.getReg .x5 = BitVec.ofInt 64 7 := by rw [hrd3 (by decide), getReg_x0]; rfl
    cases rr with
    | zero =>
      have hlt : BitVec.slt (s3.getReg .x5) (s3.getReg .x22) = true := by
        rw [ht0_3, hs6_3, bv64_slt_ofInt_iff 7 (z1 + 1) (by decide) (by decide) (by omega) (by omega)]; simp [show (7 : Int) < z1 + 1 by omega]
      rcases step_bge_false (regions := regions) (Prog.f_343 s3 hpc3) hpc3 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf1 : sf.mem = s1.mem := hmf.trans hm31
      have hpf : ∀ reg : Reg, reg ≠ .x5 → reg ≠ .x22 → sf.getReg reg = s1.getReg reg := fun reg h5 h22 => by
        rw [hregf, hfr3 reg (by simp [h5]), hfr2 reg (by simp [h22])]
      refine ⟨sf, b1, (((hr1.thenDo hr2).thenDo hr3).thenDo hrf).mono (by decide), hpcf,
        (hpf .x8 (by decide) (by decide)).trans hs0_1, (hpf .x9 (by decide) (by decide)).trans hs1_1,
        (hpf .x18 (by decide) (by decide)).trans hs2_1, (hpf .x20 (by decide) (by decide)).trans hs4_1,
        (hpf .x21 (by decide) (by decide)).trans hs5_1, (hpf .x23 (by decide) (by decide)).trans hs7_1,
        (hpf .x24 (by decide) (by decide)).trans hs8_1, (hpf .x25 (by decide) (by decide)).trans hs9_1,
        (hpf .x26 (by decide) (by decide)).trans hs10_1,
        ⟨(hpf .x10 (by decide) (by decide)).trans hB01_1.1, (hpf .x11 (by decide) (by decide)).trans hB01_1.2.1,
         (hpf .x12 (by decide) (by decide)).trans hB01_1.2.2.1, (hpf .x13 (by decide) (by decide)).trans hB01_1.2.2.2.1,
         (hpf .x14 (by decide) (by decide)).trans hB01_1.2.2.2.2.1, (hpf .x15 (by decide) (by decide)).trans hB01_1.2.2.2.2.2.1,
         (hpf .x16 (by decide) (by decide)).trans hB01_1.2.2.2.2.2.2.1, (hpf .x17 (by decide) (by decide)).trans hB01_1.2.2.2.2.2.2.2⟩,
        fun c r => by rw [getMem_of_mem_eq hmf1]; exact hB1 c r,
        fun r => by rw [getMem_of_mem_eq hmf1]; exact hBest1 r,
        hble1, fun z1' h1 h2 hnz => by have : z1' = z1 := by omega
                                       subst this; exact hcand1 hnz,
        hne1, hlat1, hpad1, hmo1.trans (memEqOutside_of_mem_eq hmf1)⟩
    | succ rr' =>
      have hge : BitVec.slt (s3.getReg .x5) (s3.getReg .x22) = false := by
        rw [ht0_3, hs6_3, bv64_slt_ofInt_iff 7 (z1 + 1) (by decide) (by decide) (by omega) (by omega)]; simp [show ¬((7 : Int) < z1 + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 294) (Prog.f_343 s3 hpc3) hpc3 hge (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hm41 : s4.mem = s1.mem := hm4.trans hm31
      have hp4 : ∀ reg : Reg, reg ≠ .x5 → reg ≠ .x22 → s4.getReg reg = s1.getReg reg := fun reg h5 h22 => by
        rw [hreg4, hfr3 reg (by simp [h5]), hfr2 reg (by simp [h22])]
      rcases ih (z1 + 1) (by omega) (by omega) (by omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc4
        ((hp4 .x8 (by decide) (by decide)).trans hs0_1) ((hp4 .x9 (by decide) (by decide)).trans hs1_1)
        ((hp4 .x18 (by decide) (by decide)).trans hs2_1) ((hp4 .x20 (by decide) (by decide)).trans hs4_1)
        ((hp4 .x21 (by decide) (by decide)).trans hs5_1) (by rw [hreg4, hs6_3])
        ((hp4 .x23 (by decide) (by decide)).trans hs7_1) ((hp4 .x24 (by decide) (by decide)).trans hs8_1)
        ((hp4 .x25 (by decide) (by decide)).trans hs9_1) ((hp4 .x26 (by decide) (by decide)).trans hs10_1)
        ⟨(hp4 .x10 (by decide) (by decide)).trans hB01_1.1, (hp4 .x11 (by decide) (by decide)).trans hB01_1.2.1,
         (hp4 .x12 (by decide) (by decide)).trans hB01_1.2.2.1, (hp4 .x13 (by decide) (by decide)).trans hB01_1.2.2.2.1,
         (hp4 .x14 (by decide) (by decide)).trans hB01_1.2.2.2.2.1, (hp4 .x15 (by decide) (by decide)).trans hB01_1.2.2.2.2.2.1,
         (hp4 .x16 (by decide) (by decide)).trans hB01_1.2.2.2.2.2.2.1, (hp4 .x17 (by decide) (by decide)).trans hB01_1.2.2.2.2.2.2.2⟩
        ⟨(hp4 .x3 (by decide) (by decide)).trans hW23_1.1, (hp4 .x4 (by decide) (by decide)).trans hW23_1.2.1,
         (hp4 .x19 (by decide) (by decide)).trans hW23_1.2.2.1, (hp4 .x27 (by decide) (by decide)).trans hW23_1.2.2.2⟩
        (fun c r => by rw [getMem_of_mem_eq hm41]; exact hB1 c r)
        (fun r => by rw [getMem_of_mem_eq hm41]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hs4f, hs5f, hs7f, hs8f, hs9f, hs10f, hB01f, hBf, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, ((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        hs0f, hs1f, hs2f, hs4f, hs5f, hs7f, hs8f, hs9f, hs10f, hB01f, hBf, hBestf, le_trans hblef hble1,
        fun z1' h1 h2 hnz => by
          by_cases heq : z1' = z1
          · subst heq; exact le_trans hblef (hcand1 hnz)
          · exact hcandf z1' (by omega) h2 hnz,
        hnef, hlatf, hpadf, (hmo1.trans (memEqOutside_of_mem_eq hm41)).trans hmof⟩

/-- Middle `z2` loop (`273..345 -> 346`, `1051 * rem` cycles): hoists `w23` once per `(z2, z3)`. -/
private theorem svp_z2_loop {regions : MemoryRegions}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4} {z3 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 ≤ (if k = 4 then 7 else 0))
    (rem : Nat) :
    ∀ {s : State} {best : Vec4} (z2 : Int),
      z2 + (rem : Int) = (if 3 ≤ k then 5 else 0) + 1 → 1 ≤ rem → -(if 3 ≤ k then 5 else 0) ≤ z2 →
      normSq4 best ≤ normSq4 (B 0) → best ≠ 0 →
      InLattice basis (extractVec hk4 best) → (∀ r : Fin 4, k ≤ r.val → best r = 0) →
      s.pc = pcOf 273 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 → s.getReg .x21 = BitVec.ofInt 64 z2 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) →
      B01InRegs s B → BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (1051 * rem) ∧
        s'.pc = pcOf 346 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x20 = BitVec.ofInt 64 z3 ∧
        s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
        s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
        s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
        s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
        B01InRegs s' B ∧ BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z2' z1' : Int, z2 ≤ z2' → z2' ≤ (if 3 ≤ k then 5 else 0) → -7 ≤ z1' → z1' ≤ 7 →
          (z1' ≠ 0 ∨ z2' ≠ 0 ∨ z3 ≠ 0) → normSq4 best' ≤ normSq4 (svpCand B z1' z2' z3)) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 128) (s0 + 160) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z2 hzr _ hz2_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs7 hs8 hs9 hs10 hB01 hB hBest
    rcases step_svp_w23 hlay hpc hs0 hs4 hs5 hB with ⟨w0, hrw0, hpcw0, hmw0, hW23_0, hfw0⟩
    rcases step_addi (regions := regions) (Prog.f_293 w0 hpcw0) hpcw0 with ⟨s0a, hr0a, hpc0a, hm0a, hrd0a, hfr0a⟩
    have hm0a_0 : s0a.mem = s.mem := hm0a.trans hmw0
    have hs6_0a : s0a.getReg .x22 = BitVec.ofInt 64 (-7) := by rw [hrd0a (by decide), getReg_x0]; decide
    have hp0a : ∀ reg : Reg, reg ∉ ([.x3, .x4, .x5, .x19, .x22, .x27] : List Reg) → s0a.getReg reg = s.getReg reg := by
      intro reg hreg
      have h22 : reg ≠ .x22 := fun h => hreg (by simp [h])
      rw [hfr0a reg (by simp [h22]), hfw0 reg (by intro h; apply hreg; simp at h ⊢; tauto)]
    rcases svp_z1_loop hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo hz3_hi hz2_lo (by split_ifs at hzr ⊢ <;> omega)
      15 (-7) (by decide) (by decide) le_rfl hble hne hlat_b hpad_b hpc0a
      ((hp0a .x8 (by decide)).trans hs0) ((hp0a .x9 (by decide)).trans hs1)
      ((hp0a .x18 (by decide)).trans hs2) ((hp0a .x20 (by decide)).trans hs4)
      ((hp0a .x21 (by decide)).trans hs5) hs6_0a
      ((hp0a .x23 (by decide)).trans hs7) ((hp0a .x24 (by decide)).trans hs8)
      ((hp0a .x25 (by decide)).trans hs9) ((hp0a .x26 (by decide)).trans hs10)
      ⟨(hp0a .x10 (by decide)).trans hB01.1, (hp0a .x11 (by decide)).trans hB01.2.1,
       (hp0a .x12 (by decide)).trans hB01.2.2.1, (hp0a .x13 (by decide)).trans hB01.2.2.2.1,
       (hp0a .x14 (by decide)).trans hB01.2.2.2.2.1, (hp0a .x15 (by decide)).trans hB01.2.2.2.2.2.1,
       (hp0a .x16 (by decide)).trans hB01.2.2.2.2.2.2.1, (hp0a .x17 (by decide)).trans hB01.2.2.2.2.2.2.2⟩
      ⟨(hfr0a .x3 (by decide)).trans hW23_0.1, (hfr0a .x4 (by decide)).trans hW23_0.2.1,
       (hfr0a .x19 (by decide)).trans hW23_0.2.2.1, (hfr0a .x27 (by decide)).trans hW23_0.2.2.2⟩
      (fun c r => by rw [getMem_of_mem_eq hm0a_0]; exact hB c r)
      (fun r => by rw [getMem_of_mem_eq hm0a_0]; exact hBest r)
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs5_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB01_1, hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    rcases step_addi (regions := regions) (Prog.f_344 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hs5_2 : s2.getReg .x21 = BitVec.ofInt 64 (z2 + 1) := by rw [hrd2 (by decide), hs5_1, bv64_ofInt_add_one]
    have hs10_2 : s2.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) := by rw [hfr2 .x26 (by decide), hs10_1]
    cases rr with
    | zero =>
      have hlt : BitVec.slt (s2.getReg .x26) (s2.getReg .x21) = true := by
        rw [hs10_2, hs5_2, bv64_slt_ofInt_iff _ (z2 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by split_ifs at hz2_lo <;> omega) (by split_ifs at hzr <;> omega)]
        simp [show (if 3 ≤ k then (5 : Int) else 0) < z2 + 1 by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_false (regions := regions) (Prog.f_345 s2 hpc2) hpc2 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf1 : sf.mem = s1.mem := hmf.trans hm2
      have hpf : ∀ reg : Reg, reg ≠ .x21 → sf.getReg reg = s1.getReg reg := fun reg h21 => by rw [hregf, hfr2 reg (by simp [h21])]
      refine ⟨sf, b1, ((((hrw0.thenDo hr0a).thenDo hr1).thenDo hr2).thenDo hrf).mono (by decide), hpcf,
        (hpf .x8 (by decide)).trans hs0_1, (hpf .x9 (by decide)).trans hs1_1,
        (hpf .x18 (by decide)).trans hs2_1, (hpf .x20 (by decide)).trans hs4_1,
        (hpf .x23 (by decide)).trans hs7_1, (hpf .x24 (by decide)).trans hs8_1,
        (hpf .x25 (by decide)).trans hs9_1, by rw [hregf, hs10_2],
        ⟨(hpf .x10 (by decide)).trans hB01_1.1, (hpf .x11 (by decide)).trans hB01_1.2.1,
         (hpf .x12 (by decide)).trans hB01_1.2.2.1, (hpf .x13 (by decide)).trans hB01_1.2.2.2.1,
         (hpf .x14 (by decide)).trans hB01_1.2.2.2.2.1, (hpf .x15 (by decide)).trans hB01_1.2.2.2.2.2.1,
         (hpf .x16 (by decide)).trans hB01_1.2.2.2.2.2.2.1, (hpf .x17 (by decide)).trans hB01_1.2.2.2.2.2.2.2⟩,
        fun c r => by rw [getMem_of_mem_eq hmf1]; exact hB1 c r,
        fun r => by rw [getMem_of_mem_eq hmf1]; exact hBest1 r,
        hble1, fun z2' z1' h1 h2 h3 h4 hnz => by
          have : z2' = z2 := by split_ifs at hzr h2 <;> omega
          subst this; exact hcand1 z1' h3 h4 hnz,
        hne1, hlat1, hpad1, ((memEqOutside_of_mem_eq hm0a_0).trans hmo1).trans (memEqOutside_of_mem_eq hmf1)⟩
    | succ rr' =>
      have hge : BitVec.slt (s2.getReg .x26) (s2.getReg .x21) = false := by
        rw [hs10_2, hs5_2, bv64_slt_ofInt_iff _ (z2 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by split_ifs at hz2_lo <;> omega) (by split_ifs at hzr <;> omega)]
        simp [show ¬((if 3 ≤ k then (5 : Int) else 0) < z2 + 1) by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_true (regions := regions) (target := 273) (Prog.f_345 s2 hpc2) hpc2 hge (by decide)
        with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hm31 : s3.mem = s1.mem := hm3.trans hm2
      have hp3 : ∀ reg : Reg, reg ≠ .x21 → s3.getReg reg = s1.getReg reg := fun reg h21 => by rw [hreg3, hfr2 reg (by simp [h21])]
      rcases ih (z2 + 1) (by omega) (by omega) (by split_ifs at hz2_lo ⊢ <;> omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc3
        ((hp3 .x8 (by decide)).trans hs0_1) ((hp3 .x9 (by decide)).trans hs1_1)
        ((hp3 .x18 (by decide)).trans hs2_1) ((hp3 .x20 (by decide)).trans hs4_1)
        (by rw [hreg3, hs5_2])
        ((hp3 .x23 (by decide)).trans hs7_1) ((hp3 .x24 (by decide)).trans hs8_1)
        ((hp3 .x25 (by decide)).trans hs9_1) (by rw [hreg3, hs10_2])
        ⟨(hp3 .x10 (by decide)).trans hB01_1.1, (hp3 .x11 (by decide)).trans hB01_1.2.1,
         (hp3 .x12 (by decide)).trans hB01_1.2.2.1, (hp3 .x13 (by decide)).trans hB01_1.2.2.2.1,
         (hp3 .x14 (by decide)).trans hB01_1.2.2.2.2.1, (hp3 .x15 (by decide)).trans hB01_1.2.2.2.2.2.1,
         (hp3 .x16 (by decide)).trans hB01_1.2.2.2.2.2.2.1, (hp3 .x17 (by decide)).trans hB01_1.2.2.2.2.2.2.2⟩
        (fun c r => by rw [getMem_of_mem_eq hm31]; exact hB1 c r)
        (fun r => by rw [getMem_of_mem_eq hm31]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hs4f, hs7f, hs8f, hs9f, hs10f, hB01f, hBf, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, (((((hrw0.thenDo hr0a).thenDo hr1).thenDo hr2).thenDo hr3).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        hs0f, hs1f, hs2f, hs4f, hs7f, hs8f, hs9f, hs10f, hB01f, hBf, hBestf, le_trans hblef hble1,
        fun z2' z1' h1 h2 h3 h4 hnz => by
          by_cases heq : z2' = z2
          · subst heq; exact le_trans hblef (hcand1 z1' h3 h4 hnz)
          · exact hcandf z2' z1' (by omega) h2 h3 h4 hnz,
        hnef, hlatf, hpadf, (((memEqOutside_of_mem_eq hm0a_0).trans hmo1).trans (memEqOutside_of_mem_eq hm31)).trans hmof⟩

/-- Outer `z3` loop (`272..347 -> 348`, `11564 * rem` cycles). -/
private theorem svp_z3_loop {regions : MemoryRegions}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (rem : Nat) :
    ∀ {s : State} {best : Vec4} (z3 : Int),
      z3 + (rem : Int) = (if k = 4 then 7 else 0) + 1 → 1 ≤ rem → 0 ≤ z3 →
      normSq4 best ≤ normSq4 (B 0) → best ≠ 0 →
      InLattice basis (extractVec hk4 best) → (∀ r : Fin 4, k ≤ r.val → best r = 0) →
      s.pc = pcOf 272 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) →
      B01InRegs s B → BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (11564 * rem) ∧
        s'.pc = pcOf 348 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z3' z2' z1' : Int, z3 ≤ z3' → z3' ≤ (if k = 4 then 7 else 0) →
          -(if 3 ≤ k then 5 else 0) ≤ z2' → z2' ≤ (if 3 ≤ k then 5 else 0) →
          -7 ≤ z1' → z1' ≤ 7 → (z1' ≠ 0 ∨ z2' ≠ 0 ∨ z3' ≠ 0) →
          normSq4 best' ≤ normSq4 (svpCand B z1' z2' z3')) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 128) (s0 + 160) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z3 hzr _ hz3_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs7 hs8 hs9 hs10 hB01 hB hBest
    rcases step_sub (regions := regions) (Prog.f_272 s hpc) hpc with ⟨s0a, hr0a, hpc0a, hm0a, hrd0a, hfr0a⟩
    have hs5_0a : s0a.getReg .x21 = BitVec.ofInt 64 (-(if 3 ≤ k then 5 else 0)) := by
      rw [hrd0a (by decide), getReg_x0, hs10, bv64_ofInt_neg]
    rcases svp_z2_loop hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo (by split_ifs at hzr ⊢ <;> omega)
      (if 3 ≤ k then 11 else 1) (-(if 3 ≤ k then 5 else 0)) (by split_ifs <;> decide) (by split_ifs <;> decide) le_rfl
      hble hne hlat_b hpad_b hpc0a
      (by rw [hfr0a .x8 (by decide), hs0]) (by rw [hfr0a .x9 (by decide), hs1])
      (by rw [hfr0a .x18 (by decide), hs2]) (by rw [hfr0a .x20 (by decide), hs4]) hs5_0a
      (by rw [hfr0a .x23 (by decide), hs7]) (by rw [hfr0a .x24 (by decide), hs8])
      (by rw [hfr0a .x25 (by decide), hs9]) (by rw [hfr0a .x26 (by decide), hs10])
      ⟨(hfr0a .x10 (by decide)).trans hB01.1, (hfr0a .x11 (by decide)).trans hB01.2.1,
       (hfr0a .x12 (by decide)).trans hB01.2.2.1, (hfr0a .x13 (by decide)).trans hB01.2.2.2.1,
       (hfr0a .x14 (by decide)).trans hB01.2.2.2.2.1, (hfr0a .x15 (by decide)).trans hB01.2.2.2.2.2.1,
       (hfr0a .x16 (by decide)).trans hB01.2.2.2.2.2.2.1, (hfr0a .x17 (by decide)).trans hB01.2.2.2.2.2.2.2⟩
      (fun c r => by rw [getMem_of_mem_eq hm0a]; exact hB c r)
      (fun r => by rw [getMem_of_mem_eq hm0a]; exact hBest r)
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB01_1, hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    rcases step_addi (regions := regions) (Prog.f_346 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hs4_2 : s2.getReg .x20 = BitVec.ofInt 64 (z3 + 1) := by rw [hrd2 (by decide), hs4_1, bv64_ofInt_add_one]
    have hs9_2 : s2.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) := by rw [hfr2 .x25 (by decide), hs9_1]
    cases rr with
    | zero =>
      have hlt : BitVec.slt (s2.getReg .x25) (s2.getReg .x20) = true := by
        rw [hs9_2, hs4_2, bv64_slt_ofInt_iff _ (z3 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by omega) (by split_ifs at hzr <;> omega)]
        simp [show (if k = 4 then (7 : Int) else 0) < z3 + 1 by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_false (regions := regions) (Prog.f_347 s2 hpc2) hpc2 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf1 : sf.mem = s1.mem := hmf.trans hm2
      refine ⟨sf, b1, (((hr0a.thenDo hr1).thenDo hr2).thenDo hrf).mono (by split_ifs <;> decide), hpcf,
        by rw [hregf, hfr2 .x8 (by decide), hs0_1], by rw [hregf, hfr2 .x9 (by decide), hs1_1],
        by rw [hregf, hfr2 .x18 (by decide), hs2_1],
        fun r => by rw [getMem_of_mem_eq hmf1]; exact hBest1 r,
        hble1, fun z3' z2' z1' h1 h2 h3 h4 h5 h6 hnz => by
          have : z3' = z3 := by split_ifs at hzr h2 <;> omega
          subst this; exact hcand1 z2' z1' h3 h4 h5 h6 hnz,
        hne1, hlat1, hpad1, ((memEqOutside_of_mem_eq hm0a).trans hmo1).trans (memEqOutside_of_mem_eq hmf1)⟩
    | succ rr' =>
      have hge : BitVec.slt (s2.getReg .x25) (s2.getReg .x20) = false := by
        rw [hs9_2, hs4_2, bv64_slt_ofInt_iff _ (z3 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by omega) (by split_ifs at hzr <;> omega)]
        simp [show ¬((if k = 4 then (7 : Int) else 0) < z3 + 1) by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_true (regions := regions) (target := 272) (Prog.f_347 s2 hpc2) hpc2 hge (by decide)
        with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hm31 : s3.mem = s1.mem := hm3.trans hm2
      have hp3 : ∀ reg : Reg, reg ≠ .x20 → s3.getReg reg = s1.getReg reg := fun reg h20 => by rw [hreg3, hfr2 reg (by simp [h20])]
      rcases ih (z3 + 1) (by omega) (by omega) (by omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc3
        ((hp3 .x8 (by decide)).trans hs0_1) ((hp3 .x9 (by decide)).trans hs1_1)
        ((hp3 .x18 (by decide)).trans hs2_1) (by rw [hreg3, hs4_2])
        ((hp3 .x23 (by decide)).trans hs7_1) ((hp3 .x24 (by decide)).trans hs8_1)
        (by rw [hreg3, hs9_2]) ((hp3 .x26 (by decide)).trans hs10_1)
        ⟨(hp3 .x10 (by decide)).trans hB01_1.1, (hp3 .x11 (by decide)).trans hB01_1.2.1,
         (hp3 .x12 (by decide)).trans hB01_1.2.2.1, (hp3 .x13 (by decide)).trans hB01_1.2.2.2.1,
         (hp3 .x14 (by decide)).trans hB01_1.2.2.2.2.1, (hp3 .x15 (by decide)).trans hB01_1.2.2.2.2.2.1,
         (hp3 .x16 (by decide)).trans hB01_1.2.2.2.2.2.2.1, (hp3 .x17 (by decide)).trans hB01_1.2.2.2.2.2.2.2⟩
        (fun c r => by rw [getMem_of_mem_eq hm31]; exact hB1 c r)
        (fun r => by rw [getMem_of_mem_eq hm31]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, ((((hr0a.thenDo hr1).thenDo hr2).thenDo hr3).thenDo hrf).mono (by split_ifs <;> omega), hpcf,
        hs0f, hs1f, hs2f, hBestf, le_trans hblef hble1,
        fun z3' z2' z1' h1 h2 h3 h4 h5 h6 hnz => by
          by_cases heq : z3' = z3
          · subst heq; exact le_trans hblef (hcand1 z2' z1' h3 h4 h5 h6 hnz)
          · exact hcandf z3' z2' z1' (by omega) h2 h3 h4 h5 h6 hnz,
        hnef, hlatf, hpadf, (((memEqOutside_of_mem_eq hm0a).trans hmo1).trans (memEqOutside_of_mem_eq hm31)).trans hmof⟩

/-- Stage 5 (v3) full theorem (`243 -> 351`, `≤ 89,907` cycles): returns exact shortest lattice vector in `OFF_BEST`. -/
theorem spec_svp_full {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2) (hbdet : basis.det ≠ 0)
    (hlll : IsLLLPrefixHalf k B)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 243)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hB : BasisInMem s s0 B) :
    ∃ s' best, RunsWithin regions Prog.image s s' 92547 ∧
      s'.pc = pcOf 351 ∧
      s'.getReg .x5 = BitVec.ofNat 64 (s0 + 128) ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      BestInMem s' s0 best ∧
      normSq4 best ≤ 2 ^ 37 ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN basis (extractVec hk4 best) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 160) := by
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by intro h; rw [h] at hdet; exact hbdet (by nlinarith)
  have hd0_pos : 0 < normSq4 (B 0) := barD_pos (by omega) hk4 B hpad hdet_ne 1 (by omega)
  have hB0_ne : B 0 ≠ 0 := fun h => by rw [h] at hd0_pos; simp [normSq4, dot4] at hd0_pos
  have hB0_lat : InLattice basis (extractVec hk4 (B 0)) := hlat ⟨0, by omega⟩
  have hB0_pad : ∀ r : Fin 4, k ≤ r.val → B 0 r = 0 := fun r hr => hpad 0 r (by omega) hr
  rcases spec_svp_init hlay hk2 hk4 hpc hs0 hs1 hs2 hB
    with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs7_1, hs8_1, hs9_1, hs10_1, hB01_1, hB1, hBest1, hmo1⟩
  rcases step_addi (regions := regions) (Prog.f_271 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hs4_2 : s2.getReg .x20 = BitVec.ofInt 64 0 := by rw [hrd2 (by decide), getReg_x0]; rfl
  rcases svp_z3_loop hlay hk2 hk4 hlat hpad hzero hdet_ne hBnorm (if k = 4 then 8 else 1)
    0 (by split_ifs <;> decide) (by split_ifs <;> decide) le_rfl le_rfl hB0_ne hB0_lat hB0_pad hpc2
    (by rw [hfr2 .x8 (by decide), hs0_1]) (by rw [hfr2 .x9 (by decide), hs1_1])
    (by rw [hfr2 .x18 (by decide), hs2_1]) hs4_2
    (by rw [hfr2 .x23 (by decide), hs7_1]) (by rw [hfr2 .x24 (by decide), hs8_1])
    (by rw [hfr2 .x25 (by decide), hs9_1]) (by rw [hfr2 .x26 (by decide), hs10_1])
    ⟨(hfr2 .x10 (by decide)).trans hB01_1.1, (hfr2 .x11 (by decide)).trans hB01_1.2.1,
     (hfr2 .x12 (by decide)).trans hB01_1.2.2.1, (hfr2 .x13 (by decide)).trans hB01_1.2.2.2.1,
     (hfr2 .x14 (by decide)).trans hB01_1.2.2.2.2.1, (hfr2 .x15 (by decide)).trans hB01_1.2.2.2.2.2.1,
     (hfr2 .x16 (by decide)).trans hB01_1.2.2.2.2.2.2.1, (hfr2 .x17 (by decide)).trans hB01_1.2.2.2.2.2.2.2⟩
    (fun c r => by rw [getMem_of_mem_eq hm2]; exact hB1 c r)
    (fun r => by rw [getMem_of_mem_eq hm2]; exact hBest1 r)
    with ⟨s3, best, hr3, hpc3, hs0_3, hs1_3, hs2_3, hBest3, hble3, henum, hne3, hlat3, hpad3, hmo3⟩
  rcases step_addi (regions := regions) (Prog.f_348 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ht0_4 : s4.getReg .x5 = BitVec.ofNat 64 (s0 + 128) := by rw [hrd4 (by decide), hs0_3, bv64_add_off s0 128 _ rfl]
  rcases step_jal (regions := regions) (target := 351) (Prog.f_349 s4 hpc4) hpc4 (by decide)
    with ⟨sf, hrf, hpcf, hmf, _, hfrf⟩
  have hmf3 : sf.mem = s3.mem := hmf.trans hm4
  have hbest_vec_ne : extractVec hk4 best ≠ 0 := by
    intro h0; apply hne3; ext r
    by_cases hr : r.val < k
    · exact congrFun h0 ⟨r.val, hr⟩
    · exact hpad3 r (by omega)
  have hbest_opt : ∀ w : Vector k, w ≠ 0 → InLattice basis w → squaredNorm (extractVec hk4 best) ≤ squaredNorm w := by
    intro w hw_ne hw_lat
    have hU : ∃ U : Matrix (Fin k) (Fin k) Int, extractBasis hk4 B = basis * U := by
      choose coeff hcoeff using hlat
      refine ⟨Matrix.of fun i j => coeff j i, ?_⟩
      ext r c; simp only [extractBasis, Matrix.mul_apply, Matrix.of_apply]
      simpa [extractVec] using hcoeff c r
    rcases hU with ⟨U, hBU⟩
    have hUdet : U.det ^ 2 = 1 := by
      have h1 : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2 * U.det ^ 2 := by rw [hBU, Matrix.det_mul]; ring
      rw [hdet] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 hbdet) (by linarith)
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
    have hlc_ne : linComb4 B c4 ≠ 0 := by intro h0; apply hw_ne; rw [← hlc_eq, h0]; rfl
    have hopt := svp_4d_optimal_half hk2 hk4 B hpad hdet_ne hlll best hble3 henum c4 hc4_zero hlc_ne
    rw [← normSq4_extractVec hk4 best hpad3] at hopt
    rw [← normSq4_extractVec hk4 (linComb4 B c4) (linComb4_padded B hpad c4 hc4_zero), hlc_eq] at hopt
    exact hopt
  have hshort := hermiteShortVector_of_optimal (by omega) hk4 basis hbdet (extractVec hk4 best) hbest_vec_ne hlat3 hbest_opt
  exact ⟨sf, best, ((((hr1.thenDo hr2).thenDo hr3).thenDo hr4).thenDo hrf).mono (by split_ifs <;> decide),
    hpcf, by rw [hfrf .x5 (by decide), ht0_4], by rw [hfrf .x9 (by decide), hfr4 .x9 (by decide), hs1_3],
    by rw [hfrf .x18 (by decide), hfr4 .x18 (by decide), hs2_3],
    fun r => by rw [getMem_of_mem_eq hmf3]; exact hBest3 r,
    le_trans hble3 (hBnorm 0 (by omega)), hshort,
    ((hmo1.trans (memEqOutside_of_mem_eq hm2)).trans hmo3).trans (memEqOutside_of_mem_eq hmf3)⟩

/-! ## Stage 6: Output Copy Loop & HALT (`351..360`) -/

private theorem out_copy_loop {regions : MemoryRegions} {s0 srcPtr outBase k : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hsrc_slot : ScratchSlot regions srcPtr)
    (hout_base : regions.output.1 = outBase) (hout_al : outBase % 8 = 0) (hout_sz : 8 * k ≤ regions.output.2)
    (hdisj : outBase + 8 * k ≤ s0) (hk4 : k ≤ 4) (rem : Nat) :
    ∀ {s : State} (i : Nat),
      i + rem = k → 1 ≤ rem →
      s.pc = pcOf 352 →
      s.getReg .x5 = BitVec.ofNat 64 (srcPtr + 8 * i) →
      s.getReg .x6 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (outBase + 8 * i) →
      (∀ r : Fin 4, r.val < k → s.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r)) →
      ∃ s', RunsWithin regions Prog.image s s' (6 * rem) ∧
        s'.pc = pcOf 358 ∧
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
    rcases step_ld (Prog.f_352 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact hsrc_acc.1)
      (by rw [ht0, bv64_add_zero]; exact hsrc_acc.2) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht2_1 : s1.getReg .x7 = BitVec.ofInt 64 (v ⟨i, by omega⟩) := by
      rw [hrd1 (by decide), ht0, bv64_add_zero]; exact hv ⟨i, by omega⟩ hi_lt
    rcases step_sd (Prog.f_353 s1 hpc1) hpc1 (by rw [hfr1 .x18 (by decide), hs2, bv64_add_zero]; exact hout_acc.1)
      (by rw [hfr1 .x18 (by decide), hs2, bv64_add_zero]; exact hout_acc.2)
      with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
    rw [hfr1 .x18 (by decide), hs2, bv64_add_zero, ht2_1] at hm2_eq
    rw [hfr1 .x18 (by decide), hs2, bv64_add_zero] at hm2_ne
    rcases step_addi (regions := regions) (Prog.f_354 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht0_3 : s3.getReg .x5 = BitVec.ofNat 64 (srcPtr + 8 * (i + 1)) := by
      rw [hrd3 (by decide), hreg2, hfr1 .x5 (by decide), ht0, bv64_add_off _ 8 _ rfl]; congr 1
    rcases step_addi (regions := regions) (Prog.f_355 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hs2_4 : s4.getReg .x18 = BitVec.ofNat 64 (outBase + 8 * (i + 1)) := by
      rw [hrd4 (by decide), hfr3 .x18 (by decide), hreg2, hfr1 .x18 (by decide), hs2, bv64_add_off _ 8 _ rfl]; congr 1
    rcases step_addi (regions := regions) (Prog.f_356 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have ht1_5 : s5.getReg .x6 = BitVec.ofNat 64 (i + 1) := by
      rw [hrd5 (by decide), hfr4 .x6 (by decide), hfr3 .x6 (by decide), hreg2, hfr1 .x6 (by decide), ht1, bv64_add_one]
    have hs1_5 : s5.getReg .x9 = BitVec.ofNat 64 k := by
      rw [hfr5 .x9 (by decide), hfr4 .x9 (by decide), hfr3 .x9 (by decide), hreg2, hfr1 .x9 (by decide), hs1]
    have hm5_2 : s5.mem = s2.mem := hm5.trans (hm4.trans hm3)
    have hmo5 : MemEqOutside s s5 (outBase + 8 * i) (outBase + 8 * (i + 1)) := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (outBase + 8 * i) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hs0_lt; omega)] at ha; omega
      rw [getMem_of_mem_eq hm5_2, hm2_ne a hne, getMem_of_mem_eq hm1]
    cases rr with
    | zero =>
      have hik : i + 1 = k := by omega
      have hge : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = false := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [hik]
      rcases step_blt_false (regions := regions) (Prog.f_357 s5 hpc5) hpc5 hge with ⟨sf, hrf, hpcf, hmf, _⟩
      refine ⟨sf, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hrf).mono (by decide), hpcf,
        fun r hr => by
          have hri : r.val = i := by omega
          simp only [MachineState.getMem, hmf, hm5_2, hri]; exact hm2_eq,
        (hmo5.widen le_rfl (by omega)).trans (memEqOutside_of_mem_eq hmf)⟩
    | succ rr' =>
      have hlt_bv : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = true := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [show i + 1 < k by omega]
      rcases step_blt_true (regions := regions) (target := 352) (Prog.f_357 s5 hpc5) hpc5 hlt_bv (by decide)
        with ⟨s6, hr6, hpc6, hm6, hreg6⟩
      have hmo6 : MemEqOutside s s6 (outBase + 8 * i) (outBase + 8 * (i + 1)) := hmo5.trans (memEqOutside_of_mem_eq hm6)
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
            rw [hmof _ (by rw [hto]; left; omega), getMem_of_mem_eq (hm6.trans hm5_2)]; exact hm2_eq
          · exact houtf r (by omega),
        (hmo6.widen le_rfl (by omega)).trans (hmof.widen (by omega) le_rfl)⟩

theorem spec_write_out_halt {regions : MemoryRegions} {s : State} {s0 srcPtr outBase k : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hsrc_slot : ScratchSlot regions srcPtr)
    (hout_base : regions.output.1 = outBase) (hout_al : outBase % 8 = 0) (hout_sz : 8 * k ≤ regions.output.2)
    (hdisj : outBase + 8 * k ≤ s0) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf 351)
    (ht0 : s.getReg .x5 = BitVec.ofNat 64 srcPtr)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hv : ∀ r : Fin 4, r.val < k → s.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r)) :
    ∃ s', RunsWithin regions Prog.image s s' 27 ∧
      s'.pc = pcOf 360 ∧
      s'.getReg .x5 = 1#64 ∧
      s'.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, s'.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) := by
  rcases step_addi (regions := regions) (Prog.f_351 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht1_1 : s1.getReg .x6 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
  rcases out_copy_loop hlay hsrc_slot hout_base hout_al hout_sz hdisj hk4 k 0 (by omega) hk1 hpc1
    (by rw [hfr1 .x5 (by decide), ht0]; simp) ht1_1 (by rw [hfr1 .x9 (by decide), hs1])
    (by rw [hfr1 .x18 (by decide), hs2]; simp) (fun r hr => by rw [getMem_of_mem_eq hm1]; exact hv r hr)
    with ⟨s2, hr2, hpc2, hout2, _⟩
  rcases step_addi (regions := regions) (Prog.f_358 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht0_3 : s3.getReg .x5 = 1#64 := by rw [hrd3 (by decide), getReg_x0]; rfl
  rcases step_addi (regions := regions) (Prog.f_359 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  exact ⟨s4, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4).mono (by omega), hpc4,
    by rw [hfr4 .x5 (by decide), ht0_3], by rw [hrd4 (by decide), getReg_x0]; rfl,
    fun r => by rw [getMem_of_mem_eq (hm4.trans hm3)]; exact hout2 r (Nat.zero_le _)⟩

/-! ## End-to-End Deterministic Solver Theorem (`W = 1202135`, `S = 32544`, `γ = GAMMA_NUM/GAMMA_DEN`) -/

def SPACE_BOUND : Nat := 32544
def CYCLE_BOUND : Nat := 1202135
def OUT_GAMMA_NUM : Nat := GAMMA_NUM
def OUT_GAMMA_DEN : Nat := GAMMA_DEN

theorem run_exact_4d {p k : Nat} (basis : Basis k) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4)
    (input : RiscvDimensionInput p basis) :
    let res := execute Prog.image CYCLE_BOUND
      (riscvDimensionInitial p Prog.image basis SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN)
      (some (dimensionRegions p k Prog.image SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN))
    res.exit = .success ∧
      HermiteShortVector OUT_GAMMA_NUM OUT_GAMMA_DEN basis
        (riscvDimensionOutput p k OUT_GAMMA_NUM OUT_GAMMA_DEN res.state) ∧
      res.cycles ≤ CYCLE_BOUND := by
  have hk4 : k ≤ 4 := by omega
  have hiw : inputLimbs p = 1 := by interval_cases p <;> decide
  have how : outputLimbs p OUT_GAMMA_NUM OUT_GAMMA_DEN = 1 := by interval_cases p <;> decide
  have hbits : riscvDimensionEntryBits p = 17 := by
    have hp1 : 0 < p := by omega
    interval_cases p <;> rfl
  have hbd : ∀ r c : Fin k, |basis r c| < 2 ^ 17 := fun r c => by
    have h := input.2 r c; rw [hbits] at h; rw [Int.abs_eq_natAbs]; exact_mod_cast h
  have hbdet : basis.det ≠ 0 := input.1
  let regs := dimensionRegions p k Prog.image SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN
  let s_init := riscvDimensionInitial p Prog.image basis SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN
  let outBase := riscvDimensionOutputBase p k
  let s0 := regs.scratch.1
  have hbyte : Prog.image.byteSize = 3124 := by rw [Prog.image_byteSize]; rfl
  have hkk : k * k ≤ 16 := by nlinarith
  have hreg_eq : regs =
      { input := (DIMENSION_INPUT_BASE, 8 * (1 + k * k))
        output := (DIMENSION_INPUT_BASE + 8 * (1 + k * k), 8 * k)
        scratch := (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * k,
          (SPACE_BOUND - (33 * 64 + 8 * (3124 + 8 * (1 + k * k) + 8 * k))) / 8) } := by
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
    have hlimb := dimensionInitial_limb (by omega : p ≤ 1024) hkp Prog.image basis SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN r c 0 (by omega)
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
    rw [hto, hdb, ite_eq_right (by change ¬(DIMENSION_INPUT_BASE ≤ s0 + off ∧ s0 + off < outBase); rw [hs0_eq, hout_eq]; omega),
        ite_eq_right (by change ¬(MEMORY_BYTES ≤ s0 + off); rw [hs0_eq]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES Prog.SCRATCH_BYTES at *; omega)]
    rfl
  have hload_cases := spec_prologue_load (regions := regs) (s := s_init) (k := k)
    (inBase := DIMENSION_INPUT_BASE) (outBase := outBase) (s0 := s0)
    hk hk4 hlay (by simp [hreg_eq]) (by simp [hreg_eq])
    (by unfold DIMENSION_INPUT_BASE; decide) (by change DIMENSION_INPUT_BASE + 8 * (1 + k * k) ≤ s0; rw [hs0_eq]; omega)
    rfl
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg]; rw [show dimensionRegions p k Prog.image SPACE_BOUND OUT_GAMMA_NUM OUT_GAMMA_DEN = regs from rfl, hreg_eq, hout_eq])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg])
    (by simp [s_init, riscvDimensionInitial, MachineState.getReg, MachineState.setReg, s0, regs])
    hin_mem hzero_init
  have hfin : ∃ s_fin v, RunsWithin regs Prog.image s_init s_fin (CYCLE_BOUND - 1) ∧
      s_fin.pc = pcOf 360 ∧ s_fin.getReg .x5 = 1#64 ∧ s_fin.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, s_fin.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) ∧
      normSq4 v ≤ 2 ^ 37 ∧
      HermiteShortVector OUT_GAMMA_NUM OUT_GAMMA_DEN basis (extractVec hk4 v) := by
    by_cases hk1 : k = 1
    · rcases hload_cases.1 hk1 with ⟨s_load, hr_load, hpc_l, hs0_l, hs1_l, hs2_l, hB_l, _⟩
      rcases step_addi (regions := regs) (Prog.f_350 s_load hpc_l) hpc_l with ⟨s_p, hr_p, hpc_p, hm_p, hrd_p, hfr_p⟩
      have ht0_p : s_p.getReg .x5 = BitVec.ofNat 64 s0 := by rw [hrd_p (by decide), hs0_l, bv64_add_zero]
      rcases spec_write_out_halt (outBase := outBase) (v := embedBasis hk4 basis 0) hlay (bSlot hlay (j := 0) (by decide))
        (by simp [hreg_eq, hout_eq]) (by rw [hout_eq]; unfold DIMENSION_INPUT_BASE; omega) (by simp [hreg_eq]) (by rw [hs0_eq, hout_eq]) hk hk4 hpc_p ht0_p
        (by rw [hfr_p .x9 (by decide), hs1_l]) (by rw [hfr_p .x18 (by decide), hs2_l])
        (fun r _ => by rw [getMem_of_mem_eq hm_p]; simpa using hB_l 0 r)
        with ⟨s_end, hr_end, hpc_end, ht0_end, ha0_end, hout_end⟩
      have hv_norm : normSq4 (embedBasis hk4 basis 0) ≤ 2 ^ 37 := by
        subst hk1
        have h00 := hbd 0 0
        have hsq : (basis 0 0) ^ 2 ≤ (2 ^ 17) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt h00) 2
        unfold normSq4 dot4 embedBasis; simp; nlinarith [hsq]
      have hv_short : HermiteShortVector OUT_GAMMA_NUM OUT_GAMMA_DEN basis (extractVec hk4 (embedBasis hk4 basis 0)) := by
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
      rcases hload_cases.2 hk2 with ⟨s_load, hr_load, hpc_l, hs0_l, hs1_l, hs2_l, hs3_l, hB_l, _⟩
      rcases spec_lll_full hlay hk2 hk4 hbdet hbd hpc_l hs0_l hs1_l hs2_l hs3_l hB_l
        with ⟨s_lll, B_lll, hr_lll, hpc_lll, hs0_lll, hs1_lll, hs2_lll, hB_lll, hlat_lll, hpad_lll, hzero_lll, hdet_lll, hlll_lll, hnorm_lll, _⟩
      rcases spec_svp_full hlay hk2 hk4 hlat_lll hpad_lll hzero_lll hdet_lll hbdet hlll_lll hnorm_lll
        hpc_lll hs0_lll hs1_lll hs2_lll hB_lll
        with ⟨s_svp, best, hr_svp, hpc_svp, ht0_svp, hs1_svp, hs2_svp, hBest_svp, hnorm_best, hshort_best, _⟩
      rcases spec_write_out_halt (outBase := outBase) (v := best) hlay (bestSlot hlay)
        (by simp [hreg_eq, hout_eq]) (by rw [hout_eq]; unfold DIMENSION_INPUT_BASE; omega) (by simp [hreg_eq]) (by rw [hs0_eq, hout_eq]) hk hk4
        hpc_svp ht0_svp hs1_svp hs2_svp (fun r _ => hBest_svp r)
        with ⟨s_end, hr_end, hpc_end, ht0_end, ha0_end, hout_end⟩
      exact ⟨s_end, best, (((hr_load.thenDo hr_lll).thenDo hr_svp).thenDo hr_end).mono (by decide),
        hpc_end, ht0_end, ha0_end, hout_end, hnorm_best, hshort_best⟩
  rcases hfin with ⟨s_fin, v, hr_fin, hpc_fin, ht0_fin, ha0_fin, hout_fin, hv_norm, hv_short⟩
  have hhalt := hr_fin.halt_at_ecall (W := CYCLE_BOUND) (by decide) hpc_fin ht0_fin ha0_fin
  rcases hhalt with ⟨hex, hst, hcyc⟩
  refine ⟨hex, ?_, hcyc⟩
  have hout_eq_vec : riscvDimensionOutput p k OUT_GAMMA_NUM OUT_GAMMA_DEN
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
