import Submission.LLLProof
import Submission.Hermite4

/-!
# v4-mini Hyper-Compact Exact 4D SVP (δ = 1/2 LLL + Rolled SVP) Certificate Proof

Opaque-state RV64IM verification (`W = 13293325`, `S = 22016`, `γ = GAMMA_NUM/GAMMA_DEN`).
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
    (hpc : s_end.pc = pcOf 307)
    (ht0 : s_end.getReg .x5 = 1#64)
    (ha0 : s_end.getReg .x10 = 0#64) :
    let res := execute Prog.image W s_start (some regions)
    res.exit = .success ∧ res.state = s_end ∧ res.cycles ≤ W := by
  rcases hrun with ⟨steps, cycles, hcyc, hguard⟩
  have hsc : steps ≤ cycles := GuardedRuns.steps_le_cycles hguard
  have hextra : W = steps + ((W - steps - 1) + 1) := by omega
  have hhalt := hguard.halt_success (Prog.f_307 s_end hpc) ht0 ha0 (W - steps - 1)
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

/-- Best candidate vector stored at `OFF_BEST` (`s0 + 128..152`). -/
def BestInMem (s : State) (s0 : Nat) (best : Vec4) : Prop :=
  ∀ r : Fin 4, s.getMem (BitVec.ofNat 64 (s0 + 128 + 8 * r.val)) = BitVec.ofInt 64 (best r)

/-- Working candidate vector `w` stored at `OFF_W` (`s0 + 160..184`). -/
def WInMem (s : State) (s0 : Nat) (w : Vec4) : Prop :=
  ∀ r : Fin 4, s.getMem (BitVec.ofNat 64 (s0 + 160 + 8 * r.val)) = BitVec.ofInt 64 (w r)

private theorem bestSlot {regions : MemoryRegions} {s0 : Nat} (hlay : ValidScratch regions s0) :
    ScratchSlot regions (s0 + 128) :=
  ⟨s0, 128, hlay, rfl, by decide, by unfold Prog.SCRATCH_BYTES; omega⟩

private theorem wSlot {regions : MemoryRegions} {s0 : Nat} (hlay : ValidScratch regions s0) :
    ScratchSlot regions (s0 + 160) :=
  ⟨s0, 160, hlay, rfl, by decide, by unfold Prog.SCRATCH_BYTES; omega⟩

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

/-! ## Stage 5: Rolled Exact 4D SVP Enumeration (`212..295`) -/

/-- Rolled 4-row SVP init loop (`216..223`, `9 * rem` cycles): copies `B 0` to `OFF_BEST` and accumulates `s7 += B 0 r ^ 2`. -/
private theorem svp_init_loop {regions : MemoryRegions} {s0 : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (rem : Nat) :
    ∀ {s : State} (idx : Nat) (acc : Int),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 217 →
      s.getReg .x5 = BitVec.ofNat 64 (s0 + 8 * idx) →
      s.getReg .x6 = BitVec.ofNat 64 (s0 + 128 + 8 * idx) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      s.getReg .x23 = BitVec.ofInt 64 acc →
      BasisInMem s s0 B →
      ∃ s', RunsWithin regions Prog.image s s' (9 * rem) ∧
        s'.pc = pcOf 225 ∧
        RegsEqExcept s s' [.x5, .x6, .x7, .x28, .x23] ∧
        s'.getReg .x23 = BitVec.ofInt 64 (acc +
          (if idx ≤ 0 then B 0 0 * B 0 0 else 0) +
          (if idx ≤ 1 then B 0 1 * B 0 1 else 0) +
          (if idx ≤ 2 then B 0 2 * B 0 2 else 0) +
          (if idx ≤ 3 then B 0 3 * B 0 3 else 0)) ∧
        (∀ r : Fin 4, idx ≤ r.val → s'.getMem (BitVec.ofNat 64 (s0 + 128 + 8 * r.val)) = BitVec.ofInt 64 (B 0 r)) ∧
        MemEqOutside s s' (s0 + 128 + 8 * idx) (s0 + 160) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s idx acc hsum _ hpc ht0 ht1 ht2 hs7 hB
    have hidx : idx < 4 := by omega
    have hsb := bSlot hlay (j := 0) (by decide)
    have hsd := bestSlot hlay
    have hlt_s0 := hlay.2.2.2
    have hacc_b := hsb.acc_limb idx hidx
    have hacc_d := hsd.acc_limb idx hidx
    rcases step_ld (Prog.f_217 s hpc) hpc
      (by rw [ht0, bv64_add_zero]; simpa using hacc_b.1)
      (by rw [ht0, bv64_add_zero]; simpa using hacc_b.2 false)
      with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht3_1 : s1.getReg .x28 = BitVec.ofInt 64 (B 0 ⟨idx, hidx⟩) := by
      rw [hrd1 (by decide), ht0, bv64_add_zero]; simpa using hB 0 ⟨idx, hidx⟩
    have ht1_1 : s1.getReg .x6 = BitVec.ofNat 64 (s0 + 128 + 8 * idx) := by rw [hfr1 .x6 (by decide), ht1]
    rcases step_sd (Prog.f_218 s1 hpc1) hpc1
      (by rw [ht1_1, bv64_add_zero]; exact hacc_d.1)
      (by rw [ht1_1, bv64_add_zero]; exact hacc_d.2 true)
      with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
    rw [ht1_1, bv64_add_zero, ht3_1] at hm2_eq; rw [ht1_1, bv64_add_zero] at hm2_ne
    rcases step_mul (regions := regions) (Prog.f_219 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht3_3 : s3.getReg .x28 = BitVec.ofInt 64 (B 0 ⟨idx, hidx⟩ * B 0 ⟨idx, hidx⟩) := by
      rw [hrd3 (by decide), hreg2, ht3_1, bv64_ofInt_mul]
    rcases step_add (regions := regions) (Prog.f_220 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hs7_4 : s4.getReg .x23 = BitVec.ofInt 64 (acc + B 0 ⟨idx, hidx⟩ * B 0 ⟨idx, hidx⟩) := by
      rw [hrd4 (by decide), hfr3 .x23 (by decide), hreg2, hfr1 .x23 (by decide), hs7, ht3_3, bv64_ofInt_add]
    rcases step_addi (regions := regions) (Prog.f_221 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    rcases step_addi (regions := regions) (Prog.f_222 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    rcases step_addi (regions := regions) (Prog.f_223 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    have hm72 : s7.mem = s2.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans hm3)))
    have ht0_7 : s7.getReg .x5 = BitVec.ofNat 64 (s0 + 8 * (idx + 1)) := by
      rw [hfr7 .x5 (by decide), hfr6 .x5 (by decide), hrd5 (by decide), hfr4 .x5 (by decide), hfr3 .x5 (by decide),
          hreg2, hfr1 .x5 (by decide), ht0, bv64_add_off _ 8 _ rfl]; congr 1
    have ht1_7 : s7.getReg .x6 = BitVec.ofNat 64 (s0 + 128 + 8 * (idx + 1)) := by
      rw [hfr7 .x6 (by decide), hrd6 (by decide), hfr5 .x6 (by decide), hfr4 .x6 (by decide), hfr3 .x6 (by decide),
          hreg2, ht1_1, bv64_add_off _ 8 _ rfl]; congr 1
    have ht2_7 : s7.getReg .x7 = BitVec.ofNat 64 rr := by
      rw [hrd7 (by decide), hfr6 .x7 (by decide), hfr5 .x7 (by decide), hfr4 .x7 (by decide), hfr3 .x7 (by decide),
          hreg2, hfr1 .x7 (by decide), ht2, bv64_add_neg1]
    have hs7_7 : s7.getReg .x23 = BitVec.ofInt 64 (acc + B 0 ⟨idx, hidx⟩ * B 0 ⟨idx, hidx⟩) := by
      rw [hfr7 .x23 (by decide), hfr6 .x23 (by decide), hfr5 .x23 (by decide), hs7_4]
    have hreg7 : RegsEqExcept s s7 [.x5, .x6, .x7, .x28, .x23] := by
      intro reg hreg
      have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
      have hn6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have hn7 : reg ≠ .x7 := fun h => hreg (by simp [h])
      have hn28 : reg ≠ .x28 := fun h => hreg (by simp [h])
      have hn23 : reg ≠ .x23 := fun h => hreg (by simp [h])
      rw [hfr7 reg (by simpa), hfr6 reg (by simpa), hfr5 reg (by simpa), hfr4 reg (by simpa),
          hfr3 reg (by simpa), hreg2, hfr1 reg (by simpa)]
    have hrun7 : RunsWithin regions Prog.image s s7 8 :=
      RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo (RunsWithin.thenDo hr1 hr2) hr3) hr4) hr5) hr6) hr7) (by decide)
    have hmo7 : MemEqOutside s s7 (s0 + 128 + 8 * idx) (s0 + 128 + 8 * idx + 8) := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (s0 + 128 + 8 * idx) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)] at ha; omega
      rw [getMem_of_mem_eq hm72, hm2_ne a hne, getMem_of_mem_eq hm1]
    cases rr with
    | zero =>
      have hidx3 : idx = 3 := by omega
      rcases step_bne_false (regions := regions) (Prog.f_224 s7 hpc7) hpc7 (by rw [ht2_7, getReg_x0])
        with ⟨s8, hr8, hpc8, hm8, hreg8⟩
      refine ⟨s8, RunsWithin.mono (RunsWithin.thenDo hrun7 hr8) (by decide), hpc8,
        fun reg hreg => (hreg8 reg).trans (hreg7 reg hreg), ?_, ?_,
        (hmo7.widen le_rfl (by omega)).trans (memEqOutside_of_mem_eq hm8)⟩
      · rw [hreg8, hs7_7]; subst hidx3; simp
      · intro r hr; have hre : r = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega)
        rw [hre, getMem_of_mem_eq (hm8.trans hm72)]; exact hm2_eq
    | succ rr' =>
      have hne0 : s7.getReg .x7 ≠ s7.getReg .x0 := by
        rw [ht2_7, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 217) (Prog.f_224 s7 hpc7) hpc7 hne0 (by decide)
        with ⟨s8, hr8, hpc8, hm8, hreg8⟩
      have hmo8 : MemEqOutside s s8 (s0 + 128 + 8 * idx) (s0 + 128 + 8 * idx + 8) :=
        hmo7.trans (memEqOutside_of_mem_eq hm8)
      rcases ih (idx + 1) (acc + B 0 ⟨idx, hidx⟩ * B 0 ⟨idx, hidx⟩) (by omega) (by omega) hpc8
        (by rw [hreg8, ht0_7]) (by rw [hreg8, ht1_7]) (by rw [hreg8, ht2_7]) (by rw [hreg8, hs7_7])
        (basisInMem_of_memEqOutside hlay hB hmo8 (by omega))
        with ⟨sf, hrf, hpcf, hregf, hs7f, hbestf, hmof⟩
      refine ⟨sf, RunsWithin.mono (RunsWithin.thenDo (RunsWithin.thenDo hrun7 hr8) hrf) (Nat.le_of_eq (by ring)),
        hpcf, fun reg hreg => (hregf reg hreg).trans ((hreg8 reg).trans (hreg7 reg hreg)), ?_, ?_,
        (hmo8.widen le_rfl (by omega)).trans (hmof.widen (by omega) le_rfl)⟩
      · rw [hs7f]; congr 1
        have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp <;> ring
      · intro r hr
        by_cases hreq : r.val = idx
        · have hre : r = ⟨idx, hidx⟩ := Fin.ext hreq
          rw [hre, hmof _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)]; omega)),
              getMem_of_mem_eq (hm8.trans hm72)]; exact hm2_eq
        · exact hbestf r (by omega)

/-- SVP initialization (`212..232 -> 233`, `≤ 49` cycles): copies `B 0` to `OFF_BEST`, sets `s7 = s8 = ‖B 0‖²`,
`s9 = if k = 4 then 7 else 0`, `s10 = if 3 ≤ k then 5 else 0`. -/
private theorem spec_svp_init {regions : MemoryRegions} {s : State} {s0 k outBase : Nat} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hpc : s.pc = pcOf 213)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hB : BasisInMem s s0 B) :
    ∃ s', RunsWithin regions Prog.image s s' 49 ∧
      s'.pc = pcOf 234 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x23 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
      s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
      BasisInMem s' s0 B ∧
      BestInMem s' s0 (B 0) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 160) := by
  rcases step_addi (regions := regions) (Prog.f_213 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_addi (regions := regions) (Prog.f_214 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  rcases step_addi (regions := regions) (Prog.f_215 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  rcases step_addi (regions := regions) (Prog.f_216 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hs0_4 : s4.getReg .x8 = BitVec.ofNat 64 s0 := by
    rw [hfr4 .x8 (by decide), hfr3 .x8 (by decide), hfr2 .x8 (by decide), hfr1 .x8 (by decide), hs0]
  have hs1_4 : s4.getReg .x9 = BitVec.ofNat 64 k := by
    rw [hfr4 .x9 (by decide), hfr3 .x9 (by decide), hfr2 .x9 (by decide), hfr1 .x9 (by decide), hs1]
  have hs2_4 : s4.getReg .x18 = BitVec.ofNat 64 outBase := by
    rw [hfr4 .x18 (by decide), hfr3 .x18 (by decide), hfr2 .x18 (by decide), hfr1 .x18 (by decide), hs2]
  rcases svp_init_loop hlay 4 0 0 (by decide) (by decide) hpc4
    (by rw [hfr4 .x5 (by decide), hfr3 .x5 (by decide), hfr2 .x5 (by decide), hrd1 (by decide), hs0, bv64_add_zero]; simp)
    (by rw [hfr4 .x6 (by decide), hfr3 .x6 (by decide), hrd2 (by decide), hfr1 .x8 (by decide), hs0, bv64_add_off _ 128 _ rfl])
    (by rw [hrd4 (by decide), getReg_x0]; rfl)
    (by rw [hfr4 .x23 (by decide), hrd3 (by decide), getReg_x0]; rfl)
    (fun c r => by rw [getMem_of_mem_eq hm40]; exact hB c r)
    with ⟨s5, hr5, hpc5, hreg5, hs7_5, hbest5, hmo5⟩
  have hs7_5' : s5.getReg .x23 = BitVec.ofInt 64 (normSq4 (B 0)) := by
    rw [hs7_5]; unfold normSq4 dot4; congr 1; simp
  -- 224..228: s8 = s7; s9 = if k = 4 then 7 else 0
  rcases step_addi (regions := regions) (Prog.f_225 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
  rcases step_addi (regions := regions) (Prog.f_226 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
  rcases step_addi (regions := regions) (Prog.f_227 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
  have hs8_8 : s8.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) := by
    rw [hfr8 .x24 (by decide), hfr7 .x24 (by decide), hrd6 (by decide), hs7_5',
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs9_8 : s8.getReg .x25 = BitVec.ofInt 64 0 := by rw [hfr8 .x25 (by decide), hrd7 (by decide), getReg_x0]; rfl
  have ht0_8 : s8.getReg .x5 = BitVec.ofNat 64 4 := by rw [hrd8 (by decide), getReg_x0]; rfl
  have hs1_8 : s8.getReg .x9 = BitVec.ofNat 64 k := by
    rw [hfr8 .x9 (by decide), hfr7 .x9 (by decide), hfr6 .x9 (by decide), hreg5 .x9 (by decide), hs1_4]
  have h229 : ∃ s9, RunsWithin regions Prog.image s8 s9 2 ∧ s9.pc = pcOf 230 ∧ s9.mem = s8.mem ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x23, .x24] : List Reg), s9.getReg reg = s8.getReg reg) ∧
      s9.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) := by
    by_cases hk_eq : k = 4
    · rcases step_bne_false (regions := regions) (Prog.f_228 s8 hpc8) hpc8 (by rw [hs1_8, ht0_8, hk_eq])
        with ⟨s8b, hr8b, hpc8b, hm8b, hreg8b⟩
      rcases step_addi (regions := regions) (Prog.f_229 s8b hpc8b) hpc8b with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
      exact ⟨s9, (hr8b.thenDo hr9).mono (by decide), hpc9, hm9.trans hm8b,
        fun reg hreg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl|rfl|rfl|rfl|rfl <;> rw [hfr9 _ (by decide), hreg8b],
        by simp only [hk_eq, ↓reduceIte]; rw [hrd9 (by decide), getReg_x0]; rfl⟩
    · have hne4 : s8.getReg .x9 ≠ s8.getReg .x5 := by rw [hs1_8, ht0_8]; exact bv64_ne_of_nat_ne (by omega) (by omega) hk_eq
      rcases step_bne_true (regions := regions) (target := 230) (Prog.f_228 s8 hpc8) hpc8 hne4 (by decide)
        with ⟨s9, hr9, hpc9, hm9, hreg9⟩
      exact ⟨s9, hr9.mono (by decide), hpc9, hm9, fun reg _ => hreg9 reg,
        by simp only [hk_eq, ↓reduceIte]; rw [hreg9, hs9_8]⟩
  rcases h229 with ⟨s9, hr9, hpc9, hm9, hp9, hs9_9⟩
  -- 229..232: s10 = if 3 ≤ k then 5 else 0
  rcases step_addi (regions := regions) (Prog.f_230 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
  rcases step_addi (regions := regions) (Prog.f_231 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
  have hs10_11 : s11.getReg .x26 = BitVec.ofInt 64 0 := by rw [hfr11 .x26 (by decide), hrd10 (by decide), getReg_x0]; rfl
  have ht0_11 : s11.getReg .x5 = BitVec.ofNat 64 3 := by rw [hrd11 (by decide), getReg_x0]; rfl
  have hs1_11 : s11.getReg .x9 = BitVec.ofNat 64 k := by
    rw [hfr11 .x9 (by decide), hfr10 .x9 (by decide), hp9 .x9 (by decide), hs1_8]
  have h233 : ∃ sf, RunsWithin regions Prog.image s11 sf 2 ∧ sf.pc = pcOf 234 ∧ sf.mem = s11.mem ∧
      (∀ reg ∈ ([.x8, .x9, .x18, .x23, .x24, .x25] : List Reg), sf.getReg reg = s11.getReg reg) ∧
      sf.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) := by
    by_cases hk3 : 3 ≤ k
    · have hge3 : BitVec.slt (s11.getReg .x9) (s11.getReg .x5) = false := by
        rw [hs1_11, ht0_11, bv64_slt_ofNat_iff k 3 (by omega) (by decide)]; simp [show ¬(k < 3) by omega]
      rcases step_blt_false (regions := regions) (Prog.f_232 s11 hpc11) hpc11 hge3 with ⟨s11b, hr11b, hpc11b, hm11b, hreg11b⟩
      rcases step_addi (regions := regions) (Prog.f_233 s11b hpc11b) hpc11b with ⟨sf, hrf, hpcf, hmf, hrdf, hfrf⟩
      exact ⟨sf, (hr11b.thenDo hrf).mono (by decide), hpcf, hmf.trans hm11b,
        fun reg hreg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [hfrf _ (by decide), hreg11b],
        by simp only [hk3, ↓reduceIte]; rw [hrdf (by decide), getReg_x0]; rfl⟩
    · have hlt3 : BitVec.slt (s11.getReg .x9) (s11.getReg .x5) = true := by
        rw [hs1_11, ht0_11, bv64_slt_ofNat_iff k 3 (by omega) (by decide)]; simp [show k < 3 by omega]
      rcases step_blt_true (regions := regions) (target := 234) (Prog.f_232 s11 hpc11) hpc11 hlt3 (by decide)
        with ⟨sf, hrf, hpcf, hmf, hregf⟩
      exact ⟨sf, hrf.mono (by decide), hpcf, hmf, fun reg _ => hregf reg,
        by simp only [hk3, ↓reduceIte]; rw [hregf, hs10_11]⟩
  rcases h233 with ⟨sf, hrf, hpcf, hmf, hpf, hs10_f⟩
  have hmf5 : sf.mem = s5.mem := hmf.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans hm6)))))
  have hmo_all : MemEqOutside s sf (s0 + 128) (s0 + 160) :=
    (memEqOutside_of_mem_eq hm40).trans ((hmo5.widen (by omega) le_rfl).trans (memEqOutside_of_mem_eq hmf5))
  exact ⟨sf, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7
      |>.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10 |>.thenDo hr11 |>.thenDo hrf).mono (by decide),
    hpcf,
    by rw [hpf .x8 (by decide), hfr11 .x8 (by decide), hfr10 .x8 (by decide), hp9 .x8 (by decide),
           hfr8 .x8 (by decide), hfr7 .x8 (by decide), hfr6 .x8 (by decide), hreg5 .x8 (by decide), hs0_4],
    by rw [hpf .x9 (by decide), hs1_11],
    by rw [hpf .x18 (by decide), hfr11 .x18 (by decide), hfr10 .x18 (by decide), hp9 .x18 (by decide),
           hfr8 .x18 (by decide), hfr7 .x18 (by decide), hfr6 .x18 (by decide), hreg5 .x18 (by decide), hs2_4],
    by rw [hpf .x23 (by decide), hfr11 .x23 (by decide), hfr10 .x23 (by decide), hp9 .x23 (by decide),
           hfr8 .x23 (by decide), hfr7 .x23 (by decide), hfr6 .x23 (by decide), hs7_5'],
    by rw [hpf .x24 (by decide), hfr11 .x24 (by decide), hfr10 .x24 (by decide), hp9 .x24 (by decide), hs8_8],
    by rw [hpf .x25 (by decide), hfr11 .x25 (by decide), hfr10 .x25 (by decide), hs9_9],
    hs10_f,
    basisInMem_of_memEqOutside hlay hB hmo_all le_rfl,
    fun r => by rw [getMem_of_mem_eq hmf5]; exact hbest5 r (Nat.zero_le _),
    hmo_all⟩

/-- Rolled 4-row `w = z1*B1 + z2*B2 + z3*B3` and `dot4 w (B 0)` loop (`242..256`, `19 * rem` cycles). -/
private theorem svp_w_loop {regions : MemoryRegions} {s0 : Nat} {B : Mat4} {z3 z2 z1 : Int}
    (hlay : ValidScratch regions s0) (rem : Nat) :
    let w : Vec4 := fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r
    ∀ {s : State} (idx : Nat) (acc : Int),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 243 →
      s.getReg .x20 = BitVec.ofInt 64 z3 →
      s.getReg .x21 = BitVec.ofInt 64 z2 →
      s.getReg .x22 = BitVec.ofInt 64 z1 →
      s.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) →
      s.getReg .x30 = BitVec.ofNat 64 rem →
      s.getReg .x31 = BitVec.ofInt 64 acc →
      BasisInMem s s0 B →
      ∃ s', RunsWithin regions Prog.image s s' (19 * rem) ∧
        s'.pc = pcOf 258 ∧
        RegsEqExcept s s' [.x5, .x6, .x7, .x29, .x30, .x31] ∧
        s'.getReg .x31 = BitVec.ofInt 64 (acc +
          (if idx ≤ 0 then w 0 * B 0 0 else 0) +
          (if idx ≤ 1 then w 1 * B 0 1 else 0) +
          (if idx ≤ 2 then w 2 * B 0 2 else 0) +
          (if idx ≤ 3 then w 3 * B 0 3 else 0)) ∧
        (∀ r : Fin 4, idx ≤ r.val → s'.getMem (BitVec.ofNat 64 (s0 + 160 + 8 * r.val)) = BitVec.ofInt 64 (w r)) ∧
        MemEqOutside s s' (s0 + 160 + 8 * idx) (s0 + 192) := by
  intro w
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s idx acc hsum _ hpc hs4 hs5 hs6 ht4 ht5 ht6 hB
    have hidx : idx < 4 := by omega
    have hlt_s0 := hlay.2.2.2
    have hacc_b0 := (bSlot hlay (j := 0) (by decide)).acc_limb idx hidx
    have hacc_b1 := (bSlot hlay (j := 1) (by decide)).acc_limb idx hidx
    have hacc_b2 := (bSlot hlay (j := 2) (by decide)).acc_limb idx hidx
    have hacc_b3 := (bSlot hlay (j := 3) (by decide)).acc_limb idx hidx
    have hacc_w := (wSlot hlay).acc_limb idx hidx
    have hadd_eq : ∀ off : Nat, s0 + 8 * idx + off = s0 + off + 8 * idx := fun _ => by omega
    -- 242..243: t1 = z1 * B 1 idx
    rcases step_ld (Prog.f_243 s hpc) hpc
      (by rw [ht4, bv64_add_off _ 32 _ rfl, hadd_eq 32]; exact hacc_b1.1)
      (by rw [ht4, bv64_add_off _ 32 _ rfl, hadd_eq 32]; exact hacc_b1.2 false)
      with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht0_1 : s1.getReg .x5 = BitVec.ofInt 64 (B 1 ⟨idx, hidx⟩) := by
      rw [hrd1 (by decide), ht4, bv64_add_off _ 32 _ rfl, hadd_eq 32]; exact hB 1 ⟨idx, hidx⟩
    rcases step_mul (regions := regions) (Prog.f_244 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have ht1_2 : s2.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 ⟨idx, hidx⟩) := by
      rw [hrd2 (by decide), hfr1 .x22 (by decide), hs6, ht0_1, bv64_ofInt_mul]
    -- 244..246: t1 += z2 * B 2 idx
    have ht4_2 : s2.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) := by rw [hfr2 .x29 (by decide), hfr1 .x29 (by decide), ht4]
    rcases step_ld (Prog.f_245 s2 hpc2) hpc2
      (by rw [ht4_2, bv64_add_off _ 64 _ rfl, hadd_eq 64]; exact hacc_b2.1)
      (by rw [ht4_2, bv64_add_off _ 64 _ rfl, hadd_eq 64]; exact hacc_b2.2 false)
      with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht0_3 : s3.getReg .x5 = BitVec.ofInt 64 (B 2 ⟨idx, hidx⟩) := by
      rw [hrd3 (by decide), ht4_2, bv64_add_off _ 64 _ rfl, hadd_eq 64, getMem_of_mem_eq (hm2.trans hm1)]; exact hB 2 ⟨idx, hidx⟩
    rcases step_mul (regions := regions) (Prog.f_246 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have ht2_4 : s4.getReg .x7 = BitVec.ofInt 64 (z2 * B 2 ⟨idx, hidx⟩) := by
      rw [hrd4 (by decide), hfr3 .x21 (by decide), hfr2 .x21 (by decide), hfr1 .x21 (by decide), hs5, ht0_3, bv64_ofInt_mul]
    rcases step_add (regions := regions) (Prog.f_247 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    have ht1_5 : s5.getReg .x6 = BitVec.ofInt 64 (z1 * B 1 ⟨idx, hidx⟩ + z2 * B 2 ⟨idx, hidx⟩) := by
      rw [hrd5 (by decide), hfr4 .x6 (by decide), hfr3 .x6 (by decide), ht1_2, ht2_4, bv64_ofInt_add]
    -- 247..249: t1 += z3 * B 3 idx = w idx
    have ht4_5 : s5.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) := by
      rw [hfr5 .x29 (by decide), hfr4 .x29 (by decide), hfr3 .x29 (by decide), ht4_2]
    have hm50 : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    rcases step_ld (Prog.f_248 s5 hpc5) hpc5
      (by rw [ht4_5, bv64_add_off _ 96 _ rfl, hadd_eq 96]; exact hacc_b3.1)
      (by rw [ht4_5, bv64_add_off _ 96 _ rfl, hadd_eq 96]; exact hacc_b3.2 false)
      with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    have ht0_6 : s6.getReg .x5 = BitVec.ofInt 64 (B 3 ⟨idx, hidx⟩) := by
      rw [hrd6 (by decide), ht4_5, bv64_add_off _ 96 _ rfl, hadd_eq 96, getMem_of_mem_eq hm50]; exact hB 3 ⟨idx, hidx⟩
    rcases step_mul (regions := regions) (Prog.f_249 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    have ht2_7 : s7.getReg .x7 = BitVec.ofInt 64 (z3 * B 3 ⟨idx, hidx⟩) := by
      rw [hrd7 (by decide), hfr6 .x20 (by decide), hfr5 .x20 (by decide), hfr4 .x20 (by decide),
          hfr3 .x20 (by decide), hfr2 .x20 (by decide), hfr1 .x20 (by decide), hs4, ht0_6, bv64_ofInt_mul]
    rcases step_add (regions := regions) (Prog.f_250 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    have ht1_8 : s8.getReg .x6 = BitVec.ofInt 64 (w ⟨idx, hidx⟩) := by
      rw [hrd8 (by decide), hfr7 .x6 (by decide), hfr6 .x6 (by decide), ht1_5, ht2_7, bv64_ofInt_add]
    have ht4_8 : s8.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) := by
      rw [hfr8 .x29 (by decide), hfr7 .x29 (by decide), hfr6 .x29 (by decide), ht4_5]
    have hm80 : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans hm50))
    -- 250: sd t1, 160(t4)
    rcases step_sd (Prog.f_251 s8 hpc8) hpc8
      (by rw [ht4_8, bv64_add_off _ 160 _ rfl, hadd_eq 160]; exact hacc_w.1)
      (by rw [ht4_8, bv64_add_off _ 160 _ rfl, hadd_eq 160]; exact hacc_w.2 true)
      with ⟨s9, hr9, hpc9, hm9_eq, hm9_ne, hreg9⟩
    rw [ht4_8, bv64_add_off _ 160 _ rfl, hadd_eq 160, ht1_8] at hm9_eq
    rw [ht4_8, bv64_add_off _ 160 _ rfl, hadd_eq 160] at hm9_ne
    -- 251..255: t6 += w idx * B 0 idx; t4 += 8; t5 -= 1
    rcases step_ld (Prog.f_252 s9 hpc9) hpc9
      (by rw [hreg9, ht4_8, bv64_add_zero]; simpa using hacc_b0.1)
      (by rw [hreg9, ht4_8, bv64_add_zero]; simpa using hacc_b0.2 false)
      with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
    have ht0_10 : s10.getReg .x5 = BitVec.ofInt 64 (B 0 ⟨idx, hidx⟩) := by
      rw [hrd10 (by decide), hreg9, ht4_8, bv64_add_zero,
          hm9_ne _ (bv64_ne_of_nat_ne (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega) (by omega)),
          getMem_of_mem_eq hm80]
      simpa using hB 0 ⟨idx, hidx⟩
    rcases step_mul (regions := regions) (Prog.f_253 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
    have ht2_11 : s11.getReg .x7 = BitVec.ofInt 64 (w ⟨idx, hidx⟩ * B 0 ⟨idx, hidx⟩) := by
      rw [hrd11 (by decide), hfr10 .x6 (by decide), hreg9, ht1_8, ht0_10, bv64_ofInt_mul]
    rcases step_add (regions := regions) (Prog.f_254 s11 hpc11) hpc11 with ⟨s12, hr12, hpc12, hm12, hrd12, hfr12⟩
    have ht6_12 : s12.getReg .x31 = BitVec.ofInt 64 (acc + w ⟨idx, hidx⟩ * B 0 ⟨idx, hidx⟩) := by
      rw [hrd12 (by decide), hfr11 .x31 (by decide), hfr10 .x31 (by decide), hreg9,
          hfr8 .x31 (by decide), hfr7 .x31 (by decide), hfr6 .x31 (by decide), hfr5 .x31 (by decide),
          hfr4 .x31 (by decide), hfr3 .x31 (by decide), hfr2 .x31 (by decide), hfr1 .x31 (by decide),
          ht6, ht2_11, bv64_ofInt_add]
    rcases step_addi (regions := regions) (Prog.f_255 s12 hpc12) hpc12 with ⟨s13, hr13, hpc13, hm13, hrd13, hfr13⟩
    rcases step_addi (regions := regions) (Prog.f_256 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
    have hm14_9 : s14.mem = s9.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10)))
    have ht4_14 : s14.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * (idx + 1)) := by
      rw [hfr14 .x29 (by decide), hrd13 (by decide), hfr12 .x29 (by decide), hfr11 .x29 (by decide),
          hfr10 .x29 (by decide), hreg9, ht4_8, bv64_add_off _ 8 _ rfl]; congr 1
    have ht5_14 : s14.getReg .x30 = BitVec.ofNat 64 rr := by
      rw [hrd14 (by decide), hfr13 .x30 (by decide), hfr12 .x30 (by decide), hfr11 .x30 (by decide),
          hfr10 .x30 (by decide), hreg9, hfr8 .x30 (by decide), hfr7 .x30 (by decide), hfr6 .x30 (by decide),
          hfr5 .x30 (by decide), hfr4 .x30 (by decide), hfr3 .x30 (by decide), hfr2 .x30 (by decide),
          hfr1 .x30 (by decide), ht5, bv64_add_neg1]
    have ht6_14 : s14.getReg .x31 = BitVec.ofInt 64 (acc + w ⟨idx, hidx⟩ * B 0 ⟨idx, hidx⟩) := by
      rw [hfr14 .x31 (by decide), hfr13 .x31 (by decide), ht6_12]
    have hreg14 : RegsEqExcept s s14 [.x5, .x6, .x7, .x29, .x30, .x31] := by
      intro reg hreg
      have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
      have hn6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have hn7 : reg ≠ .x7 := fun h => hreg (by simp [h])
      have hn29 : reg ≠ .x29 := fun h => hreg (by simp [h])
      have hn30 : reg ≠ .x30 := fun h => hreg (by simp [h])
      have hn31 : reg ≠ .x31 := fun h => hreg (by simp [h])
      rw [hfr14 reg (by simpa), hfr13 reg (by simpa), hfr12 reg (by simpa), hfr11 reg (by simpa),
          hfr10 reg (by simpa), hreg9, hfr8 reg (by simpa), hfr7 reg (by simpa), hfr6 reg (by simpa),
          hfr5 reg (by simpa), hfr4 reg (by simpa), hfr3 reg (by simpa), hfr2 reg (by simpa), hfr1 reg (by simpa)]
    have hrun14 : RunsWithin regions Prog.image s s14 18 :=
      (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7
        |>.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10 |>.thenDo hr11 |>.thenDo hr12 |>.thenDo hr13
        |>.thenDo hr14).mono (by decide)
    have hmo14 : MemEqOutside s s14 (s0 + 160 + 8 * idx) (s0 + 160 + 8 * idx + 8) := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (s0 + 160 + 8 * idx) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)] at ha; omega
      rw [getMem_of_mem_eq hm14_9, hm9_ne a hne, getMem_of_mem_eq hm80]
    cases rr with
    | zero =>
      have hidx3 : idx = 3 := by omega
      rcases step_bne_false (regions := regions) (Prog.f_257 s14 hpc14) hpc14 (by rw [ht5_14, getReg_x0])
        with ⟨s15, hr15, hpc15, hm15, hreg15⟩
      refine ⟨s15, (hrun14.thenDo hr15).mono (by decide), hpc15,
        fun reg hreg => (hreg15 reg).trans (hreg14 reg hreg), ?_, ?_,
        (hmo14.widen le_rfl (by omega)).trans (memEqOutside_of_mem_eq hm15)⟩
      · rw [hreg15, ht6_14]; subst hidx3; simp
      · intro r hr; have hre : r = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega)
        rw [hre, getMem_of_mem_eq (hm15.trans hm14_9)]; exact hm9_eq
    | succ rr' =>
      have hne0 : s14.getReg .x30 ≠ s14.getReg .x0 := by
        rw [ht5_14, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 243) (Prog.f_257 s14 hpc14) hpc14 hne0 (by decide)
        with ⟨s15, hr15, hpc15, hm15, hreg15⟩
      have hmo15 : MemEqOutside s s15 (s0 + 160 + 8 * idx) (s0 + 160 + 8 * idx + 8) :=
        hmo14.trans (memEqOutside_of_mem_eq hm15)
      rcases ih (idx + 1) (acc + w ⟨idx, hidx⟩ * B 0 ⟨idx, hidx⟩) (by omega) (by omega) hpc15
        (by rw [hreg15, hreg14 .x20 (by decide), hs4])
        (by rw [hreg15, hreg14 .x21 (by decide), hs5])
        (by rw [hreg15, hreg14 .x22 (by decide), hs6])
        (by rw [hreg15, ht4_14]) (by rw [hreg15, ht5_14]) (by rw [hreg15, ht6_14])
        (basisInMem_of_memEqOutside hlay hB hmo15 (by omega))
        with ⟨sf, hrf, hpcf, hregf, ht6f, hwf, hmof⟩
      refine ⟨sf, ((hrun14.thenDo hr15).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        fun reg hreg => (hregf reg hreg).trans ((hreg15 reg).trans (hreg14 reg hreg)), ?_, ?_,
        (hmo15.widen le_rfl (by omega)).trans (hmof.widen (by omega) le_rfl)⟩
      · rw [ht6f]; congr 1
        have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp <;> ring
      · intro r hr
        by_cases hreq : r.val = idx
        · have hre : r = ⟨idx, hidx⟩ := Fin.ext hreq
          rw [hre, hmof _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)]; omega)),
              getMem_of_mem_eq (hm15.trans hm14_9)]; exact hm9_eq
        · exact hwf r (by omega)

/-- Compute `z0 = roundDivSym (-dot4 w (B 0)) (normSq4 (B 0))` into `t5` (`257..264 -> 265`, `≤ 10` cycles). -/
private theorem step_svp_z0 {regions : MemoryRegions} {s : State} {dVal d0 : Int}
    (hd0_pos : 0 < d0) (hd0_hi : d0 ≤ 2 ^ 37) (hd_lo : -(2 ^ 45) ≤ dVal) (hd_hi : dVal ≤ 2 ^ 45)
    (hpc : s.pc = pcOf 258)
    (ht6 : s.getReg .x31 = BitVec.ofInt 64 dVal)
    (hs8 : s.getReg .x24 = BitVec.ofInt 64 d0) :
    ∃ s', RunsWithin regions Prog.image s s' 10 ∧
      s'.pc = pcOf 266 ∧ s'.mem = s.mem ∧
      RegsEqExcept s s' [.x29, .x30, .x31] ∧
      s'.getReg .x30 = BitVec.ofInt 64 (roundDivSym (-dVal) d0) := by
  rcases step_sub (regions := regions) (Prog.f_258 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht6_1 : s1.getReg .x31 = BitVec.ofInt 64 (-dVal) := by rw [hrd1 (by decide), getReg_x0, ht6, bv64_ofInt_neg]
  rcases step_slli (regions := regions) (Prog.f_259 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have ht5_2 : s2.getReg .x30 = BitVec.ofInt 64 (2 * (-dVal)) := by rw [hrd2 (by decide), ht6_1, bv64_ofInt_shl1]
  rcases step_slli (regions := regions) (Prog.f_260 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht4_3 : s3.getReg .x29 = BitVec.ofInt 64 (2 * d0) := by
    rw [hrd3 (by decide), hfr2 .x24 (by decide), hfr1 .x24 (by decide), hs8, bv64_ofInt_shl1]
  have ht6_3 : s3.getReg .x31 = BitVec.ofInt 64 (-dVal) := by rw [hfr3 .x31 (by decide), hfr2 .x31 (by decide), ht6_1]
  have hs8_3 : s3.getReg .x24 = BitVec.ofInt 64 d0 := by rw [hfr3 .x24 (by decide), hfr2 .x24 (by decide), hfr1 .x24 (by decide), hs8]
  have h264 : ∃ s4, RunsWithin regions Prog.image s3 s4 3 ∧ s4.pc = pcOf 265 ∧ s4.mem = s3.mem ∧
      RegsEqExcept s3 s4 [.x30] ∧
      s4.getReg .x30 = BitVec.ofInt 64 (if -dVal < 0 then 2 * (-dVal) - d0 else 2 * (-dVal) + d0) := by
    by_cases hneg : -dVal < 0
    · have hlt : BitVec.slt (s3.getReg .x31) (s3.getReg .x0) = true := by
        rw [ht6_3, getReg_x0, show (0#64 : Word) = BitVec.ofInt 64 0 from rfl,
            bv64_slt_ofInt_iff (-dVal) 0 (by omega) (by omega) (by decide) (by decide)]; simp; omega
      rcases step_blt_true (regions := regions) (target := 264) (Prog.f_261 s3 hpc3) hpc3 hlt (by decide)
        with ⟨s3b, hr3b, hpc3b, hm3b, hreg3b⟩
      rcases step_sub (regions := regions) (Prog.f_264 s3b hpc3b) hpc3b with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
      exact ⟨s4, (hr3b.thenDo hr4).mono (by decide), hpc4, hm4.trans hm3b,
        fun reg hreg => (hfr4 reg hreg).trans (hreg3b reg),
        by simp only [hneg, ↓reduceIte]; rw [hrd4 (by decide), hreg3b, hreg3b, hfr3 .x30 (by decide), ht5_2, hs8_3, bv64_ofInt_sub]⟩
    · have hge : BitVec.slt (s3.getReg .x31) (s3.getReg .x0) = false := by
        rw [ht6_3, getReg_x0, show (0#64 : Word) = BitVec.ofInt 64 0 from rfl,
            bv64_slt_ofInt_iff (-dVal) 0 (by omega) (by omega) (by decide) (by decide)]; simp; omega
      rcases step_blt_false (regions := regions) (Prog.f_261 s3 hpc3) hpc3 hge with ⟨s3a, hr3a, hpc3a, hm3a, hreg3a⟩
      rcases step_add (regions := regions) (Prog.f_262 s3a hpc3a) hpc3a with ⟨s3b, hr3b, hpc3b, hm3b, hrd3b, hfr3b⟩
      rcases step_jal (regions := regions) (target := 265) (Prog.f_263 s3b hpc3b) hpc3b (by decide)
        with ⟨s4, hr4, hpc4, hm4, _, hfr4⟩
      exact ⟨s4, (hr3a.thenDo hr3b |>.thenDo hr4).mono (by decide), hpc4, hm4.trans (hm3b.trans hm3a),
        fun reg hreg => by
          by_cases h0 : reg = .x0
          · subst h0; simp [getReg_x0]
          · exact (hfr4 reg (by simpa)).trans ((hfr3b reg hreg).trans (hreg3a reg)),
        by simp only [hneg, ↓reduceIte]; rw [hfr4 .x30 (by decide), hrd3b (by decide), hreg3a, hreg3a, hfr3 .x30 (by decide), ht5_2, hs8_3, bv64_ofInt_add]⟩
  rcases h264 with ⟨s4, hr4, hpc4, hm4, hreg4, ht5_4⟩
  rcases step_div (regions := regions) (Prog.f_265 s4 hpc4) hpc4 with ⟨sf, hrf, hpcf, hmf, hrdf, hfrf⟩
  refine ⟨sf, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hrf).mono (by decide), hpcf,
    hmf.trans (hm4.trans (hm3.trans (hm2.trans hm1))),
    fun reg hreg => by
      have hn29 : reg ≠ .x29 := fun h => hreg (by simp [h])
      have hn30 : reg ≠ .x30 := fun h => hreg (by simp [h])
      have hn31 : reg ≠ .x31 := fun h => hreg (by simp [h])
      rw [hfrf reg (by simpa), hreg4 reg (by simpa), hfr3 reg (by simpa), hfr2 reg (by simpa), hfr1 reg (by simpa)],
    ?_⟩
  rw [hrdf (by decide), ht5_4, hreg4 .x29 (by decide), ht4_3,
      rv64_div_ofInt (by split_ifs <;> omega) (by split_ifs <;> omega) (by omega) (by omega),
      svp_tdiv_eq_roundDivSym hd0_pos]

/-- Rolled 4-row `v = w + z0 * B 0` and `normSq4 v` loop (`268..277`, `12 * rem` cycles). -/
private theorem svp_v_loop {regions : MemoryRegions} {s0 : Nat} {B : Mat4} {w : Vec4} {z0 : Int}
    (hlay : ValidScratch regions s0) (rem : Nat) :
    let v : Vec4 := fun r => w r + z0 * B 0 r
    ∀ {s : State} (idx : Nat) (acc : Int),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 269 →
      s.getReg .x28 = BitVec.ofNat 64 rem →
      s.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) →
      s.getReg .x30 = BitVec.ofInt 64 z0 →
      s.getReg .x31 = BitVec.ofInt 64 acc →
      BasisInMem s s0 B →
      (∀ r : Fin 4, idx ≤ r.val → s.getMem (BitVec.ofNat 64 (s0 + 160 + 8 * r.val)) = BitVec.ofInt 64 (w r)) →
      ∃ s', RunsWithin regions Prog.image s s' (12 * rem) ∧
        s'.pc = pcOf 279 ∧
        RegsEqExcept s s' [.x5, .x6, .x28, .x29, .x31] ∧
        s'.getReg .x31 = BitVec.ofInt 64 (acc +
          (if idx ≤ 0 then v 0 * v 0 else 0) +
          (if idx ≤ 1 then v 1 * v 1 else 0) +
          (if idx ≤ 2 then v 2 * v 2 else 0) +
          (if idx ≤ 3 then v 3 * v 3 else 0)) ∧
        (∀ r : Fin 4, idx ≤ r.val → s'.getMem (BitVec.ofNat 64 (s0 + 160 + 8 * r.val)) = BitVec.ofInt 64 (v r)) ∧
        MemEqOutside s s' (s0 + 160 + 8 * idx) (s0 + 192) := by
  intro v
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s idx acc hsum _ hpc ht3 ht4 ht5 ht6 hB hW
    have hidx : idx < 4 := by omega
    have hlt_s0 := hlay.2.2.2
    have hacc_b0 := (bSlot hlay (j := 0) (by decide)).acc_limb idx hidx
    have hacc_w := (wSlot hlay).acc_limb idx hidx
    have hadd_eq : s0 + 8 * idx + 160 = s0 + 160 + 8 * idx := by omega
    rcases step_ld (Prog.f_269 s hpc) hpc
      (by rw [ht4, bv64_add_off _ 160 _ rfl, hadd_eq]; exact hacc_w.1)
      (by rw [ht4, bv64_add_off _ 160 _ rfl, hadd_eq]; exact hacc_w.2 false)
      with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht0_1 : s1.getReg .x5 = BitVec.ofInt 64 (w ⟨idx, hidx⟩) := by
      rw [hrd1 (by decide), ht4, bv64_add_off _ 160 _ rfl, hadd_eq]; exact hW ⟨idx, hidx⟩ le_rfl
    have ht4_1 : s1.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) := by rw [hfr1 .x29 (by decide), ht4]
    rcases step_ld (Prog.f_270 s1 hpc1) hpc1
      (by rw [ht4_1, bv64_add_zero]; simpa using hacc_b0.1)
      (by rw [ht4_1, bv64_add_zero]; simpa using hacc_b0.2 false)
      with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have ht1_2 : s2.getReg .x6 = BitVec.ofInt 64 (B 0 ⟨idx, hidx⟩) := by
      rw [hrd2 (by decide), ht4_1, bv64_add_zero, getMem_of_mem_eq hm1]; simpa using hB 0 ⟨idx, hidx⟩
    rcases step_mul (regions := regions) (Prog.f_271 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht1_3 : s3.getReg .x6 = BitVec.ofInt 64 (z0 * B 0 ⟨idx, hidx⟩) := by
      rw [hrd3 (by decide), hfr2 .x30 (by decide), hfr1 .x30 (by decide), ht5, ht1_2, bv64_ofInt_mul]
    rcases step_add (regions := regions) (Prog.f_272 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have ht0_4 : s4.getReg .x5 = BitVec.ofInt 64 (v ⟨idx, hidx⟩) := by
      rw [hrd4 (by decide), hfr3 .x5 (by decide), hfr2 .x5 (by decide), ht0_1, ht1_3, bv64_ofInt_add]
    have ht4_4 : s4.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) := by
      rw [hfr4 .x29 (by decide), hfr3 .x29 (by decide), hfr2 .x29 (by decide), ht4_1]
    have hm40 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    rcases step_sd (Prog.f_273 s4 hpc4) hpc4
      (by rw [ht4_4, bv64_add_off _ 160 _ rfl, hadd_eq]; exact hacc_w.1)
      (by rw [ht4_4, bv64_add_off _ 160 _ rfl, hadd_eq]; exact hacc_w.2 true)
      with ⟨s5, hr5, hpc5, hm5_eq, hm5_ne, hreg5⟩
    rw [ht4_4, bv64_add_off _ 160 _ rfl, hadd_eq, ht0_4] at hm5_eq
    rw [ht4_4, bv64_add_off _ 160 _ rfl, hadd_eq] at hm5_ne
    rcases step_mul (regions := regions) (Prog.f_274 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    have ht1_6 : s6.getReg .x6 = BitVec.ofInt 64 (v ⟨idx, hidx⟩ * v ⟨idx, hidx⟩) := by
      rw [hrd6 (by decide), hreg5, ht0_4, bv64_ofInt_mul]
    rcases step_add (regions := regions) (Prog.f_275 s6 hpc6) hpc6 with ⟨s7, hr7, hpc7, hm7, hrd7, hfr7⟩
    have ht6_7 : s7.getReg .x31 = BitVec.ofInt 64 (acc + v ⟨idx, hidx⟩ * v ⟨idx, hidx⟩) := by
      rw [hrd7 (by decide), hfr6 .x31 (by decide), hreg5, hfr4 .x31 (by decide), hfr3 .x31 (by decide),
          hfr2 .x31 (by decide), hfr1 .x31 (by decide), ht6, ht1_6, bv64_ofInt_add]
    rcases step_addi (regions := regions) (Prog.f_276 s7 hpc7) hpc7 with ⟨s8, hr8, hpc8, hm8, hrd8, hfr8⟩
    rcases step_addi (regions := regions) (Prog.f_277 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
    have hm95 : s9.mem = s5.mem := hm9.trans (hm8.trans (hm7.trans hm6))
    have ht4_9 : s9.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * (idx + 1)) := by
      rw [hfr9 .x29 (by decide), hrd8 (by decide), hfr7 .x29 (by decide), hfr6 .x29 (by decide), hreg5, ht4_4, bv64_add_off _ 8 _ rfl]; congr 1
    have ht3_9 : s9.getReg .x28 = BitVec.ofNat 64 rr := by
      rw [hrd9 (by decide), hfr8 .x28 (by decide), hfr7 .x28 (by decide), hfr6 .x28 (by decide), hreg5,
          hfr4 .x28 (by decide), hfr3 .x28 (by decide), hfr2 .x28 (by decide), hfr1 .x28 (by decide), ht3, bv64_add_neg1]
    have ht6_9 : s9.getReg .x31 = BitVec.ofInt 64 (acc + v ⟨idx, hidx⟩ * v ⟨idx, hidx⟩) := by
      rw [hfr9 .x31 (by decide), hfr8 .x31 (by decide), ht6_7]
    have hreg9 : RegsEqExcept s s9 [.x5, .x6, .x28, .x29, .x31] := by
      intro reg hreg
      have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
      have hn6 : reg ≠ .x6 := fun h => hreg (by simp [h])
      have hn28 : reg ≠ .x28 := fun h => hreg (by simp [h])
      have hn29 : reg ≠ .x29 := fun h => hreg (by simp [h])
      have hn31 : reg ≠ .x31 := fun h => hreg (by simp [h])
      rw [hfr9 reg (by simpa), hfr8 reg (by simpa), hfr7 reg (by simpa), hfr6 reg (by simpa),
          hreg5, hfr4 reg (by simpa), hfr3 reg (by simpa), hfr2 reg (by simpa), hfr1 reg (by simpa)]
    have hrun9 : RunsWithin regions Prog.image s s9 11 :=
      (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7
        |>.thenDo hr8 |>.thenDo hr9).mono (by decide)
    have hmo9 : MemEqOutside s s9 (s0 + 160 + 8 * idx) (s0 + 160 + 8 * idx + 8) := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (s0 + 160 + 8 * idx) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)] at ha; omega
      rw [getMem_of_mem_eq hm95, hm5_ne a hne, getMem_of_mem_eq hm40]
    cases rr with
    | zero =>
      have hidx3 : idx = 3 := by omega
      rcases step_bne_false (regions := regions) (Prog.f_278 s9 hpc9) hpc9 (by rw [ht3_9, getReg_x0])
        with ⟨s10, hr10, hpc10, hm10, hreg10⟩
      refine ⟨s10, (hrun9.thenDo hr10).mono (by decide), hpc10,
        fun reg hreg => (hreg10 reg).trans (hreg9 reg hreg), ?_, ?_,
        (hmo9.widen le_rfl (by omega)).trans (memEqOutside_of_mem_eq hm10)⟩
      · rw [hreg10, ht6_9]; subst hidx3; simp
      · intro r hr; have hre : r = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega)
        rw [hre, getMem_of_mem_eq (hm10.trans hm95)]; exact hm5_eq
    | succ rr' =>
      have hne0 : s9.getReg .x28 ≠ s9.getReg .x0 := by
        rw [ht3_9, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 269) (Prog.f_278 s9 hpc9) hpc9 hne0 (by decide)
        with ⟨s10, hr10, hpc10, hm10, hreg10⟩
      have hmo10 : MemEqOutside s s10 (s0 + 160 + 8 * idx) (s0 + 160 + 8 * idx + 8) :=
        hmo9.trans (memEqOutside_of_mem_eq hm10)
      rcases ih (idx + 1) (acc + v ⟨idx, hidx⟩ * v ⟨idx, hidx⟩) (by omega) (by omega) hpc10
        (by rw [hreg10, ht3_9]) (by rw [hreg10, ht4_9])
        (by rw [hreg10, hreg9 .x30 (by decide), ht5]) (by rw [hreg10, ht6_9])
        (basisInMem_of_memEqOutside hlay hB hmo10 (by omega))
        (fun r hr => by
          rw [hmo10 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)]; omega))]
          exact hW r (by omega))
        with ⟨sf, hrf, hpcf, hregf, ht6f, hvf, hmof⟩
      refine ⟨sf, ((hrun9.thenDo hr10).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        fun reg hreg => (hregf reg hreg).trans ((hreg10 reg).trans (hreg9 reg hreg)), ?_, ?_,
        (hmo10.widen le_rfl (by omega)).trans (hmof.widen (by omega) le_rfl)⟩
      · rw [ht6f]; congr 1
        have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> simp <;> ring
      · intro r hr
        by_cases hreq : r.val = idx
        · have hre : r = ⟨idx, hidx⟩ := Fin.ext hreq
          rw [hre, hmof _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)]; omega)),
              getMem_of_mem_eq (hm10.trans hm95)]; exact hm5_eq
        · exact hvf r (by omega)

/-- Rolled 4-row copy `OFF_BEST := OFF_W` (`282..286`, `5 * rem` cycles). -/
private theorem svp_copy_best_loop {regions : MemoryRegions} {s0 : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (rem : Nat) :
    ∀ {s : State} (idx : Nat),
      idx + rem = 4 → 1 ≤ rem →
      s.pc = pcOf 283 →
      s.getReg .x28 = BitVec.ofNat 64 rem →
      s.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) →
      WInMem s s0 v →
      ∃ s', RunsWithin regions Prog.image s s' (5 * rem) ∧
        s'.pc = pcOf 288 ∧
        RegsEqExcept s s' [.x5, .x28, .x29] ∧
        (∀ r : Fin 4, idx ≤ r.val → s'.getMem (BitVec.ofNat 64 (s0 + 128 + 8 * r.val)) = BitVec.ofInt 64 (v r)) ∧
        MemEqOutside s s' (s0 + 128 + 8 * idx) (s0 + 160) := by
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rr ih =>
    intro s idx hsum _ hpc ht3 ht4 hW
    have hidx : idx < 4 := by omega
    have hlt_s0 := hlay.2.2.2
    have hacc_w := (wSlot hlay).acc_limb idx hidx
    have hacc_b := (bestSlot hlay).acc_limb idx hidx
    have hadd_w : s0 + 8 * idx + 160 = s0 + 160 + 8 * idx := by omega
    have hadd_b : s0 + 8 * idx + 128 = s0 + 128 + 8 * idx := by omega
    rcases step_ld (Prog.f_283 s hpc) hpc
      (by rw [ht4, bv64_add_off _ 160 _ rfl, hadd_w]; exact hacc_w.1)
      (by rw [ht4, bv64_add_off _ 160 _ rfl, hadd_w]; exact hacc_w.2 false)
      with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht0_1 : s1.getReg .x5 = BitVec.ofInt 64 (v ⟨idx, hidx⟩) := by
      rw [hrd1 (by decide), ht4, bv64_add_off _ 160 _ rfl, hadd_w]; exact hW ⟨idx, hidx⟩
    have ht4_1 : s1.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * idx) := by rw [hfr1 .x29 (by decide), ht4]
    rcases step_sd (Prog.f_284 s1 hpc1) hpc1
      (by rw [ht4_1, bv64_add_off _ 128 _ rfl, hadd_b]; exact hacc_b.1)
      (by rw [ht4_1, bv64_add_off _ 128 _ rfl, hadd_b]; exact hacc_b.2 true)
      with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
    rw [ht4_1, bv64_add_off _ 128 _ rfl, hadd_b, ht0_1] at hm2_eq
    rw [ht4_1, bv64_add_off _ 128 _ rfl, hadd_b] at hm2_ne
    rcases step_addi (regions := regions) (Prog.f_285 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    rcases step_addi (regions := regions) (Prog.f_286 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hm42 : s4.mem = s2.mem := hm4.trans hm3
    have ht4_4 : s4.getReg .x29 = BitVec.ofNat 64 (s0 + 8 * (idx + 1)) := by
      rw [hfr4 .x29 (by decide), hrd3 (by decide), hreg2, ht4_1, bv64_add_off _ 8 _ rfl]; congr 1
    have ht3_4 : s4.getReg .x28 = BitVec.ofNat 64 rr := by
      rw [hrd4 (by decide), hfr3 .x28 (by decide), hreg2, hfr1 .x28 (by decide), ht3, bv64_add_neg1]
    have hreg4 : RegsEqExcept s s4 [.x5, .x28, .x29] := by
      intro reg hreg
      have hn5 : reg ≠ .x5 := fun h => hreg (by simp [h])
      have hn28 : reg ≠ .x28 := fun h => hreg (by simp [h])
      have hn29 : reg ≠ .x29 := fun h => hreg (by simp [h])
      rw [hfr4 reg (by simpa), hfr3 reg (by simpa), hreg2, hfr1 reg (by simpa)]
    have hmo4 : MemEqOutside s s4 (s0 + 128 + 8 * idx) (s0 + 128 + 8 * idx + 8) := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (s0 + 128 + 8 * idx) := by
        intro h; subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)] at ha; omega
      rw [getMem_of_mem_eq hm42, hm2_ne a hne, getMem_of_mem_eq hm1]
    have hrun4 : RunsWithin regions Prog.image s s4 4 :=
      (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4).mono (by decide)
    cases rr with
    | zero =>
      rcases step_bne_false (regions := regions) (Prog.f_287 s4 hpc4) hpc4 (by rw [ht3_4, getReg_x0])
        with ⟨s5, hr5, hpc5, hm5, hreg5⟩
      refine ⟨s5, (hrun4.thenDo hr5).mono (by decide), hpc5,
        fun reg hreg => (hreg5 reg).trans (hreg4 reg hreg), ?_,
        (hmo4.widen le_rfl (by omega)).trans (memEqOutside_of_mem_eq hm5)⟩
      intro r hr; have hre : r = ⟨idx, hidx⟩ := Fin.ext (by dsimp; omega)
      rw [hre, getMem_of_mem_eq (hm5.trans hm42)]; exact hm2_eq
    | succ rr' =>
      have hne0 : s4.getReg .x28 ≠ s4.getReg .x0 := by
        rw [ht3_4, getReg_x0]; exact bv64_ne_of_nat_ne (by omega) (by omega) (by omega)
      rcases step_bne_true (regions := regions) (target := 283) (Prog.f_287 s4 hpc4) hpc4 hne0 (by decide)
        with ⟨s5, hr5, hpc5, hm5, hreg5⟩
      have hmo5 : MemEqOutside s s5 (s0 + 128 + 8 * idx) (s0 + 128 + 8 * idx + 8) :=
        hmo4.trans (memEqOutside_of_mem_eq hm5)
      have hW5 : WInMem s5 s0 v := by
        intro r
        rw [hmo5 _ (Or.inr (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)]; omega))]
        exact hW r
      rcases ih (idx + 1) (by omega) (by omega) hpc5 (by rw [hreg5, ht3_4]) (by rw [hreg5, ht4_4]) hW5
        with ⟨sf, hrf, hpcf, hregf, hbf, hmof⟩
      refine ⟨sf, ((hrun4.thenDo hr5).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        fun reg hreg => (hregf reg hreg).trans ((hreg5 reg).trans (hreg4 reg hreg)), ?_,
        (hmo5.widen le_rfl (by omega)).trans (hmof.widen (by omega) le_rfl)⟩
      intro r hr
      by_cases hreq : r.val = idx
      · have hre : r = ⟨idx, hidx⟩ := Fin.ext hreq
        rw [hre, hmof _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Prog.SCRATCH_BYTES at hlt_s0; omega)]; omega)),
            getMem_of_mem_eq (hm5.trans hm42)]; exact hm2_eq
      · exact hbf r (by omega)

/-- Single SVP candidate step `(z3, z2, z1)` (`236..286 -> 287`, `≤ 167` cycles). -/
private theorem svp_cand_step {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4} {best : Vec4}
    {z3 z2 z1 : Int}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ≠ 0)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hz3_lo : 0 ≤ z3) (hz3_hi : z3 ≤ (if k = 4 then 7 else 0))
    (hz2_lo : -(if 3 ≤ k then 5 else 0) ≤ z2) (hz2_hi : z2 ≤ (if 3 ≤ k then 5 else 0))
    (hz1_lo : -7 ≤ z1) (hz1_hi : z1 ≤ 7)
    (hbest_le : normSq4 best ≤ normSq4 (B 0))
    (hbest_ne : best ≠ 0) (hbest_lat : InLattice basis (extractVec hk4 best))
    (hbest_pad : ∀ r : Fin 4, k ≤ r.val → best r = 0)
    (hpc : s.pc = pcOf 237)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hs4 : s.getReg .x20 = BitVec.ofInt 64 z3) (hs5 : s.getReg .x21 = BitVec.ofInt 64 z2)
    (hs6 : s.getReg .x22 = BitVec.ofInt 64 z1)
    (hs7 : s.getReg .x23 = BitVec.ofInt 64 (normSq4 best))
    (hs8 : s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)))
    (hs9 : s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0))
    (hs10 : s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0))
    (hB : BasisInMem s s0 B) (hBest : BestInMem s s0 best) :
    ∃ s' best', RunsWithin regions Prog.image s s' 167 ∧
      s'.pc = pcOf 288 ∧
      s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      s'.getReg .x20 = BitVec.ofInt 64 z3 ∧ s'.getReg .x21 = BitVec.ofInt 64 z2 ∧
      s'.getReg .x22 = BitVec.ofInt 64 z1 ∧
      s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
      s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
      s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
      s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
      BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
      normSq4 best' ≤ normSq4 best ∧
      ((z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) → normSq4 best' ≤ normSq4 (svpCand B z1 z2 z3)) ∧
      best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧
      (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 192) := by
  have hd0_pos : 0 < normSq4 (B 0) := barD_pos (by omega) hk4 B hpad hdet 1 (by omega)
  have hd0_le : normSq4 (B 0) ≤ 2 ^ 37 := hBnorm 0 (by omega)
  have hBnorm_all : ∀ c : Fin 4, normSq4 (B c) ≤ 2 ^ 37 := by
    intro c
    by_cases hck : c.val < k
    · exact hBnorm c hck
    · have hz : ∀ r, B c r = 0 := hzero c (by omega)
      unfold normSq4 dot4; simp [hz]
  -- 236..237: t0 = (s4 | s5) | s6
  rcases step_or (regions := regions) (Prog.f_237 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  rcases step_or (regions := regions) (Prog.f_238 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hm20 : s2.mem = s.mem := hm2.trans hm1
  have ht0_2 : s2.getReg .x5 = (BitVec.ofInt 64 z3 ||| BitVec.ofInt 64 z2) ||| BitVec.ofInt 64 z1 := by
    rw [hrd2 (by decide), hrd1 (by decide), hs4, hs5, hfr1 .x22 (by decide), hs6]
  have hp2 : ∀ reg ∈ ([.x8, .x9, .x18, .x20, .x21, .x22, .x23, .x24, .x25, .x26] : List Reg), s2.getReg reg = s.getReg reg := by
    intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [hfr2 _ (by decide), hfr1 _ (by decide)]
  by_cases hall0 : z1 = 0 ∧ z2 = 0 ∧ z3 = 0
  · rcases hall0 with ⟨rfl, rfl, rfl⟩
    rcases step_beq_true (regions := regions) (target := 288) (Prog.f_239 s2 hpc2) hpc2
      (by rw [ht0_2, getReg_x0]; decide) (by decide) with ⟨sf, hrf, hpcf, hmf, hregf⟩
    exact ⟨sf, best, (hr1.thenDo hr2 |>.thenDo hrf).mono (by decide), hpcf,
      by rw [hregf, hp2 .x8 (by decide), hs0], by rw [hregf, hp2 .x9 (by decide), hs1],
      by rw [hregf, hp2 .x18 (by decide), hs2], by rw [hregf, hp2 .x20 (by decide), hs4],
      by rw [hregf, hp2 .x21 (by decide), hs5], by rw [hregf, hp2 .x22 (by decide), hs6],
      by rw [hregf, hp2 .x23 (by decide), hs7], by rw [hregf, hp2 .x24 (by decide), hs8],
      by rw [hregf, hp2 .x25 (by decide), hs9], by rw [hregf, hp2 .x26 (by decide), hs10],
      fun c r => by rw [getMem_of_mem_eq (hmf.trans hm20)]; exact hB c r,
      fun r => by rw [getMem_of_mem_eq (hmf.trans hm20)]; exact hBest r,
      le_rfl, fun h => by rcases h with h|h|h <;> exact absurd rfl h,
      hbest_ne, hbest_lat, hbest_pad, memEqOutside_of_mem_eq (hmf.trans hm20)⟩
  · have hnz : z1 ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0 := by omega
    have hne0 : s2.getReg .x5 ≠ s2.getReg .x0 := by
      rw [ht0_2, getReg_x0]
      intro hor
      have h1 : (BitVec.ofInt 64 z3 ||| BitVec.ofInt 64 z2) = 0#64 ∧ BitVec.ofInt 64 z1 = 0#64 :=
        BitVec.or_eq_zero_iff.mp hor
      have h2 : BitVec.ofInt 64 z3 = 0#64 ∧ BitVec.ofInt 64 z2 = 0#64 :=
        BitVec.or_eq_zero_iff.mp h1.1
      have hz1 : z1 = 0 := by have := congrArg BitVec.toInt h1.2; rw [bitvec64_ofInt_toInt_eq (by omega) (by omega)] at this; simpa using this
      have hz2 : z2 = 0 := by have := congrArg BitVec.toInt h2.2; rw [bitvec64_ofInt_toInt_eq (by split_ifs at hz2_lo <;> omega) (by split_ifs at hz2_hi <;> omega)] at this; simpa using this
      have hz3 : z3 = 0 := by have := congrArg BitVec.toInt h2.1; rw [bitvec64_ofInt_toInt_eq (by omega) (by split_ifs at hz3_hi <;> omega)] at this; simpa using this
      exact hall0 ⟨hz1, hz2, hz3⟩
    rcases step_beq_false (regions := regions) (Prog.f_239 s2 hpc2) hpc2 hne0 with ⟨s3, hr3, hpc3, hm3, hreg3⟩
    -- 239..241: setup svp_w_loop
    rcases step_addi (regions := regions) (Prog.f_240 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    rcases step_addi (regions := regions) (Prog.f_241 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
    rcases step_addi (regions := regions) (Prog.f_242 s5 hpc5) hpc5 with ⟨s6, hr6, hpc6, hm6, hrd6, hfr6⟩
    have hm60 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans hm20)))
    have hp6 : ∀ reg ∈ ([.x8, .x9, .x18, .x20, .x21, .x22, .x23, .x24, .x25, .x26] : List Reg), s6.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfr6 _ (by decide), hfr5 _ (by decide), hfr4 _ (by decide), hreg3, hp2 _ (by decide)]
    set w : Vec4 := fun r => z1 * B 1 r + z2 * B 2 r + z3 * B 3 r
    rcases svp_w_loop (B := B) (z3 := z3) (z2 := z2) (z1 := z1) hlay 4 0 0 (by decide) (by decide) hpc6
      (by rw [hp6 .x20 (by decide), hs4]) (by rw [hp6 .x21 (by decide), hs5]) (by rw [hp6 .x22 (by decide), hs6])
      (by rw [hfr6 .x29 (by decide), hrd5 (by decide), hfr4 .x8 (by decide), hreg3, hp2 .x8 (by decide), hs0, bv64_add_zero]; simp)
      (by rw [hrd6 (by decide), getReg_x0]; rfl)
      (by rw [hfr6 .x31 (by decide), hfr5 .x31 (by decide), hrd4 (by decide), getReg_x0]; rfl)
      (fun c r => by rw [getMem_of_mem_eq hm60]; exact hB c r)
      with ⟨s7, hr7, hpc7, hreg7, ht6_7, hW7, hmo7⟩
    have ht6_7' : s7.getReg .x31 = BitVec.ofInt 64 (dot4 w (B 0)) := by
      rw [ht6_7]; unfold dot4; congr 1; simp; ring
    have hdot_bd : |dot4 w (B 0)| ≤ 2 ^ 42 := by
      have hd1 := dot4_abs_le_avg (B 1) (B 0)
      have hd2 := dot4_abs_le_avg (B 2) (B 0)
      have hd3 := dot4_abs_le_avg (B 3) (B 0)
      have h1 : |dot4 (B 1) (B 0)| ≤ 2 ^ 37 := by have := hBnorm_all 1; omega
      have h2 : |dot4 (B 2) (B 0)| ≤ 2 ^ 37 := by have := hBnorm_all 2; omega
      have h3 : |dot4 (B 3) (B 0)| ≤ 2 ^ 37 := by have := hBnorm_all 3; omega
      have heq : dot4 w (B 0) = z1 * dot4 (B 1) (B 0) + z2 * dot4 (B 2) (B 0) + z3 * dot4 (B 3) (B 0) := by
        unfold dot4 w; ring
      have hz1a : |z1| ≤ 7 := abs_le.mpr ⟨hz1_lo, hz1_hi⟩
      have hz2a : |z2| ≤ 5 := abs_le.mpr ⟨by split_ifs at hz2_lo <;> omega, by split_ifs at hz2_hi <;> omega⟩
      have hz3a : |z3| ≤ 7 := abs_le.mpr ⟨by omega, by split_ifs at hz3_hi <;> omega⟩
      have hm1 : |z1 * dot4 (B 1) (B 0)| ≤ 7 * 2 ^ 37 := by rw [abs_mul]; exact mul_le_mul hz1a h1 (abs_nonneg _) (by decide)
      have hm2 : |z2 * dot4 (B 2) (B 0)| ≤ 5 * 2 ^ 37 := by rw [abs_mul]; exact mul_le_mul hz2a h2 (abs_nonneg _) (by decide)
      have hm3 : |z3 * dot4 (B 3) (B 0)| ≤ 7 * 2 ^ 37 := by rw [abs_mul]; exact mul_le_mul hz3a h3 (abs_nonneg _) (by decide)
      rw [heq]; have ht1 := abs_add_le (z1 * dot4 (B 1) (B 0) + z2 * dot4 (B 2) (B 0)) (z3 * dot4 (B 3) (B 0))
      have ht2 := abs_add_le (z1 * dot4 (B 1) (B 0)) (z2 * dot4 (B 2) (B 0))
      linarith [show (19 : Int) * 2 ^ 37 ≤ 2 ^ 42 by decide]
    rw [abs_le] at hdot_bd
    -- 257..264: z0 = roundDivSym (-dot4 w (B 0)) (normSq4 (B 0))
    rcases step_svp_z0 hd0_pos hd0_le (by omega) (by omega) hpc7 ht6_7' (by rw [hreg7 .x24 (by decide), hp6 .x24 (by decide), hs8])
      with ⟨s8, hr8, hpc8, hm8, hreg8, ht5_8⟩
    set z0 : Int := roundDivSym (-dot4 w (B 0)) (normSq4 (B 0))
    set v : Vec4 := fun r => w r + z0 * B 0 r
    -- 265..267: setup svp_v_loop
    rcases step_addi (regions := regions) (Prog.f_266 s8 hpc8) hpc8 with ⟨s9, hr9, hpc9, hm9, hrd9, hfr9⟩
    rcases step_addi (regions := regions) (Prog.f_267 s9 hpc9) hpc9 with ⟨s10, hr10, hpc10, hm10, hrd10, hfr10⟩
    rcases step_addi (regions := regions) (Prog.f_268 s10 hpc10) hpc10 with ⟨s11, hr11, hpc11, hm11, hrd11, hfr11⟩
    have hm11_7 : s11.mem = s7.mem := hm11.trans (hm10.trans (hm9.trans hm8))
    have hp11 : ∀ reg ∈ ([.x8, .x9, .x18, .x20, .x21, .x22, .x23, .x24, .x25, .x26] : List Reg), s11.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rw [hfr11 _ (by decide), hfr10 _ (by decide), hfr9 _ (by decide), hreg8 _ (by decide), hreg7 _ (by decide), hp6 _ (by decide)]
    have hmo7_0 : MemEqOutside s s7 (s0 + 160) (s0 + 192) :=
      (memEqOutside_of_mem_eq hm60).trans (hmo7.widen (by omega) le_rfl)
    have hB11 : BasisInMem s11 s0 B :=
      basisInMem_of_memEqOutside hlay hB (hmo7_0.trans (memEqOutside_of_mem_eq hm11_7)) (by omega)
    rcases svp_v_loop (B := B) (w := w) (z0 := z0) hlay 4 0 0 (by decide) (by decide) hpc11
      (by rw [hrd11 (by decide), getReg_x0]; rfl)
      (by rw [hfr11 .x29 (by decide), hrd10 (by decide), hfr9 .x8 (by decide), hreg8 .x8 (by decide), hreg7 .x8 (by decide), hp6 .x8 (by decide), hs0, bv64_add_zero]; simp)
      (by rw [hfr11 .x30 (by decide), hfr10 .x30 (by decide), hfr9 .x30 (by decide), ht5_8])
      (by rw [hfr11 .x31 (by decide), hfr10 .x31 (by decide), hrd9 (by decide), getReg_x0]; rfl)
      hB11 (fun r _ => by rw [getMem_of_mem_eq hm11_7]; exact hW7 r (Nat.zero_le _))
      with ⟨s12, hr12, hpc12, hreg12, ht6_12, hV12, hmo12⟩
    have ht6_12' : s12.getReg .x31 = BitVec.ofInt 64 (normSq4 v) := by
      rw [ht6_12]; unfold normSq4 dot4; congr 1; simp; ring
    have hp12 : ∀ reg ∈ ([.x8, .x9, .x18, .x20, .x21, .x22, .x23, .x24, .x25, .x26] : List Reg), s12.getReg reg = s.getReg reg := by
      intro reg hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rw [hreg12 _ (by decide), hp11 _ (by decide)]
    have hmo12_0 : MemEqOutside s s12 (s0 + 160) (s0 + 192) :=
      (hmo7_0.trans (memEqOutside_of_mem_eq hm11_7)).trans (hmo12.widen (by omega) le_rfl)
    have hnv_le_w : normSq4 v ≤ normSq4 w := by
      have h := svp_roundDivSym_min_z0 B hd0_pos w 0
      simpa [v, z0] using h
    have hnw_le : normSq4 w ≤ 2 ^ 47 := by
      have hrow : ∀ r : Fin 4, w r ^ 2 ≤ 3 * (z1 ^ 2 * B 1 r ^ 2 + z2 ^ 2 * B 2 r ^ 2 + z3 ^ 2 * B 3 r ^ 2) := by
        intro r; unfold w
        nlinarith [sq_nonneg (z1 * B 1 r - z2 * B 2 r), sq_nonneg (z2 * B 2 r - z3 * B 3 r), sq_nonneg (z3 * B 3 r - z1 * B 1 r)]
      have hsum : normSq4 w ≤ 3 * (z1 ^ 2 * normSq4 (B 1) + z2 ^ 2 * normSq4 (B 2) + z3 ^ 2 * normSq4 (B 3)) := by
        unfold normSq4 dot4
        have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
        linarith [show w 0 * w 0 = w 0 ^ 2 by ring, show w 1 * w 1 = w 1 ^ 2 by ring,
                  show w 2 * w 2 = w 2 ^ 2 by ring, show w 3 * w 3 = w 3 ^ 2 by ring,
                  show B 1 0 * B 1 0 = B 1 0 ^ 2 by ring, show B 1 1 * B 1 1 = B 1 1 ^ 2 by ring,
                  show B 1 2 * B 1 2 = B 1 2 ^ 2 by ring, show B 1 3 * B 1 3 = B 1 3 ^ 2 by ring,
                  show B 2 0 * B 2 0 = B 2 0 ^ 2 by ring, show B 2 1 * B 2 1 = B 2 1 ^ 2 by ring,
                  show B 2 2 * B 2 2 = B 2 2 ^ 2 by ring, show B 2 3 * B 2 3 = B 2 3 ^ 2 by ring,
                  show B 3 0 * B 3 0 = B 3 0 ^ 2 by ring, show B 3 1 * B 3 1 = B 3 1 ^ 2 by ring,
                  show B 3 2 * B 3 2 = B 3 2 ^ 2 by ring, show B 3 3 * B 3 3 = B 3 3 ^ 2 by ring]
      have hz1s : z1 ^ 2 ≤ 49 := by nlinarith
      have hz2s : z2 ^ 2 ≤ 25 := by split_ifs at hz2_lo hz2_hi <;> nlinarith
      have hz3s : z3 ^ 2 ≤ 49 := by split_ifs at hz3_hi <;> nlinarith
      have hb1 := hBnorm_all 1; have hb2 := hBnorm_all 2; have hb3 := hBnorm_all 3
      have hnn1 := normSq4_nonneg (B 1); have hnn2 := normSq4_nonneg (B 2); have hnn3 := normSq4_nonneg (B 3)
      nlinarith [show (3 : Int) * (49 * 2 ^ 37 + 25 * 2 ^ 37 + 49 * 2 ^ 37) ≤ 2 ^ 47 by decide]
    have hnv_nn : 0 ≤ normSq4 v := normSq4_nonneg v
    have hnb_nn : 0 ≤ normSq4 best := normSq4_nonneg best
    have hnv_le_cand : normSq4 v ≤ normSq4 (svpCand B z1 z2 z3) := by
      have h := svp_roundDivSym_min_z0 B hd0_pos w (-roundDiv (dot4 w (B 0)) (normSq4 (B 0)))
      simpa [svpCand, v, w, z0] using h
    have hrun12 : RunsWithin regions Prog.image s s12 143 :=
      (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hr6 |>.thenDo hr7
        |>.thenDo hr8 |>.thenDo hr9 |>.thenDo hr10 |>.thenDo hr11 |>.thenDo hr12).mono (by decide)
    -- 278: bge t6, s7, 287
    by_cases hlt_v : normSq4 v < normSq4 best
    · have hlt_bv : BitVec.slt (s12.getReg .x31) (s12.getReg .x23) = true := by
        rw [ht6_12', hp12 .x23 (by decide), hs7,
            bv64_slt_ofInt_iff (normSq4 v) (normSq4 best) (by omega) (by omega) (by omega) (by omega)]; simp [hlt_v]
      rcases step_bge_false (regions := regions) (Prog.f_279 s12 hpc12) hpc12 hlt_bv with ⟨s13, hr13, hpc13, hm13, hreg13⟩
      rcases step_addi (regions := regions) (Prog.f_280 s13 hpc13) hpc13 with ⟨s14, hr14, hpc14, hm14, hrd14, hfr14⟩
      rcases step_addi (regions := regions) (Prog.f_281 s14 hpc14) hpc14 with ⟨s15, hr15, hpc15, hm15, hrd15, hfr15⟩
      rcases step_addi (regions := regions) (Prog.f_282 s15 hpc15) hpc15 with ⟨s16, hr16, hpc16, hm16, hrd16, hfr16⟩
      have hm16_12 : s16.mem = s12.mem := hm16.trans (hm15.trans (hm14.trans hm13))
      rcases svp_copy_best_loop (v := v) hlay 4 0 (by decide) (by decide) hpc16
        (by rw [hrd16 (by decide), getReg_x0]; rfl)
        (by rw [hfr16 .x29 (by decide), hrd15 (by decide), hfr14 .x8 (by decide), hreg13, hp12 .x8 (by decide), hs0, bv64_add_zero]; simp)
        (fun r => by rw [getMem_of_mem_eq hm16_12]; exact hV12 r (Nat.zero_le _))
        with ⟨sf, hrf, hpcf, hregf, hBestf, hmof⟩
      -- Prove v ≠ 0, InLattice, and RowPadded
      let c4 : Fin 4 → Int := ![z0, z1, z2, z3]
      have hc4_zero : ∀ j : Fin 4, k ≤ j.val → c4 j = 0 := by
        intro j hj; fin_cases j <;> dsimp [c4] at * <;> omega
      have hv_eq_lc : v = linComb4 B c4 := by ext r; unfold v w linComb4 c4; simp; ring
      have hv_pad : ∀ r : Fin 4, k ≤ r.val → v r = 0 := by rw [hv_eq_lc]; exact linComb4_padded B hpad c4 hc4_zero
      have hv_lat : InLattice basis (extractVec hk4 v) := by rw [hv_eq_lc]; exact linComb4_inLattice hk4 basis B hlat c4 hc4_zero
      have hv_ne : v ≠ 0 := by
        intro hv0
        have hlc0 : linComb4 B c4 = 0 := by rw [← hv_eq_lc, hv0]
        let y : Fin k → Int := fun j => c4 ⟨j.val, by omega⟩
        have hBy0 : (extractBasis hk4 B).mulVec y = 0 := by
          ext r; simp only [Matrix.mulVec, dotProduct, extractBasis, Matrix.of_apply, Pi.zero_apply]
          have hr0 : linComb4 B c4 ⟨r.val, by omega⟩ = 0 := congrFun hlc0 ⟨r.val, by omega⟩
          unfold linComb4 at hr0
          have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases hk_cases with rfl | rfl | rfl
          · have h2 := hc4_zero 2 (by decide); have h3 := hc4_zero 3 (by decide)
            simp [Fin.sum_univ_two, y]; rw [h2, h3] at hr0; linear_combination hr0
          · have h3 := hc4_zero 3 (by decide)
            simp [Fin.sum_univ_three, y]; rw [h3] at hr0; linear_combination hr0
          · simp [Fin.sum_univ_four, y]; linear_combination hr0
        have hy0 : y = 0 := by
          ext i
          have h1 := congrFun (congrArg (extractBasis hk4 B).adjugate.mulVec hBy0) i
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          rcases (by simpa using h1 : (extractBasis hk4 B).det = 0 ∨ y i = 0) with h | h
          · exact absurd h hdet
          · exact h
        have hz10 : z1 = 0 := by simpa [y, c4] using congrFun hy0 ⟨1, by omega⟩
        have hz20 : z2 = 0 := by
          by_cases hk3 : 3 ≤ k
          · simpa [y, c4] using congrFun hy0 ⟨2, by omega⟩
          · split_ifs at hz2_lo hz2_hi <;> omega
        have hz30 : z3 = 0 := by
          by_cases hk4e : k = 4
          · simpa [y, c4] using congrFun hy0 ⟨3, by omega⟩
          · split_ifs at hz3_hi <;> omega
        exact hall0 ⟨hz10, hz20, hz30⟩
      have hmo_all : MemEqOutside s sf (s0 + 128) (s0 + 192) :=
        ((hmo12_0.widen (by omega) le_rfl).trans (memEqOutside_of_mem_eq hm16_12)).trans (hmof.widen (by omega) (by omega))
      exact ⟨sf, v, (hrun12.thenDo hr13 |>.thenDo hr14 |>.thenDo hr15 |>.thenDo hr16 |>.thenDo hrf).mono (by decide),
        hpcf,
        by rw [hregf .x8 (by decide), hfr16 .x8 (by decide), hfr15 .x8 (by decide), hfr14 .x8 (by decide), hreg13, hp12 .x8 (by decide), hs0],
        by rw [hregf .x9 (by decide), hfr16 .x9 (by decide), hfr15 .x9 (by decide), hfr14 .x9 (by decide), hreg13, hp12 .x9 (by decide), hs1],
        by rw [hregf .x18 (by decide), hfr16 .x18 (by decide), hfr15 .x18 (by decide), hfr14 .x18 (by decide), hreg13, hp12 .x18 (by decide), hs2],
        by rw [hregf .x20 (by decide), hfr16 .x20 (by decide), hfr15 .x20 (by decide), hfr14 .x20 (by decide), hreg13, hp12 .x20 (by decide), hs4],
        by rw [hregf .x21 (by decide), hfr16 .x21 (by decide), hfr15 .x21 (by decide), hfr14 .x21 (by decide), hreg13, hp12 .x21 (by decide), hs5],
        by rw [hregf .x22 (by decide), hfr16 .x22 (by decide), hfr15 .x22 (by decide), hfr14 .x22 (by decide), hreg13, hp12 .x22 (by decide), hs6],
        by rw [hregf .x23 (by decide), hfr16 .x23 (by decide), hfr15 .x23 (by decide), hrd14 (by decide), hreg13, ht6_12',
               show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero],
        by rw [hregf .x24 (by decide), hfr16 .x24 (by decide), hfr15 .x24 (by decide), hfr14 .x24 (by decide), hreg13, hp12 .x24 (by decide), hs8],
        by rw [hregf .x25 (by decide), hfr16 .x25 (by decide), hfr15 .x25 (by decide), hfr14 .x25 (by decide), hreg13, hp12 .x25 (by decide), hs9],
        by rw [hregf .x26 (by decide), hfr16 .x26 (by decide), hfr15 .x26 (by decide), hfr14 .x26 (by decide), hreg13, hp12 .x26 (by decide), hs10],
        basisInMem_of_memEqOutside hlay hB hmo_all le_rfl,
        fun r => hBestf r (Nat.zero_le _),
        le_of_lt hlt_v, fun _ => hnv_le_cand, hv_ne, hv_lat, hv_pad, hmo_all⟩
    · have hge_bv : BitVec.slt (s12.getReg .x31) (s12.getReg .x23) = false := by
        rw [ht6_12', hp12 .x23 (by decide), hs7,
            bv64_slt_ofInt_iff (normSq4 v) (normSq4 best) (by omega) (by omega) (by omega) (by omega)]; simp [hlt_v]
      rcases step_bge_true (regions := regions) (target := 288) (Prog.f_279 s12 hpc12) hpc12 hge_bv (by decide)
        with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmo_all : MemEqOutside s sf (s0 + 160) (s0 + 192) := hmo12_0.trans (memEqOutside_of_mem_eq hmf)
      exact ⟨sf, best, (hrun12.thenDo hrf).mono (by decide), hpcf,
        by rw [hregf, hp12 .x8 (by decide), hs0], by rw [hregf, hp12 .x9 (by decide), hs1],
        by rw [hregf, hp12 .x18 (by decide), hs2], by rw [hregf, hp12 .x20 (by decide), hs4],
        by rw [hregf, hp12 .x21 (by decide), hs5], by rw [hregf, hp12 .x22 (by decide), hs6],
        by rw [hregf, hp12 .x23 (by decide), hs7], by rw [hregf, hp12 .x24 (by decide), hs8],
        by rw [hregf, hp12 .x25 (by decide), hs9], by rw [hregf, hp12 .x26 (by decide), hs10],
        basisInMem_of_memEqOutside hlay hB hmo_all (by omega),
        bestInMem_of_memEqOutside hlay hBest hmo_all (Or.inr le_rfl),
        le_rfl, fun _ => le_trans (by omega) hnv_le_cand,
        hbest_ne, hbest_lat, hbest_pad, hmo_all.widen (by omega) le_rfl⟩

/-- Inner `z1` loop (`236 -> 290`, `170 * rem` cycles, `z1 ∈ -7..7`). -/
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
      s.pc = pcOf 237 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 → s.getReg .x21 = BitVec.ofInt 64 z2 →
      s.getReg .x22 = BitVec.ofInt 64 z1 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) →
      BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (170 * rem) ∧
        s'.pc = pcOf 291 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x20 = BitVec.ofInt 64 z3 ∧ s'.getReg .x21 = BitVec.ofInt 64 z2 ∧
        s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
        s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
        s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
        s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
        BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z1' : Int, z1 ≤ z1' → z1' ≤ 7 → (z1' ≠ 0 ∨ z2 ≠ 0 ∨ z3 ≠ 0) →
          normSq4 best' ≤ normSq4 (svpCand B z1' z2 z3)) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 128) (s0 + 192) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z1 hzr _ hz1_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hB hBest
    rcases svp_cand_step hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo hz3_hi hz2_lo hz2_hi hz1_lo (by omega)
      hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs6 hs7 hs8 hs9 hs10 hB hBest
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs5_1, hs6_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    rcases step_addi (regions := regions) (Prog.f_288 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    rcases step_addi (regions := regions) (Prog.f_289 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have hm31 : s3.mem = s1.mem := hm3.trans hm2
    have hs6_3 : s3.getReg .x22 = BitVec.ofInt 64 (z1 + 1) := by rw [hfr3 .x22 (by decide), hrd2 (by decide), hs6_1, bv64_ofInt_add_one]
    have ht0_3 : s3.getReg .x5 = BitVec.ofInt 64 7 := by rw [hrd3 (by decide), getReg_x0]; rfl
    cases rr with
    | zero =>
      have hlt : BitVec.slt (s3.getReg .x5) (s3.getReg .x22) = true := by
        rw [ht0_3, hs6_3, bv64_slt_ofInt_iff 7 (z1 + 1) (by decide) (by decide) (by omega) (by omega)]; simp [show (7 : Int) < z1 + 1 by omega]
      rcases step_bge_false (regions := regions) (Prog.f_290 s3 hpc3) hpc3 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf1 : sf.mem = s1.mem := hmf.trans hm31
      refine ⟨sf, b1, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hrf).mono (by decide), hpcf,
        by rw [hregf, hfr3 .x8 (by decide), hfr2 .x8 (by decide), hs0_1],
        by rw [hregf, hfr3 .x9 (by decide), hfr2 .x9 (by decide), hs1_1],
        by rw [hregf, hfr3 .x18 (by decide), hfr2 .x18 (by decide), hs2_1],
        by rw [hregf, hfr3 .x20 (by decide), hfr2 .x20 (by decide), hs4_1],
        by rw [hregf, hfr3 .x21 (by decide), hfr2 .x21 (by decide), hs5_1],
        by rw [hregf, hfr3 .x23 (by decide), hfr2 .x23 (by decide), hs7_1],
        by rw [hregf, hfr3 .x24 (by decide), hfr2 .x24 (by decide), hs8_1],
        by rw [hregf, hfr3 .x25 (by decide), hfr2 .x25 (by decide), hs9_1],
        by rw [hregf, hfr3 .x26 (by decide), hfr2 .x26 (by decide), hs10_1],
        fun c r => by rw [getMem_of_mem_eq hmf1]; exact hB1 c r,
        fun r => by rw [getMem_of_mem_eq hmf1]; exact hBest1 r,
        hble1, fun z1' h1 h2 hnz => by
          have : z1' = z1 := by omega
          subst this; exact hcand1 hnz,
        hne1, hlat1, hpad1, hmo1.trans (memEqOutside_of_mem_eq hmf1)⟩
    | succ rr' =>
      have hge : BitVec.slt (s3.getReg .x5) (s3.getReg .x22) = false := by
        rw [ht0_3, hs6_3, bv64_slt_ofInt_iff 7 (z1 + 1) (by decide) (by decide) (by omega) (by omega)]; simp [show ¬((7 : Int) < z1 + 1) by omega]
      rcases step_bge_true (regions := regions) (target := 237) (Prog.f_290 s3 hpc3) hpc3 hge (by decide)
        with ⟨s4, hr4, hpc4, hm4, hreg4⟩
      have hm41 : s4.mem = s1.mem := hm4.trans hm31
      rcases ih (z1 + 1) (by omega) (by omega) (by omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc4
        (by rw [hreg4, hfr3 .x8 (by decide), hfr2 .x8 (by decide), hs0_1])
        (by rw [hreg4, hfr3 .x9 (by decide), hfr2 .x9 (by decide), hs1_1])
        (by rw [hreg4, hfr3 .x18 (by decide), hfr2 .x18 (by decide), hs2_1])
        (by rw [hreg4, hfr3 .x20 (by decide), hfr2 .x20 (by decide), hs4_1])
        (by rw [hreg4, hfr3 .x21 (by decide), hfr2 .x21 (by decide), hs5_1])
        (by rw [hreg4, hs6_3])
        (by rw [hreg4, hfr3 .x23 (by decide), hfr2 .x23 (by decide), hs7_1])
        (by rw [hreg4, hfr3 .x24 (by decide), hfr2 .x24 (by decide), hs8_1])
        (by rw [hreg4, hfr3 .x25 (by decide), hfr2 .x25 (by decide), hs9_1])
        (by rw [hreg4, hfr3 .x26 (by decide), hfr2 .x26 (by decide), hs10_1])
        (fun c r => by rw [getMem_of_mem_eq hm41]; exact hB1 c r)
        (fun r => by rw [getMem_of_mem_eq hm41]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hs4f, hs5f, hs7f, hs8f, hs9f, hs10f, hBf, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, ((hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        hs0f, hs1f, hs2f, hs4f, hs5f, hs7f, hs8f, hs9f, hs10f, hBf, hBestf, le_trans hblef hble1,
        fun z1' h1 h2 hnz => by
          by_cases heq : z1' = z1
          · subst heq; exact le_trans hblef (hcand1 hnz)
          · exact hcandf z1' (by omega) h2 hnz,
        hnef, hlatf, hpadf, (hmo1.trans (memEqOutside_of_mem_eq hm41)).trans hmof⟩

/-- Middle `z2` loop (`235 -> 292`, `2553 * rem` cycles). -/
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
      s.pc = pcOf 236 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 → s.getReg .x21 = BitVec.ofInt 64 z2 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) →
      BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (2553 * rem) ∧
        s'.pc = pcOf 293 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        s'.getReg .x20 = BitVec.ofInt 64 z3 ∧
        s'.getReg .x23 = BitVec.ofInt 64 (normSq4 best') ∧
        s'.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) ∧
        s'.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) ∧
        s'.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) ∧
        BasisInMem s' s0 B ∧ BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z2' z1' : Int, z2 ≤ z2' → z2' ≤ (if 3 ≤ k then 5 else 0) → -7 ≤ z1' → z1' ≤ 7 →
          (z1' ≠ 0 ∨ z2' ≠ 0 ∨ z3 ≠ 0) → normSq4 best' ≤ normSq4 (svpCand B z1' z2' z3)) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 128) (s0 + 192) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z2 hzr _ hz2_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs5 hs7 hs8 hs9 hs10 hB hBest
    rcases step_addi (regions := regions) (Prog.f_236 s hpc) hpc with ⟨s0a, hr0a, hpc0a, hm0a, hrd0a, hfr0a⟩
    have hs6_0a : s0a.getReg .x22 = BitVec.ofInt 64 (-7) := by rw [hrd0a (by decide), getReg_x0]; decide
    rcases svp_z1_loop hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo hz3_hi hz2_lo (by split_ifs at hzr ⊢ <;> omega)
      15 (-7) (by decide) (by decide) le_rfl hble hne hlat_b hpad_b hpc0a
      (by rw [hfr0a .x8 (by decide), hs0]) (by rw [hfr0a .x9 (by decide), hs1])
      (by rw [hfr0a .x18 (by decide), hs2]) (by rw [hfr0a .x20 (by decide), hs4])
      (by rw [hfr0a .x21 (by decide), hs5]) hs6_0a
      (by rw [hfr0a .x23 (by decide), hs7]) (by rw [hfr0a .x24 (by decide), hs8])
      (by rw [hfr0a .x25 (by decide), hs9]) (by rw [hfr0a .x26 (by decide), hs10])
      (fun c r => by rw [getMem_of_mem_eq hm0a]; exact hB c r)
      (fun r => by rw [getMem_of_mem_eq hm0a]; exact hBest r)
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs5_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    rcases step_addi (regions := regions) (Prog.f_291 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hs5_2 : s2.getReg .x21 = BitVec.ofInt 64 (z2 + 1) := by rw [hrd2 (by decide), hs5_1, bv64_ofInt_add_one]
    have hs10_2 : s2.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) := by rw [hfr2 .x26 (by decide), hs10_1]
    cases rr with
    | zero =>
      have hlt : BitVec.slt (s2.getReg .x26) (s2.getReg .x21) = true := by
        rw [hs10_2, hs5_2, bv64_slt_ofInt_iff _ (z2 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by split_ifs at hz2_lo <;> omega) (by split_ifs at hzr <;> omega)]
        simp [show (if 3 ≤ k then (5 : Int) else 0) < z2 + 1 by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_false (regions := regions) (Prog.f_292 s2 hpc2) hpc2 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf1 : sf.mem = s1.mem := hmf.trans hm2
      refine ⟨sf, b1, (hr0a.thenDo hr1 |>.thenDo hr2 |>.thenDo hrf).mono (by decide), hpcf,
        by rw [hregf, hfr2 .x8 (by decide), hs0_1], by rw [hregf, hfr2 .x9 (by decide), hs1_1],
        by rw [hregf, hfr2 .x18 (by decide), hs2_1], by rw [hregf, hfr2 .x20 (by decide), hs4_1],
        by rw [hregf, hfr2 .x23 (by decide), hs7_1], by rw [hregf, hfr2 .x24 (by decide), hs8_1],
        by rw [hregf, hfr2 .x25 (by decide), hs9_1], by rw [hregf, hs10_2],
        fun c r => by rw [getMem_of_mem_eq hmf1]; exact hB1 c r,
        fun r => by rw [getMem_of_mem_eq hmf1]; exact hBest1 r,
        hble1, fun z2' z1' h1 h2 h3 h4 hnz => by
          have : z2' = z2 := by split_ifs at hzr h2 <;> omega
          subst this; exact hcand1 z1' h3 h4 hnz,
        hne1, hlat1, hpad1, ((memEqOutside_of_mem_eq hm0a).trans hmo1).trans (memEqOutside_of_mem_eq hmf1)⟩
    | succ rr' =>
      have hge : BitVec.slt (s2.getReg .x26) (s2.getReg .x21) = false := by
        rw [hs10_2, hs5_2, bv64_slt_ofInt_iff _ (z2 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by split_ifs at hz2_lo <;> omega) (by split_ifs at hzr <;> omega)]
        simp [show ¬((if 3 ≤ k then (5 : Int) else 0) < z2 + 1) by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_true (regions := regions) (target := 236) (Prog.f_292 s2 hpc2) hpc2 hge (by decide)
        with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hm31 : s3.mem = s1.mem := hm3.trans hm2
      rcases ih (z2 + 1) (by omega) (by omega) (by split_ifs at hz2_lo ⊢ <;> omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc3
        (by rw [hreg3, hfr2 .x8 (by decide), hs0_1]) (by rw [hreg3, hfr2 .x9 (by decide), hs1_1])
        (by rw [hreg3, hfr2 .x18 (by decide), hs2_1]) (by rw [hreg3, hfr2 .x20 (by decide), hs4_1])
        (by rw [hreg3, hs5_2])
        (by rw [hreg3, hfr2 .x23 (by decide), hs7_1]) (by rw [hreg3, hfr2 .x24 (by decide), hs8_1])
        (by rw [hreg3, hfr2 .x25 (by decide), hs9_1]) (by rw [hreg3, hs10_2])
        (fun c r => by rw [getMem_of_mem_eq hm31]; exact hB1 c r)
        (fun r => by rw [getMem_of_mem_eq hm31]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hs4f, hs7f, hs8f, hs9f, hs10f, hBf, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, ((hr0a.thenDo hr1 |>.thenDo hr2 |>.thenDo hr3).thenDo hrf).mono (Nat.le_of_eq (by ring)), hpcf,
        hs0f, hs1f, hs2f, hs4f, hs7f, hs8f, hs9f, hs10f, hBf, hBestf, le_trans hblef hble1,
        fun z2' z1' h1 h2 h3 h4 hnz => by
          by_cases heq : z2' = z2
          · subst heq; exact le_trans hblef (hcand1 z1' h3 h4 hnz)
          · exact hcandf z2' z1' (by omega) h2 h3 h4 hnz,
        hnef, hlatf, hpadf, (((memEqOutside_of_mem_eq hm0a).trans hmo1).trans (memEqOutside_of_mem_eq hm31)).trans hmof⟩

/-- Outer `z3` loop (`234 -> 294`, `28086 * rem` cycles). -/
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
      s.pc = pcOf 235 →
      s.getReg .x8 = BitVec.ofNat 64 s0 → s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 outBase →
      s.getReg .x20 = BitVec.ofInt 64 z3 →
      s.getReg .x23 = BitVec.ofInt 64 (normSq4 best) →
      s.getReg .x24 = BitVec.ofInt 64 (normSq4 (B 0)) →
      s.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) →
      s.getReg .x26 = BitVec.ofInt 64 (if 3 ≤ k then 5 else 0) →
      BasisInMem s s0 B → BestInMem s s0 best →
      ∃ s' best', RunsWithin regions Prog.image s s' (28086 * rem) ∧
        s'.pc = pcOf 295 ∧
        s'.getReg .x8 = BitVec.ofNat 64 s0 ∧ s'.getReg .x9 = BitVec.ofNat 64 k ∧
        s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
        BestInMem s' s0 best' ∧
        normSq4 best' ≤ normSq4 best ∧
        (∀ z3' z2' z1' : Int, z3 ≤ z3' → z3' ≤ (if k = 4 then 7 else 0) →
          -(if 3 ≤ k then 5 else 0) ≤ z2' → z2' ≤ (if 3 ≤ k then 5 else 0) →
          -7 ≤ z1' → z1' ≤ 7 → (z1' ≠ 0 ∨ z2' ≠ 0 ∨ z3' ≠ 0) →
          normSq4 best' ≤ normSq4 (svpCand B z1' z2' z3')) ∧
        best' ≠ 0 ∧ InLattice basis (extractVec hk4 best') ∧ (∀ r : Fin 4, k ≤ r.val → best' r = 0) ∧
        MemEqOutside s s' (s0 + 128) (s0 + 192) := by
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rr ih =>
    intro s best z3 hzr _ hz3_lo hble hne hlat_b hpad_b hpc hs0 hs1 hs2 hs4 hs7 hs8 hs9 hs10 hB hBest
    rcases step_sub (regions := regions) (Prog.f_235 s hpc) hpc with ⟨s0a, hr0a, hpc0a, hm0a, hrd0a, hfr0a⟩
    have hs5_0a : s0a.getReg .x21 = BitVec.ofInt 64 (-(if 3 ≤ k then 5 else 0)) := by
      rw [hrd0a (by decide), getReg_x0, hs10, bv64_ofInt_neg]
    rcases svp_z2_loop hlay hk2 hk4 hlat hpad hzero hdet hBnorm hz3_lo (by split_ifs at hzr ⊢ <;> omega)
      (if 3 ≤ k then 11 else 1) (-(if 3 ≤ k then 5 else 0)) (by split_ifs <;> decide) (by split_ifs <;> decide) le_rfl
      hble hne hlat_b hpad_b hpc0a
      (by rw [hfr0a .x8 (by decide), hs0]) (by rw [hfr0a .x9 (by decide), hs1])
      (by rw [hfr0a .x18 (by decide), hs2]) (by rw [hfr0a .x20 (by decide), hs4]) hs5_0a
      (by rw [hfr0a .x23 (by decide), hs7]) (by rw [hfr0a .x24 (by decide), hs8])
      (by rw [hfr0a .x25 (by decide), hs9]) (by rw [hfr0a .x26 (by decide), hs10])
      (fun c r => by rw [getMem_of_mem_eq hm0a]; exact hB c r)
      (fun r => by rw [getMem_of_mem_eq hm0a]; exact hBest r)
      with ⟨s1, b1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs4_1, hs7_1, hs8_1, hs9_1, hs10_1,
            hB1, hBest1, hble1, hcand1, hne1, hlat1, hpad1, hmo1⟩
    rcases step_addi (regions := regions) (Prog.f_293 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
    have hs4_2 : s2.getReg .x20 = BitVec.ofInt 64 (z3 + 1) := by rw [hrd2 (by decide), hs4_1, bv64_ofInt_add_one]
    have hs9_2 : s2.getReg .x25 = BitVec.ofInt 64 (if k = 4 then 7 else 0) := by rw [hfr2 .x25 (by decide), hs9_1]
    cases rr with
    | zero =>
      have hlt : BitVec.slt (s2.getReg .x25) (s2.getReg .x20) = true := by
        rw [hs9_2, hs4_2, bv64_slt_ofInt_iff _ (z3 + 1) (by split_ifs <;> decide) (by split_ifs <;> decide)
            (by omega) (by split_ifs at hzr <;> omega)]
        simp [show (if k = 4 then (7 : Int) else 0) < z3 + 1 by split_ifs at hzr ⊢ <;> omega]
      rcases step_bge_false (regions := regions) (Prog.f_294 s2 hpc2) hpc2 hlt with ⟨sf, hrf, hpcf, hmf, hregf⟩
      have hmf1 : sf.mem = s1.mem := hmf.trans hm2
      refine ⟨sf, b1, (hr0a.thenDo hr1 |>.thenDo hr2 |>.thenDo hrf).mono (by split_ifs <;> decide), hpcf,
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
      rcases step_bge_true (regions := regions) (target := 235) (Prog.f_294 s2 hpc2) hpc2 hge (by decide)
        with ⟨s3, hr3, hpc3, hm3, hreg3⟩
      have hm31 : s3.mem = s1.mem := hm3.trans hm2
      rcases ih (z3 + 1) (by omega) (by omega) (by omega) (le_trans hble1 hble) hne1 hlat1 hpad1 hpc3
        (by rw [hreg3, hfr2 .x8 (by decide), hs0_1]) (by rw [hreg3, hfr2 .x9 (by decide), hs1_1])
        (by rw [hreg3, hfr2 .x18 (by decide), hs2_1]) (by rw [hreg3, hs4_2])
        (by rw [hreg3, hfr2 .x23 (by decide), hs7_1]) (by rw [hreg3, hfr2 .x24 (by decide), hs8_1])
        (by rw [hreg3, hs9_2]) (by rw [hreg3, hfr2 .x26 (by decide), hs10_1])
        (fun c r => by rw [getMem_of_mem_eq hm31]; exact hB1 c r)
        (fun r => by rw [getMem_of_mem_eq hm31]; exact hBest1 r)
        with ⟨sf, bf, hrf, hpcf, hs0f, hs1f, hs2f, hBestf, hblef, hcandf, hnef, hlatf, hpadf, hmof⟩
      refine ⟨sf, bf, ((hr0a.thenDo hr1 |>.thenDo hr2 |>.thenDo hr3).thenDo hrf).mono (by split_ifs <;> omega), hpcf,
        hs0f, hs1f, hs2f, hBestf, le_trans hblef hble1,
        fun z3' z2' z1' h1 h2 h3 h4 h5 h6 hnz => by
          by_cases heq : z3' = z3
          · subst heq; exact le_trans hblef (hcand1 z2' z1' h3 h4 h5 h6 hnz)
          · exact hcandf z3' z2' z1' (by omega) h2 h3 h4 h5 h6 hnz,
        hnef, hlatf, hpadf, (((memEqOutside_of_mem_eq hm0a).trans hmo1).trans (memEqOutside_of_mem_eq hm31)).trans hmof⟩

/-- Stage 5 full theorem (`212 -> 297`, `≤ 224,740` cycles): returns exact shortest lattice vector in `OFF_BEST`. -/
theorem spec_svp_full {regions : MemoryRegions} {s : State}
    {s0 k outBase : Nat} {basis : Matrix (Fin k) (Fin k) Int} {B : Mat4}
    (hlay : ValidScratch regions s0) (hk2 : 2 ≤ k) (hk4 : k ≤ 4)
    (hlat : ColumnsInLattice hk4 basis B) (hpad : RowPadded k B)
    (hzero : ∀ c : Fin 4, k ≤ c.val → ∀ r, B c r = 0)
    (hdet : (extractBasis hk4 B).det ^ 2 = basis.det ^ 2) (hbdet : basis.det ≠ 0)
    (hlll : IsLLLPrefixHalf k B)
    (hBnorm : ∀ c : Fin 4, c.val < k → normSq4 (B c) ≤ 2 ^ 37)
    (hpc : s.pc = pcOf 213)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 s0) (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hB : BasisInMem s s0 B) :
    ∃ s' best, RunsWithin regions Prog.image s s' 224740 ∧
      s'.pc = pcOf 298 ∧
      s'.getReg .x5 = BitVec.ofNat 64 (s0 + 128) ∧
      s'.getReg .x9 = BitVec.ofNat 64 k ∧
      s'.getReg .x18 = BitVec.ofNat 64 outBase ∧
      BestInMem s' s0 best ∧
      normSq4 best ≤ 2 ^ 37 ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN basis (extractVec hk4 best) ∧
      MemEqOutside s s' (s0 + 128) (s0 + 192) := by
  have hdet_ne : (extractBasis hk4 B).det ≠ 0 := by intro h; rw [h] at hdet; exact hbdet (by nlinarith)
  have hd0_pos : 0 < normSq4 (B 0) := barD_pos (by omega) hk4 B hpad hdet_ne 1 (by omega)
  have hB0_ne : B 0 ≠ 0 := fun h => by rw [h] at hd0_pos; simp [normSq4, dot4] at hd0_pos
  have hB0_lat : InLattice basis (extractVec hk4 (B 0)) := hlat ⟨0, by omega⟩
  have hB0_pad : ∀ r : Fin 4, k ≤ r.val → B 0 r = 0 := fun r hr => hpad 0 r (by omega) hr
  rcases spec_svp_init hlay hk2 hk4 hpc hs0 hs1 hs2 hB
    with ⟨s1, hr1, hpc1, hs0_1, hs1_1, hs2_1, hs7_1, hs8_1, hs9_1, hs10_1, hB1, hBest1, hmo1⟩
  rcases step_addi (regions := regions) (Prog.f_234 s1 hpc1) hpc1 with ⟨s2, hr2, hpc2, hm2, hrd2, hfr2⟩
  have hs4_2 : s2.getReg .x20 = BitVec.ofInt 64 0 := by rw [hrd2 (by decide), getReg_x0]; rfl
  rcases svp_z3_loop hlay hk2 hk4 hlat hpad hzero hdet_ne hBnorm (if k = 4 then 8 else 1)
    0 (by split_ifs <;> decide) (by split_ifs <;> decide) le_rfl le_rfl hB0_ne hB0_lat hB0_pad hpc2
    (by rw [hfr2 .x8 (by decide), hs0_1]) (by rw [hfr2 .x9 (by decide), hs1_1])
    (by rw [hfr2 .x18 (by decide), hs2_1]) hs4_2
    (by rw [hfr2 .x23 (by decide), hs7_1]) (by rw [hfr2 .x24 (by decide), hs8_1])
    (by rw [hfr2 .x25 (by decide), hs9_1]) (by rw [hfr2 .x26 (by decide), hs10_1])
    (fun c r => by rw [getMem_of_mem_eq hm2]; exact hB1 c r)
    (fun r => by rw [getMem_of_mem_eq hm2]; exact hBest1 r)
    with ⟨s3, best, hr3, hpc3, hs0_3, hs1_3, hs2_3, hBest3, hble3, henum, hne3, hlat3, hpad3, hmo3⟩
  rcases step_addi (regions := regions) (Prog.f_295 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  have ht0_4 : s4.getReg .x5 = BitVec.ofNat 64 (s0 + 128) := by rw [hrd4 (by decide), hs0_3, bv64_add_off s0 128 _ rfl]
  rcases step_jal (regions := regions) (target := 298) (Prog.f_296 s4 hpc4) hpc4 (by decide)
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
  exact ⟨sf, best, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hrf).mono (by split_ifs <;> decide),
    hpcf, by rw [hfrf .x5 (by decide), ht0_4], by rw [hfrf .x9 (by decide), hfr4 .x9 (by decide), hs1_3],
    by rw [hfrf .x18 (by decide), hfr4 .x18 (by decide), hs2_3],
    fun r => by rw [getMem_of_mem_eq hmf3]; exact hBest3 r,
    le_trans hble3 (hBnorm 0 (by omega)), hshort,
    ((hmo1.widen le_rfl (by omega)).trans ((memEqOutside_of_mem_eq hm2).trans hmo3)).trans (memEqOutside_of_mem_eq hmf3)⟩

/-! ## Stage 6: Output Copy Loop & HALT (`298..307`) -/

private theorem out_copy_loop {regions : MemoryRegions} {s0 srcPtr outBase k : Nat} {v : Vec4}
    (hlay : ValidScratch regions s0) (hsrc_slot : ScratchSlot regions srcPtr)
    (hout_base : regions.output.1 = outBase) (hout_al : outBase % 8 = 0) (hout_sz : 8 * k ≤ regions.output.2)
    (hdisj : outBase + 8 * k ≤ s0) (hk4 : k ≤ 4) (rem : Nat) :
    ∀ {s : State} (i : Nat),
      i + rem = k → 1 ≤ rem →
      s.pc = pcOf 299 →
      s.getReg .x5 = BitVec.ofNat 64 (srcPtr + 8 * i) →
      s.getReg .x6 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x18 = BitVec.ofNat 64 (outBase + 8 * i) →
      (∀ r : Fin 4, r.val < k → s.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r)) →
      ∃ s', RunsWithin regions Prog.image s s' (6 * rem) ∧
        s'.pc = pcOf 305 ∧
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
    rcases step_ld (Prog.f_299 s hpc) hpc (by rw [ht0, bv64_add_zero]; exact hsrc_acc.1)
      (by rw [ht0, bv64_add_zero]; exact hsrc_acc.2) with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
    have ht2_1 : s1.getReg .x7 = BitVec.ofInt 64 (v ⟨i, by omega⟩) := by
      rw [hrd1 (by decide), ht0, bv64_add_zero]; exact hv ⟨i, by omega⟩ hi_lt
    rcases step_sd (Prog.f_300 s1 hpc1) hpc1 (by rw [hfr1 .x18 (by decide), hs2, bv64_add_zero]; exact hout_acc.1)
      (by rw [hfr1 .x18 (by decide), hs2, bv64_add_zero]; exact hout_acc.2)
      with ⟨s2, hr2, hpc2, hm2_eq, hm2_ne, hreg2⟩
    rw [hfr1 .x18 (by decide), hs2, bv64_add_zero, ht2_1] at hm2_eq
    rw [hfr1 .x18 (by decide), hs2, bv64_add_zero] at hm2_ne
    rcases step_addi (regions := regions) (Prog.f_301 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
    have ht0_3 : s3.getReg .x5 = BitVec.ofNat 64 (srcPtr + 8 * (i + 1)) := by
      rw [hrd3 (by decide), hreg2, hfr1 .x5 (by decide), ht0, bv64_add_off _ 8 _ rfl]; congr 1
    rcases step_addi (regions := regions) (Prog.f_302 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
    have hs2_4 : s4.getReg .x18 = BitVec.ofNat 64 (outBase + 8 * (i + 1)) := by
      rw [hrd4 (by decide), hfr3 .x18 (by decide), hreg2, hfr1 .x18 (by decide), hs2, bv64_add_off _ 8 _ rfl]; congr 1
    rcases step_addi (regions := regions) (Prog.f_303 s4 hpc4) hpc4 with ⟨s5, hr5, hpc5, hm5, hrd5, hfr5⟩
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
      rcases step_blt_false (regions := regions) (Prog.f_304 s5 hpc5) hpc5 hge with ⟨sf, hrf, hpcf, hmf, _⟩
      refine ⟨sf, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4 |>.thenDo hr5 |>.thenDo hrf).mono (by decide), hpcf,
        fun r hr => by
          have hri : r.val = i := by omega
          simp only [MachineState.getMem, hmf, hm5_2, hri]; exact hm2_eq,
        (hmo5.widen le_rfl (by omega)).trans (memEqOutside_of_mem_eq hmf)⟩
    | succ rr' =>
      have hlt_bv : BitVec.slt (s5.getReg .x6) (s5.getReg .x9) = true := by
        rw [ht1_5, hs1_5, bv64_slt_ofNat_iff (i + 1) k (by omega) (by omega)]; simp [show i + 1 < k by omega]
      rcases step_blt_true (regions := regions) (target := 299) (Prog.f_304 s5 hpc5) hpc5 hlt_bv (by decide)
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
    (hpc : s.pc = pcOf 298)
    (ht0 : s.getReg .x5 = BitVec.ofNat 64 srcPtr)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 k)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 outBase)
    (hv : ∀ r : Fin 4, r.val < k → s.getMem (BitVec.ofNat 64 (srcPtr + 8 * r.val)) = BitVec.ofInt 64 (v r)) :
    ∃ s', RunsWithin regions Prog.image s s' 27 ∧
      s'.pc = pcOf 307 ∧
      s'.getReg .x5 = 1#64 ∧
      s'.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, s'.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) := by
  rcases step_addi (regions := regions) (Prog.f_298 s hpc) hpc with ⟨s1, hr1, hpc1, hm1, hrd1, hfr1⟩
  have ht1_1 : s1.getReg .x6 = BitVec.ofNat 64 0 := by rw [hrd1 (by decide), getReg_x0]; rfl
  rcases out_copy_loop hlay hsrc_slot hout_base hout_al hout_sz hdisj hk4 k 0 (by omega) hk1 hpc1
    (by rw [hfr1 .x5 (by decide), ht0]; simp) ht1_1 (by rw [hfr1 .x9 (by decide), hs1])
    (by rw [hfr1 .x18 (by decide), hs2]; simp) (fun r hr => by rw [getMem_of_mem_eq hm1]; exact hv r hr)
    with ⟨s2, hr2, hpc2, hout2, _⟩
  rcases step_addi (regions := regions) (Prog.f_305 s2 hpc2) hpc2 with ⟨s3, hr3, hpc3, hm3, hrd3, hfr3⟩
  have ht0_3 : s3.getReg .x5 = 1#64 := by rw [hrd3 (by decide), getReg_x0]; rfl
  rcases step_addi (regions := regions) (Prog.f_306 s3 hpc3) hpc3 with ⟨s4, hr4, hpc4, hm4, hrd4, hfr4⟩
  exact ⟨s4, (hr1.thenDo hr2 |>.thenDo hr3 |>.thenDo hr4).mono (by omega), hpc4,
    by rw [hfr4 .x5 (by decide), ht0_3], by rw [hrd4 (by decide), getReg_x0]; rfl,
    fun r => by rw [getMem_of_mem_eq (hm4.trans hm3)]; exact hout2 r (Nat.zero_le _)⟩

/-! ## End-to-End Deterministic Solver Theorem (`W = 13293325`, `S = 22016`, `γ = GAMMA_NUM/GAMMA_DEN`) -/

def SPACE_BOUND : Nat := 22016
def CYCLE_BOUND : Nat := 13293325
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
  have hbyte : Prog.image.byteSize = 1808 := by rw [Prog.image_byteSize]; rfl
  have hkk : k * k ≤ 16 := by nlinarith
  have hreg_eq : regs =
      { input := (DIMENSION_INPUT_BASE, 8 * (1 + k * k))
        output := (DIMENSION_INPUT_BASE + 8 * (1 + k * k), 8 * k)
        scratch := (DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * k,
          (SPACE_BOUND - (33 * 64 + 8 * (1808 + 8 * (1 + k * k) + 8 * k))) / 8) } := by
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
    rw [hto, hdb, if_neg (by change ¬(DIMENSION_INPUT_BASE ≤ s0 + off ∧ s0 + off < outBase); rw [hs0_eq, hout_eq]; omega),
        if_neg (by change ¬(MEMORY_BYTES ≤ s0 + off); rw [hs0_eq]; unfold DIMENSION_INPUT_BASE MEMORY_BYTES Prog.SCRATCH_BYTES at *; omega)]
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
      s_fin.pc = pcOf 307 ∧ s_fin.getReg .x5 = 1#64 ∧ s_fin.getReg .x10 = 0#64 ∧
      (∀ r : Fin k, s_fin.getMem (BitVec.ofNat 64 (outBase + 8 * r.val)) = BitVec.ofInt 64 (v ⟨r.val, by omega⟩)) ∧
      normSq4 v ≤ 2 ^ 37 ∧
      HermiteShortVector OUT_GAMMA_NUM OUT_GAMMA_DEN basis (extractVec hk4 v) := by
    by_cases hk1 : k = 1
    · rcases hload_cases.1 hk1 with ⟨s_load, hr_load, hpc_l, hs0_l, hs1_l, hs2_l, hB_l, _⟩
      rcases step_addi (regions := regs) (Prog.f_297 s_load hpc_l) hpc_l with ⟨s_p, hr_p, hpc_p, hm_p, hrd_p, hfr_p⟩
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
