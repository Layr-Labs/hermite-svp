import RiscvCandidate.NQDMath
import RiscvCandidate.AxpyCode

/-!
Machine segments of the probe-free nearest-quotient block (image words 4641..4721). The block
reads the limbs of `|a|` from the coefficient slot `T` directly (the probe at 2194 has zeroed the
two words above its length), forms the top window of `2|a|` with the shift `s + 1`, and corrects
the `DIVU` estimate with the signed carry chain `NQMath.chainD`.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Header: top words and the `L < 2` mask (4642..4656) -/

def nqdHeadInstructions : List Instr :=
  [.SLLI .x5 .x4 3, .ADD .x6 .x5 .x11, .ADD .x7 .x5 .x10, .LD .x8 .x6 8, .LD .x9 .x6 0, .LD .x12 .x7 16,
   .LD .x13 .x7 8, .LD .x14 .x7 0, .SLTIU .x15 .x4 2, .ADDI .x15 .x15 (BitVec.ofInt 12 (-1)),
   .AND .x9 .x9 .x15, .AND .x14 .x14 .x15, .SLLI .x12 .x12 32, .ADD .x12 .x12 .x13, .ADDI .x5 .x0 0]
def nqdHeadEnd (state : State) : State := nqdHeadInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem nqdHeadEnd_fields (state : State) (T index L dtop d1 aL a1 a2 : Nat) (hT : T < 288) (hi : index ≤ 8)
    (hL : 8 * L + 16 < 4096)
    (hd1 : d1 < 2 ^ 32) (haL : aL < 2 ^ 32) (ha1 : a1 < 2 ^ 32) (ha2 : a2 < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4642))
    (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot (192 + index))
    (mdtop : state.getMem (wordAddress (workSlot (192 + index)) (8 * L + 8)) = BitVec.ofNat 64 dtop)
    (md1 : 2 ≤ L → state.getMem (wordAddress (workSlot (192 + index)) (8 * L + 0)) = BitVec.ofNat 64 d1)
    (maL : state.getMem (wordAddress (workSlot T) (8 * L + 16)) = BitVec.ofNat 64 aL)
    (ma1 : state.getMem (wordAddress (workSlot T) (8 * L + 8)) = BitVec.ofNat 64 a1)
    (ma2 : 2 ≤ L → state.getMem (wordAddress (workSlot T) (8 * L + 0)) = BitVec.ofNat 64 a2) :
    (nqdHeadEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4657) ∧
    (nqdHeadEnd state).getReg .x8 = BitVec.ofNat 64 dtop ∧
    (nqdHeadEnd state).getReg .x9 = BitVec.ofNat 64 (if 2 ≤ L then d1 else 0) ∧
    (nqdHeadEnd state).getReg .x14 = BitVec.ofNat 64 (if 2 ≤ L then a2 else 0) ∧
    (nqdHeadEnd state).getReg .x12 = BitVec.ofNat 64 (aL * 2 ^ 32 + a1) ∧
    (nqdHeadEnd state).getReg .x5 = BitVec.ofNat 64 0 ∧
    (∀ address, (nqdHeadEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (nqdHeadEnd state).getReg reg = state.getReg reg) := by
  have A8 := addr8 (192 + index) L 8 (by omega) (by omega)
  have A0 := addr8 (192 + index) L 0 (by omega) (by omega)
  have B16 := addr8 T L 16 hT (by omega)
  have B8 := addr8 T L 8 hT (by omega)
  have B0 := addr8 T L 0 hT (by omega)
  have m1 := mask1_eq L (by omega)
  simp only [nqdHeadEnd, nqdHeadInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, reg_zero,
    shl3, r4, r10, r11, A8, A0, B16, B8, B0, m1, and_ite]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rfl
  · exact mdtop
  · by_cases h : L < 2
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega), md1 (by omega)]
  · by_cases h : L < 2
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega), ma2 (by omega)]
  · rw [ma1, maL]; exact hi_lo _ _ haL ha1
  · first | trivial | rfl
  · first | trivial | rfl
  · intro reg h5 h6 h7 h8 h9 h12 h13 h14 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_nqdHead (state : State) (T index L : Nat) (hT : T < 288) (hi : index ≤ 8) (hL : 8 * L + 16 < 4088)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4642))
    (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot (192 + index)) :
    Runs Program.image state (nqdHeadEnd state) 15 15 := by
  have A8 := addr8 (192 + index) L 8 (by omega) (by omega)
  have A0 := addr8 (192 + index) L 0 (by omega) (by omega)
  have B16 := addr8 T L 16 hT (by omega)
  have B8 := addr8 T L 8 hT (by omega)
  have B0 := addr8 T L 0 hT (by omega)
  have h := run_pathPriced nqdHeadInstructions
    [4642,4643,4644,4645,4646,4647,4648,4649,4650,4651,4652,4653,4654,4655,4656] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqdHeadInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl
      · rfl
      · refine load_valid _ _ _ _ (192 + index) (8 * L + 8) (by omega) (by omega) (by omega) ?_
        simp only [nqdHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext8', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact A8
      · refine load_valid _ _ _ _ (192 + index) (8 * L + 0) (by omega) (by omega) (by omega) ?_
        simp only [nqdHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext0', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact A0
      · refine load_valid _ _ _ _ T (8 * L + 16) hT (by omega) (by omega) ?_
        simp only [nqdHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext16', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact B16
      · refine load_valid _ _ _ _ T (8 * L + 8) hT (by omega) (by omega) ?_
        simp only [nqdHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext8', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact B8
      · refine load_valid _ _ _ _ T (8 * L + 0) hT (by omega) (by omega) ?_
        simp only [nqdHeadInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, ext0', shl3, r4, r10, r11, List.getElem_cons_succ,
          List.getElem_cons_zero, Fin.isValue]
        exact B0
      all_goals rfl)
  exact h

/-! ### Leading-zero count (4657..4676, four stages) -/

def nqdStagesInstructions : List Instr :=
  nqStage 16 4 ++ nqStage 24 3 ++ nqStage 28 2 ++ nqStage 30 1
def nqdStagesEnd (state : State) : State := nqdStagesInstructions.foldl execInstrBr state

theorem nqdStages_fields (state : State) (v : Nat) (hv : v < 2 ^ 32)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4657))
    (r8 : state.getReg .x8 = BitVec.ofNat 64 v) (r5 : state.getReg .x5 = BitVec.ofNat 64 0) :
    (nqdStagesEnd state).getReg .x8 = BitVec.ofNat 64 (NQMath.clzAll v).1 ∧
    (nqdStagesEnd state).getReg .x5 = BitVec.ofNat 64 (NQMath.clzAll v).2 ∧
    (nqdStagesEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4677) ∧
    (∀ address, (nqdStagesEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x13 → (nqdStagesEnd state).getReg reg = state.getReg reg) := by
  unfold nqdStagesEnd nqdStagesInstructions
  simp only [List.foldl_append]
  obtain ⟨a1, b1, c1, d1, e1⟩ := nqStage_fields state 16 4 16 v 0 4657 rfl (by norm_num) rfl hv (by norm_num)
    (by norm_num) pc r8 r5
  set s1 := (nqStage 16 4).foldl execInstrBr state
  have l1 := clzStep_lt 16 v 0 (by norm_num) hv
  set p1 := NQMath.clzStep 16 (v, 0)
  obtain ⟨a2, b2, c2, d2, e2⟩ := nqStage_fields s1 24 3 8 p1.1 p1.2 4662 rfl (by norm_num) rfl l1.1 (by omega)
    (by norm_num) c1 a1 b1
  set s2 := (nqStage 24 3).foldl execInstrBr s1
  have l2 := clzStep_lt 8 p1.1 p1.2 (by norm_num) l1.1
  set p2 := NQMath.clzStep 8 (p1.1, p1.2)
  obtain ⟨a3, b3, c3, d3, e3⟩ := nqStage_fields s2 28 2 4 p2.1 p2.2 4667 rfl (by norm_num) rfl l2.1 (by omega)
    (by norm_num) c2 a2 b2
  set s3 := (nqStage 28 2).foldl execInstrBr s2
  have l3 := clzStep_lt 4 p2.1 p2.2 (by norm_num) l2.1
  set p3 := NQMath.clzStep 4 (p2.1, p2.2)
  obtain ⟨a4, b4, c4, d4, e4⟩ := nqStage_fields s3 30 1 2 p3.1 p3.2 4672 rfl (by norm_num) rfl l3.1 (by omega)
    (by norm_num) c3 a3 b3
  refine ⟨a4, b4, c4, ?_, ?_⟩
  · intro address; rw [d4, d3, d2, d1]
  · intro reg h5 h8 h13
    rw [e4 reg h5 h8 h13, e3 reg h5 h8 h13, e2 reg h5 h8 h13, e1 reg h5 h8 h13]

theorem run_nqdStages (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4657)) :
    Runs Program.image state (nqdStagesEnd state) 20 20 := by
  apply run_path nqdStagesInstructions
    [4657,4658,4659,4660,4661,4662,4663,4664,4665,4666,4667,4668,4669,4670,4671,4672,4673,4674,4675,4676]
    state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [nqdStagesInstructions, nqStage, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Normalization, estimate and loop setup (4677..4695) -/

def nqdTInstructions : List Instr :=
  [.ADDI .x13 .x0 32, .SUB .x13 .x13 .x5, .SRL .x9 .x9 .x13, .ADD .x8 .x8 .x9, .ADDI .x5 .x5 1,
   .ADDI .x13 .x13 (BitVec.ofInt 12 (-1)), .SLL .x12 .x12 .x5, .SRL .x14 .x14 .x13, .ADD .x12 .x12 .x14,
   .DIVU .x12 .x12 .x8]
def nqdTEnd (state : State) : State := nqdTInstructions.foldl execInstrBr state

def nqdSInstructions : List Instr :=
  [.LD .x15 .x10 0, .ADDI .x5 .x15 0, .ADDI .x6 .x10 16, .ADDI .x7 .x11 16,
   .SLLI .x9 .x4 3, .ADD .x9 .x9 .x6, .SUB .x13 .x0 .x15,
   .ADDI .x1 .x0 (BitVec.ofInt 12 (-1)), .SRLI .x1 .x1 32]
def nqdSEnd (state : State) : State := nqdSInstructions.foldl execInstrBr state

theorem add1_ofNat (s : Nat) : BitVec.ofNat 64 s + signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (s + 1) := by
  rw [ext1', show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]

theorem neg_ofNat (n : Nat) : 0#64 - BitVec.ofNat 64 n = BitVec.ofInt 64 (-(n : ℤ)) := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]; simp

theorem dec_allOnes (s : Nat) (hs : s < 32) :
    BitVec.ofNat 64 (32 - s) + BitVec.allOnes 64 = BitVec.ofNat 64 (32 - (s + 1)) := by
  interval_cases s <;> rfl

set_option maxRecDepth 100000 in
theorem nqdTEnd_fields (state : State) (V s d W a : Nat)
    (hV : 2 ^ 30 ≤ V) (hV' : V < 2 ^ 32) (hs : s < 32) (hd : d < 2 ^ 32) (ha : a < 2 ^ 32)
    (hW : W * 2 ^ (s + 1) < 2 ^ 64) (hN : W * 2 ^ (s + 1) + a / 2 ^ (32 - (s + 1)) < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4677))
    (r8 : state.getReg .x8 = BitVec.ofNat 64 V) (r5 : state.getReg .x5 = BitVec.ofNat 64 s)
    (r9 : state.getReg .x9 = BitVec.ofNat 64 d) (r12 : state.getReg .x12 = BitVec.ofNat 64 W)
    (r14 : state.getReg .x14 = BitVec.ofNat 64 a) :
    (nqdTEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4687) ∧
    (nqdTEnd state).getReg .x12 =
      BitVec.ofNat 64 ((W * 2 ^ (s + 1) + a / 2 ^ (32 - (s + 1))) / (V + d / 2 ^ (32 - s))) ∧
    (∀ address, (nqdTEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → (nqdTEnd state).getReg reg = state.getReg reg) := by
  have e1 := add1_ofNat s
  have e4 := dec_allOnes s hs
  have e5 : (BitVec.ofNat 64 (32 - (s + 1))).toNat % 64 = 32 - (s + 1) := toNat_mod64 _ (by omega)
  have e6 : (BitVec.ofNat 64 (s + 1)).toNat % 64 = s + 1 := toNat_mod64 _ (by omega)
  have e7 : (BitVec.ofNat 64 (32 - s)).toNat % 64 = 32 - s := toNat_mod64 _ (by omega)
  have u1 : BitVec.ofNat 64 a >>> (32 - (s + 1)) = BitVec.ofNat 64 (a / 2 ^ (32 - (s + 1))) :=
    ushr_ofNat _ _ (by omega)
  have u2 : BitVec.ofNat 64 d >>> (32 - s) = BitVec.ofNat 64 (d / 2 ^ (32 - s)) := ushr_ofNat _ _ (by omega)
  have u3 : BitVec.ofNat 64 W <<< (s + 1) = BitVec.ofNat 64 (W * 2 ^ (s + 1)) := shl_ofNat _ _ hW
  simp only [nqdTEnd, nqdTInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext32, extm1,
    reg_zero, r5, r8, r9, r12, r14, BitVec.add_zero, sub32 s hs]
  simp only [e1, e4, e5, e6, e7, u1, u2, u3, BitVec.ofNat_add_ofNat]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  · rfl
  · have h1 : d / 2 ^ (32 - s) ≤ d := Nat.div_le_self _ _
    have p0 : V ≤ V + d / 2 ^ (32 - s) := Nat.le_add_right _ _
    have p1 : 0 < V + d / 2 ^ (32 - s) := by omega
    have p2 : V + d / 2 ^ (32 - s) < 2 ^ 64 := by omega
    exact divu_ofNat _ _ hN p1 p2
  · first | trivial | rfl
  · intro reg h5 h8 h9 h12 h13 h14; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem nqdSEnd_fields (state : State) (T index L n : Nat) (hT : T < 288) (hi : index ≤ 8)
    (hL : 8 * L + 16 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4687))
    (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot (192 + index))
    (mn : state.getMem (workSlot T) = BitVec.ofNat 64 n) :
    (nqdSEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4696) ∧
    (nqdSEnd state).getReg .x15 = BitVec.ofNat 64 n ∧
    (nqdSEnd state).getReg .x5 = BitVec.ofNat 64 n ∧
    (nqdSEnd state).getReg .x6 = wordAddress (workSlot T) (16 + 8 * 0) ∧
    (nqdSEnd state).getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * 0) ∧
    (nqdSEnd state).getReg .x9 = wordAddress (workSlot T) (16 + 8 * L) ∧
    (nqdSEnd state).getReg .x13 = BitVec.ofInt 64 (-(n : ℤ)) ∧
    (nqdSEnd state).getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
    (∀ address, (nqdSEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 →
      reg ≠ .x13 → reg ≠ .x15 → (nqdSEnd state).getReg reg = state.getReg reg) := by
  simp only [nqdSEnd, nqdSInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext16, extm1,
    reg_zero, shl3, r4, r10, r11, BitVec.add_zero, mask_ofNat, mn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · unfold wordAddress
    generalize workSlot T = X
    bv_omega
  · exact neg_ofNat n
  · first | trivial | rfl | decide
  · first | trivial | rfl
  · intro reg h1 h5 h6 h7 h9 h13 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_nqdT (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4677)) :
    Runs Program.image state (nqdTEnd state) 10 13 := by
  have h := run_pathPriced nqdTInstructions
    [4677,4678,4679,4680,4681,4682,4683,4684,4685,4686] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqdTInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by intro k; fin_cases k <;> rfl)
  exact h

set_option maxRecDepth 100000 in
theorem run_nqdS (state : State) (T : Nat) (hT : T < 288) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4687))
    (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (nqdSEnd state) 9 9 := by
  have h := run_pathPriced nqdSInstructions
    [4687,4688,4689,4690,4691,4692,4693,4694,4695] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqdSInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ T 0 hT (by decide) (by decide) ?_
        simp only [nqdSInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, r10, List.getElem_cons_zero, Fin.isValue]
        unfold wordAddress; simp [ext0']
      all_goals rfl)
  exact h

end HermiteSVP.RiscvCandidate.ExactDiv
