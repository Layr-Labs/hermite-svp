import RiscvCandidate.MulFast2
import RiscvCandidate.MulFast6g
import RiscvCandidate.MulFast6h
import RiscvCandidate.MulFast7
import RiscvCandidate.ProgramFast

/-!
Dispatch for a `mul64` call with an operand above six limbs (image indices 2885..2894 and
3055..3066). Calls with a side above eight limbs or a zero side jump to the general routine at
1628; both sides of seven or eight limbs run the four-word × four-word path at 3330 (`run_ff`).
Otherwise the side of seven or eight limbs is made the right
operand (swapping when it is the left), and a left side of one to four limbs runs the two-word ×
four-word path (`run_df`), five or six limbs the three-word × four-word path (`run_tf`).
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def check9Instructions : List Instr := [.SLTIU .x3 .x13 9, .SLTIU .x4 .x14 9, .AND .x3 .x3 .x4]
def check9End (state : State) : State := check9Instructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem check9End_fields (state : State) (l r : Nat) (hl : l < 2 ^ 64) (hr : r < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2885))
    (r13 : state.getReg .x13 = BitVec.ofNat 64 l) (r14 : state.getReg .x14 = BitVec.ofNat 64 r) :
    (check9End state).pc = BitVec.ofNat 64 (4096 + 4 * 2888) ∧
    ((check9End state).getReg .x3 = 0#64 ↔ ¬ (l < 9 ∧ r < 9)) ∧
    (∀ address, (check9End state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → (check9End state).getReg reg = state.getReg reg) := by
  have e9 : signExtend12 (9 : BitVec 12) = BitVec.ofNat 64 9 := by decide
  simp only [check9End, check9Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r13, r14, e9,
    fult_ofNat _ _ hl (by norm_num : 9 < 2 ^ 64), fult_ofNat _ _ hr (by norm_num : 9 < 2 ^ 64)]
  refine ⟨by bv_omega, ?_, fun _ => trivial, ?_⟩
  · by_cases a : l < 9 <;> by_cases b : r < 9 <;> simp [a, b]
  · intro reg h3 h4; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_check9 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2885)) :
    Runs Program.image state (check9End state) 3 3 := by
  apply run_path check9Instructions [2885, 2886, 2887] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [check9Instructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def sltkEnd (state : State) (rs : Reg) (k : BitVec 12) : State := execInstrBr state (.SLTIU .x3 rs k)

set_option maxRecDepth 100000 in
theorem sltkEnd_fields (state : State) (rs : Reg) (k : BitVec 12) (K L : Nat) (hK : K < 2 ^ 64)
    (hL : L < 2 ^ 64) (ek : signExtend12 k = BitVec.ofNat 64 K)
    (r : state.getReg rs = BitVec.ofNat 64 L) :
    (sltkEnd state rs k).pc = state.pc + 4 ∧
    ((sltkEnd state rs k).getReg .x3 = 0#64 ↔ ¬ L < K) ∧
    (∀ address, (sltkEnd state rs k).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → (sltkEnd state rs k).getReg reg = state.getReg reg) := by
  simp only [sltkEnd, execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg,
    reduceCtorEq, ↓reduceIte, r, ek, fult_ofNat _ _ hL hK]
  refine ⟨by first | trivial | rfl, ?_, fun _ => trivial, ?_⟩
  · by_cases a : L < K <;> simp [a]
  · intro reg h3; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_sltk (state : State) (rs : Reg) (k : BitVec 12) (index : Nat) (hidx : index < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index))
    (decoded : (fastCode (index)).bind decodeInstruction = some (.base (.SLTIU .x3 rs k))) :
    Runs Program.image state (sltkEnd state rs k) 1 1 := by
  apply run_path [.SLTIU .x3 rs k] [index] state rfl
  · intro i; fin_cases i; exact decoded
  · intro i; fin_cases i; simpa using pc
  · intro i; fin_cases i; exact hidx
  · intro i; fin_cases i; rfl
  · intro i; fin_cases i; rfl

set_option maxRecDepth 100000 in
theorem swapEnd_fields6 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3057)) :
    (swapEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3063) ∧
    (swapEnd state).getReg .x11 = state.getReg .x12 ∧ (swapEnd state).getReg .x12 = state.getReg .x11 ∧
    (swapEnd state).getReg .x13 = state.getReg .x14 ∧ (swapEnd state).getReg .x14 = state.getReg .x13 ∧
    (∀ address, (swapEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (swapEnd state).getReg reg = state.getReg reg) := by
  simp only [swapEnd, swapInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, reg_zero, BitVec.add_zero]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg a b c d e; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_swap6 (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3057)) :
    Runs Program.image state (swapEnd state) 6 6 := by
  apply run_path swapInstructions [3057, 3058, 3059, 3060, 3061, 3062] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [swapInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-- Cycles from 2885 to the end of the call, given `S` bounding the general routine plus two. -/
def b8Cycles (l r S : Nat) : Nat :=
  if 9 ≤ l ∨ 9 ≤ r then S + 3
  else if l = 0 ∨ r = 0 then S + 5
  else if 7 ≤ l ∧ 7 ≤ r then 305
  else if l < 7 then (if l < 5 then 193 else 242)
  else (if r < 5 then 201 else 251)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem run_b8 (state t : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (fit : ld.length + rd.length ≤ 256)
    (left : Stores state X ls ld) (right : Stores state Y rs rd)
    (pc0 : t.pc = BitVec.ofNat 64 (4096 + 4 * 2885))
    (x10 : t.getReg .x10 = D) (x11 : t.getReg .x11 = X) (x12 : t.getReg .x12 = Y)
    (x13 : t.getReg .x13 = BitVec.ofNat 64 ld.length) (x14 : t.getReg .x14 = BitVec.ofNat 64 rd.length)
    (mem0 : ∀ address, t.getMem address = state.getMem address)
    (keep0 : ∀ reg, ¬ MulScratch reg → t.getReg reg = state.getReg reg)
    (big7 : ¬ (ld.length < 7 ∧ rd.length < 7)) (S : Nat)
    (slow : ∀ u : State, u.pc = BitVec.ofNat 64 (4096 + 4 * 1628) →
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → u.getReg reg = t.getReg reg) →
      (∀ a, u.getMem a = state.getMem a) →
      ∃ finish steps cycles, Runs Program.image u finish steps cycles ∧
        cycles + 2 ≤ S ∧ MulOut state finish D ls rs ld rd) :
    ∃ finish steps cycles, Runs Program.image t finish steps cycles ∧
      cycles ≤ b8Cycles ld.length rd.length S ∧ MulOut state finish D ls rs ld rd := by
  have hl : ld.length < 2 ^ 64 := by omega
  have hr : rd.length < 2 ^ 64 := by omega
  have f1 := check9End_fields t ld.length rd.length hl hr pc0 x13 x14
  have run1 := run_check9 t pc0
  let s1 := check9End t
  have reg1 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s1.getReg reg = t.getReg reg := f1.2.2.2
  have mem1 : ∀ a, s1.getMem a = state.getMem a := fun a => by rw [f1.2.2.1, mem0]
  have keepR : ∀ u : State, (∀ reg, reg ≠ .x3 → reg ≠ .x4 → u.getReg reg = t.getReg reg) →
      ∀ reg, ¬ MulScratch reg → u.getReg reg = state.getReg reg := by
    intro u hu reg h; have h' := h; simp only [MulScratch, not_or] at h'
    rw [hu reg h'.1 h'.2.1, keep0 reg h]
  -- the jump at 3066 to the general routine
  have gen : ∀ u : State, u.pc = BitVec.ofNat 64 (4096 + 4 * 3066) →
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → u.getReg reg = t.getReg reg) →
      (∀ a, u.getMem a = state.getMem a) →
      ∃ finish steps cycles, Runs Program.image u finish steps cycles ∧
        cycles + 1 ≤ S ∧ MulOut state finish D ls rs ld rd := by
    intro u upc ureg umem
    have runj := run_jal0' u 3066 (BitVec.ofInt 21 (-5752)) upc (by decide) rfl
    obtain ⟨finish, steps, cycles, runs, cyc, res⟩ := slow (execInstrBr u (.JAL .x0 (BitVec.ofInt 21 (-5752))))
      (by rw [jal0_pc', upc]; decide) (fun reg a b => by rw [jal0_regs', ureg reg a b])
      (fun a => by rw [jal0_mem', umem])
    exact ⟨finish, _, _, runj.thenDo runs, by omega, res⟩
  by_cases ovr : ¬ (ld.length < 9 ∧ rd.length < 9)
  · have run2 := run_beq_taken s1 2888 .x3 .x0 712 f1.1 (by decide) rfl
      (by rw [(f1.2.1).2 ovr, reg_zero])
    obtain ⟨finish, steps, cycles, run3, cyc, res⟩ := gen (s1.setPC (s1.pc + signExtend13 712))
      (by show s1.pc + _ = _; rw [f1.1]; decide)
      (fun reg a b => by rw [reg_pc, reg1 reg a b]) (fun a => by rw [mem_pc, mem1])
    refine ⟨finish, _, _, (run1.thenDo run2).thenDo run3, ?_, res⟩
    unfold b8Cycles; rw [if_pos (by omega)]; omega
  have run2 := run_beq_fall s1 2888 .x3 .x0 712 f1.1 (by decide) rfl
    (by rw [reg_zero]; intro e; exact ((f1.2.1).1 e) (by omega))
  let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (2888 + 1)))
  have reg2 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s2.getReg reg = t.getReg reg :=
    fun reg a b => by rw [reg_pc, reg1 reg a b]
  have mem2 : ∀ a, s2.getMem a = state.getMem a := fun a => by rw [mem_pc, mem1]
  by_cases z1 : ld.length = 0
  · have run3 := run_beq_taken s2 2889 .x13 .x0 708 rfl (by decide) rfl
      (by rw [reg2 _ (by decide) (by decide), x13, z1, reg_zero])
    obtain ⟨finish, steps, cycles, run4, cyc, res⟩ := gen (s2.setPC (s2.pc + signExtend13 708))
      (by show (s1.setPC _).pc + _ = _; rw [pc_set]; decide)
      (fun reg a b => by rw [reg_pc, reg2 reg a b]) (fun a => by rw [mem_pc, mem2])
    refine ⟨finish, _, _, ((run1.thenDo run2).thenDo run3).thenDo run4, ?_, res⟩
    unfold b8Cycles; rw [if_neg (by omega), if_pos (by omega)]; omega
  have run3 := run_beq_fall s2 2889 .x13 .x0 708 rfl (by decide) rfl
    (by rw [reg2 _ (by decide) (by decide), x13, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
  let s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (2889 + 1)))
  have reg3 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s3.getReg reg = t.getReg reg :=
    fun reg a b => by rw [reg_pc, reg2 reg a b]
  have mem3 : ∀ a, s3.getMem a = state.getMem a := fun a => by rw [mem_pc, mem2]
  by_cases z2 : rd.length = 0
  · have run4 := run_beq_taken s3 2890 .x14 .x0 704 rfl (by decide) rfl
      (by rw [reg3 _ (by decide) (by decide), x14, z2, reg_zero])
    obtain ⟨finish, steps, cycles, run5, cyc, res⟩ := gen (s3.setPC (s3.pc + signExtend13 704))
      (by show (s2.setPC _).pc + _ = _; rw [pc_set]; decide)
      (fun reg a b => by rw [reg_pc, reg3 reg a b]) (fun a => by rw [mem_pc, mem3])
    refine ⟨finish, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, ?_, res⟩
    unfold b8Cycles; rw [if_neg (by omega), if_pos (by omega)]; omega
  have run4 := run_beq_fall s3 2890 .x14 .x0 704 rfl (by decide) rfl
    (by rw [reg3 _ (by decide) (by decide), x14, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
  let s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (2890 + 1)))
  have reg4 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s4.getReg reg = t.getReg reg :=
    fun reg a b => by rw [reg_pc, reg3 reg a b]
  have mem4 : ∀ a, s4.getMem a = state.getMem a := fun a => by rw [mem_pc, mem3]
  -- left side 7..8?
  have f5 := sltkEnd_fields s4 .x13 7 7 ld.length (by norm_num) hl (by decide)
    (by rw [reg4 _ (by decide) (by decide), x13])
  have run5 := run_sltk s4 .x13 7 2891 (by decide) rfl rfl
  let s5 := sltkEnd s4 .x13 7
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 2892) := by rw [f5.1]; rfl
  have reg5 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s5.getReg reg = t.getReg reg :=
    fun reg a b => by rw [f5.2.2.2 reg a, reg4 reg a b]
  have mem5 : ∀ a, s5.getMem a = state.getMem a := fun a => by rw [f5.2.2.1, mem4]
  by_cases l7 : ¬ ld.length < 7
  · have run6 := run_beq_taken s5 2892 .x3 .x0 652 pc5 (by decide) rfl
      (by rw [(f5.2.1).2 l7, reg_zero])
    let s6 := s5.setPC (s5.pc + signExtend13 652)
    have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 3055) := by show s5.pc + _ = _; rw [pc5]; decide
    have reg6 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s6.getReg reg = t.getReg reg :=
      fun reg a b => by rw [reg_pc, reg5 reg a b]
    have mem6 : ∀ a, s6.getMem a = state.getMem a := fun a => by rw [mem_pc, mem5]
    have f7 := sltkEnd_fields s6 .x14 7 7 rd.length (by norm_num) hr (by decide)
      (by rw [reg6 _ (by decide) (by decide), x14])
    have run7 := run_sltk s6 .x14 7 3055 (by decide) pc6 rfl
    let s7 := sltkEnd s6 .x14 7
    have pc7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 3056) := by rw [f7.1, pc6]; rfl
    have reg7 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s7.getReg reg = t.getReg reg :=
      fun reg a b => by rw [f7.2.2.2 reg a, reg6 reg a b]
    have mem7 : ∀ a, s7.getMem a = state.getMem a := fun a => by rw [f7.2.2.1, mem6]
    by_cases r7 : ¬ rd.length < 7
    · have run8 := run_beq_taken s7 3056 .x3 .x0 1096 pc7 (by decide) rfl
        (by rw [(f7.2.1).2 r7, reg_zero])
      let s8 := s7.setPC (s7.pc + signExtend13 1096)
      have reg8 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s8.getReg reg = t.getReg reg :=
        fun reg a b => by rw [reg_pc, reg7 reg a b]
      obtain ⟨finish, steps, cycles, run9, cyc, res⟩ :=
        run_ff state s8 D X Y ls rs ld rd sD sX sY (by omega) (by omega) (by omega) (by omega)
          (by show s7.pc + _ = _; rw [pc7]; decide)
          (by rw [reg8 _ (by decide) (by decide), x10]) (by rw [reg8 _ (by decide) (by decide), x11])
          (by rw [reg8 _ (by decide) (by decide), x12]) (by rw [reg8 _ (by decide) (by decide), x13])
          (by rw [reg8 _ (by decide) (by decide), x14]) (fun a => by rw [mem_pc, mem7]) (keepR s8 reg8) left right
      refine ⟨finish, _, _, (((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo
        run7).thenDo run8).thenDo run9, ?_, res⟩
      unfold b8Cycles; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    have run8 := run_beq_fall s7 3056 .x3 .x0 1096 pc7 (by decide) rfl
      (by rw [reg_zero]; intro e; exact r7 ((f7.2.1).1 e))
    let s8 := s7.setPC (BitVec.ofNat 64 (4096 + 4 * (3056 + 1)))
    have reg8 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s8.getReg reg = t.getReg reg :=
      fun reg a b => by rw [reg_pc, reg7 reg a b]
    have mem8 : ∀ a, s8.getMem a = state.getMem a := fun a => by rw [mem_pc, mem7]
    have f9 := swapEnd_fields6 s8 rfl
    have run9 := run_swap6 s8 rfl
    let s9 := swapEnd s8
    have reg9 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
        reg ≠ .x14 → s9.getReg reg = t.getReg reg :=
      fun reg a b c d e f g => by rw [f9.2.2.2.2.2.2 reg c d e f g, reg8 reg a b]
    have y10 : s9.getReg .x10 = D := by
      rw [reg9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x10]
    have y11 : s9.getReg .x11 = Y := by rw [f9.2.1, reg8 _ (by decide) (by decide), x12]
    have y12 : s9.getReg .x12 = X := by rw [f9.2.2.1, reg8 _ (by decide) (by decide), x11]
    have y13 : s9.getReg .x13 = BitVec.ofNat 64 rd.length := by
      rw [f9.2.2.2.1, reg8 _ (by decide) (by decide), x14]
    have y14 : s9.getReg .x14 = BitVec.ofNat 64 ld.length := by
      rw [f9.2.2.2.2.1, reg8 _ (by decide) (by decide), x13]
    have mem9 : ∀ a, s9.getMem a = state.getMem a := fun a => by rw [f9.2.2.2.2.2.1, mem8]
    have keep9 : ∀ reg, ¬ MulScratch reg → s9.getReg reg = state.getReg reg := fun reg h => by
      have h' := h; simp only [MulScratch, not_or] at h'
      rw [reg9 reg h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.1 h'.2.2.2.2.2.2.2.2.2.1
        h'.2.2.2.2.2.2.2.2.2.2.1, keep0 reg h]
    have f10 := sltkEnd_fields s9 .x13 5 5 rd.length (by norm_num) hr (by decide) y13
    have run10 := run_sltk s9 .x13 5 3063 (by decide) f9.1 rfl
    let s10 := sltkEnd s9 .x13 5
    have pc10 : s10.pc = BitVec.ofNat 64 (4096 + 4 * 3064) := by rw [f10.1, f9.1]; rfl
    have reg10 : ∀ reg, reg ≠ .x3 → s10.getReg reg = s9.getReg reg := f10.2.2.2
    have mem10 : ∀ a, s10.getMem a = state.getMem a := fun a => by rw [f10.2.2.1, mem9]
    have keep10 : ∀ reg, ¬ MulScratch reg → s10.getReg reg = state.getReg reg := fun reg h => by
      have h' := h; simp only [MulScratch, not_or] at h'
      rw [reg10 reg h'.1, keep9 reg h]
    by_cases r5 : rd.length < 5
    · have run11 := run_bne_taken s10 3064 .x3 .x0 12 pc10 (by decide) rfl
        (by rw [reg_zero]; intro e; exact ((f10.2.1).1 e) r5)
      let s11 := s10.setPC (s10.pc + signExtend13 12)
      have pc11 : s11.pc = BitVec.ofNat 64 (4096 + 4 * 3067) := by show s10.pc + _ = _; rw [pc10]; decide
      obtain ⟨finish, steps, cycles, run12, cyc, res⟩ :=
        run_df state s11 D Y X rs ls rd ld sD sY sX (by omega) (by omega) (by omega) (by omega) pc11
          (by rw [reg_pc, reg10 _ (by decide), y10]) (by rw [reg_pc, reg10 _ (by decide), y11])
          (by rw [reg_pc, reg10 _ (by decide), y12]) (by rw [reg_pc, reg10 _ (by decide), y13])
          (by rw [reg_pc, reg10 _ (by decide), y14]) (fun a => by rw [mem_pc, mem10])
          (fun reg h => by rw [reg_pc, keep10 reg h]) right left
      refine ⟨finish, _, _, ((((((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo
        run6).thenDo run7).thenDo run8).thenDo run9).thenDo run10).thenDo run11).thenDo run12, ?_,
        MulOut_swap res⟩
      unfold b8Cycles
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos r5]; omega
    have run11 := run_bne_fall s10 3064 .x3 .x0 12 pc10 (by decide) rfl (by rw [(f10.2.1).2 r5, reg_zero])
    let s11 := s10.setPC (BitVec.ofNat 64 (4096 + 4 * (3064 + 1)))
    have run12 := run_jal0' s11 3065 (BitVec.ofInt 21 (-680)) rfl (by decide) rfl
    let s12 := execInstrBr s11 (.JAL .x0 (BitVec.ofInt 21 (-680)))
    have pc12 : s12.pc = BitVec.ofNat 64 (4096 + 4 * 2895) := by rw [jal0_pc']; show (s10.setPC _).pc + _ = _; rw [pc_set]; decide
    have regs12 : ∀ reg, s12.getReg reg = s10.getReg reg := fun reg => by rw [jal0_regs', reg_pc]
    obtain ⟨finish, steps, cycles, run13, cyc, res⟩ :=
      run_tf state s12 D Y X rs ls rd ld sD sY sX (by omega) (by omega) (by omega) (by omega) pc12
        (by rw [regs12, reg10 _ (by decide), y10]) (by rw [regs12, reg10 _ (by decide), y11])
        (by rw [regs12, reg10 _ (by decide), y12]) (by rw [regs12, reg10 _ (by decide), y13])
        (by rw [regs12, reg10 _ (by decide), y14]) (fun a => by rw [jal0_mem', mem_pc, mem10])
        (fun reg h => by rw [regs12, keep10 reg h]) right left
    refine ⟨finish, _, _, (((((((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo
      run6).thenDo run7).thenDo run8).thenDo run9).thenDo run10).thenDo run11).thenDo run12).thenDo run13, ?_,
      MulOut_swap res⟩
    unfold b8Cycles
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg r5]; omega
  -- left side 1..6, right side 7..8
  have run6 := run_beq_fall s5 2892 .x3 .x0 652 pc5 (by decide) rfl
    (by rw [reg_zero]; intro e; exact l7 ((f5.2.1).1 e))
  let s6 := s5.setPC (BitVec.ofNat 64 (4096 + 4 * (2892 + 1)))
  have reg6 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s6.getReg reg = t.getReg reg :=
    fun reg a b => by rw [reg_pc, reg5 reg a b]
  have mem6 : ∀ a, s6.getMem a = state.getMem a := fun a => by rw [mem_pc, mem5]
  have f7 := sltkEnd_fields s6 .x13 5 5 ld.length (by norm_num) hl (by decide)
    (by rw [reg6 _ (by decide) (by decide), x13])
  have run7 := run_sltk s6 .x13 5 2893 (by decide) rfl rfl
  let s7 := sltkEnd s6 .x13 5
  have pc7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 2894) := by rw [f7.1]; rfl
  have reg7 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s7.getReg reg = t.getReg reg :=
    fun reg a b => by rw [f7.2.2.2 reg a, reg6 reg a b]
  have mem7 : ∀ a, s7.getMem a = state.getMem a := fun a => by rw [f7.2.2.1, mem6]
  by_cases l5 : ld.length < 5
  · have run8 := run_bne_taken s7 2894 .x3 .x0 692 pc7 (by decide) rfl
      (by rw [reg_zero]; intro e; exact ((f7.2.1).1 e) l5)
    let s8 := s7.setPC (s7.pc + signExtend13 692)
    have pc8 : s8.pc = BitVec.ofNat 64 (4096 + 4 * 3067) := by show s7.pc + _ = _; rw [pc7]; decide
    have reg8 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s8.getReg reg = t.getReg reg :=
      fun reg a b => by rw [reg_pc, reg7 reg a b]
    obtain ⟨finish, steps, cycles, run9, cyc, res⟩ :=
      run_df state s8 D X Y ls rs ld rd sD sX sY (by omega) (by omega) (by omega) (by omega) pc8
        (by rw [reg8 _ (by decide) (by decide), x10]) (by rw [reg8 _ (by decide) (by decide), x11])
        (by rw [reg8 _ (by decide) (by decide), x12]) (by rw [reg8 _ (by decide) (by decide), x13])
        (by rw [reg8 _ (by decide) (by decide), x14]) (fun a => by rw [mem_pc, mem7]) (keepR s8 reg8) left right
    refine ⟨finish, _, _, (((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo
      run7).thenDo run8).thenDo run9, ?_, res⟩
    unfold b8Cycles
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos l5]; omega
  have run8 := run_bne_fall s7 2894 .x3 .x0 692 pc7 (by decide) rfl (by rw [(f7.2.1).2 l5, reg_zero])
  let s8 := s7.setPC (BitVec.ofNat 64 (4096 + 4 * (2894 + 1)))
  have reg8 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → s8.getReg reg = t.getReg reg :=
    fun reg a b => by rw [reg_pc, reg7 reg a b]
  obtain ⟨finish, steps, cycles, run9, cyc, res⟩ :=
    run_tf state s8 D X Y ls rs ld rd sD sX sY (by omega) (by omega) (by omega) (by omega) rfl
      (by rw [reg8 _ (by decide) (by decide), x10]) (by rw [reg8 _ (by decide) (by decide), x11])
      (by rw [reg8 _ (by decide) (by decide), x12]) (by rw [reg8 _ (by decide) (by decide), x13])
      (by rw [reg8 _ (by decide) (by decide), x14]) (fun a => by rw [mem_pc, mem7]) (keepR s8 reg8) left right
  refine ⟨finish, _, _, (((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo
    run7).thenDo run8).thenDo run9, ?_, res⟩
  unfold b8Cycles
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg l5]; omega

end HermiteSVP.RiscvCandidate.MulWide
