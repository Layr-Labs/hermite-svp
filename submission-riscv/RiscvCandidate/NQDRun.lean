import RiscvCandidate.NQDCode
import RiscvCandidate.LazyCodeC

/-!
Runs of the probe-free nearest-quotient block: the signed compare chain (4696..4705), the
correction/rounding tail (4706..4719), the zero exit (4720..4721), the main path from 4642 and
the whole block from the length test at 4641.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### The compare chain -/

def nqdBodyInstructions : List Instr :=
  [.LD .x14 .x7 0, .MUL .x14 .x14 .x12, .LD .x8 .x6 0, .SLLI .x8 .x8 1, .SUB .x8 .x8 .x14,
   .ADD .x8 .x8 .x13, .SRAI .x13 .x8 32, .ADDI .x6 .x6 8, .ADDI .x7 .x7 8]
def nqdBodyEnd (state : State) : State := nqdBodyInstructions.foldl execInstrBr state

theorem chain_word (v d qh : Nat) (c : ℤ) :
    BitVec.ofNat 64 (v * 2) - BitVec.ofNat 64 (d * qh) + BitVec.ofInt 64 c =
      BitVec.ofInt 64 (2 * (v : ℤ) - (qh : ℤ) * (d : ℤ) + c) := by
  have e1 : BitVec.ofNat 64 (v * 2) = BitVec.ofInt 64 ((v * 2 : ℕ) : ℤ) := by rw [BitVec.ofInt_natCast]
  have e2 : BitVec.ofNat 64 (d * qh) = BitVec.ofInt 64 ((d * qh : ℕ) : ℤ) := by rw [BitVec.ofInt_natCast]
  rw [e1, e2, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
  congr 1
  push_cast; ring

theorem shl1_ofNat (v : Nat) (h : v < 2 ^ 63) :
    BitVec.ofNat 64 v <<< (1 : BitVec 6).toNat = BitVec.ofNat 64 (v * 2) := by
  rw [show (1 : BitVec 6).toNat = 1 from rfl, shl_ofNat _ _ (by omega)]; rfl

theorem chain_bound (v d qh : Nat) (c : ℤ) (hv : v < 2 ^ 32) (hd : d < 2 ^ 32) (hq : qh < 2 ^ 30)
    (hc1 : -((qh : ℤ) + 1) ≤ c) (hc2 : c ≤ 1) :
    -2 ^ 63 ≤ 2 * (v : ℤ) - (qh : ℤ) * (d : ℤ) + c ∧ 2 * (v : ℤ) - (qh : ℤ) * (d : ℤ) + c < 2 ^ 63 := by
  have h1 : (qh : ℤ) * (d : ℤ) ≤ 2 ^ 30 * 2 ^ 32 := by
    have : (qh * d : ℕ) ≤ 2 ^ 30 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast this
  have h0 : (0 : ℤ) ≤ (qh : ℤ) * (d : ℤ) := by positivity
  have hv' : (v : ℤ) < 2 ^ 32 := by exact_mod_cast hv
  have hq' : (qh : ℤ) < 2 ^ 30 := by exact_mod_cast hq
  constructor <;> omega

set_option maxRecDepth 100000 in
theorem nqdBodyEnd_fields (state : State) (T index i qh Vi Di : Nat) (c : ℤ) (hDi : Di < 2 ^ 32)
    (hVi : Vi < 2 ^ 32) (hq : qh < 2 ^ 30) (hc1 : -((qh : ℤ) + 1) ≤ c) (hc2 : c ≤ 1)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4696))
    (r6 : state.getReg .x6 = wordAddress (workSlot T) (16 + 8 * i))
    (r7 : state.getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * i))
    (r12 : state.getReg .x12 = BitVec.ofNat 64 qh) (r13 : state.getReg .x13 = BitVec.ofInt 64 c)
    (mD : state.getMem (wordAddress (workSlot (192 + index)) (16 + 8 * i)) = BitVec.ofNat 64 Di)
    (mV : state.getMem (wordAddress (workSlot T) (16 + 8 * i)) = BitVec.ofNat 64 Vi) :
    (nqdBodyEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4705) ∧
    (nqdBodyEnd state).getReg .x13 =
      BitVec.ofInt 64 ((2 * (Vi : ℤ) - (qh : ℤ) * (Di : ℤ) + c) / 4294967296) ∧
    (nqdBodyEnd state).getReg .x6 = wordAddress (workSlot T) (16 + 8 * (i + 1)) ∧
    (nqdBodyEnd state).getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * (i + 1)) ∧
    (∀ address, (nqdBodyEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x14 →
      (nqdBodyEnd state).getReg reg = state.getReg reg) := by
  have prod : BitVec.ofNat 64 Di * BitVec.ofNat 64 qh = BitVec.ofNat 64 (Di * qh) := by
    rw [← BitVec.ofNat_mul]
  have a6 : wordAddress (workSlot T) (16 + 8 * i) + 8#64 = wordAddress (workSlot T) (16 + 8 * (i + 1)) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wordAddress_add]; congr 1
  have a7 : wordAddress (workSlot (192 + index)) (16 + 8 * i) + 8#64 =
      wordAddress (workSlot (192 + index)) (16 + 8 * (i + 1)) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, wordAddress_add]; congr 1
  have sh := shl1_ofNat Vi (by omega)
  have cw := chain_word Vi Di qh c
  obtain ⟨b1, b2⟩ := chain_bound Vi Di qh c hVi hDi hq hc1 hc2
  have sr := Axpy.sra_ofInt _ b1 b2
  simp only [nqdBodyEnd, nqdBodyInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, BitVec.add_zero,
    r6, r7, r12, r13, mD, mV, prod, a6, a7]
  refine ⟨?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · rfl
  · rw [sh, cw]; exact sr
  · first | trivial | rfl
  · first | trivial | rfl
  · first | trivial | rfl
  · intro reg h6 h7 h8 h13 h14; cases reg <;> simp_all [reg_zero]

theorem run_nqdBody (state : State) (T index i : Nat) (hT : T < 288) (hi : index ≤ 8)
    (hL : 16 + 8 * i + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4696))
    (r6 : state.getReg .x6 = wordAddress (workSlot T) (16 + 8 * i))
    (r7 : state.getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * i)) :
    Runs Program.image state (nqdBodyEnd state) 9 12 := by
  have h := run_pathPriced nqdBodyInstructions [4696,4697,4698,4699,4700,4701,4702,4703,4704] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqdBodyInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ (192 + index) (16 + 8 * i) (by omega) (by omega) hL ?_
        simp [nqdBodyInstructions, r7, ext0']
      · rfl
      · refine load_valid _ _ _ _ T (16 + 8 * i) hT (by omega) hL ?_
        simp [nqdBodyInstructions, execInstrBr, reg_pc, reg_set, r6, ext0']
      all_goals rfl)
  exact h

open ExactDivMath in
theorem run_nqdLoop (Df Vf : ℕ → ℕ) (T index L qh n : ℕ) (hT : T < 288) (hi : index ≤ 8)
    (hL : 8 * L + 16 ≤ 4096) (hqh : qh < 2 ^ 30) (hn : n ≤ 1) (hD : ∀ j, Df j < B) (hV : ∀ j, Vf j < B) :
    ∀ (count i : ℕ) (state : State), i + count = L → 0 < count →
      state.pc = BitVec.ofNat 64 (4096 + 4 * 4696) →
      state.getReg .x6 = wordAddress (workSlot T) (16 + 8 * i) →
      state.getReg .x7 = wordAddress (workSlot (192 + index)) (16 + 8 * i) →
      state.getReg .x9 = wordAddress (workSlot T) (16 + 8 * L) →
      state.getReg .x12 = BitVec.ofNat 64 qh →
      state.getReg .x13 = BitVec.ofInt 64 (NQMath.chainD qh Df Vf n i) →
      (∀ j < L, state.getMem (wordAddress (workSlot (192 + index)) (16 + 8 * j)) = BitVec.ofNat 64 (Df j)) →
      (∀ j < L, state.getMem (wordAddress (workSlot T) (16 + 8 * j)) = BitVec.ofNat 64 (Vf j)) →
      ∃ finish steps, Runs Program.image state finish steps (13 * count) ∧
        finish.pc = BitVec.ofNat 64 (4096 + 4 * 4706) ∧
        finish.getReg .x13 = BitVec.ofInt 64 (NQMath.chainD qh Df Vf n L) ∧
        finish.getReg .x6 = wordAddress (workSlot T) (16 + 8 * L) ∧
        (∀ address, finish.getMem address = state.getMem address) ∧
        (∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x13 → reg ≠ .x14 →
          finish.getReg reg = state.getReg reg) := by
  intro count
  induction count with
  | zero => intro i state _ h; omega
  | succ count ih =>
    intro i state total _ pc r6 r7 r9 r12 r13 memD memV
    obtain ⟨cb1, cb2⟩ := NQMath.chainD_bounds qh n hn Df Vf hD hV i
    have hB : B = 2 ^ 32 := rfl
    have f1 := nqdBodyEnd_fields state T index i qh (Vf i) (Df i) (NQMath.chainD qh Df Vf n i)
      (by rw [← hB]; exact hD i) (by rw [← hB]; exact hV i) hqh cb1 cb2 pc r6 r7 r12 r13
      (memD i (by omega)) (memV i (by omega))
    have run1 := run_nqdBody state T index i hT hi (by omega) pc r6 r7
    let s1 := nqdBodyEnd state
    obtain ⟨pc1, x13, x6, x7, mem1, regs1⟩ := f1
    have e : NQMath.chainD qh Df Vf n (i + 1) =
        (2 * (Vf i : ℤ) - (qh : ℤ) * (Df i : ℤ) + NQMath.chainD qh Df Vf n i) / (B : ℤ) := rfl
    have x13' : s1.getReg .x13 = BitVec.ofInt 64 (NQMath.chainD qh Df Vf n (i + 1)) := by
      rw [e]; exact x13
    have x9 : s1.getReg .x9 = wordAddress (workSlot T) (16 + 8 * L) := by
      rw [regs1 .x9 (by decide) (by decide) (by decide) (by decide) (by decide), r9]
    by_cases last : count = 0
    · subst last
      have same : s1.getReg .x6 = s1.getReg .x9 := by rw [x6, x9, show i + 1 = L by omega]
      have run2 := run_bne_fall s1 4705 .x6 .x9 _ pc1 (by decide) rfl same
      refine ⟨_, _, run1.thenDo run2, rfl, ?_, ?_, ?_, ?_⟩
      · rw [reg_pc, x13', show i + 1 = L by omega]
      · rw [reg_pc, x6, show i + 1 = L by omega]
      · intro address; rw [mem_pc, mem1]
      · intro reg h6 h7 h8 h13 h14
        rw [reg_pc, regs1 reg h6 h7 h8 h13 h14]
    · have different : s1.getReg .x6 ≠ s1.getReg .x9 := by
        rw [x6, x9]; exact wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)
      have run2 := run_bne_taken s1 4705 .x6 .x9 _ pc1 (by decide) rfl different
      let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 (-36)))
      have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4696) := by
        show (nqdBodyEnd state).pc + signExtend13 (BitVec.ofInt 13 (-36)) = _
        rw [pc1]; decide
      obtain ⟨finish, steps, run3, p3, y13, y6, mem3, regs3⟩ :=
        ih (i + 1) s2 (by omega) (by omega) pc2 (by rw [reg_pc, x6]) (by rw [reg_pc, x7])
          (by rw [reg_pc, x9])
          (by rw [reg_pc, regs1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), r12])
          (by rw [reg_pc, x13'])
          (by intro j hj; rw [mem_pc, mem1, memD j hj])
          (by intro j hj; rw [mem_pc, mem1, memV j hj])
      have run := (run1.thenDo run2).thenDo run3
      rw [show 12 + 1 + 13 * count = 13 * (count + 1) by ring] at run
      refine ⟨finish, _, run, p3, y13, y6, ?_, ?_⟩
      · intro address; rw [mem3, mem_pc, mem1]
      · intro reg h6 h7 h8 h13 h14
        rw [regs3 reg h6 h7 h8 h13 h14, reg_pc, regs1 reg h6 h7 h8 h13 h14]


/-! ### Correction, rounding and store (4706..4719) -/

theorem tail_word (v : Nat) (c : ℤ) :
    BitVec.ofNat 64 (v * 2) + BitVec.ofInt 64 c = BitVec.ofInt 64 (2 * (v : ℤ) + c) := by
  have e1 : BitVec.ofNat 64 (v * 2) = BitVec.ofInt 64 ((v * 2 : ℕ) : ℤ) := by rw [BitVec.ofInt_natCast]
  rw [e1, ← BitVec.ofInt_add]
  congr 1
  push_cast; ring

theorem slt_bit (x : ℤ) (h1 : -2^63 ≤ x) (h2 : x < 2^63) :
    (if BitVec.slt (BitVec.ofInt 64 x) 0#64 then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if x < 0 then 1 else 0) := by
  rw [Lazy.slt_word x h1 h2]
  by_cases h : x < 0
  · simp only [h, decide_true, ↓reduceIte]; rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

def nqdTailInstructions : List Instr :=
  [.LD .x8 .x6 0, .SLLI .x8 .x8 1, .ADD .x8 .x8 .x13, .SLT .x14 .x8 .x0, .SUB .x12 .x12 .x14,
   .ADDI .x7 .x12 1, .SRLI .x12 .x7 1, .SLTU .x14 .x0 .x12, .AND .x5 .x5 .x14, .LUI .x10 528,
   .SD .x10 .x5 0, .SD .x10 .x14 8, .SD .x10 .x12 16, .JAL .x0 (BitVec.ofInt 21 (-18024))]
def nqdTailEnd (state : State) : State := nqdTailInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem nqdTailEnd_fields (state : State) (T L VL qh n : Nat) (c : ℤ) (hVL : VL < 2 ^ 32)
    (hc1 : -((qh : ℤ) + 1) ≤ c) (hc2 : c ≤ 1)
    (hqh : qh < 2 ^ 32) (hn : n ≤ 1) (hk : (if 2 * (VL : ℤ) + c < 0 then 1 else 0) ≤ qh)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4706))
    (r6 : state.getReg .x6 = wordAddress (workSlot T) (16 + 8 * L))
    (mVL : state.getMem (wordAddress (workSlot T) (16 + 8 * L)) = BitVec.ofNat 64 VL)
    (r13 : state.getReg .x13 = BitVec.ofInt 64 c)
    (r12 : state.getReg .x12 = BitVec.ofNat 64 qh) (r5 : state.getReg .x5 = BitVec.ofNat 64 n) :
    let m := (qh - (if 2 * (VL : ℤ) + c < 0 then 1 else 0) + 1) / 2
    (nqdTailEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 213) ∧
    (nqdTailEnd state).getReg .x12 = BitVec.ofNat 64 m ∧
    (nqdTailEnd state).getReg .x7 = BitVec.ofNat 64 (qh - (if 2 * (VL : ℤ) + c < 0 then 1 else 0) + 1) ∧
    (nqdTailEnd state).getMem (0x210000#64 + 0#64) = BitVec.ofNat 64 (if (if 0 < m then 1 else 0) = 1 then n else 0) ∧
    (nqdTailEnd state).getMem (0x210000#64 + 8#64) = BitVec.ofNat 64 (if 0 < m then 1 else 0) ∧
    (nqdTailEnd state).getMem (0x210000#64 + 16#64) = BitVec.ofNat 64 m ∧
    (∀ address, address ≠ 0x210000#64 + 0#64 → address ≠ 0x210000#64 + 8#64 → address ≠ 0x210000#64 + 16#64 →
      (nqdTailEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x10 → reg ≠ .x12 → reg ≠ .x14 →
      (nqdTailEnd state).getReg reg = state.getReg reg) := by
  intro m
  have k1 : (if 2 * (VL : ℤ) + c < 0 then 1 else 0) ≤ 1 := by split <;> omega
  have hVL' : (VL : ℤ) < 2 ^ 32 := by exact_mod_cast hVL
  have hq' : (qh : ℤ) < 2 ^ 32 := by exact_mod_cast hqh
  have sh := shl1_ofNat VL (by omega)
  have tw := tail_word VL c
  have s1 := slt_bit (2 * (VL : ℤ) + c) (by omega) (by omega)
  have s2 := sub_ofNat qh (if 2 * (VL : ℤ) + c < 0 then 1 else 0) (by omega) hk
  have s3 : BitVec.ofNat 64 (qh - (if 2 * (VL : ℤ) + c < 0 then 1 else 0)) + 1#64 =
      BitVec.ofNat 64 (qh - (if 2 * (VL : ℤ) + c < 0 then 1 else 0) + 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
  have s4 : BitVec.ofNat 64 (qh - (if 2 * (VL : ℤ) + c < 0 then 1 else 0) + 1) >>> (1 : BitVec 6).toNat =
      BitVec.ofNat 64 m := by
    rw [ushr_ofNat _ _ (by omega)]; rfl
  have s5 : (if BitVec.ult (0 : BitVec 64) (BitVec.ofNat 64 m) then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if 0 < m then 1 else 0) := sltu_ofNat 0 m (by norm_num) (by omega)
  have s5' : (if BitVec.ult (0#64) (BitVec.ofNat 64 m) then (1 : BitVec 64) else 0) =
      BitVec.ofNat 64 (if 0 < m then 1 else 0) := sltu_ofNat 0 m (by norm_num) (by omega)
  have s6 := and_bit n (if 0 < m then 1 else 0) hn (by split <;> omega)
  simp only [nqdTailEnd, nqdTailInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, reduceCtorEq, ↓reduceIte, pc, ext0, ext8, ext16, ext1', BitVec.add_zero,
    r6, r12, r13, r5, mVL, sh, tw, s1, s2, s3, s4, lui528, reg_zero, reg_setMem, mem_set, pc_setMem,
    MachineState.getMem_setReg]
  try simp only [s5, s5', s6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · first | trivial | rfl
  · first | trivial | rfl
  · rw [if_neg (by decide), if_neg (by decide)]
  · rw [if_neg (by decide)]
  · first | trivial | rfl
  · intro address h0 h8 h16; rw [if_neg h16, if_neg h8, if_neg h0]
  · intro reg h5 h7 h8 h10 h12 h14; cases reg <;> simp_all [reg_zero]

theorem run_nqdTail (state : State) (T L : Nat) (hT : T < 288) (hL : 16 + 8 * L + 8 ≤ 4096)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4706))
    (r6 : state.getReg .x6 = wordAddress (workSlot T) (16 + 8 * L)) :
    Runs Program.image state (nqdTailEnd state) 14 14 := by
  have h := run_pathPriced nqdTailInstructions
    [4706,4707,4708,4709,4710,4711,4712,4713,4714,4715,4716,4717,4718,4719] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqdTailInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · refine load_valid _ _ _ _ T (16 + 8 * L) hT (by omega) hL ?_
        simp [nqdTailInstructions, r6, ext0']
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · refine store_valid _ _ _ _ 272 0 (by decide) (by decide) (by decide) ?_
        simp only [nqdTailInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, lui528, MachineState.getMem_setReg]
        decide
      · refine store_valid _ _ _ _ 272 8 (by decide) (by decide) (by decide) ?_
        simp only [nqdTailInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, lui528, reg_setMem]
        decide
      · refine store_valid _ _ _ _ 272 16 (by decide) (by decide) (by decide) ?_
        simp only [nqdTailInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, lui528, reg_setMem]
        decide
      all_goals rfl)
  exact h

def nqdZeroInstructions : List Instr :=
  [.ADDI .x12 .x0 0, .JAL .x0 (BitVec.ofInt 21 (-18032))]
def nqdZeroEnd (state : State) : State := nqdZeroInstructions.foldl execInstrBr state

theorem nqdZeroEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4720)) :
    (nqdZeroEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 213) ∧
    (nqdZeroEnd state).getReg .x12 = BitVec.ofNat 64 0 ∧
    (∀ address, (nqdZeroEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x12 → (nqdZeroEnd state).getReg reg = state.getReg reg) := by
  simp only [nqdZeroEnd, nqdZeroInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, reduceCtorEq, ↓reduceIte, pc, ext0, BitVec.add_zero, reg_zero,
    MachineState.getMem_setReg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · first | rfl | trivial | decide
  · intro address; first | rfl | trivial
  · intro reg h12; cases reg <;> simp_all [reg_zero]

theorem run_nqdZero (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4720)) :
    Runs Program.image state (nqdZeroEnd state) 2 2 := by
  have h := run_pathPriced nqdZeroInstructions [4720,4721] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [nqdZeroInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · rfl
      · rfl)
  exact h


/-! ### Arithmetic glue -/

open ExactDivMath in
theorem nqd_shift (V L t : ℕ) (hL : 1 ≤ L) (ht : t ≤ 32) :
    V * 2 ^ t / B ^ (L - 1) =
      V / B ^ (L - 1) * 2 ^ t + (if 2 ≤ L then V / B ^ (L - 2) % B else 0) / 2 ^ (32 - t) := by
  by_cases h : 2 ≤ L
  · rw [if_pos h, NQMath.top_shift' V (L - 1) t ht (by omega), show L - 1 - 1 = L - 2 by omega]
  · rw [if_neg h, show L - 1 = 0 by omega]; simp

open ExactDivMath in
theorem nqd_estimate (V D n L s : ℕ) (hL : 1 ≤ L) (hn : n ≤ 1) (hnA : n ≤ 2 * V) (hD : 0 < D)
    (hDhi : D < B ^ L) (hQ : (2 * V - n) / D ≤ 2 ^ 29) (hs : s < 32)
    (hV : 2 ^ 30 ≤ D / B ^ (L - 1) * 2 ^ s) (hV' : D / B ^ (L - 1) * 2 ^ s < 2 ^ 32) :
    let d1 := if 2 ≤ L then D / B ^ (L - 2) % B else 0
    let a2 := if 2 ≤ L then V / B ^ (L - 2) % B else 0
    let W := V / B ^ L % B * 2 ^ 32 + V / B ^ (L - 1) % B
    let Dt := D / B ^ (L - 1) * 2 ^ s + d1 / 2 ^ (32 - s)
    let Nt := W * 2 ^ (s + 1) + a2 / 2 ^ (32 - (s + 1))
    W * 2 ^ (s + 1) < 2 ^ 64 ∧ Nt < 2 ^ 64 ∧ (2 * V - n) / D ≤ Nt / Dt ∧ Nt / Dt ≤ (2 * V - n) / D + 1 ∧
      2 * V < B ^ (L + 1) ∧ d1 < 2 ^ 32 ∧ a2 < 2 ^ 32 := by
  intro d1 a2 W Dt Nt
  obtain ⟨_, eN, eLo, eHi, bigA, hd1, _⟩ := nq_estimate (2 * V) D n L s hL hn hnA hD hDhi hQ hs hV hV'
  have hV1 : V < B ^ (L + 1) := by omega
  have eOld : (2 * V) / B ^ L % B * 2 ^ 32 + (2 * V) / B ^ (L - 1) % B = (2 * V) / B ^ (L - 1) :=
    nq_W (2 * V) L hL bigA
  have eOld' := nq_shift (2 * V) L s hL hs
  have eNew : Nt = V * 2 ^ (s + 1) / B ^ (L - 1) := by
    show (V / B ^ L % B * 2 ^ 32 + V / B ^ (L - 1) % B) * 2 ^ (s + 1) + a2 / 2 ^ (32 - (s + 1)) = _
    rw [nq_W V L hL hV1, nqd_shift V L (s + 1) hL (by omega)]
  have same : 2 * V * 2 ^ s = V * 2 ^ (s + 1) := by ring
  have eq : Nt = ((2 * V) / B ^ L % B * 2 ^ 32 + (2 * V) / B ^ (L - 1) % B) * 2 ^ s +
      (if 2 ≤ L then (2 * V) / B ^ (L - 2) % B else 0) / 2 ^ (32 - s) := by
    rw [eNew, ← same, eOld', eOld]
  have ha2 : a2 < 2 ^ 32 := by
    show (if 2 ≤ L then V / B ^ (L - 2) % B else 0) < 2 ^ 32
    split
    · exact Nat.mod_lt _ B_pos
    · norm_num
  have nt : Nt < 2 ^ 64 := by rw [eq]; exact eN
  refine ⟨?_, nt, ?_, ?_, bigA, hd1, ha2⟩
  · exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) nt
  · rw [eq]; exact eLo
  · rw [eq]; exact eHi


/-! ### The main path from 4642 to 213 -/

open ExactDivMath in
set_option maxRecDepth 100000 in
theorem run_nqdMain (state : State) (T index L V D n : ℕ) (hT : T < 288) (hi : index ≤ 8) (hL : 1 ≤ L)
    (hL9 : L ≤ 9) (hn : n ≤ 1) (hnA : n ≤ 2 * V) (hDlo : B ^ (L - 1) ≤ D) (hDhi : D < B ^ L)
    (hQ : (2 * V - n) / D ≤ 2 ^ 29)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 4642))
    (r4 : state.getReg .x4 = BitVec.ofNat 64 L)
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot (192 + index))
    (memD : ∀ j < L, state.getMem (wordAddress (workSlot (192 + index)) (16 + 8 * j)) =
      BitVec.ofNat 64 (D / B ^ j % B))
    (memV : ∀ j ≤ L, state.getMem (wordAddress (workSlot T) (16 + 8 * j)) =
      BitVec.ofNat 64 (V / B ^ j % B))
    (mn : state.getMem (workSlot T) = BitVec.ofNat 64 n) :
    ∃ finish steps, Runs Program.image state finish steps (71 + 13 * L) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 213) ∧
      finish.getReg .x12 = BitVec.ofNat 64 (((2 * V - n) / D + 1) / 2) ∧
      finish.getReg .x7 = BitVec.ofNat 64 ((2 * V - n) / D + 1) ∧
      finish.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
      finish.getReg .x4 = BitVec.ofNat 64 L ∧ finish.getReg .x11 = workSlot (192 + index) ∧
      finish.getMem (0x210000#64 + 0#64) = BitVec.ofNat 64
        (if (if 0 < ((2 * V - n) / D + 1) / 2 then 1 else 0) = 1 then n else 0) ∧
      finish.getMem (0x210000#64 + 8#64) = BitVec.ofNat 64 (if 0 < ((2 * V - n) / D + 1) / 2 then 1 else 0) ∧
      finish.getMem (0x210000#64 + 16#64) = BitVec.ofNat 64 (((2 * V - n) / D + 1) / 2) ∧
      (∀ address, address ≠ 0x210000#64 + 0#64 → address ≠ 0x210000#64 + 8#64 →
        address ≠ 0x210000#64 + 16#64 → finish.getMem address = state.getMem address) ∧
      (∀ reg, MainRegister reg → finish.getReg reg = state.getReg reg) := by
  have hBpos : 0 < B := B_pos
  have hD : 0 < D := lt_of_lt_of_le (pow_pos hBpos _) hDlo
  have topD : D / B ^ (L - 1) < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hBpos _), ← pow_succ', Nat.sub_add_cancel hL]; exact hDhi
  have topD1 : 1 ≤ D / B ^ (L - 1) := (Nat.le_div_iff_mul_le (pow_pos hBpos _)).2 (by simpa using hDlo)
  have mdtop : state.getMem (wordAddress (workSlot (192 + index)) (8 * L + 8)) =
      BitVec.ofNat 64 (D / B ^ (L - 1)) := by
    rw [show 8 * L + 8 = 16 + 8 * (L - 1) by omega, memD (L - 1) (by omega), Nat.mod_eq_of_lt topD]
  have md1 : 2 ≤ L → state.getMem (wordAddress (workSlot (192 + index)) (8 * L + 0)) =
      BitVec.ofNat 64 (D / B ^ (L - 2) % B) := by
    intro h; rw [show 8 * L + 0 = 16 + 8 * (L - 2) by omega, memD (L - 2) (by omega)]
  have maL : state.getMem (wordAddress (workSlot T) (8 * L + 16)) = BitVec.ofNat 64 (V / B ^ L % B) := by
    rw [show 8 * L + 16 = 16 + 8 * L by omega, memV L le_rfl]
  have ma1 : state.getMem (wordAddress (workSlot T) (8 * L + 8)) = BitVec.ofNat 64 (V / B ^ (L - 1) % B) := by
    rw [show 8 * L + 8 = 16 + 8 * (L - 1) by omega, memV (L - 1) (by omega)]
  have ma2 : 2 ≤ L → state.getMem (wordAddress (workSlot T) (8 * L + 0)) =
      BitVec.ofNat 64 (V / B ^ (L - 2) % B) := by
    intro h; rw [show 8 * L + 0 = 16 + 8 * (L - 2) by omega, memV (L - 2) (by omega)]
  -- header
  obtain ⟨pc1, h8, h9, h14, h12, h5, hmem1, hregs1⟩ :=
    nqdHeadEnd_fields state T index L (D / B ^ (L - 1)) (D / B ^ (L - 2) % B) (V / B ^ L % B)
      (V / B ^ (L - 1) % B) (V / B ^ (L - 2) % B) hT hi (by omega) (Nat.mod_lt _ hBpos)
      (Nat.mod_lt _ hBpos) (Nat.mod_lt _ hBpos) (Nat.mod_lt _ hBpos) pc r4 r10 r11 mdtop md1 maL ma1 ma2
  have run1 := run_nqdHead state T index L hT hi (by omega) pc r4 r10 r11
  set s1 := nqdHeadEnd state
  have k1 := fun reg (a : reg ≠ .x5) (b : reg ≠ .x6) (c : reg ≠ .x7) (d : reg ≠ .x8) (e : reg ≠ .x9)
    (f : reg ≠ .x12) (g : reg ≠ .x13) (h : reg ≠ .x14) (i : reg ≠ .x15) => hregs1 reg a b c d e f g h i
  have s1r4 : s1.getReg .x4 = BitVec.ofNat 64 L := by
    rw [k1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r4]
  have s1r10 : s1.getReg .x10 = workSlot T := by
    rw [k1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r10]
  have s1r11 : s1.getReg .x11 = workSlot (192 + index) := by
    rw [k1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r11]
  -- clz
  obtain ⟨cz1, cz2, cz3, cz4⟩ := NQMath.clzAll_spec (D / B ^ (L - 1)) topD1 topD
  obtain ⟨g8, g5, pc2, hmem2, hregs2⟩ := nqdStages_fields s1 (D / B ^ (L - 1)) topD pc1 h8 h5
  have run2 := run_nqdStages s1 pc1
  set s2 := nqdStagesEnd s1
  set s := (NQMath.clzAll (D / B ^ (L - 1))).2
  rw [cz1] at g8 cz2 cz3
  have k2 := fun reg (a : reg ≠ .x5) (b : reg ≠ .x8) (c : reg ≠ .x13) => hregs2 reg a b c
  -- estimate
  obtain ⟨eW, eN, eLo, eHi, bigA, hd1, ha2⟩ := nqd_estimate V D n L s hL hn hnA hD hDhi hQ cz4 cz2 cz3
  obtain ⟨pc3, t12, hmem3, hregs3⟩ :=
    nqdTEnd_fields s2 (D / B ^ (L - 1) * 2 ^ s) s (if 2 ≤ L then D / B ^ (L - 2) % B else 0)
      (V / B ^ L % B * 2 ^ 32 + V / B ^ (L - 1) % B) (if 2 ≤ L then V / B ^ (L - 2) % B else 0)
      cz2 cz3 cz4 hd1 ha2 eW eN pc2 g8 g5
      (by rw [k2 .x9 (by decide) (by decide) (by decide), h9])
      (by rw [k2 .x12 (by decide) (by decide) (by decide), h12])
      (by rw [k2 .x14 (by decide) (by decide) (by decide), h14])
  have run3 := run_nqdT s2 pc2
  set s3 := nqdTEnd s2
  have k3 := fun reg (a : reg ≠ .x5) (b : reg ≠ .x8) (c : reg ≠ .x9) (d : reg ≠ .x12) (e : reg ≠ .x13)
    (f : reg ≠ .x14) => hregs3 reg a b c d e f
  have s3r4 : s3.getReg .x4 = BitVec.ofNat 64 L := by
    rw [k3 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k2 .x4 (by decide) (by decide) (by decide), s1r4]
  have s3r10 : s3.getReg .x10 = workSlot T := by
    rw [k3 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k2 .x10 (by decide) (by decide) (by decide), s1r10]
  have s3r11 : s3.getReg .x11 = workSlot (192 + index) := by
    rw [k3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k2 .x11 (by decide) (by decide) (by decide), s1r11]
  -- setup
  obtain ⟨pc4, u15, u5, u6, u7, u9, u13, u1, hmem4, hregs4⟩ :=
    nqdSEnd_fields s3 T index L n hT hi (by omega) pc3 s3r4 s3r10 s3r11 (by rw [hmem3, hmem2, hmem1, mn])
  have run4 := run_nqdS s3 T hT pc3 s3r10
  set s4 := nqdSEnd s3
  have k4 := fun reg (a : reg ≠ .x1) (b : reg ≠ .x5) (c : reg ≠ .x6) (d : reg ≠ .x7) (e : reg ≠ .x9)
    (f : reg ≠ .x13) (g : reg ≠ .x15) => hregs4 reg a b c d e f g
  set qh := ((V / B ^ L % B * 2 ^ 32 + V / B ^ (L - 1) % B) * 2 ^ (s + 1) +
      (if 2 ≤ L then V / B ^ (L - 2) % B else 0) / 2 ^ (32 - (s + 1))) /
    (D / B ^ (L - 1) * 2 ^ s + (if 2 ≤ L then D / B ^ (L - 2) % B else 0) / 2 ^ (32 - s)) with hqh
  have qh30 : qh < 2 ^ 30 := by omega
  have s4r12 : s4.getReg .x12 = BitVec.ofNat 64 qh := by
    rw [k4 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), t12]
  -- loop
  have hDf : ∀ j, D / B ^ j % B < B := fun j => Nat.mod_lt _ hBpos
  have hVf : ∀ j, V / B ^ j % B < B := fun j => Nat.mod_lt _ hBpos
  obtain ⟨s5, steps5, run5, pc5, l13, l6, hmem5, hregs5⟩ :=
    run_nqdLoop (fun j => D / B ^ j % B) (fun j => V / B ^ j % B) T index L qh n hT hi (by omega) qh30 hn
      hDf hVf L 0 s4 (by omega) (by omega) pc4 u6 u7 u9 s4r12 (by rw [u13]; rfl)
      (by intro j hj; rw [hmem4, hmem3, hmem2, hmem1, memD j hj])
      (by intro j hj; rw [hmem4, hmem3, hmem2, hmem1, memV j (by omega)])
  have k5 := fun reg (a : reg ≠ .x6) (b : reg ≠ .x7) (c : reg ≠ .x8) (d : reg ≠ .x13) (e : reg ≠ .x14) =>
    hregs5 reg a b c d e
  -- tail
  obtain ⟨cb1, cb2⟩ := NQMath.chainD_bounds qh n hn (fun j => D / B ^ j % B) (fun j => V / B ^ j % B)
    hDf hVf L
  have fin := NQMath.chainD_final qh D V n L (fun j => D / B ^ j % B) (fun j => V / B ^ j % B)
    (fun _ => rfl) (fun _ => rfl) hDhi
  set c := NQMath.chainD qh (fun j => D / B ^ j % B) (fun j => V / B ^ j % B) n L
  have VLlt : V / B ^ L < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos hBpos _), ← pow_succ']; omega
  have kEq : (if 2 * ((V / B ^ L : ℕ) : ℤ) + c < 0 then 1 else 0) = (if 2 * V < qh * D + n then 1 else 0) := by
    by_cases h : 2 * V < qh * D + n
    · rw [if_pos h, if_pos (fin.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (fin.2 h'))]
  obtain ⟨kle, keq⟩ := nq_correct (2 * V) D n qh hn hnA hD eLo eHi
  rw [← kEq] at kle keq
  have mVL : s5.getMem (wordAddress (workSlot T) (16 + 8 * L)) = BitVec.ofNat 64 (V / B ^ L) := by
    rw [hmem5, hmem4, hmem3, hmem2, hmem1, memV L le_rfl, Nat.mod_eq_of_lt VLlt]
  have s5r13 : s5.getReg .x13 = BitVec.ofInt 64 c := l13
  have s5r12 : s5.getReg .x12 = BitVec.ofNat 64 qh := by
    rw [k5 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), s4r12]
  have s5r5 : s5.getReg .x5 = BitVec.ofNat 64 n := by
    rw [k5 .x5 (by decide) (by decide) (by decide) (by decide) (by decide), u5]
  obtain ⟨pc6, x12F, x7F, w0, w8, w16, hmem6, hregs6⟩ :=
    nqdTailEnd_fields s5 T L (V / B ^ L) qh n c VLlt cb1 cb2 (by omega) hn kle pc5 l6 mVL s5r13 s5r12 s5r5
  have run6 := run_nqdTail s5 T L hT (by omega) pc5 l6
  rw [keq] at w0 w8 w16 x12F x7F
  have k6 := fun reg (a : reg ≠ .x5) (b : reg ≠ .x7) (c : reg ≠ .x8) (d : reg ≠ .x10) (e : reg ≠ .x12)
    (f : reg ≠ .x14) => hregs6 reg a b c d e f
  have x1F : (nqdTailEnd s5).getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) := by
    rw [k6 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k5 .x1 (by decide) (by decide) (by decide) (by decide) (by decide), u1]
  have x4F : (nqdTailEnd s5).getReg .x4 = BitVec.ofNat 64 L := by
    rw [k6 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k5 .x4 (by decide) (by decide) (by decide) (by decide) (by decide),
      k4 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s3r4]
  have x11F : (nqdTailEnd s5).getReg .x11 = workSlot (192 + index) := by
    rw [k6 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      k5 .x11 (by decide) (by decide) (by decide) (by decide) (by decide),
      k4 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), s3r11]
  have run := ((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6
  rw [show 15 + 20 + 13 + 9 + 13 * L + 14 = 71 + 13 * L by ring] at run
  refine ⟨_, _, run, pc6, x12F, x7F, x1F, x4F, x11F, w0, w8, w16, ?_, ?_⟩
  · intro address a0 a8 a16
    rw [hmem6 address a0 a8 a16, hmem5, hmem4, hmem3, hmem2, hmem1]
  · intro reg main
    obtain ⟨n1, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := main_ne reg main
    rw [k6 reg n5 n7 n8 n10 n12 n14, k5 reg n6 n7 n8 n13 n14, k4 reg n1 n5 n6 n7 n9 n13 n15,
      k3 reg n5 n8 n9 n12 n13 n14, k2 reg n5 n8 n13, k1 reg n5 n6 n7 n8 n9 n12 n13 n14 n15]

end HermiteSVP.RiscvCandidate.ExactDiv
