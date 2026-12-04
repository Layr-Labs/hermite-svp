import RiscvCandidate.BRow
import RiscvCandidate.SwapFast
import RiscvCandidate.MulWideFirst

/-!
Entry conversion to the shadow basis (image words 2390..2412).

After fraction-free elimination, word 171 jumps here. For every basis cell
(r, c) with r, c < n, the block decodes the canonical one-limb integer in slot
8r + c into a signed 64-bit word and stores it at offset 0 of the same slot.
It then finishes the fuel initialisation (`x23 = 28008`) and jumps to the
determinant-square cache fill at 4722 (`SquareInit`), which enters the LLL loop head at 172.
-/
namespace HermiteSVP.RiscvCandidate.MainExecution
namespace ShadowIn

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem rows_addr (n : Nat) (hn : n ≤ 8) :
    BitVec.ofNat 64 n <<< (15 : BitVec 6).toNat + 0x100000#64 = workSlot (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [workSlot_toNat _ (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp only [show (15 : BitVec 6).toNat = 15 from rfl, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem len_addr (n : Nat) (hn : n ≤ 8) :
    BitVec.ofNat 64 n <<< (12 : BitVec 6).toNat = BitVec.ofNat 64 (4096 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [show (12 : BitVec 6).toNat = 12 from rfl, Nat.shiftLeft_eq]
  omega

theorem slot0 : (0x100000#64 : BitVec 64) = workSlot 0 := by decide

/-! ### Setup -/

def setupI : List Instr :=
  [.LUI .x5 256, .SLLI .x3 .x18 15, .ADD .x3 .x3 .x5, .SLLI .x4 .x18 12, .LUI .x7 1]
def setup (s : State) : State := setupI.foldl execInstrBr s

set_option maxRecDepth 100000 in
theorem setup_fields (s : State) (n : Nat) (hn : n ≤ 8) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2390))
    (rn : s.getReg .x18 = BitVec.ofNat 64 n) :
    (setup s).pc = BitVec.ofNat 64 (4096 + 4 * 2395) ∧
    (setup s).getReg .x5 = workSlot 0 ∧
    (setup s).getReg .x3 = workSlot (8 * n) ∧
    (setup s).getReg .x4 = BitVec.ofNat 64 (4096 * n) ∧
    (setup s).getReg .x7 = 4096#64 ∧
    (∀ a, (setup s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x7 → (setup s).getReg reg = s.getReg reg) := by
  simp only [setup, setupI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, rn,
    brow_lui256, brow_lui1, rows_addr n hn, len_addr n hn]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · exact slot0
  · first | rfl | trivial
  · first | rfl | trivial
  · first | rfl | trivial
  · first | rfl | trivial
  · intro reg h3 h4 h5 h7; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_setup (s : State) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2390)) :
    Runs Program.image s (setup s) 5 5 := by
  apply run_path setupI [2390, 2391, 2392, 2393, 2394] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Row head -/

def headI : List Instr := [.ADD .x6 .x5 .x4, .ADDI .x10 .x5 0]
def head (s : State) : State := headI.foldl execInstrBr s

theorem head_fields (s : State) (n r : Nat) (hr : r < n) (hn : n ≤ 8)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2395))
    (r5 : s.getReg .x5 = workSlot (8 * r)) (r4 : s.getReg .x4 = BitVec.ofNat 64 (4096 * n)) :
    (head s).pc = BitVec.ofNat 64 (4096 + 4 * 2397) ∧
    (head s).getReg .x6 = workSlot (8 * r + n) ∧
    (head s).getReg .x10 = workSlot (8 * r + 0) ∧
    (∀ a, (head s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x10 → (head s).getReg reg = s.getReg reg) := by
  simp only [head, headI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r5, r4]
  refine ⟨?_, ?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · exact SwapFast.slot_add _ _ (by omega)
  · simp [ext0']
  · first | rfl | trivial
  · intro reg h6 h10; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_head (s : State) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2395)) :
    Runs Program.image s (head s) 2 2 := by
  apply run_path headI [2395, 2396] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [headI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Cell conversion -/

def cellI : List Instr :=
  [.LD .x8 .x10 8, .LD .x9 .x10 16, .SUB .x8 .x0 .x8, .AND .x9 .x9 .x8, .LD .x8 .x10 0, .SUB .x8 .x0 .x8,
   .XOR .x9 .x9 .x8, .SUB .x9 .x9 .x8, .SD .x10 .x9 0, .ADD .x10 .x10 .x7]
def cell (s : State) : State := cellI.foldl execInstrBr s

set_option maxRecDepth 100000 in
theorem cell_fields (s : State) (A : BitVec 64) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2397))
    (r10 : s.getReg .x10 = A) :
    (cell s).pc = BitVec.ofNat 64 (4096 + 4 * 2407) ∧
    (cell s).getReg .x10 = A + s.getReg .x7 ∧
    (∀ a, (cell s).getMem a = if a = A then shortWord s A else s.getMem a) ∧
    (∀ reg, reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 → (cell s).getReg reg = s.getReg reg) := by
  simp only [cell, cellI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, ExactDiv.reg_setMem, ExactDiv.mem_set, reduceCtorEq,
    ↓reduceIte, pc, ExactDiv.reg_zero, r10]
  refine ⟨?_, ?_, fun a => ?_, ?_⟩
  · decide
  · first | rfl | trivial
  · unfold shortWord
    have e : A + signExtend12 (0 : BitVec 12) = A := by
      rw [show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]
    rw [e]
  · intro reg h8 h9 h10; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_cell (s : State) (X : Nat) (hX : X < 288) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2397))
    (r10 : s.getReg .x10 = workSlot X) :
    Runs Program.image s (cell s) 10 10 := by
  have h := run_pathPriced cellI [2397,2398,2399,2400,2401,2402,2403,2404,2405,2406] s rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [cellI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact slot_load _ _ _ _ X hX (by simpa [cellI] using r10) (by decide)
      · exact slot_load _ _ _ _ X hX (by simp [cellI, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      · rfl
      · rfl
      · exact slot_load _ _ _ _ X hX (by simp [cellI, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      · rfl
      · rfl
      · rfl
      · exact slot_store _ _ _ _ X hX (by simp [cellI, execInstrBr, reg_pc, reg_set, r10]) (by decide)
      · rfl)
  exact h

/-! ### Row tail -/

def tailI : List Instr := [.LUI .x8 8, .ADD .x5 .x5 .x8]
def tail (s : State) : State := tailI.foldl execInstrBr s

theorem tail_fields (s : State) (r : Nat) (hr : r < 8)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2408)) (r5 : s.getReg .x5 = workSlot (8 * r)) :
    (tail s).pc = BitVec.ofNat 64 (4096 + 4 * 2410) ∧
    (tail s).getReg .x5 = workSlot (8 * (r + 1)) ∧
    (∀ a, (tail s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → (tail s).getReg reg = s.getReg reg) := by
  simp only [tail, tailI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r5, SwapFast.lui8]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · rw [show (32768#64 : BitVec 64) = BitVec.ofNat 64 (4096 * 8) from rfl, SwapFast.slot_add _ _ (by omega)]
    congr 1
  · first | rfl | trivial
  · intro reg h5 h8; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_tail (s : State) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2408)) :
    Runs Program.image s (tail s) 2 2 := by
  apply run_path tailI [2408, 2409] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [tailI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

/-! ### Loop invariants -/

def Done (n r c r' c' : Nat) : Prop := r' < n ∧ c' < n ∧ (r' < r ∨ (r' = r ∧ c' < c))

structure CellInv (start cur : State) (n r c : Nat) (B : Nat → Nat → Int) : Prop where
  pc : cur.pc = BitVec.ofNat 64 (4096 + 4 * (if c < n then 2397 else 2408))
  r5 : cur.getReg .x5 = workSlot (8 * r)
  r6 : cur.getReg .x6 = workSlot (8 * r + n)
  r10 : cur.getReg .x10 = workSlot (8 * r + c)
  r3 : cur.getReg .x3 = workSlot (8 * n)
  r4 : cur.getReg .x4 = BitVec.ofNat 64 (4096 * n)
  r7 : cur.getReg .x7 = 4096#64
  regs : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
    reg ≠ .x10 → cur.getReg reg = start.getReg reg
  done : ∀ r' c', Done n r c r' c' → cur.getMem (workSlot (8 * r' + c')) = BitVec.ofInt 64 (B r' c')
  rest : ∀ a, (∀ r' c', Done n r c r' c' → a ≠ workSlot (8 * r' + c')) → cur.getMem a = start.getMem a

theorem shortWord_same (a b : State) (A : BitVec 64)
    (h0 : b.getMem (A + signExtend12 0) = a.getMem (A + signExtend12 0))
    (h8 : b.getMem (A + signExtend12 8) = a.getMem (A + signExtend12 8))
    (h16 : b.getMem (A + signExtend12 16) = a.getMem (A + signExtend12 16)) :
    shortWord b A = shortWord a A := by
  unfold shortWord; rw [h0, h8, h16]

theorem cell_addr_ne (X Y : Nat) (hX : X < 288) (hY : Y < 288) (ne : X ≠ Y) (k : Nat) (hk : k = 0 ∨ k = 8 ∨ k = 16) :
    workSlot X + signExtend12 (BitVec.ofNat 12 k) ≠ workSlot Y := by
  have h := slots_ne X Y k 0 hX hY (by omega) (by decide) ne
  rcases hk with rfl | rfl | rfl <;> simpa [wordAddress, ext0', ext8', ext16'] using h

theorem cellStep (start cur : State) (n r c : Nat) (B : Nat → Nat → Int) (hn : n ≤ 8) (hr : r < n) (hc : c < n)
    (inv : CellInv start cur n r c B)
    (stored : StoresInt start (workSlot (8 * r + c)) (B r c)) (small : (B r c).natAbs < 2 ^ 32) :
    ∃ next, Runs Program.image cur next 11 11 ∧ CellInv start next n r (c + 1) B := by
  have pcA : cur.pc = BitVec.ofNat 64 (4096 + 4 * 2397) := by simpa [hc] using inv.pc
  let A := workSlot (8 * r + c)
  have runA := run_cell cur (8 * r + c) (by omega) pcA inv.r10
  obtain ⟨aPc, aX10, aMem, aRegs⟩ := cell_fields cur A pcA inv.r10
  -- the decoded value
  have notDone (a : Nat) (ha : a = 0 ∨ a = 8 ∨ a = 16) :
      cur.getMem (A + signExtend12 (BitVec.ofNat 12 a)) = start.getMem (A + signExtend12 (BitVec.ofNat 12 a)) := by
    apply inv.rest
    intro r' c' d
    obtain ⟨hr', hc', d⟩ := d
    exact cell_addr_ne _ _ (by omega) (by omega) (by rcases d with d | ⟨rfl, d⟩ <;> omega) a ha
  have word : shortWord cur A = BitVec.ofInt 64 (B r c) := by
    rw [shortWord_same start cur A (notDone 0 (by omega)) (notDone 8 (by omega)) (notDone 16 (by omega))]
    obtain ⟨neg, dig, st, val⟩ := stored
    rw [shortWord_value st (stores_length_le st 1 (by rw [val]; simpa [limbBase] using small)), val]
  have keep (reg : Reg) (h8 : reg ≠ .x8) (h9 : reg ≠ .x9) (h10 : reg ≠ .x10) :
      (cell cur).getReg reg = cur.getReg reg := aRegs reg h8 h9 h10
  have x10B : (cell cur).getReg .x10 = workSlot (8 * r + (c + 1)) := by
    rw [aX10, inv.r7, brow_next _ (by omega)]; rfl
  have x6B : (cell cur).getReg .x6 = workSlot (8 * r + n) := by
    rw [keep .x6 (by decide) (by decide) (by decide), inv.r6]
  let target : BitVec 64 := BitVec.ofNat 64 (4096 + 4 * (if c + 1 < n then 2397 else 2408))
  have runC : Runs Program.image (cell cur) ((cell cur).setPC target) 1 1 := by
    by_cases more : c + 1 < n
    · have ne : (cell cur).getReg .x10 ≠ (cell cur).getReg .x6 := by
        rw [x10B, x6B]; intro e
        have := workSlot_inj _ _ (by omega) (by omega) e; omega
      have h := run_bne_taken (cell cur) 2407 .x10 .x6 (BitVec.ofInt 13 (-40)) aPc (by decide) rfl ne
      have e : (cell cur).pc + signExtend13 (BitVec.ofInt 13 (-40)) = target := by
        simp only [target, more, ite_true, aPc]; decide
      rwa [e] at h
    · have same : (cell cur).getReg .x10 = (cell cur).getReg .x6 := by
        rw [x10B, x6B, show c + 1 = n by omega]
      have h := run_bne_fall (cell cur) 2407 .x10 .x6 (BitVec.ofInt 13 (-40)) aPc (by decide) rfl same
      simpa only [target, more, ite_false] using h
  refine ⟨(cell cur).setPC target, runA.thenDo runC, ?_⟩
  refine ⟨by simp only [pc_set, target], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_pc, keep .x5 (by decide) (by decide) (by decide), inv.r5]
  · rw [reg_pc, x6B]
  · rw [reg_pc, x10B]
  · rw [reg_pc, keep .x3 (by decide) (by decide) (by decide), inv.r3]
  · rw [reg_pc, keep .x4 (by decide) (by decide) (by decide), inv.r4]
  · rw [reg_pc, keep .x7 (by decide) (by decide) (by decide), inv.r7]
  · intro reg h3 h4 h5 h6 h7 h8 h9 h10
    rw [reg_pc, keep reg h8 h9 h10]; exact inv.regs reg h3 h4 h5 h6 h7 h8 h9 h10
  · intro r' c' d
    rw [mem_pc, aMem]
    by_cases same : r' = r ∧ c' = c
    · obtain ⟨rfl, rfl⟩ := same
      rw [if_pos rfl, word]
    · obtain ⟨hr', hc', d⟩ := d
      have ne : workSlot (8 * r' + c') ≠ A := by
        intro e
        have := workSlot_inj _ _ (by omega) (by omega) e
        apply same; constructor <;> omega
      rw [if_neg ne]
      apply inv.done r' c'
      refine ⟨hr', hc', ?_⟩
      rcases d with d | ⟨rfl, d⟩
      · exact Or.inl d
      · exact Or.inr ⟨rfl, by omega⟩
  · intro a outside
    rw [mem_pc, aMem]
    have ne : a ≠ A := outside r c ⟨hr, hc, Or.inr ⟨rfl, by omega⟩⟩
    rw [if_neg ne]
    apply inv.rest
    intro r' c' d
    obtain ⟨hr', hc', d⟩ := d
    apply outside r' c' ⟨hr', hc', ?_⟩
    rcases d with d | ⟨rfl, d⟩
    · exact Or.inl d
    · exact Or.inr ⟨rfl, by omega⟩

theorem cellLoop (start cur : State) (n r : Nat) (B : Nat → Nat → Int) (hn : n ≤ 8) (hr : r < n)
    (inv0 : CellInv start cur n r 0 B)
    (stored : ∀ c, c < n → StoresInt start (workSlot (8 * r + c)) (B r c))
    (small : ∀ c, c < n → (B r c).natAbs < 2 ^ 32) :
    ∀ m, m ≤ n → ∃ fin, Runs Program.image cur fin (11 * m) (11 * m) ∧ CellInv start fin n r m B := by
  intro m
  induction m with
  | zero => intro _; exact ⟨cur, Runs.zero _ _, inv0⟩
  | succ m ih =>
    intro hm
    obtain ⟨mid, run, inv⟩ := ih (by omega)
    obtain ⟨next, run2, inv2⟩ := cellStep start mid n r m B hn hr (by omega) inv (stored m (by omega))
      (small m (by omega))
    exact ⟨next, run.thenDo run2, inv2⟩

structure RowInv (start cur : State) (n r : Nat) (B : Nat → Nat → Int) : Prop where
  pc : cur.pc = BitVec.ofNat 64 (4096 + 4 * (if r < n then 2395 else 2411))
  r5 : cur.getReg .x5 = workSlot (8 * r)
  r3 : cur.getReg .x3 = workSlot (8 * n)
  r4 : cur.getReg .x4 = BitVec.ofNat 64 (4096 * n)
  r7 : cur.getReg .x7 = 4096#64
  regs : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
    reg ≠ .x10 → cur.getReg reg = start.getReg reg
  done : ∀ r' c', Done n r 0 r' c' → cur.getMem (workSlot (8 * r' + c')) = BitVec.ofInt 64 (B r' c')
  rest : ∀ a, (∀ r' c', Done n r 0 r' c' → a ≠ workSlot (8 * r' + c')) → cur.getMem a = start.getMem a

theorem done_row (n r r' c' : Nat) : Done n r n r' c' ↔ Done n (r + 1) 0 r' c' := by
  unfold Done; constructor
  · rintro ⟨a, b, c⟩; refine ⟨a, b, Or.inl ?_⟩; omega
  · rintro ⟨a, b, c⟩; refine ⟨a, b, ?_⟩; omega

theorem rowStep (start cur : State) (n r : Nat) (B : Nat → Nat → Int) (hn : n ≤ 8) (hr : r < n)
    (inv : RowInv start cur n r B)
    (stored : ∀ c, c < n → StoresInt start (workSlot (8 * r + c)) (B r c))
    (small : ∀ c, c < n → (B r c).natAbs < 2 ^ 32) :
    ∃ next, Runs Program.image cur next (5 + 11 * n) (5 + 11 * n) ∧ RowInv start next n (r + 1) B := by
  have pcH : cur.pc = BitVec.ofNat 64 (4096 + 4 * 2395) := by simpa [hr] using inv.pc
  have runH := run_head cur pcH
  obtain ⟨hPc, hX6, hX10, hMem, hRegs⟩ := head_fields cur n r hr hn pcH inv.r5 inv.r4
  have hkeep (reg : Reg) (h6 : reg ≠ .x6) (h10 : reg ≠ .x10) : (head cur).getReg reg = cur.getReg reg :=
    hRegs reg h6 h10
  have cinv : CellInv start (head cur) n r 0 B := by
    refine ⟨by simpa [show 0 < n by omega] using hPc, ?_, hX6, hX10, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hkeep .x5 (by decide) (by decide), inv.r5]
    · rw [hkeep .x3 (by decide) (by decide), inv.r3]
    · rw [hkeep .x4 (by decide) (by decide), inv.r4]
    · rw [hkeep .x7 (by decide) (by decide), inv.r7]
    · intro reg h3 h4 h5 h6 h7 h8 h9 h10
      rw [hkeep reg h6 h10]; exact inv.regs reg h3 h4 h5 h6 h7 h8 h9 h10
    · intro r' c' d; rw [hMem]; exact inv.done r' c' d
    · intro a outside; rw [hMem]; exact inv.rest a outside
  obtain ⟨fin, runL, linv⟩ := cellLoop start (head cur) n r B hn hr cinv stored small n le_rfl
  have pcT : fin.pc = BitVec.ofNat 64 (4096 + 4 * 2408) := by simpa using linv.pc
  have runT := run_tail fin pcT
  obtain ⟨tPc, tX5, tMem, tRegs⟩ := tail_fields fin r (by omega) pcT linv.r5
  have tkeep (reg : Reg) (h5 : reg ≠ .x5) (h8 : reg ≠ .x8) : (tail fin).getReg reg = fin.getReg reg :=
    tRegs reg h5 h8
  have x3T : (tail fin).getReg .x3 = workSlot (8 * n) := by
    rw [tkeep .x3 (by decide) (by decide), linv.r3]
  let target : BitVec 64 := BitVec.ofNat 64 (4096 + 4 * (if r + 1 < n then 2395 else 2411))
  have runB : Runs Program.image (tail fin) ((tail fin).setPC target) 1 1 := by
    by_cases more : r + 1 < n
    · have ne : (tail fin).getReg .x5 ≠ (tail fin).getReg .x3 := by
        rw [tX5, x3T]; intro e
        have := workSlot_inj _ _ (by omega) (by omega) e; omega
      have h := run_bne_taken (tail fin) 2410 .x5 .x3 (BitVec.ofInt 13 (-60)) tPc (by decide) rfl ne
      have e : (tail fin).pc + signExtend13 (BitVec.ofInt 13 (-60)) = target := by
        simp only [target, more, ite_true, tPc]; decide
      rwa [e] at h
    · have same : (tail fin).getReg .x5 = (tail fin).getReg .x3 := by
        rw [tX5, x3T, show r + 1 = n by omega]
      have h := run_bne_fall (tail fin) 2410 .x5 .x3 (BitVec.ofInt 13 (-60)) tPc (by decide) rfl same
      simpa only [target, more, ite_false] using h
  have runAll := ((runH.thenDo runL).thenDo runT).thenDo runB
  rw [show 2 + 11 * n + 2 + 1 = 5 + 11 * n by ring] at runAll
  refine ⟨(tail fin).setPC target, runAll, ?_⟩
  refine ⟨by simp only [pc_set, target], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_pc, tX5]
  · rw [reg_pc, x3T]
  · rw [reg_pc, tkeep .x4 (by decide) (by decide), linv.r4]
  · rw [reg_pc, tkeep .x7 (by decide) (by decide), linv.r7]
  · intro reg h3 h4 h5 h6 h7 h8 h9 h10
    rw [reg_pc, tkeep reg h5 h8]; exact linv.regs reg h3 h4 h5 h6 h7 h8 h9 h10
  · intro r' c' d
    rw [mem_pc, tMem]; exact linv.done r' c' ((done_row n r r' c').2 d)
  · intro a outside
    rw [mem_pc, tMem]
    exact linv.rest a (fun r' c' d => outside r' c' ((done_row n r r' c').1 d))

theorem rowLoop (start cur : State) (n : Nat) (B : Nat → Nat → Int) (hn : n ≤ 8)
    (inv0 : RowInv start cur n 0 B)
    (stored : ∀ r c, r < n → c < n → StoresInt start (workSlot (8 * r + c)) (B r c))
    (small : ∀ r c, r < n → c < n → (B r c).natAbs < 2 ^ 32) :
    ∀ m, m ≤ n → ∃ fin, Runs Program.image cur fin ((5 + 11 * n) * m) ((5 + 11 * n) * m) ∧
      RowInv start fin n m B := by
  intro m
  induction m with
  | zero => intro _; exact ⟨cur, Runs.zero _ _, inv0⟩
  | succ m ih =>
    intro hm
    obtain ⟨mid, run, inv⟩ := ih (by omega)
    obtain ⟨next, run2, inv2⟩ := rowStep start mid n m B hn (by omega) inv
      (fun c hc => stored m c (by omega) hc) (fun c hc => small m c (by omega) hc)
    refine ⟨next, ?_, inv2⟩
    have := run.thenDo run2
    rwa [show (5 + 11 * n) * m + (5 + 11 * n) = (5 + 11 * n) * (m + 1) by ring] at this

/-! ### Final instructions and the whole conversion -/

def finI : List Instr := [.ADDI .x23 .x23 (BitVec.ofInt 12 (-664)), .JAL .x0 9240]
def fin (s : State) : State := finI.foldl execInstrBr s

theorem fin_fields (s : State) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2411))
    (r23 : s.getReg .x23 = BitVec.ofNat 64 28672) :
    (fin s).pc = BitVec.ofNat 64 (4096 + 4 * 4722) ∧
    (fin s).getReg .x23 = BitVec.ofNat 64 28008 ∧
    (∀ a, (fin s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x23 → (fin s).getReg reg = s.getReg reg) := by
  simp only [fin, finI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, r23]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · decide
  · first | rfl | trivial
  · intro reg h; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_fin (s : State) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2411)) :
    Runs Program.image s (fin s) 2 2 := by
  apply run_path finI [2411, 2412] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [finI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def shadowInCycles (n : Nat) : Nat := 7 + (5 + 11 * n) * n

theorem run_shadowIn (state : State) (n : Nat) (B : Nat → Nat → Int) (positive : 0 < n) (hn : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2390))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (r23 : state.getReg .x23 = BitVec.ofNat 64 28672)
    (stored : ∀ r c, r < n → c < n → StoresInt state (workSlot (8 * r + c)) (B r c))
    (small : ∀ r c, r < n → c < n → (B r c).natAbs < 2 ^ 32) :
    ∃ finish steps, Runs Program.image state finish steps (shadowInCycles n) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 4722) ∧
      finish.getReg .x23 = BitVec.ofNat 64 28008 ∧
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
        reg ≠ .x10 → reg ≠ .x23 → finish.getReg reg = state.getReg reg) ∧
      (∀ r c, r < n → c < n → finish.getMem (workSlot (8 * r + c)) = BitVec.ofInt 64 (B r c)) ∧
      (∀ index, 64 ≤ index → index < 288 → SlotMemoryEq state finish (workSlot index)) := by
  have runS := run_setup state pc
  obtain ⟨sPc, sX5, sX3, sX4, sX7, sMem, sRegs⟩ := setup_fields state n hn pc rn
  have inv0 : RowInv state (setup state) n 0 B := by
    refine ⟨by simpa [positive] using sPc, by simpa using sX5, sX3, sX4, sX7, ?_, ?_, ?_⟩
    · intro reg h3 h4 h5 h6 h7 h8 h9 h10; exact sRegs reg h3 h4 h5 h7
    · intro r' c' d; exfalso; obtain ⟨_, _, d⟩ := d; omega
    · intro a _; exact sMem a
  obtain ⟨mid, runL, linv⟩ := rowLoop state (setup state) n B hn inv0 stored small n le_rfl
  have pcF : mid.pc = BitVec.ofNat 64 (4096 + 4 * 2411) := by simpa using linv.pc
  have r23m : mid.getReg .x23 = BitVec.ofNat 64 28672 := by
    rw [linv.regs .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r23]
  obtain ⟨fPc, fX23, fMem, fRegs⟩ := fin_fields mid pcF r23m
  have runAll := (runS.thenDo runL).thenDo (run_fin mid pcF)
  rw [show 5 + (5 + 11 * n) * n + 2 = shadowInCycles n by unfold shadowInCycles; ring] at runAll
  refine ⟨fin mid, shadowInCycles n, runAll, fPc, fX23, ?_, ?_, ?_⟩
  · intro reg h3 h4 h5 h6 h7 h8 h9 h10 h23
    rw [fRegs reg h23, linv.regs reg h3 h4 h5 h6 h7 h8 h9 h10]
  · intro r c hr hc
    rw [fMem]; exact linv.done r c ⟨hr, hc, Or.inl hr⟩
  · intro index lo hi offset ho
    rw [fMem]
    apply linv.rest
    intro r' c' d
    obtain ⟨hr', hc', _⟩ := d
    have := slots_ne index (8 * r' + c') offset 0 hi (by omega) ho (by decide) (by omega)
    simpa [wordAddress] using this

end ShadowIn
end HermiteSVP.RiscvCandidate.MainExecution
