import RiscvCandidate.ShadowIn

/-!
Exit conversion from the shadow basis (word 178 and image words 2413..2435).

When the LLL loop ends, the guard at 172 branches to word 178, which jumps here.
For each coordinate c < n of the first basis row, the block reads the signed
64-bit shadow word at offset 0 of slot c and writes the canonical integer back
(sign, limb count and both 32-bit limbs), then jumps to the output code at 489.
-/
namespace HermiteSVP.RiscvCandidate.MainExecution
namespace ShadowOut

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramSetWord ExactDiv
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem row0_end (n : Nat) (hn : n ≤ 8) :
    BitVec.ofNat 64 n <<< (12 : BitVec 6).toNat + 0x100000#64 = workSlot n := by
  apply BitVec.eq_of_toNat_eq
  rw [workSlot_toNat _ (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp only [show (12 : BitVec 6).toNat = 12 from rfl, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

def setupI : List Instr :=
  [.LUI .x5 256, .SLLI .x3 .x18 12, .ADD .x3 .x3 .x5, .LUI .x7 1, .ADDI .x1 .x0 (BitVec.ofInt 12 (-1)),
   .SRLI .x1 .x1 32]
def setup (s : State) : State := setupI.foldl execInstrBr s

set_option maxRecDepth 100000 in
theorem setup_fields (s : State) (n : Nat) (hn : n ≤ 8) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2413))
    (rn : s.getReg .x18 = BitVec.ofNat 64 n) :
    (setup s).pc = BitVec.ofNat 64 (4096 + 4 * 2419) ∧
    (setup s).getReg .x5 = workSlot 0 ∧
    (setup s).getReg .x3 = workSlot n ∧
    (setup s).getReg .x7 = 4096#64 ∧
    (setup s).getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
    (∀ a, (setup s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x7 → (setup s).getReg reg = s.getReg reg) := by
  simp only [setup, setupI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, pc, rn,
    brow_lui256, brow_lui1, row0_end n hn, ExactDiv.reg_zero, brow_mask]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · exact ShadowIn.slot0
  · first | rfl | trivial
  · first | rfl | trivial
  · first | rfl | trivial
  · first | rfl | trivial
  · intro reg h1 h3 h5 h7; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_setup (s : State) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2413)) :
    Runs Program.image s (setup s) 6 6 := by
  apply run_path setupI [2413, 2414, 2415, 2416, 2417, 2418] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [setupI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

def bodyI : List Instr :=
  [.LD .x12 .x5 0, .SLT .x11 .x12 .x0, .SUB .x13 .x0 .x11, .XOR .x12 .x12 .x13, .SUB .x12 .x12 .x13,
   .SRLI .x13 .x12 32, .SLTU .x14 .x0 .x13, .SLTU .x8 .x0 .x12, .ADD .x14 .x14 .x8, .AND .x8 .x12 .x1,
   .SD .x5 .x11 0, .SD .x5 .x14 8, .SD .x5 .x8 16, .SD .x5 .x13 24, .ADD .x5 .x5 .x7]
def body (s : State) : State := bodyI.foldl execInstrBr s

set_option maxRecDepth 100000 in
theorem body_fields (s : State) (T : BitVec 64) (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2419))
    (r1 : s.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1)) (r5 : s.getReg .x5 = T) :
    (body s).pc = BitVec.ofNat 64 (4096 + 4 * 2434) ∧
    (body s).getReg .x5 = T + s.getReg .x7 ∧
    (body s).getMem (T + 0#64) = (if wordNegative (s.getMem (T + 0#64)) then (1 : BitVec 64) else 0) ∧
    (body s).getMem (T + 8#64) = BitVec.ofNat 64 (wordDigits (wordMagnitude (s.getMem (T + 0#64)))).length ∧
    (body s).getMem (T + 16#64) = BitVec.ofNat 64 ((wordMagnitude (s.getMem (T + 0#64))).toNat % 2 ^ 32) ∧
    (body s).getMem (T + 24#64) = BitVec.ofNat 64 ((wordMagnitude (s.getMem (T + 0#64))).toNat / 2 ^ 32) ∧
    (∀ address, address ≠ T + 0#64 → address ≠ T + 8#64 → address ≠ T + 16#64 → address ≠ T + 24#64 →
      (body s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 →
      (body s).getReg reg = s.getReg reg) := by
  have o := brow_offs T
  simp only [body, bodyI, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, ExactDiv.reg_setMem, ExactDiv.mem_set, reduceCtorEq, ↓reduceIte, pc,
    ExactDiv.reg_zero, ext0, ext8, ext16, ext24, r1, r5]
  rw [brow_negmag]
  try simp only [brow_hi, brow_lo]
  try simp only [brow_len]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := o
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · first | rfl | trivial
  · simp only [o1, o2, o3, if_false]; rfl
  · simp only [o4, o5, if_false]
  · simp only [o6, if_false]
  · simp only [if_true]
  · intro address a0 a8 a16 a24; simp only [a0, a8, a16, a24, if_false]
  · intro reg h5 h8 h11 h12 h13 h14; cases reg <;> simp_all [ExactDiv.reg_zero]

theorem run_body (s : State) (T : Nat) (hT : T < 288)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2419)) (r5 : s.getReg .x5 = workSlot T) :
    Runs Program.image s (body s) 15 15 := by
  have h := run_pathPriced bodyI
    [2419,2420,2421,2422,2423,2424,2425,2426,2427,2428,2429,2430,2431,2432,2433] s rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [bodyI, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro k; fin_cases k
      · exact slot_load _ _ _ _ T hT (by simpa [bodyI] using r5) (by decide)
      all_goals first
        | rfl
        | exact slot_store _ _ _ _ T hT (by simp [bodyI, execInstrBr, reg_pc, reg_set, ExactDiv.reg_setMem, mem_pc, r5]) (by decide))
  exact h

structure OutInv (start cur : State) (n c : Nat) (v : Nat → Int) : Prop where
  pc : cur.pc = BitVec.ofNat 64 (4096 + 4 * (if c < n then 2419 else 2435))
  r5 : cur.getReg .x5 = workSlot c
  r3 : cur.getReg .x3 = workSlot n
  r7 : cur.getReg .x7 = 4096#64
  r1 : cur.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1)
  regs : ∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 →
    reg ≠ .x13 → reg ≠ .x14 → cur.getReg reg = start.getReg reg
  done : ∀ c', c' < c → StoresInt cur (workSlot c') (v c')
  rest : ∀ c', c ≤ c' → c' < n → cur.getMem (workSlot c') = start.getMem (workSlot c')

theorem word_ne (X Y p q : Nat) (hX : X < 288) (hY : Y < 288) (ne : X ≠ Y) (hp : p < 4096) (hq : q < 4096) :
    workSlot X + BitVec.ofNat 64 p ≠ workSlot Y + BitVec.ofNat 64 q := by
  have h := slots_ne X Y p q hX hY hp hq ne
  simpa [wordAddress] using h

theorem outStep (start cur : State) (n c : Nat) (v : Nat → Int) (hn : n ≤ 8) (hc : c < n)
    (inv : OutInv start cur n c v)
    (shadow : start.getMem (workSlot c) = BitVec.ofInt 64 (v c)) (small : (v c).natAbs < 2 ^ 63) :
    ∃ next, Runs Program.image cur next 16 16 ∧ OutInv start next n (c + 1) v := by
  have pcA : cur.pc = BitVec.ofNat 64 (4096 + 4 * 2419) := by simpa [hc] using inv.pc
  let T := workSlot c
  have runA := run_body cur c (by omega) pcA inv.r5
  obtain ⟨aPc, aX5, m0, m8, m16, m24, aMem, aRegs⟩ := body_fields cur T pcA inv.r1 inv.r5
  have w : cur.getMem (T + 0#64) = BitVec.ofInt 64 (v c) := by
    rw [BitVec.add_zero, inv.rest c le_rfl hc, shadow]
  have keep (reg : Reg) (h5 : reg ≠ .x5) (h8 : reg ≠ .x8) (h11 : reg ≠ .x11) (h12 : reg ≠ .x12)
      (h13 : reg ≠ .x13) (h14 : reg ≠ .x14) : (body cur).getReg reg = cur.getReg reg :=
    aRegs reg h5 h8 h11 h12 h13 h14
  have x5B : (body cur).getReg .x5 = workSlot (c + 1) := by
    rw [aX5, inv.r7, brow_next _ (by omega)]
  have x3B : (body cur).getReg .x3 = workSlot n := by
    rw [keep .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), inv.r3]
  let target : BitVec 64 := BitVec.ofNat 64 (4096 + 4 * (if c + 1 < n then 2419 else 2435))
  have runC : Runs Program.image (body cur) ((body cur).setPC target) 1 1 := by
    by_cases more : c + 1 < n
    · have ne : (body cur).getReg .x5 ≠ (body cur).getReg .x3 := by
        rw [x5B, x3B]; intro e
        have := workSlot_inj _ _ (by omega) (by omega) e; omega
      have h := run_bne_taken (body cur) 2434 .x5 .x3 (BitVec.ofInt 13 (-60)) aPc (by decide) rfl ne
      have e : (body cur).pc + signExtend13 (BitVec.ofInt 13 (-60)) = target := by
        simp only [target, more, ite_true, aPc]; decide
      rwa [e] at h
    · have same : (body cur).getReg .x5 = (body cur).getReg .x3 := by
        rw [x5B, x3B, show c + 1 = n by omega]
      have h := run_bne_fall (body cur) 2434 .x5 .x3 (BitVec.ofInt 13 (-60)) aPc (by decide) rfl same
      simpa only [target, more, ite_false] using h
  have frame (X : Nat) (hX : X < 288) (ne : X ≠ c) (p : Nat) (hp : p < 4096) :
      ((body cur).setPC target).getMem (workSlot X + BitVec.ofNat 64 p) = cur.getMem (workSlot X + BitVec.ofNat 64 p) := by
    rw [mem_pc]
    apply aMem
    · exact word_ne X c p 0 hX (by omega) ne hp (by decide)
    · exact word_ne X c p 8 hX (by omega) ne hp (by decide)
    · exact word_ne X c p 16 hX (by omega) ne hp (by decide)
    · exact word_ne X c p 24 hX (by omega) ne hp (by decide)
  refine ⟨(body cur).setPC target, runA.thenDo runC, ?_⟩
  refine ⟨by simp only [pc_set, target], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_pc, x5B]
  · rw [reg_pc, x3B]
  · rw [reg_pc, keep .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), inv.r7]
  · rw [reg_pc, keep .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), inv.r1]
  · intro reg h1 h3 h5 h7 h8 h11 h12 h13 h14
    rw [reg_pc, keep reg h5 h8 h11 h12 h13 h14]; exact inv.regs reg h1 h3 h5 h7 h8 h11 h12 h13 h14
  · intro c' hc'
    by_cases same : c' = c
    · subst same
      have value : (BitVec.ofInt 64 (v c')).toInt = v c' := by
        rw [BitVec.toInt_ofInt_eq_self] <;> omega
      rw [← value]
      rw [w] at m0 m8 m16 m24
      apply brow_stores
      · rw [mem_pc]; exact m0
      · rw [mem_pc]; exact m8
      · rw [mem_pc]; exact m16
      · rw [mem_pc]; exact m24
    · apply (inv.done c' (by omega)).frame
      intro offset ho
      have f := frame c' (by omega) same offset ho
      simpa [wordAddress] using f
  · intro c' lo hi
    have f := frame c' (by omega) (by omega) 0 (by decide)
    have e : workSlot c' + BitVec.ofNat 64 0 = workSlot c' := by simp
    rw [e] at f
    rw [f]; exact inv.rest c' (by omega) hi

theorem outLoop (start cur : State) (n : Nat) (v : Nat → Int) (hn : n ≤ 8)
    (inv0 : OutInv start cur n 0 v)
    (shadow : ∀ c, c < n → start.getMem (workSlot c) = BitVec.ofInt 64 (v c))
    (small : ∀ c, c < n → (v c).natAbs < 2 ^ 63) :
    ∀ m, m ≤ n → ∃ fin, Runs Program.image cur fin (16 * m) (16 * m) ∧ OutInv start fin n m v := by
  intro m
  induction m with
  | zero => intro _; exact ⟨cur, Runs.zero _ _, inv0⟩
  | succ m ih =>
    intro hm
    obtain ⟨mid, run, inv⟩ := ih (by omega)
    obtain ⟨next, run2, inv2⟩ := outStep start mid n m v hn (by omega) inv (shadow m (by omega))
      (small m (by omega))
    exact ⟨next, run.thenDo run2, inv2⟩

def shadowOutCycles (n : Nat) : Nat := 8 + 16 * n

theorem run_shadowOut (state : State) (n : Nat) (v : Nat → Int) (positive : 0 < n) (hn : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 178))
    (rn : state.getReg .x18 = BitVec.ofNat 64 n)
    (shadow : ∀ c, c < n → state.getMem (workSlot c) = BitVec.ofInt 64 (v c))
    (small : ∀ c, c < n → (v c).natAbs < 2 ^ 63) :
    ∃ finish, Runs Program.image state finish (shadowOutCycles n) (shadowOutCycles n) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 489) ∧
      finish.getReg .x18 = BitVec.ofNat 64 n ∧
      (∀ c, c < n → StoresInt finish (workSlot c) (v c)) := by
  have runJ := MulWide.run_jal0' state 178 8940 pc (by decide) rfl
  let s1 := execInstrBr state (.JAL .x0 8940)
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 2413) := by rw [MulWide.jal0_pc', pc]; decide
  have mem1 : ∀ a, s1.getMem a = state.getMem a := fun a => MulWide.jal0_mem' state _ a
  have runS := run_setup s1 pc1
  obtain ⟨sPc, sX5, sX3, sX7, sX1, sMem, sRegs⟩ := setup_fields s1 n hn pc1 (by rw [MulWide.jal0_regs']; exact rn)
  have inv0 : OutInv state (setup s1) n 0 v := by
    refine ⟨by simpa [positive] using sPc, sX5, sX3, sX7, sX1, ?_, ?_, ?_⟩
    · intro reg h1 h3 h5 h7 h8 h11 h12 h13 h14
      rw [sRegs reg h1 h3 h5 h7, MulWide.jal0_regs']
    · intro c' h; omega
    · intro c' _ _; rw [sMem, mem1]
  obtain ⟨mid, runL, linv⟩ := outLoop state (setup s1) n v hn inv0 shadow small n le_rfl
  have pcF : mid.pc = BitVec.ofNat 64 (4096 + 4 * 2435) := by simpa using linv.pc
  have runF := MulWide.run_jal0' mid 2435 (BitVec.ofInt 21 (-7784)) pcF (by decide) rfl
  have runAll := ((runJ.thenDo runS).thenDo runL).thenDo runF
  rw [show 1 + 6 + 16 * n + 1 = shadowOutCycles n by unfold shadowOutCycles; ring] at runAll
  refine ⟨_, runAll, ?_, ?_, ?_⟩
  · rw [MulWide.jal0_pc', pcF]; decide
  · rw [MulWide.jal0_regs', linv.regs .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), rn]
  · intro c hc
    exact (linv.done c hc).frame (fun _ _ => MulWide.jal0_mem' mid _ _)

end ShadowOut
end HermiteSVP.RiscvCandidate.MainExecution
