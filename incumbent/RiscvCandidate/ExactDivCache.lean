import RiscvCandidate.ExtractFast
import RiscvCandidate.H64Pack

/-!
The divisor cache of `exact_div` (image words 2357..2362).

After the Newton inverse, word 1457 jumps to a six-word block that stores the
prepared divisor data at the top of work slot 281, above every extracted digit:
the trailing bit count `t` (offset 4088), the address of the first nonzero divisor
limb (4080), the inverse (4072) and the end address of the shifted divisor digits
(4064). The block then jumps to `cpk` (3207, `H64Pack`), which also packs the shifted divisor digits two per
word (offsets 2064..), caches the 64-bit inverse (4056) and the end of the packed divisor (4048), and continues
with the column setup at 1841. The cached data,
together with the shifted divisor digits that slot 281 already holds, lets a later
division by the same divisor skip the whole divisor preparation.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Address of a cache word in slot 281. -/
def cAddr (offset : Nat) : BitVec 64 := wordAddress (workSlot 281) offset

theorem cAddr4088 : cAddr 4088 = 0x219FF8#64 := by decide
theorem cAddr4080 : cAddr 4080 = 0x219FF0#64 := by decide
theorem cAddr4072 : cAddr 4072 = 0x219FE8#64 := by decide
theorem cAddr4064 : cAddr 4064 = 0x219FE0#64 := by decide

theorem lui538 : BitVec.signExtend 64 (BitVec.zeroExtend 32 (538 : BitVec 20) <<< 12) = 0x21A000#64 := by
  decide

def cacheInstructions : List Instr :=
  [.LUI .x13 538, .SD .x13 .x4 (BitVec.ofInt 12 (-8)), .SD .x13 .x12 (BitVec.ofInt 12 (-16)),
   .SD .x13 .x7 (BitVec.ofInt 12 (-24)), .SD .x13 .x11 (BitVec.ofInt 12 (-32)),
   .JAL .x0 3380]
def cacheEnd (state : State) : State := cacheInstructions.foldl execInstrBr state

theorem extN8 : signExtend12 (BitVec.ofInt 12 (-8)) = 0#64 - 8#64 := by decide
theorem extN16 : signExtend12 (BitVec.ofInt 12 (-16)) = 0#64 - 16#64 := by decide
theorem extN24 : signExtend12 (BitVec.ofInt 12 (-24)) = 0#64 - 24#64 := by decide
theorem extN32 : signExtend12 (BitVec.ofInt 12 (-32)) = 0#64 - 32#64 := by decide

theorem cacheEnd_fields (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2357)) :
    (cacheEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 3207) ∧
    (cacheEnd state).getReg .x13 = 0x21A000#64 ∧
    (∀ address, (cacheEnd state).getMem address =
      if address = cAddr 4064 then state.getReg .x11 else
      if address = cAddr 4072 then state.getReg .x7 else
      if address = cAddr 4080 then state.getReg .x12 else
      if address = cAddr 4088 then state.getReg .x4 else state.getMem address) ∧
    (∀ reg, reg ≠ .x13 → (cacheEnd state).getReg reg = state.getReg reg) := by
  simp only [cacheEnd, cacheInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set,
    reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, pc, lui538, extN8, extN16, extN24, extN32,
    cAddr4064, cAddr4072, cAddr4080, cAddr4088]
  refine ⟨?_, trivial, fun address => ?_, ?_⟩
  · simp [signExtend21]
  · have e1 : (0x21A000#64 + (0#64 - 32#64)) = 0x219FE0#64 := by decide
    have e2 : (0x21A000#64 + (0#64 - 24#64)) = 0x219FE8#64 := by decide
    have e3 : (0x21A000#64 + (0#64 - 16#64)) = 0x219FF0#64 := by decide
    have e4 : (0x21A000#64 + (0#64 - 8#64)) = 0x219FF8#64 := by decide
    simp only [e1, e2, e3, e4]
  · intro reg h; cases reg <;> simp_all [reg_zero]

theorem run_cache (state : State) (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2357)) :
    Runs Program.image state (cacheEnd state) 6 6 := by
  apply run_path cacheInstructions [2357, 2358, 2359, 2360, 2361, 2362] state rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;>
      simp [cacheInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega
  · intro i; fin_cases i <;> decide
  · intro k; fin_cases k
    · rfl
    · refine store_valid _ _ _ _ 281 4088 (by decide) (by decide) (by decide) ?_
      simp only [cacheInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, lui538, extN8,
        wordAddress, slot281, List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte]
      first | rfl | bv_omega
    · refine store_valid _ _ _ _ 281 4080 (by decide) (by decide) (by decide) ?_
      simp only [cacheInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, reg_setMem, lui538, extN16,
        wordAddress, slot281, List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte]
      first | rfl | bv_omega
    · refine store_valid _ _ _ _ 281 4072 (by decide) (by decide) (by decide) ?_
      simp only [cacheInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, reg_setMem, lui538, extN24,
        wordAddress, slot281, List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte]
      first | rfl | bv_omega
    · refine store_valid _ _ _ _ 281 4064 (by decide) (by decide) (by decide) ?_
      simp only [cacheInstructions, List.take, List.foldl, execInstrBr, reg_pc, reg_set, reg_setMem, lui538, extN32,
        wordAddress, slot281, List.getElem_cons_succ, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte]
      first | rfl | bv_omega
    · rfl
  · intro i; fin_cases i <;> rfl

/-- The shifted divisor digits and cache words for divisor digits `dd` stored in slot `den`. -/
def PreparedDigits (state : State) (den : Nat) (dd : List Nat) : Prop :=
  ∃ a, a < dd.length ∧ (∀ i < a, dd.getD i 0 = 0) ∧ dd.getD a 0 ≠ 0 ∧
    (∀ x < dd.length - a, state.getMem (wordAddress (workSlot 281) (16 + 8 * x)) =
      BitVec.ofNat 64 (shiftedDigit (fun k => dd.getD k 0) dd.length a (ctzAll (dd.getD a 0)).2 x)) ∧
    state.getMem (cAddr 4088) = BitVec.ofNat 64 (ctzAll (dd.getD a 0)).2 ∧
    state.getMem (cAddr 4080) = wordAddress (workSlot den) (16 + 8 * a) ∧
    state.getMem (cAddr 4072) =
      newton (BitVec.ofNat 64 (shiftedDigit (fun k => dd.getD k 0) dd.length a (ctzAll (dd.getD a 0)).2 0)) ∧
    state.getMem (cAddr 4064) = wordAddress (workSlot 281) (16 + 8 * (dd.length - a)) ∧
    (∀ k < (dd.length - a + 1) / 2, state.getMem (pAddr k) =
      BitVec.ofNat 64 (pairF (shiftedDigit (fun k => dd.getD k 0) dd.length a (ctzAll (dd.getD a 0)).2) k)) ∧
    pairF (shiftedDigit (fun k => dd.getD k 0) dd.length a (ctzAll (dd.getD a 0)).2) 0 *
      (state.getMem inv64Addr).toNat % 2 ^ 64 = 1 ∧
    state.getMem pendAddr = pAddr ((dd.length - a + 1) / 2)

/-- Slot `den` holds the positive divisor `divisor`, and slot 281 holds its prepared form. -/
def Prepared (state : State) (den : Nat) (divisor : Int) : Prop :=
  ∃ dd, Stores state (workSlot den) false dd ∧ (limbValue dd : Int) = divisor ∧ PreparedDigits state den dd

theorem stores_frame {start finish : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores start address negative digits) (frame : SlotMemoryEq start finish address) :
    Stores finish address negative digits := by
  have sign : finish.getMem address = start.getMem address := by
    simpa [wordAddress] using frame 0 (by decide)
  have length : finish.getMem (address + 8#64) = start.getMem (address + 8#64) := frame 8 (by decide)
  refine ⟨sign.trans stored.1, length.trans stored.2.1, stored.2.2.1, stored.2.2.2.1,
    stored.2.2.2.2.1, stored.2.2.2.2.2.1, ?_⟩
  intro i
  exact (frame (16 + 8 * i.val) (by have h := stored.2.2.1; change digits.length ≤ 256 at h; omega)).trans
    (stored.2.2.2.2.2.2 i)

theorem PreparedDigits.frame {start finish : State} {den : Nat} {dd : List Nat}
    (prepared : PreparedDigits start den dd) (hD : dd.length ≤ 256)
    (frame : SlotMemoryEq start finish (workSlot 281)) : PreparedDigits finish den dd := by
  obtain ⟨a, haD, hlow, hne, digits, c1, c2, c3, c4, c5, c6, c7⟩ := prepared
  refine ⟨a, haD, hlow, hne, fun x hx => (frame _ (by omega)).trans (digits x hx), ?_, ?_, ?_, ?_,
    fun k hk => (frame (2064 + 8 * k) (by omega)).trans (c5 k hk), ?_, ?_⟩
  · exact (frame 4088 (by decide)).trans c1
  · exact (frame 4080 (by decide)).trans c2
  · exact (frame 4072 (by decide)).trans c3
  · exact (frame 4064 (by decide)).trans c4
  · show _ * (finish.getMem (wordAddress (workSlot 281) 4056)).toNat % _ = 1
    rw [frame 4056 (by decide)]; exact c6
  · exact (frame 4048 (by decide)).trans c7

theorem Prepared.frame {start finish : State} {den : Nat} {divisor : Int}
    (prepared : Prepared start den divisor)
    (slot : SlotMemoryEq start finish (workSlot den)) (cache : SlotMemoryEq start finish (workSlot 281)) :
    Prepared finish den divisor := by
  obtain ⟨dd, stored, value, digits⟩ := prepared
  exact ⟨dd, stores_frame stored slot, value, digits.frame stored.2.2.1 cache⟩

end HermiteSVP.RiscvCandidate.ExactDiv
