import Submission.WideOutputMath

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice StraightExecution

variable {whole : Image} {regions : Option MemoryRegions} {leaf : Nat}
variable (bounded : leaf+29<2^40) (placed : Placed whole leaf)

def prepBlock : List Instr := [.LD .x2 .x29 8,.SUB .x3 .x29 .x2,.DIVU .x3 .x3 .x30,.SUB .x4 .x20 .x2,.SRLI .x4 .x4 3,.MUL .x4 .x4 .x3,.ADD .x4 .x4 .x2,.ADD .x5 .x4 .x3,.LD .x6 .x18 (-16),.LD .x7 .x18 (-8),.SUB .x8 .x0 .x7,.ADDI .x9 .x18 0,.ADDI .x10 .x0 0]
def prep (s : State) : State := runBlock prepBlock s
theorem prep_adv : ∀ i ∈ prepBlock, Advances i := by
  intro i member
  simp only [prepBlock,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> intro s <;> rfl
theorem prep_pc (s : State) : (prep s).pc=s.pc+52 := block_pc prepBlock prep_adv s
include bounded placed in theorem prep_at (s : State) (pc : s.pc=pcAt (leaf+0))
    (access0 : Digit32FloorEntry.Read whole regions (s.getReg .x29+8))
    (access8 : Digit32FloorEntry.Read whole regions (s.getReg .x18-16))
    (access9 : Digit32FloorEntry.Read whole regions (s.getReg .x18-8))
    : Cps whole regions s (prep s) 13 17 := by
  have safe : Safe whole regions prepBlock s := by
    have h0 := Digit32FloorEntry.load_ok whole regions s .x2 .x29 8
      (by simpa [signExtend12,BitVec.sub_eq_add_neg] using access0)
    let s1 := execInstrBr s (.LD .x2 .x29 8)
    have h1 := FixedMemorySafety.pure_ok whole regions s1 (.SUB .x3 .x29 .x2) rfl
    let s2 := execInstrBr s1 (.SUB .x3 .x29 .x2)
    have h2 : instructionMemoryAllowed regions whole s2 (.base (.DIVU .x3 .x3 .x30))=true ∧
        ordinaryStep s2 (.base (.DIVU .x3 .x3 .x30))=some (execInstrBr s2 (.DIVU .x3 .x3 .x30)) := by
      constructor
      · cases regions <;> rfl
      · rfl
    let s3 := execInstrBr s2 (.DIVU .x3 .x3 .x30)
    have h3 := FixedMemorySafety.pure_ok whole regions s3 (.SUB .x4 .x20 .x2) rfl
    let s4 := execInstrBr s3 (.SUB .x4 .x20 .x2)
    have h4 := FixedMemorySafety.pure_ok whole regions s4 (.SRLI .x4 .x4 3) rfl
    let s5 := execInstrBr s4 (.SRLI .x4 .x4 3)
    have h5 := FixedMemorySafety.pure_ok whole regions s5 (.MUL .x4 .x4 .x3) rfl
    let s6 := execInstrBr s5 (.MUL .x4 .x4 .x3)
    have h6 := FixedMemorySafety.pure_ok whole regions s6 (.ADD .x4 .x4 .x2) rfl
    let s7 := execInstrBr s6 (.ADD .x4 .x4 .x2)
    have h7 := FixedMemorySafety.pure_ok whole regions s7 (.ADD .x5 .x4 .x3) rfl
    let s8 := execInstrBr s7 (.ADD .x5 .x4 .x3)
    have p8 : s8.getReg .x18=s.getReg .x18 := rfl
    have h8 := Digit32FloorEntry.load_ok whole regions s8 .x6 .x18 (-16)
      (by rw [p8];simpa [signExtend12,BitVec.sub_eq_add_neg] using access8)
    let s9 := execInstrBr s8 (.LD .x6 .x18 (-16))
    have p9 : s9.getReg .x18=s.getReg .x18 := rfl
    have h9 := Digit32FloorEntry.load_ok whole regions s9 .x7 .x18 (-8)
      (by rw [p9];simpa [signExtend12,BitVec.sub_eq_add_neg] using access9)
    let s10 := execInstrBr s9 (.LD .x7 .x18 (-8))
    have h10 := FixedMemorySafety.pure_ok whole regions s10 (.SUB .x8 .x0 .x7) rfl
    let s11 := execInstrBr s10 (.SUB .x8 .x0 .x7)
    have h11 := FixedMemorySafety.pure_ok whole regions s11 (.ADDI .x9 .x18 0) rfl
    let s12 := execInstrBr s11 (.ADDI .x9 .x18 0)
    have h12 := FixedMemorySafety.pure_ok whole regions s12 (.ADDI .x10 .x0 0) rfl
    exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2,h12.1,h12.2,True.intro⟩
  intro fuel
  exact block_at prepBlock prep_adv whole (leaf+0) (by change _+13<2^40;omega)
    (by intro j hj;change j<13 at hj;rw [show leaf+0+j=leaf+(0+j) by omega, placed (0+j) (by omega)]
        interval_cases j <;> rfl) s pc fuel regions safe
theorem prep_reg (s : State) (r : Reg) (kept : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x9,.x10]) : (prep s).getReg r=s.getReg r := by
  cases r <;> simp at kept <;> rfl
theorem prep_mem (s : State) : (prep s).mem=s.mem := rfl

def zeroLowBlock : List Instr := [.ADDI .x11 .x0 0]
def zeroLow (s : State) : State := runBlock zeroLowBlock s
theorem zeroLow_adv : ∀ i ∈ zeroLowBlock, Advances i := by
  exact SignedControl.advances_of_all _ (by rfl)
theorem zeroLow_pc (s : State) : (zeroLow s).pc=s.pc+4 := block_pc zeroLowBlock zeroLow_adv s
include bounded placed in theorem zeroLow_at (s : State) (pc : s.pc=pcAt (leaf+13))
    : Cps whole regions s (zeroLow s) 1 1 := by
  have safe : Safe whole regions zeroLowBlock s := by
    have h0 := FixedMemorySafety.pure_ok whole regions s (.ADDI .x11 .x0 0) rfl
    exact ⟨h0.1,h0.2,True.intro⟩
  intro fuel
  exact block_at zeroLowBlock zeroLow_adv whole (leaf+13) (by change _+1<2^40;omega)
    (by intro j hj;change j<1 at hj;rw [show leaf+13+j=leaf+(13+j) by omega, placed (13+j) (by omega)]
        interval_cases j <;> rfl) s pc fuel regions safe
theorem zeroLow_reg (s : State) (r : Reg) (kept : r∉[.x11]) : (zeroLow s).getReg r=s.getReg r := by
  cases r <;> simp at kept <;> rfl
theorem zeroLow_mem (s : State) : (zeroLow s).mem=s.mem := rfl

def lowBlock : List Instr := [.LD .x11 .x9 0,.ADDI .x12 .x10 1]
def low (s : State) : State := runBlock lowBlock s
theorem low_adv : ∀ i ∈ lowBlock, Advances i := by
  exact SignedControl.advances_of_all _ (by rfl)
theorem low_pc (s : State) : (low s).pc=s.pc+8 := block_pc lowBlock low_adv s
include bounded placed in theorem low_at (s : State) (pc : s.pc=pcAt (leaf+15))
    (access0 : Digit32FloorEntry.Read whole regions (s.getReg .x9))
    : Cps whole regions s (low s) 2 2 := by
  have safe : Safe whole regions lowBlock s := by
    have h0 := Digit32FloorEntry.load_ok whole regions s .x11 .x9 0
      (by simpa [signExtend12,BitVec.sub_eq_add_neg] using access0)
    let s1 := execInstrBr s (.LD .x11 .x9 0)
    have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x12 .x10 1) rfl
    exact ⟨h0.1,h0.2,h1.1,h1.2,True.intro⟩
  intro fuel
  exact block_at lowBlock low_adv whole (leaf+15) (by change _+2<2^40;omega)
    (by intro j hj;change j<2 at hj;rw [show leaf+15+j=leaf+(15+j) by omega, placed (15+j) (by omega)]
        interval_cases j <;> rfl) s pc fuel regions safe
theorem low_reg (s : State) (r : Reg) (kept : r∉[.x11,.x12]) : (low s).getReg r=s.getReg r := by
  cases r <;> simp at kept <;> rfl
theorem low_mem (s : State) : (low s).mem=s.mem := rfl

def highBlock : List Instr := [.LD .x12 .x9 8,.SLLI .x12 .x12 32,.OR .x11 .x11 .x12]
def high (s : State) : State := runBlock highBlock s
theorem high_adv : ∀ i ∈ highBlock, Advances i := by
  exact SignedControl.advances_of_all _ (by rfl)
theorem high_pc (s : State) : (high s).pc=s.pc+12 := block_pc highBlock high_adv s
include bounded placed in theorem high_at (s : State) (pc : s.pc=pcAt (leaf+18))
    (access0 : Digit32FloorEntry.Read whole regions (s.getReg .x9+8))
    : Cps whole regions s (high s) 3 3 := by
  have safe : Safe whole regions highBlock s := by
    have h0 := Digit32FloorEntry.load_ok whole regions s .x12 .x9 8
      (by simpa [signExtend12,BitVec.sub_eq_add_neg] using access0)
    let s1 := execInstrBr s (.LD .x12 .x9 8)
    have h1 := FixedMemorySafety.pure_ok whole regions s1 (.SLLI .x12 .x12 32) rfl
    let s2 := execInstrBr s1 (.SLLI .x12 .x12 32)
    have h2 := FixedMemorySafety.pure_ok whole regions s2 (.OR .x11 .x11 .x12) rfl
    exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,True.intro⟩
  intro fuel
  exact block_at highBlock high_adv whole (leaf+18) (by change _+3<2^40;omega)
    (by intro j hj;change j<3 at hj;rw [show leaf+18+j=leaf+(18+j) by omega, placed (18+j) (by omega)]
        interval_cases j <;> rfl) s pc fuel regions safe
theorem high_reg (s : State) (r : Reg) (kept : r∉[.x11,.x12]) : (high s).getReg r=s.getReg r := by
  cases r <;> simp at kept <;> rfl
theorem high_mem (s : State) : (high s).mem=s.mem := rfl

def finishBlock : List Instr := [.XOR .x11 .x11 .x8,.ADD .x12 .x11 .x7,.SLTU .x7 .x12 .x11,.SD .x4 .x12 0,.ADDI .x4 .x4 8,.ADDI .x9 .x9 16,.ADDI .x10 .x10 2]
def finish (s : State) : State := runBlock finishBlock s
theorem finish_adv : ∀ i ∈ finishBlock, Advances i := by
  exact SignedControl.advances_of_all _ (by rfl)
theorem finish_pc (s : State) : (finish s).pc=s.pc+28 := block_pc finishBlock finish_adv s
include bounded placed in theorem finish_at (s : State) (pc : s.pc=pcAt (leaf+21))
    (access3 : Digit32FloorEntry.Write whole regions (s.getReg .x4))
    : Cps whole regions s (finish s) 7 7 := by
  have safe : Safe whole regions finishBlock s := by
    have h0 := FixedMemorySafety.pure_ok whole regions s (.XOR .x11 .x11 .x8) rfl
    let s1 := execInstrBr s (.XOR .x11 .x11 .x8)
    have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADD .x12 .x11 .x7) rfl
    let s2 := execInstrBr s1 (.ADD .x12 .x11 .x7)
    have h2 := FixedMemorySafety.pure_ok whole regions s2 (.SLTU .x7 .x12 .x11) rfl
    let s3 := execInstrBr s2 (.SLTU .x7 .x12 .x11)
    have p3 : s3.getReg .x4=s.getReg .x4 := rfl
    have h3 := Digit32FloorEntry.store_ok whole regions s3 .x4 .x12 0
      (by rw [p3];simpa [signExtend12,BitVec.sub_eq_add_neg] using access3)
    let s4 := execInstrBr s3 (.SD .x4 .x12 0)
    have h4 := FixedMemorySafety.pure_ok whole regions s4 (.ADDI .x4 .x4 8) rfl
    let s5 := execInstrBr s4 (.ADDI .x4 .x4 8)
    have h5 := FixedMemorySafety.pure_ok whole regions s5 (.ADDI .x9 .x9 16) rfl
    let s6 := execInstrBr s5 (.ADDI .x9 .x9 16)
    have h6 := FixedMemorySafety.pure_ok whole regions s6 (.ADDI .x10 .x10 2) rfl
    exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,True.intro⟩
  intro fuel
  exact block_at finishBlock finish_adv whole (leaf+21) (by change _+7<2^40;omega)
    (by intro j hj;change j<7 at hj;rw [show leaf+21+j=leaf+(21+j) by omega, placed (21+j) (by omega)]
        interval_cases j <;> rfl) s pc fuel regions safe
theorem finish_reg (s : State) (r : Reg) (kept : r∉[.x4,.x7,.x9,.x10,.x11,.x12]) : (finish s).getReg r=s.getReg r := by
  cases r <;> simp at kept <;> rfl

end HermiteSVP.Lll.WideOutput
