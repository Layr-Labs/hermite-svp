import Submission.Digit32OutputWordModel

namespace HermiteSVP.Lll.Digit32OutputWord
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory SignedMemory
open Digit32SignedAdd (Cps pcAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def Read (whole : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions whole address false=true ∧ accessValid address 8=true
def Write (whole : Image) (regions : Option MemoryRegions) (address : Word) : Prop :=
  MemoryCopy.allows regions whole address true=true ∧ accessValid address 8=true
structure Access (whole : Image) (regions : Option MemoryRegions) (wide : Bool) (source out : Word) : Prop where
  length : Read whole regions (source-16)
  sign : Read whole regions (source-8)
  low : Read whole regions source
  high : wide=true → Read whole regions (source+8)
  output : Write whole regions out

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State) (rd rs : Reg) (offset : BitVec 12)
    (access : Read whole regions (s.getReg rs+signExtend12 offset)) :
    instructionMemoryAllowed regions whole s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact access.1
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [access.2];rfl
private theorem store_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (access : Write whole regions (s.getReg .x20)) :
    instructionMemoryAllowed regions whole s (.base (.SD .x20 .x4 0))=true ∧
    ordinaryStep s (.base (.SD .x20 .x4 0))=some (stored s) := by
  have address : s.getReg .x20+signExtend12 (0#12)=s.getReg .x20 := by simp [signExtend12]
  constructor
  · cases regions with
    | none => rfl
    | some regions =>
      change MemoryCopy.allows (some regions) whole (s.getReg .x20+signExtend12 (0#12)) true=true
      rw [address];exact access.1
  · change (if accessValid (s.getReg .x20+signExtend12 (0#12)) 8 then some _ else none)=_
    rw [address,access.2];rfl

theorem begun_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (length : Read whole regions (s.getReg .x18-16)) (low : Read whole regions (s.getReg .x18)) : Safe whole regions beginBlock s := by
  have h0 := load_ok whole regions s .x2 .x18 (-16) (by simpa [signExtend12,BitVec.sub_eq_add_neg] using length)
  let s1 := execInstrBr s (.LD .x2 .x18 (-16))
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x3 .x0 1) rfl
  let s2 := execInstrBr s1 (.ADDI .x3 .x0 1)
  have p : s2.getReg .x18=s.getReg .x18 := rfl
  have h2 := load_ok whole regions s2 .x4 .x18 0 (by rw [p];simpa [signExtend12] using low)
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,True.intro⟩

theorem widened_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (high : Read whole regions (s.getReg .x18+8)) : Safe whole regions wideBlock s := by
  have h0 := load_ok whole regions s .x2 .x18 8 (by simpa [signExtend12] using high)
  let s1 := execInstrBr s (.LD .x2 .x18 8)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.SLLI .x2 .x2 32) rfl
  let s2 := execInstrBr s1 (.SLLI .x2 .x2 32)
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADD .x4 .x4 .x2) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,True.intro⟩

theorem begun_pc (s : State) : (begun s).pc=s.pc+12 := block_pc beginBlock (SignedControl.advances_of_all _ (by rfl)) s
theorem widened_pc (s : State) : (widened s).pc=s.pc+12 := block_pc wideBlock (SignedControl.advances_of_all _ (by rfl)) s

theorem lengthTest_pc (wide : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start 0)
    (length : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 (count wide)) :
    (lengthTest (begun s)).pc=pcAt start (if wide then 4 else 7) := by
  rw [lengthTest,beq_pc,(begun_fields s).1,(begun_fields s).2.1,length,begun_pc,pc]
  cases wide <;> norm_num [count,signExtend13] <;> unfold pcAt <;> bv_omega

theorem magnitude_pc (wide : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start 0)
    (length : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 (count wide)) : (magnitude wide s).pc=pcAt start 7 := by
  cases wide
  · exact lengthTest_pc false s start pc length
  · change (widened (lengthTest (begun s))).pc=_
    rw [widened_pc,lengthTest_pc true s start pc length]
    exact Digit32SignedAdd.pcAt_add start 4 3

theorem signLoaded_memory (s : State) : (signLoaded s).mem=s.mem := rfl
theorem signLoaded_field (s : State) : (signLoaded s).getReg .x2=s.getMem (s.getReg .x18-8) := by
  simp [signLoaded,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]
theorem signLoaded_pc (s : State) : (signLoaded s).pc=s.pc+4 := rfl

theorem signTest_pc (negative : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start 7)
    (sign : (s.getMem (s.getReg .x18-8) != 0)=negative) :
    (signTest (signLoaded s)).pc=pcAt start (if negative then 9 else 10) := by
  rw [signTest,beq_pc,signLoaded_field,show (signLoaded s).getReg .x0=0#64 from rfl,signLoaded_pc,pc]
  cases negative
  · have zero : s.getMem (s.getReg .x18-8)=0#64 := by simpa using sign
    rw [zero];norm_num [signExtend13];unfold pcAt;bv_omega
  · have nonzero : s.getMem (s.getReg .x18-8)≠0#64 := by simpa using sign
    simp only [beq_iff_eq,nonzero,ite_false,ite_true]
    rw [BitVec.add_assoc];exact Digit32SignedAdd.pcAt_add start 7 2

theorem signed_pc (negative : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start 7)
    (sign : (s.getMem (s.getReg .x18-8) != 0)=negative) : (signed negative s).pc=pcAt start 10 := by
  cases negative
  · exact signTest_pc false s start pc sign
  · change (signTest (signLoaded s)).pc+4=_
    rw [signTest_pc true s start pc sign]
    exact Digit32SignedAdd.pcAt_add start 9 1

theorem run_pc (wide negative : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start 0)
    (length : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 (count wide))
    (sign : (s.getMem (s.getReg .x18-8) != 0)=negative) : (run wide negative s).pc=pcAt start 11 := by
  have sign' : ((magnitude wide s).getMem ((magnitude wide s).getReg .x18-8) != 0)=negative := by
    rw [magnitude_register _ _ .x18 (by decide)];exact (congrArg (fun m => m (s.getReg .x18-8) != 0) (magnitude_memory wide s)).trans sign
  change (signed negative (magnitude wide s)).pc+4=_
  rw [signed_pc negative _ start (magnitude_pc wide s start pc length) sign']
  exact Digit32SignedAdd.pcAt_add start 10 1

theorem begun_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+11<2^40)
    (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 0)
    (length : Read whole regions (s.getReg .x18-16)) (low : Read whole regions (s.getReg .x18)) : Cps whole regions s (begun s) 3 := by
  intro fuel
  apply block_at beginBlock (SignedControl.advances_of_all _ (by rfl)) whole start (by change start+3<2^40;omega)
  · intro i hi;change i<3 at hi;rw [placed i (by omega)];interval_cases i <;> rfl
  · exact pc
  · exact begun_safe whole regions s length low

theorem widened_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+11<2^40)
    (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 4)
    (high : Read whole regions (s.getReg .x18+8)) : Cps whole regions s (widened s) 3 := by
  intro fuel
  apply block_at wideBlock (SignedControl.advances_of_all _ (by rfl)) whole (start+4) (by change _+3<2^40;omega)
  · intro i hi;change i<3 at hi;rw [show start+4+i=start+(4+i) by omega,placed (4+i) (by omega)];interval_cases i <;> rfl
  · exact pc
  · exact widened_safe whole regions s high

inductive Single where | length | sign | signTest | negate | store deriving DecidableEq
def singleInstr : Single → Instr
  | .length => .BEQ .x2 .x3 16 | .sign => .LD .x2 .x18 (-8) | .signTest => .BEQ .x2 .x0 8 | .negate => .SUB .x4 .x0 .x4 | .store => .SD .x20 .x4 0
def singleIndex : Single → Nat
  | .length => 3 | .sign => 7 | .signTest => 8 | .negate => 9 | .store => 10

theorem single_cps (kind : Single) (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+11<2^40)
    (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start (singleIndex kind))
    (read : kind=.sign → Read whole regions (s.getReg .x18-8))
    (write : kind=.store → Write whole regions (s.getReg .x20)) :
    Cps whole regions s (execInstrBr s (singleInstr kind)) 1 := by
  have okay : instructionMemoryAllowed regions whole s (.base (singleInstr kind))=true ∧
      ordinaryStep s (.base (singleInstr kind))=some (execInstrBr s (singleInstr kind)) := by
    cases kind
    · exact ⟨by cases regions <;> rfl,rfl⟩
    · exact load_ok whole regions s .x2 .x18 (-8) (by simpa [signExtend12,BitVec.sub_eq_add_neg] using read rfl)
    · exact ⟨by cases regions <;> rfl,rfl⟩
    · exact FixedMemorySafety.pure_ok whole regions s (.SUB .x4 .x0 .x4) rfl
    · exact store_ok whole regions s (write rfl)
  intro fuel
  have h := ordinary_step whole s fuel regions (singleInstr kind)
    (fetch_of_code whole s (start+singleIndex kind) _ (by cases kind <;> simp only [singleIndex] <;> omega) pc
      (by rw [placed (singleIndex kind) (by cases kind <;> decide)];cases kind <;> rfl)) okay.1 okay.2
  simpa only [Nat.add_comm,show instructionCycles (.base (singleInstr kind))=1 by cases kind <;> rfl] using h

theorem magnitude_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+11<2^40)
    (placed : Placed whole start) (wide : Bool) (s : State) (pc : s.pc=pcAt start 0)
    (length : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 (count wide))
    (access : Access whole regions wide (s.getReg .x18) (s.getReg .x20)) :
    Cps whole regions s (magnitude wide s) (4+(if wide then 3 else 0)) := by
  have front := begun_cps whole regions start bounded placed s pc access.length access.low
  have branch := single_cps .length whole regions start bounded placed (begun s)
    (by rw [begun_pc,pc];exact Digit32SignedAdd.pcAt_add start 0 3) (by intro h;cases h) (by intro h;cases h)
  have both := Cps.trans front branch
  cases wide
  · exact both
  · have high : Read whole regions ((lengthTest (begun s)).getReg .x18+8) := by
      rw [lengthTest,beq_register,begun_register s .x18 (by decide)];exact access.high rfl
    exact Cps.trans both (widened_cps whole regions start bounded placed _ (lengthTest_pc true s start pc length) high)

theorem signed_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+11<2^40)
    (placed : Placed whole start) (negative : Bool) (s : State) (pc : s.pc=pcAt start 7)
    (sign : (s.getMem (s.getReg .x18-8) != 0)=negative)
    (read : Read whole regions (s.getReg .x18-8)) : Cps whole regions s (signed negative s) (2+(if negative then 1 else 0)) := by
  have loaded := single_cps .sign whole regions start bounded placed s pc (by intro _;exact read) (by intro h;cases h)
  have branch := single_cps .signTest whole regions start bounded placed (signLoaded s)
    (by rw [signLoaded_pc,pc];exact Digit32SignedAdd.pcAt_add start 7 1) (by intro h;cases h) (by intro h;cases h)
  have both := Cps.trans loaded branch
  cases negative
  · exact both
  · exact Cps.trans both (single_cps .negate whole regions start bounded placed _ (signTest_pc true s start pc sign) (by intro h;cases h) (by intro h;cases h))

theorem run_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+11<2^40)
    (placed : Placed whole start) (wide negative : Bool) (s : State) (pc : s.pc=pcAt start 0)
    (length : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 (count wide))
    (sign : (s.getMem (s.getReg .x18-8) != 0)=negative)
    (access : Access whole regions wide (s.getReg .x18) (s.getReg .x20)) : Cps whole regions s (run wide negative s) (steps wide negative) := by
  have sign' : ((magnitude wide s).getMem ((magnitude wide s).getReg .x18-8) != 0)=negative := by
    rw [magnitude_register _ _ .x18 (by decide)];exact (congrArg (fun m => m (s.getReg .x18-8) != 0) (magnitude_memory wide s)).trans sign
  have front := magnitude_cps whole regions start bounded placed wide s pc length access
  have signedpart := signed_cps whole regions start bounded placed negative (magnitude wide s) (magnitude_pc wide s start pc length) sign'
    (by rw [magnitude_register _ _ .x18 (by decide)];exact access.sign)
  have last := single_cps .store whole regions start bounded placed (signed negative (magnitude wide s))
    (signed_pc negative _ start (magnitude_pc wide s start pc length) sign') (by intro h;cases h)
    (by intro _;rw [signed_register _ _ .x20 (by decide),magnitude_register _ _ .x20 (by decide)];exact access.output)
  have all := Cps.trans (Cps.trans front signedpart) last
  simpa only [run,stored,singleInstr,steps,show 4+(if wide then 3 else 0)+(2+(if negative then 1 else 0))+1=7+(if wide then 3 else 0)+(if negative then 1 else 0) by omega] using all
end HermiteSVP.Lll.Digit32OutputWord
