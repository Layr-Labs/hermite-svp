import Submission.Input
import Submission.FirstColumn

set_option maxRecDepth 4096

namespace HermiteSVP.Fast2
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter RiscvChallenge

def image : Image := ⟨[
  0x00853383, -- .LD .x7 .x10 8
  0x01853403, -- .LD .x8 .x10 24
  0x02d60863, -- .BEQ .x12 .x13 48
  0x01053303, -- .LD .x6 .x10 16
  0x02053483, -- .LD .x9 .x10 32
  0x029384b3, -- .MUL .x9 .x7 .x9
  0x02830333, -- .MUL .x6 .x6 .x8
  0x406484b3, -- .SUB .x9 .x9 .x6
  0x00020337, -- .LUI .x6 32
  0x00648333, -- .ADD .x6 .x9 .x6
  0x01235313, -- .SRLI .x6 .x6 18
  0x00031663, -- .BNE .x6 .x0 12
  0x00048393, -- .ADDI .x7 .x9 0
  0x00000413, -- .ADDI .x8 .x0 0
  0x0075b023, -- .SD .x11 .x7 0
  0x0085b423, -- .SD .x11 .x8 8
  0x00100293, -- .ADDI .x5 .x0 1
  0x00000513, -- .ADDI .x10 .x0 0
  0x00000073 -- .ECALL
], []⟩

private theorem read_write (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem storePair (q : State) (d : Word) (ptr : q.getReg .x11 = d) (x : Word) :
    let r := execInstrBr q (.SD .x11 .x7 0)
    let t := execInstrBr r (.SD .x11 .x8 8)
    t.getMem x = if x = d + 8 then q.getReg .x8 else if x = d then q.getReg .x7 else q.getMem x := by
  change ((q.setMem (q.getReg .x11 + 0#64) (q.getReg .x7)).setMem
      (q.getReg .x11 + 8#64) (q.getReg .x8)).getMem x = _
  rw [read_write, read_write, ptr, BitVec.add_zero]
  rfl


private theorem traceOne (p : Nat) (hp : 1 ≤ p) (hp2 : p ≤ 2) (s : State)
    (pc : s.pc = 4096) (src : s.getReg .x10 = 2097152) (dst : s.getReg .x11 = 2097168)
    (dim : s.getReg .x12 = 1) (limbs : s.getReg .x13 = 1) :
    let r := execute image 21 s (some (dimensionRegions p 1 image 3168 gammaNumerator gammaDenominator))
    r.exit = .success ∧ r.cycles ≤ 21 ∧
    r.state.getMem 2097168 = s.getMem 2097160 := by
  let regions := dimensionRegions p 1 image 3168 gammaNumerator gammaDenominator
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  have pc1 : s1.pc = 4100 := by change s.pc + 4 = _; rw [pc]; rfl
  have step0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8#64).toNat 8 false = true
      rw [src]
      unfold regions
      interval_cases p <;> decide
    · have ok : accessValid (s.getReg .x10 + 8#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 8#64) 8 then some s1 else none) = _
      rw [ok]; rfl
  let s2 := execInstrBr s1 (.LD .x8 .x10 24)
  have pc2 : s2.pc = 4104 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x8 .x10 24)) (by decide) pc1 rfl)
    · change regions.permits image (s.getReg .x10 + 24#64).toNat 8 false = true
      rw [src]
      unfold regions
      interval_cases p <;> decide
    · have ok : accessValid (s.getReg .x10 + 24#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 24#64) 8 then some s2 else none) = _
      rw [ok]; rfl
  let s14 := s2.setPC 4152
  have pc14 : s14.pc = 4152 := by rfl
  have step2 : GuardedRuns regions image s2 s14 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BEQ .x12 .x13 48)) (by decide) pc2 rfl)
    · rfl
    · change some (execInstrBr s2 (.BEQ .x12 .x13 48)) = some s14
      have d : s2.getReg .x12 = 1 := dim
      have w : s2.getReg .x13 = 1 := limbs
      simp [s14, execInstrBr, d, w, pc2]; rfl
  let s15 := execInstrBr s14 (.SD .x11 .x7 0)
  have pc15 : s15.pc = 4156 := by change s14.pc + 4 = _; rw [pc14]; rfl
  have step14 : GuardedRuns regions image s14 s15 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s14 14 (.base (.SD .x11 .x7 0)) (by decide) pc14 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> decide
    · have ok : accessValid (s.getReg .x11 + 0#64) 8 = true := by rw [dst]; decide
      change (if accessValid (s.getReg .x11 + 0#64) 8 then some s15 else none) = _
      rw [ok]; rfl
  let s16 := execInstrBr s15 (.SD .x11 .x8 8)
  have pc16 : s16.pc = 4160 := by change s15.pc + 4 = _; rw [pc15]; rfl
  have step15 : GuardedRuns regions image s15 s16 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s15 15 (.base (.SD .x11 .x8 8)) (by decide) pc15 rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> decide
    · have ok : accessValid (s.getReg .x11 + 8#64) 8 = true := by rw [dst]; decide
      change (if accessValid (s.getReg .x11 + 8#64) 8 then some s16 else none) = _
      rw [ok]; rfl
  let s17 := execInstrBr s16 (.ADDI .x5 .x0 1)
  have pc17 : s17.pc = 4164 := by change s16.pc + 4 = _; rw [pc16]; rfl
  have step16 : GuardedRuns regions image s16 s17 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s16 16 (.base (.ADDI .x5 .x0 1)) (by decide) pc16 rfl)
    · rfl
    · rfl
  let s18 := execInstrBr s17 (.ADDI .x10 .x0 0)
  have pc18 : s18.pc = 4168 := by change s17.pc + 4 = _; rw [pc17]; rfl
  have step17 : GuardedRuns regions image s17 s18 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s17 17 (.base (.ADDI .x10 .x0 0)) (by decide) pc17 rfl)
    · rfl
    · rfl
  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step14 |>.thenDo step15 |>.thenDo step16 |>.thenDo step17
  have halted := steps.halt_success (fetch_of_code image s18 18 (.base .ECALL) (by decide) pc18 rfl)
    rfl rfl 13
  have done : execute image 21 s (some regions) =
      { exit := .success, state := s18, cycles := 8 } := halted
  unfold regions at done
  dsimp only
  rw [done]
  have mem (x : Word) : s18.getMem x =
      if x = 2097176 then s14.getReg .x8 else if x = 2097168 then s14.getReg .x7 else s.getMem x := by
    have d : s14.getReg .x11 = 2097168 := dst
    exact storePair s14 2097168 d x
  refine ⟨rfl, by change 8 ≤ 21; decide, ?_⟩
  · change s18.getMem 2097168 = _
    rw [mem, ite_eq_right (by decide), ite_eq_left rfl]
    change s.getMem (s.getReg .x10 + 8) = _; rw [src]; rfl


private theorem traceSmall {num den : ℕ} (width : outputLimbs 2 num den = 1) (s : State)
    (pc : s.pc = 4096) (src : s.getReg .x10 = 2097152) (dst : s.getReg .x11 = 2097192)
    (dim : s.getReg .x12 = 2) (limbs : s.getReg .x13 = 1)
    (D : Int) (det : s.getMem 2097160 * s.getMem 2097184 -
      s.getMem 2097168 * s.getMem 2097176 = BitVec.ofInt 64 D)
    (test : small D) :
    let r := execute image 21 s (some (dimensionRegions 2 2 image 3168 num den))
    r.exit = .success ∧ r.cycles = 21 ∧
    r.state.getMem 2097192 = BitVec.ofInt 64 D ∧
    r.state.getMem 2097200 = 0 := by
  let regions := dimensionRegions 2 2 image 3168 num den
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  have pc1 : s1.pc = 4100 := by change s.pc + 4 = _; rw [pc]; rfl
  have step0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8#64).toNat 8 false = true
      rw [src]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x10 + 8#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 8#64) 8 then some s1 else none) = _
      rw [ok]; rfl
  let s2 := execInstrBr s1 (.LD .x8 .x10 24)
  have pc2 : s2.pc = 4104 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x8 .x10 24)) (by decide) pc1 rfl)
    · change regions.permits image (s.getReg .x10 + 24#64).toNat 8 false = true
      rw [src]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x10 + 24#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 24#64) 8 then some s2 else none) = _
      rw [ok]; rfl
  let s3 := s2.setPC 4108
  have pc3 : s3.pc = 4108 := by rfl
  have step2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BEQ .x12 .x13 48)) (by decide) pc2 rfl)
    · rfl
    · change some (execInstrBr s2 (.BEQ .x12 .x13 48)) = some s3
      have d : s2.getReg .x12 = 2 := dim
      have w : s2.getReg .x13 = 1 := limbs
      simp [s3, execInstrBr, d, w, pc2]
  let s4 := execInstrBr s3 (.LD .x6 .x10 16)
  have pc4 : s4.pc = 4112 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have step3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x6 .x10 16)) (by decide) pc3 rfl)
    · change regions.permits image (s.getReg .x10 + 16#64).toNat 8 false = true
      rw [src]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x10 + 16#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 16#64) 8 then some s4 else none) = _
      rw [ok]; rfl
  let s5 := execInstrBr s4 (.LD .x9 .x10 32)
  have pc5 : s5.pc = 4116 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have step4 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.LD .x9 .x10 32)) (by decide) pc4 rfl)
    · change regions.permits image (s.getReg .x10 + 32#64).toNat 8 false = true
      rw [src]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x10 + 32#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 32#64) 8 then some s5 else none) = _
      rw [ok]; rfl
  let s6 := execInstrBr s5 (.MUL .x9 .x7 .x9)
  have pc6 : s6.pc = 4120 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have step5 : GuardedRuns regions image s5 s6 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.MUL .x9 .x7 .x9)) (by decide) pc5 rfl)
    · rfl
    · rfl
  let s7 := execInstrBr s6 (.MUL .x6 .x6 .x8)
  have pc7 : s7.pc = 4124 := by change s6.pc + 4 = _; rw [pc6]; rfl
  have step6 : GuardedRuns regions image s6 s7 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.MUL .x6 .x6 .x8)) (by decide) pc6 rfl)
    · rfl
    · rfl
  let s8 := execInstrBr s7 (.SUB .x9 .x9 .x6)
  have pc8 : s8.pc = 4128 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have step7 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.SUB .x9 .x9 .x6)) (by decide) pc7 rfl)
    · rfl
    · rfl
  let s9 := execInstrBr s8 (.LUI .x6 32)
  have pc9 : s9.pc = 4132 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have step8 : GuardedRuns regions image s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.LUI .x6 32)) (by decide) pc8 rfl)
    · rfl
    · rfl
  let s10 := execInstrBr s9 (.ADD .x6 .x9 .x6)
  have pc10 : s10.pc = 4136 := by change s9.pc + 4 = _; rw [pc9]; rfl
  have step9 : GuardedRuns regions image s9 s10 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.ADD .x6 .x9 .x6)) (by decide) pc9 rfl)
    · rfl
    · rfl
  let s11 := execInstrBr s10 (.SRLI .x6 .x6 18)
  have pc11 : s11.pc = 4140 := by change s10.pc + 4 = _; rw [pc10]; rfl
  have step10 : GuardedRuns regions image s10 s11 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.SRLI .x6 .x6 18)) (by decide) pc10 rfl)
    · rfl
    · rfl
  have flag : s11.getReg .x6 = 0#64 := by
    change ((s.getMem (s.getReg .x10 + 8) * s.getMem (s.getReg .x10 + 32) -
      s.getMem (s.getReg .x10 + 16) * s.getMem (s.getReg .x10 + 24) + 131072#64) >>> 18) = 0
    rw [src]
    change ((s.getMem 2097160 * s.getMem 2097184 - s.getMem 2097168 * s.getMem 2097176 + 131072#64) >>> 18) = 0
    rw [det]
    exact test
  let s12 := s11.setPC 4144
  have pc12 : s12.pc = 4144 := by rfl
  have step11 : GuardedRuns regions image s11 s12 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s11 11 (.base (.BNE .x6 .x0 12)) (by decide) pc11 rfl)
    · rfl
    · change some (execInstrBr s11 (.BNE .x6 .x0 12)) = some s12
      simp [s12, execInstrBr, flag, show s11.getReg .x0 = 0 from rfl, pc11]
  let s13 := execInstrBr s12 (.ADDI .x7 .x9 0)
  have pc13 : s13.pc = 4148 := by change s12.pc + 4 = _; rw [pc12]; rfl
  have step12 : GuardedRuns regions image s12 s13 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s12 12 (.base (.ADDI .x7 .x9 0)) (by decide) pc12 rfl)
    · rfl
    · rfl
  let s14 := execInstrBr s13 (.ADDI .x8 .x0 0)
  have pc14 : s14.pc = 4152 := by change s13.pc + 4 = _; rw [pc13]; rfl
  have step13 : GuardedRuns regions image s13 s14 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s13 13 (.base (.ADDI .x8 .x0 0)) (by decide) pc13 rfl)
    · rfl
    · rfl
  let s15 := execInstrBr s14 (.SD .x11 .x7 0)
  have pc15 : s15.pc = 4156 := by change s14.pc + 4 = _; rw [pc14]; rfl
  have step14 : GuardedRuns regions image s14 s15 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s14 14 (.base (.SD .x11 .x7 0)) (by decide) pc14 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dst]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x11 + 0#64) 8 = true := by rw [dst]; decide
      change (if accessValid (s.getReg .x11 + 0#64) 8 then some s15 else none) = _
      rw [ok]; rfl
  let s16 := execInstrBr s15 (.SD .x11 .x8 8)
  have pc16 : s16.pc = 4160 := by change s15.pc + 4 = _; rw [pc15]; rfl
  have step15 : GuardedRuns regions image s15 s16 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s15 15 (.base (.SD .x11 .x8 8)) (by decide) pc15 rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [dst]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x11 + 8#64) 8 = true := by rw [dst]; decide
      change (if accessValid (s.getReg .x11 + 8#64) 8 then some s16 else none) = _
      rw [ok]; rfl
  let s17 := execInstrBr s16 (.ADDI .x5 .x0 1)
  have pc17 : s17.pc = 4164 := by change s16.pc + 4 = _; rw [pc16]; rfl
  have step16 : GuardedRuns regions image s16 s17 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s16 16 (.base (.ADDI .x5 .x0 1)) (by decide) pc16 rfl)
    · rfl
    · rfl
  let s18 := execInstrBr s17 (.ADDI .x10 .x0 0)
  have pc18 : s18.pc = 4168 := by change s17.pc + 4 = _; rw [pc17]; rfl
  have step17 : GuardedRuns regions image s17 s18 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s17 17 (.base (.ADDI .x10 .x0 0)) (by decide) pc17 rfl)
    · rfl
    · rfl
  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5 |>.thenDo step6 |>.thenDo step7 |>.thenDo step8 |>.thenDo step9 |>.thenDo step10 |>.thenDo step11 |>.thenDo step12 |>.thenDo step13 |>.thenDo step14 |>.thenDo step15 |>.thenDo step16 |>.thenDo step17
  have halted := steps.halt_success (fetch_of_code image s18 18 (.base .ECALL) (by decide) pc18 rfl)
    rfl rfl 2
  have done : execute image 21 s (some regions) =
      { exit := .success, state := s18, cycles := 21 } := halted
  unfold regions at done
  dsimp only
  rw [done]
  have mem (x : Word) : s18.getMem x =
      if x = 2097200 then s14.getReg .x8 else if x = 2097192 then s14.getReg .x7 else s.getMem x := by
    have d : s14.getReg .x11 = 2097192 := dst
    exact storePair s14 2097192 d x
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change s18.getMem 2097192 = _
    rw [mem, ite_eq_right (by decide), ite_eq_left rfl]
    change (s.getMem (s.getReg .x10 + 8) * s.getMem (s.getReg .x10 + 32) -
      s.getMem (s.getReg .x10 + 16) * s.getMem (s.getReg .x10 + 24)) + 0#64 = _
    rw [BitVec.add_zero, src]
    exact det
  · change s18.getMem 2097200 = _
    rw [mem, ite_eq_left rfl]
    rfl

private theorem traceLarge {num den : ℕ} (width : outputLimbs 2 num den = 1) (s : State)
    (pc : s.pc = 4096) (src : s.getReg .x10 = 2097152) (dst : s.getReg .x11 = 2097192)
    (dim : s.getReg .x12 = 2) (limbs : s.getReg .x13 = 1)
    (D : Int) (det : s.getMem 2097160 * s.getMem 2097184 -
      s.getMem 2097168 * s.getMem 2097176 = BitVec.ofInt 64 D)
    (test : ¬ small D) :
    let r := execute image 21 s (some (dimensionRegions 2 2 image 3168 num den))
    r.exit = .success ∧ r.cycles = 19 ∧
    r.state.getMem 2097192 = s.getMem 2097160 ∧
    r.state.getMem 2097200 = s.getMem 2097176 := by
  let regions := dimensionRegions 2 2 image 3168 num den
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  have pc1 : s1.pc = 4100 := by change s.pc + 4 = _; rw [pc]; rfl
  have step0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8#64).toNat 8 false = true
      rw [src]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x10 + 8#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 8#64) 8 then some s1 else none) = _
      rw [ok]; rfl
  let s2 := execInstrBr s1 (.LD .x8 .x10 24)
  have pc2 : s2.pc = 4104 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x8 .x10 24)) (by decide) pc1 rfl)
    · change regions.permits image (s.getReg .x10 + 24#64).toNat 8 false = true
      rw [src]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x10 + 24#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 24#64) 8 then some s2 else none) = _
      rw [ok]; rfl
  let s3 := s2.setPC 4108
  have pc3 : s3.pc = 4108 := by rfl
  have step2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.BEQ .x12 .x13 48)) (by decide) pc2 rfl)
    · rfl
    · change some (execInstrBr s2 (.BEQ .x12 .x13 48)) = some s3
      have d : s2.getReg .x12 = 2 := dim
      have w : s2.getReg .x13 = 1 := limbs
      simp [s3, execInstrBr, d, w, pc2]
  let s4 := execInstrBr s3 (.LD .x6 .x10 16)
  have pc4 : s4.pc = 4112 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have step3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x6 .x10 16)) (by decide) pc3 rfl)
    · change regions.permits image (s.getReg .x10 + 16#64).toNat 8 false = true
      rw [src]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x10 + 16#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 16#64) 8 then some s4 else none) = _
      rw [ok]; rfl
  let s5 := execInstrBr s4 (.LD .x9 .x10 32)
  have pc5 : s5.pc = 4116 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have step4 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.LD .x9 .x10 32)) (by decide) pc4 rfl)
    · change regions.permits image (s.getReg .x10 + 32#64).toNat 8 false = true
      rw [src]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x10 + 32#64) 8 = true := by rw [src]; decide
      change (if accessValid (s.getReg .x10 + 32#64) 8 then some s5 else none) = _
      rw [ok]; rfl
  let s6 := execInstrBr s5 (.MUL .x9 .x7 .x9)
  have pc6 : s6.pc = 4120 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have step5 : GuardedRuns regions image s5 s6 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.MUL .x9 .x7 .x9)) (by decide) pc5 rfl)
    · rfl
    · rfl
  let s7 := execInstrBr s6 (.MUL .x6 .x6 .x8)
  have pc7 : s7.pc = 4124 := by change s6.pc + 4 = _; rw [pc6]; rfl
  have step6 : GuardedRuns regions image s6 s7 1 2 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.MUL .x6 .x6 .x8)) (by decide) pc6 rfl)
    · rfl
    · rfl
  let s8 := execInstrBr s7 (.SUB .x9 .x9 .x6)
  have pc8 : s8.pc = 4128 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have step7 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.SUB .x9 .x9 .x6)) (by decide) pc7 rfl)
    · rfl
    · rfl
  let s9 := execInstrBr s8 (.LUI .x6 32)
  have pc9 : s9.pc = 4132 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have step8 : GuardedRuns regions image s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.LUI .x6 32)) (by decide) pc8 rfl)
    · rfl
    · rfl
  let s10 := execInstrBr s9 (.ADD .x6 .x9 .x6)
  have pc10 : s10.pc = 4136 := by change s9.pc + 4 = _; rw [pc9]; rfl
  have step9 : GuardedRuns regions image s9 s10 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.ADD .x6 .x9 .x6)) (by decide) pc9 rfl)
    · rfl
    · rfl
  let s11 := execInstrBr s10 (.SRLI .x6 .x6 18)
  have pc11 : s11.pc = 4140 := by change s10.pc + 4 = _; rw [pc10]; rfl
  have step10 : GuardedRuns regions image s10 s11 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.SRLI .x6 .x6 18)) (by decide) pc10 rfl)
    · rfl
    · rfl
  have flag : s11.getReg .x6 ≠ 0#64 := by
    change ((s.getMem (s.getReg .x10 + 8) * s.getMem (s.getReg .x10 + 32) -
      s.getMem (s.getReg .x10 + 16) * s.getMem (s.getReg .x10 + 24) + 131072#64) >>> 18) ≠ 0
    rw [src]
    change ((s.getMem 2097160 * s.getMem 2097184 - s.getMem 2097168 * s.getMem 2097176 + 131072#64) >>> 18) ≠ 0
    rw [det]
    exact test
  let s14 := s11.setPC 4152
  have pc14 : s14.pc = 4152 := by rfl
  have step11 : GuardedRuns regions image s11 s14 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s11 11 (.base (.BNE .x6 .x0 12)) (by decide) pc11 rfl)
    · rfl
    · change some (execInstrBr s11 (.BNE .x6 .x0 12)) = some s14
      simp [s14, execInstrBr, flag, show s11.getReg .x0 = 0 from rfl, pc11]; rfl
  let s15 := execInstrBr s14 (.SD .x11 .x7 0)
  have pc15 : s15.pc = 4156 := by change s14.pc + 4 = _; rw [pc14]; rfl
  have step14 : GuardedRuns regions image s14 s15 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s14 14 (.base (.SD .x11 .x7 0)) (by decide) pc14 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dst]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x11 + 0#64) 8 = true := by rw [dst]; decide
      change (if accessValid (s.getReg .x11 + 0#64) 8 then some s15 else none) = _
      rw [ok]; rfl
  let s16 := execInstrBr s15 (.SD .x11 .x8 8)
  have pc16 : s16.pc = 4160 := by change s15.pc + 4 = _; rw [pc15]; rfl
  have step15 : GuardedRuns regions image s15 s16 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s15 15 (.base (.SD .x11 .x8 8)) (by decide) pc15 rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [dst]
      simp only [regions, dimensionRegions, fixedSpaceBits, outputBytes, width]
      decide
    · have ok : accessValid (s.getReg .x11 + 8#64) 8 = true := by rw [dst]; decide
      change (if accessValid (s.getReg .x11 + 8#64) 8 then some s16 else none) = _
      rw [ok]; rfl
  let s17 := execInstrBr s16 (.ADDI .x5 .x0 1)
  have pc17 : s17.pc = 4164 := by change s16.pc + 4 = _; rw [pc16]; rfl
  have step16 : GuardedRuns regions image s16 s17 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s16 16 (.base (.ADDI .x5 .x0 1)) (by decide) pc16 rfl)
    · rfl
    · rfl
  let s18 := execInstrBr s17 (.ADDI .x10 .x0 0)
  have pc18 : s18.pc = 4168 := by change s17.pc + 4 = _; rw [pc17]; rfl
  have step17 : GuardedRuns regions image s17 s18 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s17 17 (.base (.ADDI .x10 .x0 0)) (by decide) pc17 rfl)
    · rfl
    · rfl
  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5 |>.thenDo step6 |>.thenDo step7 |>.thenDo step8 |>.thenDo step9 |>.thenDo step10 |>.thenDo step11 |>.thenDo step14 |>.thenDo step15 |>.thenDo step16 |>.thenDo step17
  have halted := steps.halt_success (fetch_of_code image s18 18 (.base .ECALL) (by decide) pc18 rfl)
    rfl rfl 4
  have done : execute image 21 s (some regions) =
      { exit := .success, state := s18, cycles := 19 } := halted
  unfold regions at done
  dsimp only
  rw [done]
  have mem (x : Word) : s18.getMem x =
      if x = 2097200 then s14.getReg .x8 else if x = 2097192 then s14.getReg .x7 else s.getMem x := by
    have d : s14.getReg .x11 = 2097192 := dst
    exact storePair s14 2097192 d x
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change s18.getMem 2097192 = _
    rw [mem, ite_eq_right (by decide), ite_eq_left rfl]
    change s.getMem (s.getReg .x10 + 8) = _; rw [src]; rfl
  · change s18.getMem 2097200 = _
    rw [mem, ite_eq_left rfl]
    change s.getMem (s.getReg .x10 + 24) = _; rw [src]; rfl

private theorem decode (z : Int) (bound : |z| ≤ 34359738368) :
    (BitVec.ofInt 64 z).toInt = z := by
  have := abs_le.mp bound
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem runOne (p : Nat) (hp : 1 ≤ p) (hp2 : p ≤ 2) (B : Basis 1)
    (input : RiscvDimensionInput p B) :
    let r := execute image 21 (riscvDimensionInitial p image B 3168 gammaNumerator gammaDenominator)
      (some (dimensionRegions p 1 image 3168 gammaNumerator gammaDenominator))
    r.exit = .success ∧ HermiteShortVector gammaNumerator gammaDenominator B (riscvDimensionOutput p 1 gammaNumerator gammaDenominator r.state)
      ∧ r.cycles ≤ 21 := by
  let s := riscvDimensionInitial p image B 3168 gammaNumerator gammaDenominator
  have val : s.getMem 2097160 = BitVec.ofInt 64 (B 0 0) := by
    have hi : inputLimbs p = 1 := by interval_cases p <;> decide
    have limb := dimensionInitial_limb (by omega : p ≤ 1024) hp image B 3168 gammaNumerator gammaDenominator 0 0 0 (by omega)
    simp only [hi, Nat.mul_one, Nat.add_zero, signedLimb] at limb
    exact limb
  have dst : s.getReg .x11 = 2097168 := by unfold s; interval_cases p <;> rfl
  have limbs : s.getReg .x13 = 1 := by unfold s; interval_cases p <;> rfl
  obtain ⟨ok, cost, out⟩ := traceOne p hp hp2 s rfl rfl dst rfl limbs
  refine ⟨ok, ?_, cost⟩
  have h := input.2 0 0
  have width : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  rw [width] at h
  have bound : |B 0 0| ≤ 34359738368 := by rw [← Int.natCast_natAbs]; omega
  have eq := (congrArg BitVec.toInt (out.trans val)).trans (decode _ bound)
  apply (show ∀ v : Vector 1, v 0 = B 0 0 → HermiteShortVector gammaNumerator gammaDenominator B v from by
    intro v hv
    rw [show v = (fun i => B i 0) by funext i; fin_cases i; exact hv]
    exact one_short B input.1)
  unfold s at eq
  interval_cases p <;> exact eq

/-- Exact branch outputs and costs, for any fraction using one output limb. -/
theorem runTwo {num den : ℕ} (B : Basis 2) (input : RiscvDimensionInput 2 B)
    (width : outputLimbs 2 num den = 1) :
    let r := execute image 21 (riscvDimensionInitial 2 image B 3168 num den)
      (some (dimensionRegions 2 2 image 3168 num den))
    r.exit = .success ∧ riscvDimensionOutput 2 2 num den r.state = result2 B ∧
      r.cycles = (if small B.det then 21 else 19) := by
  let s := riscvDimensionInitial 2 image B 3168 num den
  let r := execute image 21 s (some (dimensionRegions 2 2 image 3168 num den))
  have limb (i j : Fin 2) := dimensionInitial_limb (by decide : 2 ≤ 1024)
    (by decide : 2 ≤ 2) image B 3168 num den i j 0 (by decide)
  have a : s.getMem 2097160 = BitVec.ofInt 64 (B 0 0) := limb 0 0
  have b : s.getMem 2097168 = BitVec.ofInt 64 (B 0 1) := limb 0 1
  have c : s.getMem 2097176 = BitVec.ofInt 64 (B 1 0) := limb 1 0
  have d : s.getMem 2097184 = BitVec.ofInt 64 (B 1 1) := limb 1 1
  have det : s.getMem 2097160 * s.getMem 2097184 - s.getMem 2097168 * s.getMem 2097176 =
      BitVec.ofInt 64 B.det := by
    rw [a,b,c,d,Matrix.det_fin_two, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
      BitVec.ofInt_mul, BitVec.ofInt_mul]
    exact BitVec.sub_eq_add_neg _ _
  have complete (x : Vector 2)
      (h0 : (r.state.getMem 2097192).toInt = x 0) (h1 : (r.state.getMem 2097200).toInt = x 1) :
      riscvDimensionOutput 2 2 num den r.state = x := by
    funext i
    unfold riscvDimensionOutput
    rw [width]
    fin_cases i
    · exact h0
    · exact h1
  by_cases e : small B.det
  · obtain ⟨ok, cost, u, v⟩ := traceSmall width s rfl rfl rfl rfl rfl B.det det e
    simp only [result2, ite_eq_left e]
    refine ⟨ok, complete _ ?_ ?_, cost⟩
    · exact (congrArg BitVec.toInt u).trans (decode _ (detFits B input))
    · exact congrArg BitVec.toInt v
  · obtain ⟨ok, cost, u, v⟩ := traceLarge width s rfl rfl rfl rfl rfl B.det det e
    simp only [result2, ite_eq_right e]
    refine ⟨ok, complete _ ?_ ?_, cost⟩
    · exact (congrArg BitVec.toInt (u.trans a)).trans (decode _ ((entries2 B input 0 0).trans (by decide)))
    · exact (congrArg BitVec.toInt (v.trans c)).trans (decode _ ((entries2 B input 1 0).trans (by decide)))

end HermiteSVP.Fast2
