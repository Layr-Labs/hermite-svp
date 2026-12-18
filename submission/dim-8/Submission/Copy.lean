import Submission.Input

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Load all slots before storing. The common allocation covers the extra words. -/
def image : Image := ⟨[
  0x00361313, -- .SLLI .x6 .x12 3
  0x00853883, -- .LD .x17 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853903, -- .LD .x18 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853983, -- .LD .x19 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853a03, -- .LD .x20 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853a83, -- .LD .x21 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853b03, -- .LD .x22 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853b83, -- .LD .x23 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853c03, -- .LD .x24 .x10 8
  0x0115b023, -- .SD .x11 .x17 0
  0x0125b423, -- .SD .x11 .x18 8
  0x0135b823, -- .SD .x11 .x19 16
  0x0145bc23, -- .SD .x11 .x20 24
  0x0355b023, -- .SD .x11 .x21 32
  0x0365b423, -- .SD .x11 .x22 40
  0x0375b823, -- .SD .x11 .x23 48
  0x0385bc23, -- .SD .x11 .x24 56
  0x00100293, -- .ADDI .x5 .x0 1
  0x00000513, -- .ADDI .x10 .x0 0
  0x00000073 -- .ECALL
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem read_write (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem copy {p n : Nat} (s : State) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 8)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (dim : s.getReg .x12 = word n) :
    let result := execute image 27 s (some (dimensionRegions p n image 7648 741452371762340511 1000000000000))
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) =
        s.getMem (word (source n i.val))) ∧ result.cycles = 27 := by
  let regions := dimensionRegions p n image 7648 741452371762340511 1000000000000
  let s1 := execInstrBr s (.SLLI .x6 .x12 3)
  have pc1 : s1.pc = 4100 := by change s.pc + 4 = _; rw [pc]; rfl
  have step0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 (.LD .x17 .x10 8)
  have pc2 : s2.pc = 4104 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x17 .x10 8)) (by decide) pc1 rfl)
    · change regions.permits image (s.getReg .x10 + 8#64).toNat 8 false = true
      rw [src]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + 8#64) 8 = true := by
        rw [src]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + 8#64) 8 then some s2 else none) = _
      rw [ok]; rfl
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  have pc3 : s3.pc = 4108 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have step2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADD .x10 .x10 .x6)) (by decide) pc2 rfl)
    · rfl
    · rfl
  let s4 := execInstrBr s3 (.LD .x18 .x10 8)
  have pc4 : s4.pc = 4112 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have step3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x18 .x10 8)) (by decide) pc3 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64) 8 then some s4 else none) = _
      rw [ok]; rfl
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  have pc5 : s5.pc = 4116 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have step4 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.ADD .x10 .x10 .x6)) (by decide) pc4 rfl)
    · rfl
    · rfl
  let s6 := execInstrBr s5 (.LD .x19 .x10 8)
  have pc6 : s6.pc = 4120 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have step5 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.LD .x19 .x10 8)) (by decide) pc5 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s6 else none) = _
      rw [ok]; rfl
  let s7 := execInstrBr s6 (.ADD .x10 .x10 .x6)
  have pc7 : s7.pc = 4124 := by change s6.pc + 4 = _; rw [pc6]; rfl
  have step6 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.ADD .x10 .x10 .x6)) (by decide) pc6 rfl)
    · rfl
    · rfl
  let s8 := execInstrBr s7 (.LD .x20 .x10 8)
  have pc8 : s8.pc = 4128 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have step7 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.LD .x20 .x10 8)) (by decide) pc7 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s8 else none) = _
      rw [ok]; rfl
  let s9 := execInstrBr s8 (.ADD .x10 .x10 .x6)
  have pc9 : s9.pc = 4132 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have step8 : GuardedRuns regions image s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.ADD .x10 .x10 .x6)) (by decide) pc8 rfl)
    · rfl
    · rfl
  let s10 := execInstrBr s9 (.LD .x21 .x10 8)
  have pc10 : s10.pc = 4136 := by change s9.pc + 4 = _; rw [pc9]; rfl
  have step9 : GuardedRuns regions image s9 s10 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.LD .x21 .x10 8)) (by decide) pc9 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s10 else none) = _
      rw [ok]; rfl
  let s11 := execInstrBr s10 (.ADD .x10 .x10 .x6)
  have pc11 : s11.pc = 4140 := by change s10.pc + 4 = _; rw [pc10]; rfl
  have step10 : GuardedRuns regions image s10 s11 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.ADD .x10 .x10 .x6)) (by decide) pc10 rfl)
    · rfl
    · rfl
  let s12 := execInstrBr s11 (.LD .x22 .x10 8)
  have pc12 : s12.pc = 4144 := by change s11.pc + 4 = _; rw [pc11]; rfl
  have step11 : GuardedRuns regions image s11 s12 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s11 11 (.base (.LD .x22 .x10 8)) (by decide) pc11 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s12 else none) = _
      rw [ok]; rfl
  let s13 := execInstrBr s12 (.ADD .x10 .x10 .x6)
  have pc13 : s13.pc = 4148 := by change s12.pc + 4 = _; rw [pc12]; rfl
  have step12 : GuardedRuns regions image s12 s13 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s12 12 (.base (.ADD .x10 .x10 .x6)) (by decide) pc12 rfl)
    · rfl
    · rfl
  let s14 := execInstrBr s13 (.LD .x23 .x10 8)
  have pc14 : s14.pc = 4152 := by change s13.pc + 4 = _; rw [pc13]; rfl
  have step13 : GuardedRuns regions image s13 s14 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s13 13 (.base (.LD .x23 .x10 8)) (by decide) pc13 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s14 else none) = _
      rw [ok]; rfl
  let s15 := execInstrBr s14 (.ADD .x10 .x10 .x6)
  have pc15 : s15.pc = 4156 := by change s14.pc + 4 = _; rw [pc14]; rfl
  have step14 : GuardedRuns regions image s14 s15 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s14 14 (.base (.ADD .x10 .x10 .x6)) (by decide) pc14 rfl)
    · rfl
    · rfl
  let s16 := execInstrBr s15 (.LD .x24 .x10 8)
  have pc16 : s16.pc = 4160 := by change s15.pc + 4 = _; rw [pc15]; rfl
  have step15 : GuardedRuns regions image s15 s16 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s15 15 (.base (.LD .x24 .x10 8)) (by decide) pc15 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s16 else none) = _
      rw [ok]; rfl
  let s17 := execInstrBr s16 (.SD .x11 .x17 0)
  have pc17 : s17.pc = 4164 := by change s16.pc + 4 = _; rw [pc16]; rfl
  have step16 : GuardedRuns regions image s16 s17 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s16 16 (.base (.SD .x11 .x17 0)) (by decide) pc16 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 0#64) 8 = true := by
        rw [dst]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 0#64) 8 then some s17 else none) = _
      rw [ok]; rfl
  let s18 := execInstrBr s17 (.SD .x11 .x18 8)
  have pc18 : s18.pc = 4168 := by change s17.pc + 4 = _; rw [pc17]; rfl
  have step17 : GuardedRuns regions image s17 s18 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s17 17 (.base (.SD .x11 .x18 8)) (by decide) pc17 rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 8#64) 8 = true := by
        rw [dst]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 8#64) 8 then some s18 else none) = _
      rw [ok]; rfl
  let s19 := execInstrBr s18 (.SD .x11 .x19 16)
  have pc19 : s19.pc = 4172 := by change s18.pc + 4 = _; rw [pc18]; rfl
  have step18 : GuardedRuns regions image s18 s19 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s18 18 (.base (.SD .x11 .x19 16)) (by decide) pc18 rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 16#64) 8 = true := by
        rw [dst]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 16#64) 8 then some s19 else none) = _
      rw [ok]; rfl
  let s20 := execInstrBr s19 (.SD .x11 .x20 24)
  have pc20 : s20.pc = 4176 := by change s19.pc + 4 = _; rw [pc19]; rfl
  have step19 : GuardedRuns regions image s19 s20 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s19 19 (.base (.SD .x11 .x20 24)) (by decide) pc19 rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 24#64) 8 = true := by
        rw [dst]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 24#64) 8 then some s20 else none) = _
      rw [ok]; rfl
  let s21 := execInstrBr s20 (.SD .x11 .x21 32)
  have pc21 : s21.pc = 4180 := by change s20.pc + 4 = _; rw [pc20]; rfl
  have step20 : GuardedRuns regions image s20 s21 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s20 20 (.base (.SD .x11 .x21 32)) (by decide) pc20 rfl)
    · change regions.permits image (s.getReg .x11 + 32#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 32#64) 8 = true := by
        rw [dst]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 32#64) 8 then some s21 else none) = _
      rw [ok]; rfl
  let s22 := execInstrBr s21 (.SD .x11 .x22 40)
  have pc22 : s22.pc = 4184 := by change s21.pc + 4 = _; rw [pc21]; rfl
  have step21 : GuardedRuns regions image s21 s22 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s21 21 (.base (.SD .x11 .x22 40)) (by decide) pc21 rfl)
    · change regions.permits image (s.getReg .x11 + 40#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 40#64) 8 = true := by
        rw [dst]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 40#64) 8 then some s22 else none) = _
      rw [ok]; rfl
  let s23 := execInstrBr s22 (.SD .x11 .x23 48)
  have pc23 : s23.pc = 4188 := by change s22.pc + 4 = _; rw [pc22]; rfl
  have step22 : GuardedRuns regions image s22 s23 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s22 22 (.base (.SD .x11 .x23 48)) (by decide) pc22 rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 48#64) 8 = true := by
        rw [dst]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 48#64) 8 then some s23 else none) = _
      rw [ok]; rfl
  let s24 := execInstrBr s23 (.SD .x11 .x24 56)
  have pc24 : s24.pc = 4192 := by change s23.pc + 4 = _; rw [pc23]; rfl
  have step23 : GuardedRuns regions image s23 s24 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s23 23 (.base (.SD .x11 .x24 56)) (by decide) pc23 rfl)
    · change regions.permits image (s.getReg .x11 + 56#64).toNat 8 true = true
      rw [dst]
      unfold regions
      interval_cases p <;> interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 56#64) 8 = true := by
        rw [dst]
        have h : n ≤ 8 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 56#64) 8 then some s24 else none) = _
      rw [ok]; rfl
  let s25 := execInstrBr s24 (.ADDI .x5 .x0 1)
  have pc25 : s25.pc = 4196 := by change s24.pc + 4 = _; rw [pc24]; rfl
  have step24 : GuardedRuns regions image s24 s25 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s24 24 (.base (.ADDI .x5 .x0 1)) (by decide) pc24 rfl)
    · rfl
    · rfl
  let s26 := execInstrBr s25 (.ADDI .x10 .x0 0)
  have pc26 : s26.pc = 4200 := by change s25.pc + 4 = _; rw [pc25]; rfl
  have step25 : GuardedRuns regions image s25 s26 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s25 25 (.base (.ADDI .x10 .x0 0)) (by decide) pc25 rfl)
    · rfl
    · rfl
  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5 |>.thenDo step6 |>.thenDo step7 |>.thenDo step8 |>.thenDo step9 |>.thenDo step10 |>.thenDo step11 |>.thenDo step12 |>.thenDo step13 |>.thenDo step14 |>.thenDo step15 |>.thenDo step16 |>.thenDo step17 |>.thenDo step18 |>.thenDo step19 |>.thenDo step20 |>.thenDo step21 |>.thenDo step22 |>.thenDo step23 |>.thenDo step24 |>.thenDo step25
  have halted := steps.halt_success (fetch_of_code image s26 26 (.base .ECALL) (by decide) pc26 rfl)
    rfl rfl 0
  have done : execute image 27 s (some regions) =
      { exit := .success, state := s26, cycles := 27 } := halted
  unfold regions at done
  dsimp only
  rw [done]
  refine ⟨rfl, ?_, rfl⟩
  intro i
  change ((((((((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8#64))).setMem (s.getReg .x11 + 8#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 16#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 24#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 32#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 40#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 48#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 56#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).getMem (word (destination n i.val)) = _
  rw [src, dst, dim]
  simp only [read_write]
  have h : n ≤ 8 := by omega
  interval_cases n <;> fin_cases i <;> rfl

theorem run {p n : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 8)
    (input : RiscvDimensionInput p basis) :
    let result := execute image 27 (riscvDimensionInitial p image basis 7648 741452371762340511 1000000000000)
      (some (dimensionRegions p n image 7648 741452371762340511 1000000000000))
    result.exit = .success ∧ riscvDimensionOutput p n 741452371762340511 1000000000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 27 := by
  let initial := riscvDimensionInitial p image basis 7648 741452371762340511 1000000000000
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := copy initial pos hn hp rfl rfl (congrArg word base) rfl
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have ow : outputLimbs p 741452371762340511 1000000000000 = 1 := by interval_cases p <;> decide
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, base]
  have eq := (outputs i).trans (Starter.initial_firstColumn image basis hn (by omega) 7648 i)
  refine (congrArg BitVec.toInt eq).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have bits : 2 ^ riscvDimensionEntryBits p ≤ 262144 := by interval_cases p <;> decide
  have small := entry.trans_le bits
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
