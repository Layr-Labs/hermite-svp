import Submission.Input

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 30000
set_option maxHeartbeats 64000000

/-- Copy 28 slots before reusing registers for the remaining slots. The common allocation covers the extra words. -/
def image : Image := ⟨[
  0x00361313, -- .SLLI .x6 .x12 3
  0x00853083, -- .LD .x1 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853103, -- .LD .x2 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853183, -- .LD .x3 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853203, -- .LD .x4 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853283, -- .LD .x5 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853383, -- .LD .x7 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853403, -- .LD .x8 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853483, -- .LD .x9 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853603, -- .LD .x12 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853683, -- .LD .x13 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853703, -- .LD .x14 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853783, -- .LD .x15 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853803, -- .LD .x16 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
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
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853c83, -- .LD .x25 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853d03, -- .LD .x26 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853d83, -- .LD .x27 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853e03, -- .LD .x28 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853e83, -- .LD .x29 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853f03, -- .LD .x30 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853f83, -- .LD .x31 .x10 8
  0x0015b023, -- .SD .x11 .x1 0
  0x0025b423, -- .SD .x11 .x2 8
  0x0035b823, -- .SD .x11 .x3 16
  0x0045bc23, -- .SD .x11 .x4 24
  0x0255b023, -- .SD .x11 .x5 32
  0x0275b423, -- .SD .x11 .x7 40
  0x0285b823, -- .SD .x11 .x8 48
  0x0295bc23, -- .SD .x11 .x9 56
  0x04c5b023, -- .SD .x11 .x12 64
  0x04d5b423, -- .SD .x11 .x13 72
  0x04e5b823, -- .SD .x11 .x14 80
  0x04f5bc23, -- .SD .x11 .x15 88
  0x0705b023, -- .SD .x11 .x16 96
  0x0715b423, -- .SD .x11 .x17 104
  0x0725b823, -- .SD .x11 .x18 112
  0x0735bc23, -- .SD .x11 .x19 120
  0x0945b023, -- .SD .x11 .x20 128
  0x0955b423, -- .SD .x11 .x21 136
  0x0965b823, -- .SD .x11 .x22 144
  0x0975bc23, -- .SD .x11 .x23 152
  0x0b85b023, -- .SD .x11 .x24 160
  0x0b95b423, -- .SD .x11 .x25 168
  0x0ba5b823, -- .SD .x11 .x26 176
  0x0bb5bc23, -- .SD .x11 .x27 184
  0x0dc5b023, -- .SD .x11 .x28 192
  0x0dd5b423, -- .SD .x11 .x29 200
  0x0de5b823, -- .SD .x11 .x30 208
  0x0df5bc23, -- .SD .x11 .x31 216
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853083, -- .LD .x1 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853103, -- .LD .x2 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853183, -- .LD .x3 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853203, -- .LD .x4 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853283, -- .LD .x5 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853383, -- .LD .x7 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853403, -- .LD .x8 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853483, -- .LD .x9 .x10 8
  0x0e15b023, -- .SD .x11 .x1 224
  0x0e25b423, -- .SD .x11 .x2 232
  0x0e35b823, -- .SD .x11 .x3 240
  0x0e45bc23, -- .SD .x11 .x4 248
  0x1055b023, -- .SD .x11 .x5 256
  0x1075b423, -- .SD .x11 .x7 264
  0x1085b823, -- .SD .x11 .x8 272
  0x1095bc23, -- .SD .x11 .x9 280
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

private theorem copy {p n : Nat} (s : State) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 36)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (dim : s.getReg .x12 = word n) :
    let result := execute image 111 s (some (dimensionRegions p n image 90976 2013265860000000000 10000000000))
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) =
        s.getMem (word (source n i.val))) ∧ result.cycles = 111 := by
  let regions := dimensionRegions p n image 90976 2013265860000000000 10000000000
  have layout : regions = dimensionRegions 1 n image 90976 2013265860000000000 10000000000 := by
    unfold regions; interval_cases p <;> rfl
  have boundN : n ≤ 36 := by omega
  let s1 := execInstrBr s (.SLLI .x6 .x12 3)
  have pc1 : s1.pc = 4100 := by change s.pc + 4 = _; rw [pc]; rfl
  have step0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl)
    · rfl
    · rfl
  let s2 := execInstrBr s1 (.LD .x1 .x10 8)
  have pc2 : s2.pc = 4104 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have step1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 1 (.base (.LD .x1 .x10 8)) (by decide) pc1 rfl)
    · change regions.permits image (s.getReg .x10 + 8#64).toNat 8 false = true
      rw [src]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + 8#64) 8 = true := by
        rw [src]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + 8#64) 8 then some s2 else none) = _
      rw [ok]; rfl
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  have pc3 : s3.pc = 4108 := by change s2.pc + 4 = _; rw [pc2]; rfl
  have step2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 2 (.base (.ADD .x10 .x10 .x6)) (by decide) pc2 rfl)
    · rfl
    · rfl
  let s4 := execInstrBr s3 (.LD .x2 .x10 8)
  have pc4 : s4.pc = 4112 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have step3 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x2 .x10 8)) (by decide) pc3 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64) 8 then some s4 else none) = _
      rw [ok]; rfl
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  have pc5 : s5.pc = 4116 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have step4 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 4 (.base (.ADD .x10 .x10 .x6)) (by decide) pc4 rfl)
    · rfl
    · rfl
  let s6 := execInstrBr s5 (.LD .x3 .x10 8)
  have pc6 : s6.pc = 4120 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have step5 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s5 5 (.base (.LD .x3 .x10 8)) (by decide) pc5 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s6 else none) = _
      rw [ok]; rfl
  let s7 := execInstrBr s6 (.ADD .x10 .x10 .x6)
  have pc7 : s7.pc = 4124 := by change s6.pc + 4 = _; rw [pc6]; rfl
  have step6 : GuardedRuns regions image s6 s7 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s6 6 (.base (.ADD .x10 .x10 .x6)) (by decide) pc6 rfl)
    · rfl
    · rfl
  let s8 := execInstrBr s7 (.LD .x4 .x10 8)
  have pc8 : s8.pc = 4128 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have step7 : GuardedRuns regions image s7 s8 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s7 7 (.base (.LD .x4 .x10 8)) (by decide) pc7 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s8 else none) = _
      rw [ok]; rfl
  let s9 := execInstrBr s8 (.ADD .x10 .x10 .x6)
  have pc9 : s9.pc = 4132 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have step8 : GuardedRuns regions image s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 8 (.base (.ADD .x10 .x10 .x6)) (by decide) pc8 rfl)
    · rfl
    · rfl
  let s10 := execInstrBr s9 (.LD .x5 .x10 8)
  have pc10 : s10.pc = 4136 := by change s9.pc + 4 = _; rw [pc9]; rfl
  have step9 : GuardedRuns regions image s9 s10 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s9 9 (.base (.LD .x5 .x10 8)) (by decide) pc9 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s10 else none) = _
      rw [ok]; rfl
  let s11 := execInstrBr s10 (.ADD .x10 .x10 .x6)
  have pc11 : s11.pc = 4140 := by change s10.pc + 4 = _; rw [pc10]; rfl
  have step10 : GuardedRuns regions image s10 s11 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s10 10 (.base (.ADD .x10 .x10 .x6)) (by decide) pc10 rfl)
    · rfl
    · rfl
  let s12 := execInstrBr s11 (.LD .x7 .x10 8)
  have pc12 : s12.pc = 4144 := by change s11.pc + 4 = _; rw [pc11]; rfl
  have step11 : GuardedRuns regions image s11 s12 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s11 11 (.base (.LD .x7 .x10 8)) (by decide) pc11 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s12 else none) = _
      rw [ok]; rfl
  let s13 := execInstrBr s12 (.ADD .x10 .x10 .x6)
  have pc13 : s13.pc = 4148 := by change s12.pc + 4 = _; rw [pc12]; rfl
  have step12 : GuardedRuns regions image s12 s13 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s12 12 (.base (.ADD .x10 .x10 .x6)) (by decide) pc12 rfl)
    · rfl
    · rfl
  let s14 := execInstrBr s13 (.LD .x8 .x10 8)
  have pc14 : s14.pc = 4152 := by change s13.pc + 4 = _; rw [pc13]; rfl
  have step13 : GuardedRuns regions image s13 s14 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s13 13 (.base (.LD .x8 .x10 8)) (by decide) pc13 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s14 else none) = _
      rw [ok]; rfl
  let s15 := execInstrBr s14 (.ADD .x10 .x10 .x6)
  have pc15 : s15.pc = 4156 := by change s14.pc + 4 = _; rw [pc14]; rfl
  have step14 : GuardedRuns regions image s14 s15 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s14 14 (.base (.ADD .x10 .x10 .x6)) (by decide) pc14 rfl)
    · rfl
    · rfl
  let s16 := execInstrBr s15 (.LD .x9 .x10 8)
  have pc16 : s16.pc = 4160 := by change s15.pc + 4 = _; rw [pc15]; rfl
  have step15 : GuardedRuns regions image s15 s16 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s15 15 (.base (.LD .x9 .x10 8)) (by decide) pc15 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s16 else none) = _
      rw [ok]; rfl
  let s17 := execInstrBr s16 (.ADD .x10 .x10 .x6)
  have pc17 : s17.pc = 4164 := by change s16.pc + 4 = _; rw [pc16]; rfl
  have step16 : GuardedRuns regions image s16 s17 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s16 16 (.base (.ADD .x10 .x10 .x6)) (by decide) pc16 rfl)
    · rfl
    · rfl
  let s18 := execInstrBr s17 (.LD .x12 .x10 8)
  have pc18 : s18.pc = 4168 := by change s17.pc + 4 = _; rw [pc17]; rfl
  have step17 : GuardedRuns regions image s17 s18 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s17 17 (.base (.LD .x12 .x10 8)) (by decide) pc17 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s18 else none) = _
      rw [ok]; rfl
  let s19 := execInstrBr s18 (.ADD .x10 .x10 .x6)
  have pc19 : s19.pc = 4172 := by change s18.pc + 4 = _; rw [pc18]; rfl
  have step18 : GuardedRuns regions image s18 s19 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s18 18 (.base (.ADD .x10 .x10 .x6)) (by decide) pc18 rfl)
    · rfl
    · rfl
  let s20 := execInstrBr s19 (.LD .x13 .x10 8)
  have pc20 : s20.pc = 4176 := by change s19.pc + 4 = _; rw [pc19]; rfl
  have step19 : GuardedRuns regions image s19 s20 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s19 19 (.base (.LD .x13 .x10 8)) (by decide) pc19 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s20 else none) = _
      rw [ok]; rfl
  let s21 := execInstrBr s20 (.ADD .x10 .x10 .x6)
  have pc21 : s21.pc = 4180 := by change s20.pc + 4 = _; rw [pc20]; rfl
  have step20 : GuardedRuns regions image s20 s21 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s20 20 (.base (.ADD .x10 .x10 .x6)) (by decide) pc20 rfl)
    · rfl
    · rfl
  let s22 := execInstrBr s21 (.LD .x14 .x10 8)
  have pc22 : s22.pc = 4184 := by change s21.pc + 4 = _; rw [pc21]; rfl
  have step21 : GuardedRuns regions image s21 s22 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s21 21 (.base (.LD .x14 .x10 8)) (by decide) pc21 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s22 else none) = _
      rw [ok]; rfl
  let s23 := execInstrBr s22 (.ADD .x10 .x10 .x6)
  have pc23 : s23.pc = 4188 := by change s22.pc + 4 = _; rw [pc22]; rfl
  have step22 : GuardedRuns regions image s22 s23 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s22 22 (.base (.ADD .x10 .x10 .x6)) (by decide) pc22 rfl)
    · rfl
    · rfl
  let s24 := execInstrBr s23 (.LD .x15 .x10 8)
  have pc24 : s24.pc = 4192 := by change s23.pc + 4 = _; rw [pc23]; rfl
  have step23 : GuardedRuns regions image s23 s24 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s23 23 (.base (.LD .x15 .x10 8)) (by decide) pc23 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s24 else none) = _
      rw [ok]; rfl
  let s25 := execInstrBr s24 (.ADD .x10 .x10 .x6)
  have pc25 : s25.pc = 4196 := by change s24.pc + 4 = _; rw [pc24]; rfl
  have step24 : GuardedRuns regions image s24 s25 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s24 24 (.base (.ADD .x10 .x10 .x6)) (by decide) pc24 rfl)
    · rfl
    · rfl
  let s26 := execInstrBr s25 (.LD .x16 .x10 8)
  have pc26 : s26.pc = 4200 := by change s25.pc + 4 = _; rw [pc25]; rfl
  have step25 : GuardedRuns regions image s25 s26 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s25 25 (.base (.LD .x16 .x10 8)) (by decide) pc25 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s26 else none) = _
      rw [ok]; rfl
  let s27 := execInstrBr s26 (.ADD .x10 .x10 .x6)
  have pc27 : s27.pc = 4204 := by change s26.pc + 4 = _; rw [pc26]; rfl
  have step26 : GuardedRuns regions image s26 s27 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s26 26 (.base (.ADD .x10 .x10 .x6)) (by decide) pc26 rfl)
    · rfl
    · rfl
  let s28 := execInstrBr s27 (.LD .x17 .x10 8)
  have pc28 : s28.pc = 4208 := by change s27.pc + 4 = _; rw [pc27]; rfl
  have step27 : GuardedRuns regions image s27 s28 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s27 27 (.base (.LD .x17 .x10 8)) (by decide) pc27 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s28 else none) = _
      rw [ok]; rfl
  let s29 := execInstrBr s28 (.ADD .x10 .x10 .x6)
  have pc29 : s29.pc = 4212 := by change s28.pc + 4 = _; rw [pc28]; rfl
  have step28 : GuardedRuns regions image s28 s29 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s28 28 (.base (.ADD .x10 .x10 .x6)) (by decide) pc28 rfl)
    · rfl
    · rfl
  let s30 := execInstrBr s29 (.LD .x18 .x10 8)
  have pc30 : s30.pc = 4216 := by change s29.pc + 4 = _; rw [pc29]; rfl
  have step29 : GuardedRuns regions image s29 s30 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s29 29 (.base (.LD .x18 .x10 8)) (by decide) pc29 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s30 else none) = _
      rw [ok]; rfl
  let s31 := execInstrBr s30 (.ADD .x10 .x10 .x6)
  have pc31 : s31.pc = 4220 := by change s30.pc + 4 = _; rw [pc30]; rfl
  have step30 : GuardedRuns regions image s30 s31 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s30 30 (.base (.ADD .x10 .x10 .x6)) (by decide) pc30 rfl)
    · rfl
    · rfl
  let s32 := execInstrBr s31 (.LD .x19 .x10 8)
  have pc32 : s32.pc = 4224 := by change s31.pc + 4 = _; rw [pc31]; rfl
  have step31 : GuardedRuns regions image s31 s32 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s31 31 (.base (.LD .x19 .x10 8)) (by decide) pc31 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s32 else none) = _
      rw [ok]; rfl
  let s33 := execInstrBr s32 (.ADD .x10 .x10 .x6)
  have pc33 : s33.pc = 4228 := by change s32.pc + 4 = _; rw [pc32]; rfl
  have step32 : GuardedRuns regions image s32 s33 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s32 32 (.base (.ADD .x10 .x10 .x6)) (by decide) pc32 rfl)
    · rfl
    · rfl
  let s34 := execInstrBr s33 (.LD .x20 .x10 8)
  have pc34 : s34.pc = 4232 := by change s33.pc + 4 = _; rw [pc33]; rfl
  have step33 : GuardedRuns regions image s33 s34 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s33 33 (.base (.LD .x20 .x10 8)) (by decide) pc33 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s34 else none) = _
      rw [ok]; rfl
  let s35 := execInstrBr s34 (.ADD .x10 .x10 .x6)
  have pc35 : s35.pc = 4236 := by change s34.pc + 4 = _; rw [pc34]; rfl
  have step34 : GuardedRuns regions image s34 s35 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s34 34 (.base (.ADD .x10 .x10 .x6)) (by decide) pc34 rfl)
    · rfl
    · rfl
  let s36 := execInstrBr s35 (.LD .x21 .x10 8)
  have pc36 : s36.pc = 4240 := by change s35.pc + 4 = _; rw [pc35]; rfl
  have step35 : GuardedRuns regions image s35 s36 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s35 35 (.base (.LD .x21 .x10 8)) (by decide) pc35 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s36 else none) = _
      rw [ok]; rfl
  let s37 := execInstrBr s36 (.ADD .x10 .x10 .x6)
  have pc37 : s37.pc = 4244 := by change s36.pc + 4 = _; rw [pc36]; rfl
  have step36 : GuardedRuns regions image s36 s37 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s36 36 (.base (.ADD .x10 .x10 .x6)) (by decide) pc36 rfl)
    · rfl
    · rfl
  let s38 := execInstrBr s37 (.LD .x22 .x10 8)
  have pc38 : s38.pc = 4248 := by change s37.pc + 4 = _; rw [pc37]; rfl
  have step37 : GuardedRuns regions image s37 s38 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s37 37 (.base (.LD .x22 .x10 8)) (by decide) pc37 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s38 else none) = _
      rw [ok]; rfl
  let s39 := execInstrBr s38 (.ADD .x10 .x10 .x6)
  have pc39 : s39.pc = 4252 := by change s38.pc + 4 = _; rw [pc38]; rfl
  have step38 : GuardedRuns regions image s38 s39 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s38 38 (.base (.ADD .x10 .x10 .x6)) (by decide) pc38 rfl)
    · rfl
    · rfl
  let s40 := execInstrBr s39 (.LD .x23 .x10 8)
  have pc40 : s40.pc = 4256 := by change s39.pc + 4 = _; rw [pc39]; rfl
  have step39 : GuardedRuns regions image s39 s40 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s39 39 (.base (.LD .x23 .x10 8)) (by decide) pc39 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s40 else none) = _
      rw [ok]; rfl
  let s41 := execInstrBr s40 (.ADD .x10 .x10 .x6)
  have pc41 : s41.pc = 4260 := by change s40.pc + 4 = _; rw [pc40]; rfl
  have step40 : GuardedRuns regions image s40 s41 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s40 40 (.base (.ADD .x10 .x10 .x6)) (by decide) pc40 rfl)
    · rfl
    · rfl
  let s42 := execInstrBr s41 (.LD .x24 .x10 8)
  have pc42 : s42.pc = 4264 := by change s41.pc + 4 = _; rw [pc41]; rfl
  have step41 : GuardedRuns regions image s41 s42 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s41 41 (.base (.LD .x24 .x10 8)) (by decide) pc41 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s42 else none) = _
      rw [ok]; rfl
  let s43 := execInstrBr s42 (.ADD .x10 .x10 .x6)
  have pc43 : s43.pc = 4268 := by change s42.pc + 4 = _; rw [pc42]; rfl
  have step42 : GuardedRuns regions image s42 s43 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s42 42 (.base (.ADD .x10 .x10 .x6)) (by decide) pc42 rfl)
    · rfl
    · rfl
  let s44 := execInstrBr s43 (.LD .x25 .x10 8)
  have pc44 : s44.pc = 4272 := by change s43.pc + 4 = _; rw [pc43]; rfl
  have step43 : GuardedRuns regions image s43 s44 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s43 43 (.base (.LD .x25 .x10 8)) (by decide) pc43 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s44 else none) = _
      rw [ok]; rfl
  let s45 := execInstrBr s44 (.ADD .x10 .x10 .x6)
  have pc45 : s45.pc = 4276 := by change s44.pc + 4 = _; rw [pc44]; rfl
  have step44 : GuardedRuns regions image s44 s45 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s44 44 (.base (.ADD .x10 .x10 .x6)) (by decide) pc44 rfl)
    · rfl
    · rfl
  let s46 := execInstrBr s45 (.LD .x26 .x10 8)
  have pc46 : s46.pc = 4280 := by change s45.pc + 4 = _; rw [pc45]; rfl
  have step45 : GuardedRuns regions image s45 s46 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s45 45 (.base (.LD .x26 .x10 8)) (by decide) pc45 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s46 else none) = _
      rw [ok]; rfl
  let s47 := execInstrBr s46 (.ADD .x10 .x10 .x6)
  have pc47 : s47.pc = 4284 := by change s46.pc + 4 = _; rw [pc46]; rfl
  have step46 : GuardedRuns regions image s46 s47 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s46 46 (.base (.ADD .x10 .x10 .x6)) (by decide) pc46 rfl)
    · rfl
    · rfl
  let s48 := execInstrBr s47 (.LD .x27 .x10 8)
  have pc48 : s48.pc = 4288 := by change s47.pc + 4 = _; rw [pc47]; rfl
  have step47 : GuardedRuns regions image s47 s48 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s47 47 (.base (.LD .x27 .x10 8)) (by decide) pc47 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s48 else none) = _
      rw [ok]; rfl
  let s49 := execInstrBr s48 (.ADD .x10 .x10 .x6)
  have pc49 : s49.pc = 4292 := by change s48.pc + 4 = _; rw [pc48]; rfl
  have step48 : GuardedRuns regions image s48 s49 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s48 48 (.base (.ADD .x10 .x10 .x6)) (by decide) pc48 rfl)
    · rfl
    · rfl
  let s50 := execInstrBr s49 (.LD .x28 .x10 8)
  have pc50 : s50.pc = 4296 := by change s49.pc + 4 = _; rw [pc49]; rfl
  have step49 : GuardedRuns regions image s49 s50 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s49 49 (.base (.LD .x28 .x10 8)) (by decide) pc49 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s50 else none) = _
      rw [ok]; rfl
  let s51 := execInstrBr s50 (.ADD .x10 .x10 .x6)
  have pc51 : s51.pc = 4300 := by change s50.pc + 4 = _; rw [pc50]; rfl
  have step50 : GuardedRuns regions image s50 s51 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s50 50 (.base (.ADD .x10 .x10 .x6)) (by decide) pc50 rfl)
    · rfl
    · rfl
  let s52 := execInstrBr s51 (.LD .x29 .x10 8)
  have pc52 : s52.pc = 4304 := by change s51.pc + 4 = _; rw [pc51]; rfl
  have step51 : GuardedRuns regions image s51 s52 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s51 51 (.base (.LD .x29 .x10 8)) (by decide) pc51 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s52 else none) = _
      rw [ok]; rfl
  let s53 := execInstrBr s52 (.ADD .x10 .x10 .x6)
  have pc53 : s53.pc = 4308 := by change s52.pc + 4 = _; rw [pc52]; rfl
  have step52 : GuardedRuns regions image s52 s53 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s52 52 (.base (.ADD .x10 .x10 .x6)) (by decide) pc52 rfl)
    · rfl
    · rfl
  let s54 := execInstrBr s53 (.LD .x30 .x10 8)
  have pc54 : s54.pc = 4312 := by change s53.pc + 4 = _; rw [pc53]; rfl
  have step53 : GuardedRuns regions image s53 s54 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s53 53 (.base (.LD .x30 .x10 8)) (by decide) pc53 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s54 else none) = _
      rw [ok]; rfl
  let s55 := execInstrBr s54 (.ADD .x10 .x10 .x6)
  have pc55 : s55.pc = 4316 := by change s54.pc + 4 = _; rw [pc54]; rfl
  have step54 : GuardedRuns regions image s54 s55 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s54 54 (.base (.ADD .x10 .x10 .x6)) (by decide) pc54 rfl)
    · rfl
    · rfl
  let s56 := execInstrBr s55 (.LD .x31 .x10 8)
  have pc56 : s56.pc = 4320 := by change s55.pc + 4 = _; rw [pc55]; rfl
  have step55 : GuardedRuns regions image s55 s56 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s55 55 (.base (.LD .x31 .x10 8)) (by decide) pc55 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s56 else none) = _
      rw [ok]; rfl
  let s57 := execInstrBr s56 (.SD .x11 .x1 0)
  have pc57 : s57.pc = 4324 := by change s56.pc + 4 = _; rw [pc56]; rfl
  have step56 : GuardedRuns regions image s56 s57 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s56 56 (.base (.SD .x11 .x1 0)) (by decide) pc56 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 0#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 0#64) 8 then some s57 else none) = _
      rw [ok]; rfl
  let s58 := execInstrBr s57 (.SD .x11 .x2 8)
  have pc58 : s58.pc = 4328 := by change s57.pc + 4 = _; rw [pc57]; rfl
  have step57 : GuardedRuns regions image s57 s58 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s57 57 (.base (.SD .x11 .x2 8)) (by decide) pc57 rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 8#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 8#64) 8 then some s58 else none) = _
      rw [ok]; rfl
  let s59 := execInstrBr s58 (.SD .x11 .x3 16)
  have pc59 : s59.pc = 4332 := by change s58.pc + 4 = _; rw [pc58]; rfl
  have step58 : GuardedRuns regions image s58 s59 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s58 58 (.base (.SD .x11 .x3 16)) (by decide) pc58 rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 16#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 16#64) 8 then some s59 else none) = _
      rw [ok]; rfl
  let s60 := execInstrBr s59 (.SD .x11 .x4 24)
  have pc60 : s60.pc = 4336 := by change s59.pc + 4 = _; rw [pc59]; rfl
  have step59 : GuardedRuns regions image s59 s60 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s59 59 (.base (.SD .x11 .x4 24)) (by decide) pc59 rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 24#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 24#64) 8 then some s60 else none) = _
      rw [ok]; rfl
  let s61 := execInstrBr s60 (.SD .x11 .x5 32)
  have pc61 : s61.pc = 4340 := by change s60.pc + 4 = _; rw [pc60]; rfl
  have step60 : GuardedRuns regions image s60 s61 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s60 60 (.base (.SD .x11 .x5 32)) (by decide) pc60 rfl)
    · change regions.permits image (s.getReg .x11 + 32#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 32#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 32#64) 8 then some s61 else none) = _
      rw [ok]; rfl
  let s62 := execInstrBr s61 (.SD .x11 .x7 40)
  have pc62 : s62.pc = 4344 := by change s61.pc + 4 = _; rw [pc61]; rfl
  have step61 : GuardedRuns regions image s61 s62 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s61 61 (.base (.SD .x11 .x7 40)) (by decide) pc61 rfl)
    · change regions.permits image (s.getReg .x11 + 40#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 40#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 40#64) 8 then some s62 else none) = _
      rw [ok]; rfl
  let s63 := execInstrBr s62 (.SD .x11 .x8 48)
  have pc63 : s63.pc = 4348 := by change s62.pc + 4 = _; rw [pc62]; rfl
  have step62 : GuardedRuns regions image s62 s63 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s62 62 (.base (.SD .x11 .x8 48)) (by decide) pc62 rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 48#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 48#64) 8 then some s63 else none) = _
      rw [ok]; rfl
  let s64 := execInstrBr s63 (.SD .x11 .x9 56)
  have pc64 : s64.pc = 4352 := by change s63.pc + 4 = _; rw [pc63]; rfl
  have step63 : GuardedRuns regions image s63 s64 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s63 63 (.base (.SD .x11 .x9 56)) (by decide) pc63 rfl)
    · change regions.permits image (s.getReg .x11 + 56#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 56#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 56#64) 8 then some s64 else none) = _
      rw [ok]; rfl
  let s65 := execInstrBr s64 (.SD .x11 .x12 64)
  have pc65 : s65.pc = 4356 := by change s64.pc + 4 = _; rw [pc64]; rfl
  have step64 : GuardedRuns regions image s64 s65 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s64 64 (.base (.SD .x11 .x12 64)) (by decide) pc64 rfl)
    · change regions.permits image (s.getReg .x11 + 64#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 64#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 64#64) 8 then some s65 else none) = _
      rw [ok]; rfl
  let s66 := execInstrBr s65 (.SD .x11 .x13 72)
  have pc66 : s66.pc = 4360 := by change s65.pc + 4 = _; rw [pc65]; rfl
  have step65 : GuardedRuns regions image s65 s66 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s65 65 (.base (.SD .x11 .x13 72)) (by decide) pc65 rfl)
    · change regions.permits image (s.getReg .x11 + 72#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 72#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 72#64) 8 then some s66 else none) = _
      rw [ok]; rfl
  let s67 := execInstrBr s66 (.SD .x11 .x14 80)
  have pc67 : s67.pc = 4364 := by change s66.pc + 4 = _; rw [pc66]; rfl
  have step66 : GuardedRuns regions image s66 s67 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s66 66 (.base (.SD .x11 .x14 80)) (by decide) pc66 rfl)
    · change regions.permits image (s.getReg .x11 + 80#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 80#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 80#64) 8 then some s67 else none) = _
      rw [ok]; rfl
  let s68 := execInstrBr s67 (.SD .x11 .x15 88)
  have pc68 : s68.pc = 4368 := by change s67.pc + 4 = _; rw [pc67]; rfl
  have step67 : GuardedRuns regions image s67 s68 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s67 67 (.base (.SD .x11 .x15 88)) (by decide) pc67 rfl)
    · change regions.permits image (s.getReg .x11 + 88#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 88#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 88#64) 8 then some s68 else none) = _
      rw [ok]; rfl
  let s69 := execInstrBr s68 (.SD .x11 .x16 96)
  have pc69 : s69.pc = 4372 := by change s68.pc + 4 = _; rw [pc68]; rfl
  have step68 : GuardedRuns regions image s68 s69 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s68 68 (.base (.SD .x11 .x16 96)) (by decide) pc68 rfl)
    · change regions.permits image (s.getReg .x11 + 96#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 96#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 96#64) 8 then some s69 else none) = _
      rw [ok]; rfl
  let s70 := execInstrBr s69 (.SD .x11 .x17 104)
  have pc70 : s70.pc = 4376 := by change s69.pc + 4 = _; rw [pc69]; rfl
  have step69 : GuardedRuns regions image s69 s70 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s69 69 (.base (.SD .x11 .x17 104)) (by decide) pc69 rfl)
    · change regions.permits image (s.getReg .x11 + 104#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 104#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 104#64) 8 then some s70 else none) = _
      rw [ok]; rfl
  let s71 := execInstrBr s70 (.SD .x11 .x18 112)
  have pc71 : s71.pc = 4380 := by change s70.pc + 4 = _; rw [pc70]; rfl
  have step70 : GuardedRuns regions image s70 s71 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s70 70 (.base (.SD .x11 .x18 112)) (by decide) pc70 rfl)
    · change regions.permits image (s.getReg .x11 + 112#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 112#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 112#64) 8 then some s71 else none) = _
      rw [ok]; rfl
  let s72 := execInstrBr s71 (.SD .x11 .x19 120)
  have pc72 : s72.pc = 4384 := by change s71.pc + 4 = _; rw [pc71]; rfl
  have step71 : GuardedRuns regions image s71 s72 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s71 71 (.base (.SD .x11 .x19 120)) (by decide) pc71 rfl)
    · change regions.permits image (s.getReg .x11 + 120#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 120#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 120#64) 8 then some s72 else none) = _
      rw [ok]; rfl
  let s73 := execInstrBr s72 (.SD .x11 .x20 128)
  have pc73 : s73.pc = 4388 := by change s72.pc + 4 = _; rw [pc72]; rfl
  have step72 : GuardedRuns regions image s72 s73 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s72 72 (.base (.SD .x11 .x20 128)) (by decide) pc72 rfl)
    · change regions.permits image (s.getReg .x11 + 128#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 128#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 128#64) 8 then some s73 else none) = _
      rw [ok]; rfl
  let s74 := execInstrBr s73 (.SD .x11 .x21 136)
  have pc74 : s74.pc = 4392 := by change s73.pc + 4 = _; rw [pc73]; rfl
  have step73 : GuardedRuns regions image s73 s74 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s73 73 (.base (.SD .x11 .x21 136)) (by decide) pc73 rfl)
    · change regions.permits image (s.getReg .x11 + 136#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 136#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 136#64) 8 then some s74 else none) = _
      rw [ok]; rfl
  let s75 := execInstrBr s74 (.SD .x11 .x22 144)
  have pc75 : s75.pc = 4396 := by change s74.pc + 4 = _; rw [pc74]; rfl
  have step74 : GuardedRuns regions image s74 s75 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s74 74 (.base (.SD .x11 .x22 144)) (by decide) pc74 rfl)
    · change regions.permits image (s.getReg .x11 + 144#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 144#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 144#64) 8 then some s75 else none) = _
      rw [ok]; rfl
  let s76 := execInstrBr s75 (.SD .x11 .x23 152)
  have pc76 : s76.pc = 4400 := by change s75.pc + 4 = _; rw [pc75]; rfl
  have step75 : GuardedRuns regions image s75 s76 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s75 75 (.base (.SD .x11 .x23 152)) (by decide) pc75 rfl)
    · change regions.permits image (s.getReg .x11 + 152#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 152#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 152#64) 8 then some s76 else none) = _
      rw [ok]; rfl
  let s77 := execInstrBr s76 (.SD .x11 .x24 160)
  have pc77 : s77.pc = 4404 := by change s76.pc + 4 = _; rw [pc76]; rfl
  have step76 : GuardedRuns regions image s76 s77 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s76 76 (.base (.SD .x11 .x24 160)) (by decide) pc76 rfl)
    · change regions.permits image (s.getReg .x11 + 160#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 160#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 160#64) 8 then some s77 else none) = _
      rw [ok]; rfl
  let s78 := execInstrBr s77 (.SD .x11 .x25 168)
  have pc78 : s78.pc = 4408 := by change s77.pc + 4 = _; rw [pc77]; rfl
  have step77 : GuardedRuns regions image s77 s78 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s77 77 (.base (.SD .x11 .x25 168)) (by decide) pc77 rfl)
    · change regions.permits image (s.getReg .x11 + 168#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 168#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 168#64) 8 then some s78 else none) = _
      rw [ok]; rfl
  let s79 := execInstrBr s78 (.SD .x11 .x26 176)
  have pc79 : s79.pc = 4412 := by change s78.pc + 4 = _; rw [pc78]; rfl
  have step78 : GuardedRuns regions image s78 s79 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s78 78 (.base (.SD .x11 .x26 176)) (by decide) pc78 rfl)
    · change regions.permits image (s.getReg .x11 + 176#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 176#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 176#64) 8 then some s79 else none) = _
      rw [ok]; rfl
  let s80 := execInstrBr s79 (.SD .x11 .x27 184)
  have pc80 : s80.pc = 4416 := by change s79.pc + 4 = _; rw [pc79]; rfl
  have step79 : GuardedRuns regions image s79 s80 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s79 79 (.base (.SD .x11 .x27 184)) (by decide) pc79 rfl)
    · change regions.permits image (s.getReg .x11 + 184#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 184#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 184#64) 8 then some s80 else none) = _
      rw [ok]; rfl
  let s81 := execInstrBr s80 (.SD .x11 .x28 192)
  have pc81 : s81.pc = 4420 := by change s80.pc + 4 = _; rw [pc80]; rfl
  have step80 : GuardedRuns regions image s80 s81 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s80 80 (.base (.SD .x11 .x28 192)) (by decide) pc80 rfl)
    · change regions.permits image (s.getReg .x11 + 192#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 192#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 192#64) 8 then some s81 else none) = _
      rw [ok]; rfl
  let s82 := execInstrBr s81 (.SD .x11 .x29 200)
  have pc82 : s82.pc = 4424 := by change s81.pc + 4 = _; rw [pc81]; rfl
  have step81 : GuardedRuns regions image s81 s82 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s81 81 (.base (.SD .x11 .x29 200)) (by decide) pc81 rfl)
    · change regions.permits image (s.getReg .x11 + 200#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 200#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 200#64) 8 then some s82 else none) = _
      rw [ok]; rfl
  let s83 := execInstrBr s82 (.SD .x11 .x30 208)
  have pc83 : s83.pc = 4428 := by change s82.pc + 4 = _; rw [pc82]; rfl
  have step82 : GuardedRuns regions image s82 s83 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s82 82 (.base (.SD .x11 .x30 208)) (by decide) pc82 rfl)
    · change regions.permits image (s.getReg .x11 + 208#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 208#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 208#64) 8 then some s83 else none) = _
      rw [ok]; rfl
  let s84 := execInstrBr s83 (.SD .x11 .x31 216)
  have pc84 : s84.pc = 4432 := by change s83.pc + 4 = _; rw [pc83]; rfl
  have step83 : GuardedRuns regions image s83 s84 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s83 83 (.base (.SD .x11 .x31 216)) (by decide) pc83 rfl)
    · change regions.permits image (s.getReg .x11 + 216#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 216#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 216#64) 8 then some s84 else none) = _
      rw [ok]; rfl
  let s85 := execInstrBr s84 (.ADD .x10 .x10 .x6)
  have pc85 : s85.pc = 4436 := by change s84.pc + 4 = _; rw [pc84]; rfl
  have step84 : GuardedRuns regions image s84 s85 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s84 84 (.base (.ADD .x10 .x10 .x6)) (by decide) pc84 rfl)
    · rfl
    · rfl
  let s86 := execInstrBr s85 (.LD .x1 .x10 8)
  have pc86 : s86.pc = 4440 := by change s85.pc + 4 = _; rw [pc85]; rfl
  have step85 : GuardedRuns regions image s85 s86 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s85 85 (.base (.LD .x1 .x10 8)) (by decide) pc85 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s86 else none) = _
      rw [ok]; rfl
  let s87 := execInstrBr s86 (.ADD .x10 .x10 .x6)
  have pc87 : s87.pc = 4444 := by change s86.pc + 4 = _; rw [pc86]; rfl
  have step86 : GuardedRuns regions image s86 s87 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s86 86 (.base (.ADD .x10 .x10 .x6)) (by decide) pc86 rfl)
    · rfl
    · rfl
  let s88 := execInstrBr s87 (.LD .x2 .x10 8)
  have pc88 : s88.pc = 4448 := by change s87.pc + 4 = _; rw [pc87]; rfl
  have step87 : GuardedRuns regions image s87 s88 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s87 87 (.base (.LD .x2 .x10 8)) (by decide) pc87 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s88 else none) = _
      rw [ok]; rfl
  let s89 := execInstrBr s88 (.ADD .x10 .x10 .x6)
  have pc89 : s89.pc = 4452 := by change s88.pc + 4 = _; rw [pc88]; rfl
  have step88 : GuardedRuns regions image s88 s89 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s88 88 (.base (.ADD .x10 .x10 .x6)) (by decide) pc88 rfl)
    · rfl
    · rfl
  let s90 := execInstrBr s89 (.LD .x3 .x10 8)
  have pc90 : s90.pc = 4456 := by change s89.pc + 4 = _; rw [pc89]; rfl
  have step89 : GuardedRuns regions image s89 s90 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s89 89 (.base (.LD .x3 .x10 8)) (by decide) pc89 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s90 else none) = _
      rw [ok]; rfl
  let s91 := execInstrBr s90 (.ADD .x10 .x10 .x6)
  have pc91 : s91.pc = 4460 := by change s90.pc + 4 = _; rw [pc90]; rfl
  have step90 : GuardedRuns regions image s90 s91 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s90 90 (.base (.ADD .x10 .x10 .x6)) (by decide) pc90 rfl)
    · rfl
    · rfl
  let s92 := execInstrBr s91 (.LD .x4 .x10 8)
  have pc92 : s92.pc = 4464 := by change s91.pc + 4 = _; rw [pc91]; rfl
  have step91 : GuardedRuns regions image s91 s92 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s91 91 (.base (.LD .x4 .x10 8)) (by decide) pc91 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s92 else none) = _
      rw [ok]; rfl
  let s93 := execInstrBr s92 (.ADD .x10 .x10 .x6)
  have pc93 : s93.pc = 4468 := by change s92.pc + 4 = _; rw [pc92]; rfl
  have step92 : GuardedRuns regions image s92 s93 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s92 92 (.base (.ADD .x10 .x10 .x6)) (by decide) pc92 rfl)
    · rfl
    · rfl
  let s94 := execInstrBr s93 (.LD .x5 .x10 8)
  have pc94 : s94.pc = 4472 := by change s93.pc + 4 = _; rw [pc93]; rfl
  have step93 : GuardedRuns regions image s93 s94 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s93 93 (.base (.LD .x5 .x10 8)) (by decide) pc93 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s94 else none) = _
      rw [ok]; rfl
  let s95 := execInstrBr s94 (.ADD .x10 .x10 .x6)
  have pc95 : s95.pc = 4476 := by change s94.pc + 4 = _; rw [pc94]; rfl
  have step94 : GuardedRuns regions image s94 s95 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s94 94 (.base (.ADD .x10 .x10 .x6)) (by decide) pc94 rfl)
    · rfl
    · rfl
  let s96 := execInstrBr s95 (.LD .x7 .x10 8)
  have pc96 : s96.pc = 4480 := by change s95.pc + 4 = _; rw [pc95]; rfl
  have step95 : GuardedRuns regions image s95 s96 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s95 95 (.base (.LD .x7 .x10 8)) (by decide) pc95 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s96 else none) = _
      rw [ok]; rfl
  let s97 := execInstrBr s96 (.ADD .x10 .x10 .x6)
  have pc97 : s97.pc = 4484 := by change s96.pc + 4 = _; rw [pc96]; rfl
  have step96 : GuardedRuns regions image s96 s97 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s96 96 (.base (.ADD .x10 .x10 .x6)) (by decide) pc96 rfl)
    · rfl
    · rfl
  let s98 := execInstrBr s97 (.LD .x8 .x10 8)
  have pc98 : s98.pc = 4488 := by change s97.pc + 4 = _; rw [pc97]; rfl
  have step97 : GuardedRuns regions image s97 s98 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s97 97 (.base (.LD .x8 .x10 8)) (by decide) pc97 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s98 else none) = _
      rw [ok]; rfl
  let s99 := execInstrBr s98 (.ADD .x10 .x10 .x6)
  have pc99 : s99.pc = 4492 := by change s98.pc + 4 = _; rw [pc98]; rfl
  have step98 : GuardedRuns regions image s98 s99 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s98 98 (.base (.ADD .x10 .x10 .x6)) (by decide) pc98 rfl)
    · rfl
    · rfl
  let s100 := execInstrBr s99 (.LD .x9 .x10 8)
  have pc100 : s100.pc = 4496 := by change s99.pc + 4 = _; rw [pc99]; rfl
  have step99 : GuardedRuns regions image s99 s100 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s99 99 (.base (.LD .x9 .x10 8)) (by decide) pc99 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s100 else none) = _
      rw [ok]; rfl
  let s101 := execInstrBr s100 (.SD .x11 .x1 224)
  have pc101 : s101.pc = 4500 := by change s100.pc + 4 = _; rw [pc100]; rfl
  have step100 : GuardedRuns regions image s100 s101 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s100 100 (.base (.SD .x11 .x1 224)) (by decide) pc100 rfl)
    · change regions.permits image (s.getReg .x11 + 224#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 224#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 224#64) 8 then some s101 else none) = _
      rw [ok]; rfl
  let s102 := execInstrBr s101 (.SD .x11 .x2 232)
  have pc102 : s102.pc = 4504 := by change s101.pc + 4 = _; rw [pc101]; rfl
  have step101 : GuardedRuns regions image s101 s102 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s101 101 (.base (.SD .x11 .x2 232)) (by decide) pc101 rfl)
    · change regions.permits image (s.getReg .x11 + 232#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 232#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 232#64) 8 then some s102 else none) = _
      rw [ok]; rfl
  let s103 := execInstrBr s102 (.SD .x11 .x3 240)
  have pc103 : s103.pc = 4508 := by change s102.pc + 4 = _; rw [pc102]; rfl
  have step102 : GuardedRuns regions image s102 s103 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s102 102 (.base (.SD .x11 .x3 240)) (by decide) pc102 rfl)
    · change regions.permits image (s.getReg .x11 + 240#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 240#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 240#64) 8 then some s103 else none) = _
      rw [ok]; rfl
  let s104 := execInstrBr s103 (.SD .x11 .x4 248)
  have pc104 : s104.pc = 4512 := by change s103.pc + 4 = _; rw [pc103]; rfl
  have step103 : GuardedRuns regions image s103 s104 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s103 103 (.base (.SD .x11 .x4 248)) (by decide) pc103 rfl)
    · change regions.permits image (s.getReg .x11 + 248#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 248#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 248#64) 8 then some s104 else none) = _
      rw [ok]; rfl
  let s105 := execInstrBr s104 (.SD .x11 .x5 256)
  have pc105 : s105.pc = 4516 := by change s104.pc + 4 = _; rw [pc104]; rfl
  have step104 : GuardedRuns regions image s104 s105 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s104 104 (.base (.SD .x11 .x5 256)) (by decide) pc104 rfl)
    · change regions.permits image (s.getReg .x11 + 256#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 256#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 256#64) 8 then some s105 else none) = _
      rw [ok]; rfl
  let s106 := execInstrBr s105 (.SD .x11 .x7 264)
  have pc106 : s106.pc = 4520 := by change s105.pc + 4 = _; rw [pc105]; rfl
  have step105 : GuardedRuns regions image s105 s106 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s105 105 (.base (.SD .x11 .x7 264)) (by decide) pc105 rfl)
    · change regions.permits image (s.getReg .x11 + 264#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 264#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 264#64) 8 then some s106 else none) = _
      rw [ok]; rfl
  let s107 := execInstrBr s106 (.SD .x11 .x8 272)
  have pc107 : s107.pc = 4524 := by change s106.pc + 4 = _; rw [pc106]; rfl
  have step106 : GuardedRuns regions image s106 s107 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s106 106 (.base (.SD .x11 .x8 272)) (by decide) pc106 rfl)
    · change regions.permits image (s.getReg .x11 + 272#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 272#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 272#64) 8 then some s107 else none) = _
      rw [ok]; rfl
  let s108 := execInstrBr s107 (.SD .x11 .x9 280)
  have pc108 : s108.pc = 4528 := by change s107.pc + 4 = _; rw [pc107]; rfl
  have step107 : GuardedRuns regions image s107 s108 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s107 107 (.base (.SD .x11 .x9 280)) (by decide) pc107 rfl)
    · change regions.permits image (s.getReg .x11 + 280#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 280#64) 8 = true := by
        rw [dst]
        have h : n ≤ 36 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 280#64) 8 then some s108 else none) = _
      rw [ok]; rfl
  let s109 := execInstrBr s108 (.ADDI .x5 .x0 1)
  have pc109 : s109.pc = 4532 := by change s108.pc + 4 = _; rw [pc108]; rfl
  have step108 : GuardedRuns regions image s108 s109 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s108 108 (.base (.ADDI .x5 .x0 1)) (by decide) pc108 rfl)
    · rfl
    · rfl
  let s110 := execInstrBr s109 (.ADDI .x10 .x0 0)
  have pc110 : s110.pc = 4536 := by change s109.pc + 4 = _; rw [pc109]; rfl
  have step109 : GuardedRuns regions image s109 s110 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s109 109 (.base (.ADDI .x10 .x0 0)) (by decide) pc109 rfl)
    · rfl
    · rfl
  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5 |>.thenDo step6 |>.thenDo step7 |>.thenDo step8 |>.thenDo step9 |>.thenDo step10 |>.thenDo step11 |>.thenDo step12 |>.thenDo step13 |>.thenDo step14 |>.thenDo step15 |>.thenDo step16 |>.thenDo step17 |>.thenDo step18 |>.thenDo step19 |>.thenDo step20 |>.thenDo step21 |>.thenDo step22 |>.thenDo step23 |>.thenDo step24 |>.thenDo step25 |>.thenDo step26 |>.thenDo step27 |>.thenDo step28 |>.thenDo step29 |>.thenDo step30 |>.thenDo step31 |>.thenDo step32 |>.thenDo step33 |>.thenDo step34 |>.thenDo step35 |>.thenDo step36 |>.thenDo step37 |>.thenDo step38 |>.thenDo step39 |>.thenDo step40 |>.thenDo step41 |>.thenDo step42 |>.thenDo step43 |>.thenDo step44 |>.thenDo step45 |>.thenDo step46 |>.thenDo step47 |>.thenDo step48 |>.thenDo step49 |>.thenDo step50 |>.thenDo step51 |>.thenDo step52 |>.thenDo step53 |>.thenDo step54 |>.thenDo step55 |>.thenDo step56 |>.thenDo step57 |>.thenDo step58 |>.thenDo step59 |>.thenDo step60 |>.thenDo step61 |>.thenDo step62 |>.thenDo step63 |>.thenDo step64 |>.thenDo step65 |>.thenDo step66 |>.thenDo step67 |>.thenDo step68 |>.thenDo step69 |>.thenDo step70 |>.thenDo step71 |>.thenDo step72 |>.thenDo step73 |>.thenDo step74 |>.thenDo step75 |>.thenDo step76 |>.thenDo step77 |>.thenDo step78 |>.thenDo step79 |>.thenDo step80 |>.thenDo step81 |>.thenDo step82 |>.thenDo step83 |>.thenDo step84 |>.thenDo step85 |>.thenDo step86 |>.thenDo step87 |>.thenDo step88 |>.thenDo step89 |>.thenDo step90 |>.thenDo step91 |>.thenDo step92 |>.thenDo step93 |>.thenDo step94 |>.thenDo step95 |>.thenDo step96 |>.thenDo step97 |>.thenDo step98 |>.thenDo step99 |>.thenDo step100 |>.thenDo step101 |>.thenDo step102 |>.thenDo step103 |>.thenDo step104 |>.thenDo step105 |>.thenDo step106 |>.thenDo step107 |>.thenDo step108 |>.thenDo step109
  have halted := steps.halt_success (fetch_of_code image s110 110 (.base .ECALL) (by decide) pc110 rfl)
    rfl rfl 0
  have done : execute image 111 s (some regions) =
      { exit := .success, state := s110, cycles := 111 } := halted
  unfold regions at done
  dsimp only
  rw [done]
  refine ⟨rfl, ?_, rfl⟩
  have keep (j : Nat) (lo : 28 ≤ j) (hi : j < n) :
      s84.getMem (word (source n j)) = s.getMem (word (source n j)) := by
    change ((((((((((((((((((((((((((((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8#64))).setMem (s.getReg .x11 + 8#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 16#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 24#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 32#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 40#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 48#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 56#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 64#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 72#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 80#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 88#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 96#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 104#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 112#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 120#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 128#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 136#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 144#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 152#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 160#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 168#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 176#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 184#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 192#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 200#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 208#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 216#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).getMem (word (source n j)) = _
    rw [src, dst, dim]
    simp only [read_write]
    interval_cases n <;> interval_cases j <;> rfl
  intro i
  trans (if i.val < 28 then s else s84).getMem (word (source n i.val))
  · change ((((((((((((((((((((((((((((((((((((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8#64))).setMem (s.getReg .x11 + 8#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 16#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 24#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 32#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 40#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 48#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 56#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 64#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 72#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 80#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 88#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 96#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 104#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 112#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 120#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 128#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 136#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 144#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 152#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 160#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 168#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 176#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 184#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 192#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 200#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 208#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 216#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 224#64) (s84.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 232#64) (s84.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 240#64) (s84.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 248#64) (s84.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 256#64) (s84.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 264#64) (s84.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 272#64) (s84.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 280#64) (s84.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).getMem (word (destination n i.val)) = _
    rw [src, dst, dim]
    simp only [read_write]
    interval_cases n <;> fin_cases i <;> rfl
  · split
    · rfl
    · exact keep i.val (by omega) i.isLt

theorem run {p n : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 36)
    (input : RiscvDimensionInput p basis) :
    let result := execute image 111 (riscvDimensionInitial p image basis 90976 2013265860000000000 10000000000)
      (some (dimensionRegions p n image 90976 2013265860000000000 10000000000))
    result.exit = .success ∧ riscvDimensionOutput p n 2013265860000000000 10000000000 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 111 := by
  let initial := riscvDimensionInitial p image basis 90976 2013265860000000000 10000000000
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := copy initial pos hn hp rfl rfl (congrArg word base) rfl
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have ow : outputLimbs p 2013265860000000000 10000000000 = 1 := by interval_cases p <;> decide
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, base]
  have eq := (outputs i).trans (Starter.initial_firstColumn image basis hn (by omega) 90976 i)
  refine (congrArg BitVec.toInt eq).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have bits : 2 ^ riscvDimensionEntryBits p ≤ 33554432 := by interval_cases p <;> decide
  have small := entry.trans_le bits
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy

