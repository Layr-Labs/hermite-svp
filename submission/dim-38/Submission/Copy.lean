import Submission.Input

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 30000
set_option maxHeartbeats 180000000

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
  0x43f0d093, -- .SRAI .x1 .x1 63
  0x0015b423, -- .SD .x11 .x1 8
  0x0025b823, -- .SD .x11 .x2 16
  0x43f15113, -- .SRAI .x2 .x2 63
  0x0025bc23, -- .SD .x11 .x2 24
  0x0235b023, -- .SD .x11 .x3 32
  0x43f1d193, -- .SRAI .x3 .x3 63
  0x0235b423, -- .SD .x11 .x3 40
  0x0245b823, -- .SD .x11 .x4 48
  0x43f25213, -- .SRAI .x4 .x4 63
  0x0245bc23, -- .SD .x11 .x4 56
  0x0455b023, -- .SD .x11 .x5 64
  0x43f2d293, -- .SRAI .x5 .x5 63
  0x0455b423, -- .SD .x11 .x5 72
  0x0475b823, -- .SD .x11 .x7 80
  0x43f3d393, -- .SRAI .x7 .x7 63
  0x0475bc23, -- .SD .x11 .x7 88
  0x0685b023, -- .SD .x11 .x8 96
  0x43f45413, -- .SRAI .x8 .x8 63
  0x0685b423, -- .SD .x11 .x8 104
  0x0695b823, -- .SD .x11 .x9 112
  0x43f4d493, -- .SRAI .x9 .x9 63
  0x0695bc23, -- .SD .x11 .x9 120
  0x08c5b023, -- .SD .x11 .x12 128
  0x43f65613, -- .SRAI .x12 .x12 63
  0x08c5b423, -- .SD .x11 .x12 136
  0x08d5b823, -- .SD .x11 .x13 144
  0x43f6d693, -- .SRAI .x13 .x13 63
  0x08d5bc23, -- .SD .x11 .x13 152
  0x0ae5b023, -- .SD .x11 .x14 160
  0x43f75713, -- .SRAI .x14 .x14 63
  0x0ae5b423, -- .SD .x11 .x14 168
  0x0af5b823, -- .SD .x11 .x15 176
  0x43f7d793, -- .SRAI .x15 .x15 63
  0x0af5bc23, -- .SD .x11 .x15 184
  0x0d05b023, -- .SD .x11 .x16 192
  0x43f85813, -- .SRAI .x16 .x16 63
  0x0d05b423, -- .SD .x11 .x16 200
  0x0d15b823, -- .SD .x11 .x17 208
  0x43f8d893, -- .SRAI .x17 .x17 63
  0x0d15bc23, -- .SD .x11 .x17 216
  0x0f25b023, -- .SD .x11 .x18 224
  0x43f95913, -- .SRAI .x18 .x18 63
  0x0f25b423, -- .SD .x11 .x18 232
  0x0f35b823, -- .SD .x11 .x19 240
  0x43f9d993, -- .SRAI .x19 .x19 63
  0x0f35bc23, -- .SD .x11 .x19 248
  0x1145b023, -- .SD .x11 .x20 256
  0x43fa5a13, -- .SRAI .x20 .x20 63
  0x1145b423, -- .SD .x11 .x20 264
  0x1155b823, -- .SD .x11 .x21 272
  0x43fada93, -- .SRAI .x21 .x21 63
  0x1155bc23, -- .SD .x11 .x21 280
  0x1365b023, -- .SD .x11 .x22 288
  0x43fb5b13, -- .SRAI .x22 .x22 63
  0x1365b423, -- .SD .x11 .x22 296
  0x1375b823, -- .SD .x11 .x23 304
  0x43fbdb93, -- .SRAI .x23 .x23 63
  0x1375bc23, -- .SD .x11 .x23 312
  0x1585b023, -- .SD .x11 .x24 320
  0x43fc5c13, -- .SRAI .x24 .x24 63
  0x1585b423, -- .SD .x11 .x24 328
  0x1595b823, -- .SD .x11 .x25 336
  0x43fcdc93, -- .SRAI .x25 .x25 63
  0x1595bc23, -- .SD .x11 .x25 344
  0x17a5b023, -- .SD .x11 .x26 352
  0x43fd5d13, -- .SRAI .x26 .x26 63
  0x17a5b423, -- .SD .x11 .x26 360
  0x17b5b823, -- .SD .x11 .x27 368
  0x43fddd93, -- .SRAI .x27 .x27 63
  0x17b5bc23, -- .SD .x11 .x27 376
  0x19c5b023, -- .SD .x11 .x28 384
  0x43fe5e13, -- .SRAI .x28 .x28 63
  0x19c5b423, -- .SD .x11 .x28 392
  0x19d5b823, -- .SD .x11 .x29 400
  0x43fede93, -- .SRAI .x29 .x29 63
  0x19d5bc23, -- .SD .x11 .x29 408
  0x1be5b023, -- .SD .x11 .x30 416
  0x43ff5f13, -- .SRAI .x30 .x30 63
  0x1be5b423, -- .SD .x11 .x30 424
  0x1bf5b823, -- .SD .x11 .x31 432
  0x43ffdf93, -- .SRAI .x31 .x31 63
  0x1bf5bc23, -- .SD .x11 .x31 440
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
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853603, -- .LD .x12 .x10 8
  0x00650533, -- .ADD .x10 .x10 .x6
  0x00853683, -- .LD .x13 .x10 8
  0x1c15b023, -- .SD .x11 .x1 448
  0x43f0d093, -- .SRAI .x1 .x1 63
  0x1c15b423, -- .SD .x11 .x1 456
  0x1c25b823, -- .SD .x11 .x2 464
  0x43f15113, -- .SRAI .x2 .x2 63
  0x1c25bc23, -- .SD .x11 .x2 472
  0x1e35b023, -- .SD .x11 .x3 480
  0x43f1d193, -- .SRAI .x3 .x3 63
  0x1e35b423, -- .SD .x11 .x3 488
  0x1e45b823, -- .SD .x11 .x4 496
  0x43f25213, -- .SRAI .x4 .x4 63
  0x1e45bc23, -- .SD .x11 .x4 504
  0x2055b023, -- .SD .x11 .x5 512
  0x43f2d293, -- .SRAI .x5 .x5 63
  0x2055b423, -- .SD .x11 .x5 520
  0x2075b823, -- .SD .x11 .x7 528
  0x43f3d393, -- .SRAI .x7 .x7 63
  0x2075bc23, -- .SD .x11 .x7 536
  0x2285b023, -- .SD .x11 .x8 544
  0x43f45413, -- .SRAI .x8 .x8 63
  0x2285b423, -- .SD .x11 .x8 552
  0x2295b823, -- .SD .x11 .x9 560
  0x43f4d493, -- .SRAI .x9 .x9 63
  0x2295bc23, -- .SD .x11 .x9 568
  0x24c5b023, -- .SD .x11 .x12 576
  0x43f65613, -- .SRAI .x12 .x12 63
  0x24c5b423, -- .SD .x11 .x12 584
  0x24d5b823, -- .SD .x11 .x13 592
  0x43f6d693, -- .SRAI .x13 .x13 63
  0x24d5bc23, -- .SD .x11 .x13 600
  0x00100293, -- .ADDI .x5 .x0 1
  0x00000513, -- .ADDI .x10 .x0 0
  0x00000073 -- .ECALL
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private abbrev word := BitVec.ofNat 64

private def cursor (n : Nat) : Nat → Word
  | 0 => word DIMENSION_INPUT_BASE
  | j+1 => cursor n j + (word n <<< 3)

private theorem viaCursor (n j : Nat) :
    word (source n j) = cursor n j + 8#64 := by
  have step : word n <<< 3 = word (8*n) := by
    unfold word
    rw [Nat.mul_comm, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  have c : cursor n j = word (DIMENSION_INPUT_BASE + 8*n*j) := by
    induction j with
    | zero => simp [cursor]
    | succ j ih => rw [cursor, ih, step, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]
  rw [c, ← show word 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  unfold source
  congr 1
  ring

private theorem offsetWord (n j : Nat) :
    word (destination n j) = word (destination n 0) + word (8*j) := by
  simp only [destination, Nat.mul_zero, Nat.add_zero, BitVec.ofNat_add, word]

private theorem read_write (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem extend (v : BitVec 64) :
    (v.toNat : Int) + (2 : Int)^64 * (v.sshiftRight 63).toInt = v.toInt := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_eq_msb_cond v, BitVec.msb_eq_decide]
  have small := v.isLt
  split <;> simp_all only [decide_eq_true_eq] <;> omega

private theorem copy {p n : Nat} (s : State) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 38)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (dim : s.getReg .x12 = word n) :
    let result := execute image 193 s (some (dimensionRegions p n image 105632 687194767360 10))
    result.exit = .success ∧
      (∀ i : Fin n, (result.state.getMem (word (destination n (i.val*2))), result.state.getMem (word (destination n (i.val*2+1)))) =
        (s.getMem (word (source n i.val)), (s.getMem (word (source n i.val))).sshiftRight 63)) ∧ result.cycles = 193 := by
  let regions := dimensionRegions p n image 105632 687194767360 10
  have positivePrecision : 0 < p := by omega
  have layout : regions = dimensionRegions 1 n image 105632 687194767360 10 := by
    unfold regions; interval_cases p <;> rfl
  have boundN : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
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
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 0#64) 8 then some s57 else none) = _
      rw [ok]; rfl
  let s58 := execInstrBr s57 (.SRAI .x1 .x1 63)
  have pc58 : s58.pc = 4328 := by change s57.pc + 4 = _; rw [pc57]; rfl
  have step57 : GuardedRuns regions image s57 s58 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s57 57 (.base (.SRAI .x1 .x1 63)) (by decide) pc57 rfl)
    · rfl
    · rfl
  let s59 := execInstrBr s58 (.SD .x11 .x1 8)
  have pc59 : s59.pc = 4332 := by change s58.pc + 4 = _; rw [pc58]; rfl
  have step58 : GuardedRuns regions image s58 s59 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s58 58 (.base (.SD .x11 .x1 8)) (by decide) pc58 rfl)
    · change regions.permits image (s.getReg .x11 + 8#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 8#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 8#64) 8 then some s59 else none) = _
      rw [ok]; rfl
  let s60 := execInstrBr s59 (.SD .x11 .x2 16)
  have pc60 : s60.pc = 4336 := by change s59.pc + 4 = _; rw [pc59]; rfl
  have step59 : GuardedRuns regions image s59 s60 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s59 59 (.base (.SD .x11 .x2 16)) (by decide) pc59 rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 16#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 16#64) 8 then some s60 else none) = _
      rw [ok]; rfl
  let s61 := execInstrBr s60 (.SRAI .x2 .x2 63)
  have pc61 : s61.pc = 4340 := by change s60.pc + 4 = _; rw [pc60]; rfl
  have step60 : GuardedRuns regions image s60 s61 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s60 60 (.base (.SRAI .x2 .x2 63)) (by decide) pc60 rfl)
    · rfl
    · rfl
  let s62 := execInstrBr s61 (.SD .x11 .x2 24)
  have pc62 : s62.pc = 4344 := by change s61.pc + 4 = _; rw [pc61]; rfl
  have step61 : GuardedRuns regions image s61 s62 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s61 61 (.base (.SD .x11 .x2 24)) (by decide) pc61 rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 24#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 24#64) 8 then some s62 else none) = _
      rw [ok]; rfl
  let s63 := execInstrBr s62 (.SD .x11 .x3 32)
  have pc63 : s63.pc = 4348 := by change s62.pc + 4 = _; rw [pc62]; rfl
  have step62 : GuardedRuns regions image s62 s63 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s62 62 (.base (.SD .x11 .x3 32)) (by decide) pc62 rfl)
    · change regions.permits image (s.getReg .x11 + 32#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 32#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 32#64) 8 then some s63 else none) = _
      rw [ok]; rfl
  let s64 := execInstrBr s63 (.SRAI .x3 .x3 63)
  have pc64 : s64.pc = 4352 := by change s63.pc + 4 = _; rw [pc63]; rfl
  have step63 : GuardedRuns regions image s63 s64 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s63 63 (.base (.SRAI .x3 .x3 63)) (by decide) pc63 rfl)
    · rfl
    · rfl
  let s65 := execInstrBr s64 (.SD .x11 .x3 40)
  have pc65 : s65.pc = 4356 := by change s64.pc + 4 = _; rw [pc64]; rfl
  have step64 : GuardedRuns regions image s64 s65 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s64 64 (.base (.SD .x11 .x3 40)) (by decide) pc64 rfl)
    · change regions.permits image (s.getReg .x11 + 40#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 40#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 40#64) 8 then some s65 else none) = _
      rw [ok]; rfl
  let s66 := execInstrBr s65 (.SD .x11 .x4 48)
  have pc66 : s66.pc = 4360 := by change s65.pc + 4 = _; rw [pc65]; rfl
  have step65 : GuardedRuns regions image s65 s66 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s65 65 (.base (.SD .x11 .x4 48)) (by decide) pc65 rfl)
    · change regions.permits image (s.getReg .x11 + 48#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 48#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 48#64) 8 then some s66 else none) = _
      rw [ok]; rfl
  let s67 := execInstrBr s66 (.SRAI .x4 .x4 63)
  have pc67 : s67.pc = 4364 := by change s66.pc + 4 = _; rw [pc66]; rfl
  have step66 : GuardedRuns regions image s66 s67 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s66 66 (.base (.SRAI .x4 .x4 63)) (by decide) pc66 rfl)
    · rfl
    · rfl
  let s68 := execInstrBr s67 (.SD .x11 .x4 56)
  have pc68 : s68.pc = 4368 := by change s67.pc + 4 = _; rw [pc67]; rfl
  have step67 : GuardedRuns regions image s67 s68 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s67 67 (.base (.SD .x11 .x4 56)) (by decide) pc67 rfl)
    · change regions.permits image (s.getReg .x11 + 56#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 56#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 56#64) 8 then some s68 else none) = _
      rw [ok]; rfl
  let s69 := execInstrBr s68 (.SD .x11 .x5 64)
  have pc69 : s69.pc = 4372 := by change s68.pc + 4 = _; rw [pc68]; rfl
  have step68 : GuardedRuns regions image s68 s69 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s68 68 (.base (.SD .x11 .x5 64)) (by decide) pc68 rfl)
    · change regions.permits image (s.getReg .x11 + 64#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 64#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 64#64) 8 then some s69 else none) = _
      rw [ok]; rfl
  let s70 := execInstrBr s69 (.SRAI .x5 .x5 63)
  have pc70 : s70.pc = 4376 := by change s69.pc + 4 = _; rw [pc69]; rfl
  have step69 : GuardedRuns regions image s69 s70 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s69 69 (.base (.SRAI .x5 .x5 63)) (by decide) pc69 rfl)
    · rfl
    · rfl
  let s71 := execInstrBr s70 (.SD .x11 .x5 72)
  have pc71 : s71.pc = 4380 := by change s70.pc + 4 = _; rw [pc70]; rfl
  have step70 : GuardedRuns regions image s70 s71 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s70 70 (.base (.SD .x11 .x5 72)) (by decide) pc70 rfl)
    · change regions.permits image (s.getReg .x11 + 72#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 72#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 72#64) 8 then some s71 else none) = _
      rw [ok]; rfl
  let s72 := execInstrBr s71 (.SD .x11 .x7 80)
  have pc72 : s72.pc = 4384 := by change s71.pc + 4 = _; rw [pc71]; rfl
  have step71 : GuardedRuns regions image s71 s72 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s71 71 (.base (.SD .x11 .x7 80)) (by decide) pc71 rfl)
    · change regions.permits image (s.getReg .x11 + 80#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 80#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 80#64) 8 then some s72 else none) = _
      rw [ok]; rfl
  let s73 := execInstrBr s72 (.SRAI .x7 .x7 63)
  have pc73 : s73.pc = 4388 := by change s72.pc + 4 = _; rw [pc72]; rfl
  have step72 : GuardedRuns regions image s72 s73 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s72 72 (.base (.SRAI .x7 .x7 63)) (by decide) pc72 rfl)
    · rfl
    · rfl
  let s74 := execInstrBr s73 (.SD .x11 .x7 88)
  have pc74 : s74.pc = 4392 := by change s73.pc + 4 = _; rw [pc73]; rfl
  have step73 : GuardedRuns regions image s73 s74 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s73 73 (.base (.SD .x11 .x7 88)) (by decide) pc73 rfl)
    · change regions.permits image (s.getReg .x11 + 88#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 88#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 88#64) 8 then some s74 else none) = _
      rw [ok]; rfl
  let s75 := execInstrBr s74 (.SD .x11 .x8 96)
  have pc75 : s75.pc = 4396 := by change s74.pc + 4 = _; rw [pc74]; rfl
  have step74 : GuardedRuns regions image s74 s75 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s74 74 (.base (.SD .x11 .x8 96)) (by decide) pc74 rfl)
    · change regions.permits image (s.getReg .x11 + 96#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 96#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 96#64) 8 then some s75 else none) = _
      rw [ok]; rfl
  let s76 := execInstrBr s75 (.SRAI .x8 .x8 63)
  have pc76 : s76.pc = 4400 := by change s75.pc + 4 = _; rw [pc75]; rfl
  have step75 : GuardedRuns regions image s75 s76 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s75 75 (.base (.SRAI .x8 .x8 63)) (by decide) pc75 rfl)
    · rfl
    · rfl
  let s77 := execInstrBr s76 (.SD .x11 .x8 104)
  have pc77 : s77.pc = 4404 := by change s76.pc + 4 = _; rw [pc76]; rfl
  have step76 : GuardedRuns regions image s76 s77 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s76 76 (.base (.SD .x11 .x8 104)) (by decide) pc76 rfl)
    · change regions.permits image (s.getReg .x11 + 104#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 104#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 104#64) 8 then some s77 else none) = _
      rw [ok]; rfl
  let s78 := execInstrBr s77 (.SD .x11 .x9 112)
  have pc78 : s78.pc = 4408 := by change s77.pc + 4 = _; rw [pc77]; rfl
  have step77 : GuardedRuns regions image s77 s78 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s77 77 (.base (.SD .x11 .x9 112)) (by decide) pc77 rfl)
    · change regions.permits image (s.getReg .x11 + 112#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 112#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 112#64) 8 then some s78 else none) = _
      rw [ok]; rfl
  let s79 := execInstrBr s78 (.SRAI .x9 .x9 63)
  have pc79 : s79.pc = 4412 := by change s78.pc + 4 = _; rw [pc78]; rfl
  have step78 : GuardedRuns regions image s78 s79 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s78 78 (.base (.SRAI .x9 .x9 63)) (by decide) pc78 rfl)
    · rfl
    · rfl
  let s80 := execInstrBr s79 (.SD .x11 .x9 120)
  have pc80 : s80.pc = 4416 := by change s79.pc + 4 = _; rw [pc79]; rfl
  have step79 : GuardedRuns regions image s79 s80 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s79 79 (.base (.SD .x11 .x9 120)) (by decide) pc79 rfl)
    · change regions.permits image (s.getReg .x11 + 120#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 120#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 120#64) 8 then some s80 else none) = _
      rw [ok]; rfl
  let s81 := execInstrBr s80 (.SD .x11 .x12 128)
  have pc81 : s81.pc = 4420 := by change s80.pc + 4 = _; rw [pc80]; rfl
  have step80 : GuardedRuns regions image s80 s81 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s80 80 (.base (.SD .x11 .x12 128)) (by decide) pc80 rfl)
    · change regions.permits image (s.getReg .x11 + 128#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 128#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 128#64) 8 then some s81 else none) = _
      rw [ok]; rfl
  let s82 := execInstrBr s81 (.SRAI .x12 .x12 63)
  have pc82 : s82.pc = 4424 := by change s81.pc + 4 = _; rw [pc81]; rfl
  have step81 : GuardedRuns regions image s81 s82 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s81 81 (.base (.SRAI .x12 .x12 63)) (by decide) pc81 rfl)
    · rfl
    · rfl
  let s83 := execInstrBr s82 (.SD .x11 .x12 136)
  have pc83 : s83.pc = 4428 := by change s82.pc + 4 = _; rw [pc82]; rfl
  have step82 : GuardedRuns regions image s82 s83 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s82 82 (.base (.SD .x11 .x12 136)) (by decide) pc82 rfl)
    · change regions.permits image (s.getReg .x11 + 136#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 136#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 136#64) 8 then some s83 else none) = _
      rw [ok]; rfl
  let s84 := execInstrBr s83 (.SD .x11 .x13 144)
  have pc84 : s84.pc = 4432 := by change s83.pc + 4 = _; rw [pc83]; rfl
  have step83 : GuardedRuns regions image s83 s84 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s83 83 (.base (.SD .x11 .x13 144)) (by decide) pc83 rfl)
    · change regions.permits image (s.getReg .x11 + 144#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 144#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 144#64) 8 then some s84 else none) = _
      rw [ok]; rfl
  let s85 := execInstrBr s84 (.SRAI .x13 .x13 63)
  have pc85 : s85.pc = 4436 := by change s84.pc + 4 = _; rw [pc84]; rfl
  have step84 : GuardedRuns regions image s84 s85 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s84 84 (.base (.SRAI .x13 .x13 63)) (by decide) pc84 rfl)
    · rfl
    · rfl
  let s86 := execInstrBr s85 (.SD .x11 .x13 152)
  have pc86 : s86.pc = 4440 := by change s85.pc + 4 = _; rw [pc85]; rfl
  have step85 : GuardedRuns regions image s85 s86 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s85 85 (.base (.SD .x11 .x13 152)) (by decide) pc85 rfl)
    · change regions.permits image (s.getReg .x11 + 152#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 152#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 152#64) 8 then some s86 else none) = _
      rw [ok]; rfl
  let s87 := execInstrBr s86 (.SD .x11 .x14 160)
  have pc87 : s87.pc = 4444 := by change s86.pc + 4 = _; rw [pc86]; rfl
  have step86 : GuardedRuns regions image s86 s87 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s86 86 (.base (.SD .x11 .x14 160)) (by decide) pc86 rfl)
    · change regions.permits image (s.getReg .x11 + 160#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 160#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 160#64) 8 then some s87 else none) = _
      rw [ok]; rfl
  let s88 := execInstrBr s87 (.SRAI .x14 .x14 63)
  have pc88 : s88.pc = 4448 := by change s87.pc + 4 = _; rw [pc87]; rfl
  have step87 : GuardedRuns regions image s87 s88 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s87 87 (.base (.SRAI .x14 .x14 63)) (by decide) pc87 rfl)
    · rfl
    · rfl
  let s89 := execInstrBr s88 (.SD .x11 .x14 168)
  have pc89 : s89.pc = 4452 := by change s88.pc + 4 = _; rw [pc88]; rfl
  have step88 : GuardedRuns regions image s88 s89 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s88 88 (.base (.SD .x11 .x14 168)) (by decide) pc88 rfl)
    · change regions.permits image (s.getReg .x11 + 168#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 168#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 168#64) 8 then some s89 else none) = _
      rw [ok]; rfl
  let s90 := execInstrBr s89 (.SD .x11 .x15 176)
  have pc90 : s90.pc = 4456 := by change s89.pc + 4 = _; rw [pc89]; rfl
  have step89 : GuardedRuns regions image s89 s90 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s89 89 (.base (.SD .x11 .x15 176)) (by decide) pc89 rfl)
    · change regions.permits image (s.getReg .x11 + 176#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 176#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 176#64) 8 then some s90 else none) = _
      rw [ok]; rfl
  let s91 := execInstrBr s90 (.SRAI .x15 .x15 63)
  have pc91 : s91.pc = 4460 := by change s90.pc + 4 = _; rw [pc90]; rfl
  have step90 : GuardedRuns regions image s90 s91 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s90 90 (.base (.SRAI .x15 .x15 63)) (by decide) pc90 rfl)
    · rfl
    · rfl
  let s92 := execInstrBr s91 (.SD .x11 .x15 184)
  have pc92 : s92.pc = 4464 := by change s91.pc + 4 = _; rw [pc91]; rfl
  have step91 : GuardedRuns regions image s91 s92 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s91 91 (.base (.SD .x11 .x15 184)) (by decide) pc91 rfl)
    · change regions.permits image (s.getReg .x11 + 184#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 184#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 184#64) 8 then some s92 else none) = _
      rw [ok]; rfl
  let s93 := execInstrBr s92 (.SD .x11 .x16 192)
  have pc93 : s93.pc = 4468 := by change s92.pc + 4 = _; rw [pc92]; rfl
  have step92 : GuardedRuns regions image s92 s93 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s92 92 (.base (.SD .x11 .x16 192)) (by decide) pc92 rfl)
    · change regions.permits image (s.getReg .x11 + 192#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 192#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 192#64) 8 then some s93 else none) = _
      rw [ok]; rfl
  let s94 := execInstrBr s93 (.SRAI .x16 .x16 63)
  have pc94 : s94.pc = 4472 := by change s93.pc + 4 = _; rw [pc93]; rfl
  have step93 : GuardedRuns regions image s93 s94 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s93 93 (.base (.SRAI .x16 .x16 63)) (by decide) pc93 rfl)
    · rfl
    · rfl
  let s95 := execInstrBr s94 (.SD .x11 .x16 200)
  have pc95 : s95.pc = 4476 := by change s94.pc + 4 = _; rw [pc94]; rfl
  have step94 : GuardedRuns regions image s94 s95 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s94 94 (.base (.SD .x11 .x16 200)) (by decide) pc94 rfl)
    · change regions.permits image (s.getReg .x11 + 200#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 200#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 200#64) 8 then some s95 else none) = _
      rw [ok]; rfl
  let s96 := execInstrBr s95 (.SD .x11 .x17 208)
  have pc96 : s96.pc = 4480 := by change s95.pc + 4 = _; rw [pc95]; rfl
  have step95 : GuardedRuns regions image s95 s96 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s95 95 (.base (.SD .x11 .x17 208)) (by decide) pc95 rfl)
    · change regions.permits image (s.getReg .x11 + 208#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 208#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 208#64) 8 then some s96 else none) = _
      rw [ok]; rfl
  let s97 := execInstrBr s96 (.SRAI .x17 .x17 63)
  have pc97 : s97.pc = 4484 := by change s96.pc + 4 = _; rw [pc96]; rfl
  have step96 : GuardedRuns regions image s96 s97 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s96 96 (.base (.SRAI .x17 .x17 63)) (by decide) pc96 rfl)
    · rfl
    · rfl
  let s98 := execInstrBr s97 (.SD .x11 .x17 216)
  have pc98 : s98.pc = 4488 := by change s97.pc + 4 = _; rw [pc97]; rfl
  have step97 : GuardedRuns regions image s97 s98 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s97 97 (.base (.SD .x11 .x17 216)) (by decide) pc97 rfl)
    · change regions.permits image (s.getReg .x11 + 216#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 216#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 216#64) 8 then some s98 else none) = _
      rw [ok]; rfl
  let s99 := execInstrBr s98 (.SD .x11 .x18 224)
  have pc99 : s99.pc = 4492 := by change s98.pc + 4 = _; rw [pc98]; rfl
  have step98 : GuardedRuns regions image s98 s99 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s98 98 (.base (.SD .x11 .x18 224)) (by decide) pc98 rfl)
    · change regions.permits image (s.getReg .x11 + 224#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 224#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 224#64) 8 then some s99 else none) = _
      rw [ok]; rfl
  let s100 := execInstrBr s99 (.SRAI .x18 .x18 63)
  have pc100 : s100.pc = 4496 := by change s99.pc + 4 = _; rw [pc99]; rfl
  have step99 : GuardedRuns regions image s99 s100 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s99 99 (.base (.SRAI .x18 .x18 63)) (by decide) pc99 rfl)
    · rfl
    · rfl
  let s101 := execInstrBr s100 (.SD .x11 .x18 232)
  have pc101 : s101.pc = 4500 := by change s100.pc + 4 = _; rw [pc100]; rfl
  have step100 : GuardedRuns regions image s100 s101 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s100 100 (.base (.SD .x11 .x18 232)) (by decide) pc100 rfl)
    · change regions.permits image (s.getReg .x11 + 232#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 232#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 232#64) 8 then some s101 else none) = _
      rw [ok]; rfl
  let s102 := execInstrBr s101 (.SD .x11 .x19 240)
  have pc102 : s102.pc = 4504 := by change s101.pc + 4 = _; rw [pc101]; rfl
  have step101 : GuardedRuns regions image s101 s102 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s101 101 (.base (.SD .x11 .x19 240)) (by decide) pc101 rfl)
    · change regions.permits image (s.getReg .x11 + 240#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 240#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 240#64) 8 then some s102 else none) = _
      rw [ok]; rfl
  let s103 := execInstrBr s102 (.SRAI .x19 .x19 63)
  have pc103 : s103.pc = 4508 := by change s102.pc + 4 = _; rw [pc102]; rfl
  have step102 : GuardedRuns regions image s102 s103 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s102 102 (.base (.SRAI .x19 .x19 63)) (by decide) pc102 rfl)
    · rfl
    · rfl
  let s104 := execInstrBr s103 (.SD .x11 .x19 248)
  have pc104 : s104.pc = 4512 := by change s103.pc + 4 = _; rw [pc103]; rfl
  have step103 : GuardedRuns regions image s103 s104 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s103 103 (.base (.SD .x11 .x19 248)) (by decide) pc103 rfl)
    · change regions.permits image (s.getReg .x11 + 248#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 248#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 248#64) 8 then some s104 else none) = _
      rw [ok]; rfl
  let s105 := execInstrBr s104 (.SD .x11 .x20 256)
  have pc105 : s105.pc = 4516 := by change s104.pc + 4 = _; rw [pc104]; rfl
  have step104 : GuardedRuns regions image s104 s105 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s104 104 (.base (.SD .x11 .x20 256)) (by decide) pc104 rfl)
    · change regions.permits image (s.getReg .x11 + 256#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 256#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 256#64) 8 then some s105 else none) = _
      rw [ok]; rfl
  let s106 := execInstrBr s105 (.SRAI .x20 .x20 63)
  have pc106 : s106.pc = 4520 := by change s105.pc + 4 = _; rw [pc105]; rfl
  have step105 : GuardedRuns regions image s105 s106 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s105 105 (.base (.SRAI .x20 .x20 63)) (by decide) pc105 rfl)
    · rfl
    · rfl
  let s107 := execInstrBr s106 (.SD .x11 .x20 264)
  have pc107 : s107.pc = 4524 := by change s106.pc + 4 = _; rw [pc106]; rfl
  have step106 : GuardedRuns regions image s106 s107 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s106 106 (.base (.SD .x11 .x20 264)) (by decide) pc106 rfl)
    · change regions.permits image (s.getReg .x11 + 264#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 264#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 264#64) 8 then some s107 else none) = _
      rw [ok]; rfl
  let s108 := execInstrBr s107 (.SD .x11 .x21 272)
  have pc108 : s108.pc = 4528 := by change s107.pc + 4 = _; rw [pc107]; rfl
  have step107 : GuardedRuns regions image s107 s108 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s107 107 (.base (.SD .x11 .x21 272)) (by decide) pc107 rfl)
    · change regions.permits image (s.getReg .x11 + 272#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 272#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 272#64) 8 then some s108 else none) = _
      rw [ok]; rfl
  let s109 := execInstrBr s108 (.SRAI .x21 .x21 63)
  have pc109 : s109.pc = 4532 := by change s108.pc + 4 = _; rw [pc108]; rfl
  have step108 : GuardedRuns regions image s108 s109 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s108 108 (.base (.SRAI .x21 .x21 63)) (by decide) pc108 rfl)
    · rfl
    · rfl
  let s110 := execInstrBr s109 (.SD .x11 .x21 280)
  have pc110 : s110.pc = 4536 := by change s109.pc + 4 = _; rw [pc109]; rfl
  have step109 : GuardedRuns regions image s109 s110 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s109 109 (.base (.SD .x11 .x21 280)) (by decide) pc109 rfl)
    · change regions.permits image (s.getReg .x11 + 280#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 280#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 280#64) 8 then some s110 else none) = _
      rw [ok]; rfl
  let s111 := execInstrBr s110 (.SD .x11 .x22 288)
  have pc111 : s111.pc = 4540 := by change s110.pc + 4 = _; rw [pc110]; rfl
  have step110 : GuardedRuns regions image s110 s111 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s110 110 (.base (.SD .x11 .x22 288)) (by decide) pc110 rfl)
    · change regions.permits image (s.getReg .x11 + 288#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 288#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 288#64) 8 then some s111 else none) = _
      rw [ok]; rfl
  let s112 := execInstrBr s111 (.SRAI .x22 .x22 63)
  have pc112 : s112.pc = 4544 := by change s111.pc + 4 = _; rw [pc111]; rfl
  have step111 : GuardedRuns regions image s111 s112 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s111 111 (.base (.SRAI .x22 .x22 63)) (by decide) pc111 rfl)
    · rfl
    · rfl
  let s113 := execInstrBr s112 (.SD .x11 .x22 296)
  have pc113 : s113.pc = 4548 := by change s112.pc + 4 = _; rw [pc112]; rfl
  have step112 : GuardedRuns regions image s112 s113 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s112 112 (.base (.SD .x11 .x22 296)) (by decide) pc112 rfl)
    · change regions.permits image (s.getReg .x11 + 296#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 296#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 296#64) 8 then some s113 else none) = _
      rw [ok]; rfl
  let s114 := execInstrBr s113 (.SD .x11 .x23 304)
  have pc114 : s114.pc = 4552 := by change s113.pc + 4 = _; rw [pc113]; rfl
  have step113 : GuardedRuns regions image s113 s114 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s113 113 (.base (.SD .x11 .x23 304)) (by decide) pc113 rfl)
    · change regions.permits image (s.getReg .x11 + 304#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 304#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 304#64) 8 then some s114 else none) = _
      rw [ok]; rfl
  let s115 := execInstrBr s114 (.SRAI .x23 .x23 63)
  have pc115 : s115.pc = 4556 := by change s114.pc + 4 = _; rw [pc114]; rfl
  have step114 : GuardedRuns regions image s114 s115 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s114 114 (.base (.SRAI .x23 .x23 63)) (by decide) pc114 rfl)
    · rfl
    · rfl
  let s116 := execInstrBr s115 (.SD .x11 .x23 312)
  have pc116 : s116.pc = 4560 := by change s115.pc + 4 = _; rw [pc115]; rfl
  have step115 : GuardedRuns regions image s115 s116 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s115 115 (.base (.SD .x11 .x23 312)) (by decide) pc115 rfl)
    · change regions.permits image (s.getReg .x11 + 312#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 312#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 312#64) 8 then some s116 else none) = _
      rw [ok]; rfl
  let s117 := execInstrBr s116 (.SD .x11 .x24 320)
  have pc117 : s117.pc = 4564 := by change s116.pc + 4 = _; rw [pc116]; rfl
  have step116 : GuardedRuns regions image s116 s117 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s116 116 (.base (.SD .x11 .x24 320)) (by decide) pc116 rfl)
    · change regions.permits image (s.getReg .x11 + 320#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 320#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 320#64) 8 then some s117 else none) = _
      rw [ok]; rfl
  let s118 := execInstrBr s117 (.SRAI .x24 .x24 63)
  have pc118 : s118.pc = 4568 := by change s117.pc + 4 = _; rw [pc117]; rfl
  have step117 : GuardedRuns regions image s117 s118 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s117 117 (.base (.SRAI .x24 .x24 63)) (by decide) pc117 rfl)
    · rfl
    · rfl
  let s119 := execInstrBr s118 (.SD .x11 .x24 328)
  have pc119 : s119.pc = 4572 := by change s118.pc + 4 = _; rw [pc118]; rfl
  have step118 : GuardedRuns regions image s118 s119 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s118 118 (.base (.SD .x11 .x24 328)) (by decide) pc118 rfl)
    · change regions.permits image (s.getReg .x11 + 328#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 328#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 328#64) 8 then some s119 else none) = _
      rw [ok]; rfl
  let s120 := execInstrBr s119 (.SD .x11 .x25 336)
  have pc120 : s120.pc = 4576 := by change s119.pc + 4 = _; rw [pc119]; rfl
  have step119 : GuardedRuns regions image s119 s120 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s119 119 (.base (.SD .x11 .x25 336)) (by decide) pc119 rfl)
    · change regions.permits image (s.getReg .x11 + 336#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 336#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 336#64) 8 then some s120 else none) = _
      rw [ok]; rfl
  let s121 := execInstrBr s120 (.SRAI .x25 .x25 63)
  have pc121 : s121.pc = 4580 := by change s120.pc + 4 = _; rw [pc120]; rfl
  have step120 : GuardedRuns regions image s120 s121 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s120 120 (.base (.SRAI .x25 .x25 63)) (by decide) pc120 rfl)
    · rfl
    · rfl
  let s122 := execInstrBr s121 (.SD .x11 .x25 344)
  have pc122 : s122.pc = 4584 := by change s121.pc + 4 = _; rw [pc121]; rfl
  have step121 : GuardedRuns regions image s121 s122 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s121 121 (.base (.SD .x11 .x25 344)) (by decide) pc121 rfl)
    · change regions.permits image (s.getReg .x11 + 344#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 344#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 344#64) 8 then some s122 else none) = _
      rw [ok]; rfl
  let s123 := execInstrBr s122 (.SD .x11 .x26 352)
  have pc123 : s123.pc = 4588 := by change s122.pc + 4 = _; rw [pc122]; rfl
  have step122 : GuardedRuns regions image s122 s123 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s122 122 (.base (.SD .x11 .x26 352)) (by decide) pc122 rfl)
    · change regions.permits image (s.getReg .x11 + 352#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 352#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 352#64) 8 then some s123 else none) = _
      rw [ok]; rfl
  let s124 := execInstrBr s123 (.SRAI .x26 .x26 63)
  have pc124 : s124.pc = 4592 := by change s123.pc + 4 = _; rw [pc123]; rfl
  have step123 : GuardedRuns regions image s123 s124 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s123 123 (.base (.SRAI .x26 .x26 63)) (by decide) pc123 rfl)
    · rfl
    · rfl
  let s125 := execInstrBr s124 (.SD .x11 .x26 360)
  have pc125 : s125.pc = 4596 := by change s124.pc + 4 = _; rw [pc124]; rfl
  have step124 : GuardedRuns regions image s124 s125 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s124 124 (.base (.SD .x11 .x26 360)) (by decide) pc124 rfl)
    · change regions.permits image (s.getReg .x11 + 360#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 360#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 360#64) 8 then some s125 else none) = _
      rw [ok]; rfl
  let s126 := execInstrBr s125 (.SD .x11 .x27 368)
  have pc126 : s126.pc = 4600 := by change s125.pc + 4 = _; rw [pc125]; rfl
  have step125 : GuardedRuns regions image s125 s126 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s125 125 (.base (.SD .x11 .x27 368)) (by decide) pc125 rfl)
    · change regions.permits image (s.getReg .x11 + 368#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 368#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 368#64) 8 then some s126 else none) = _
      rw [ok]; rfl
  let s127 := execInstrBr s126 (.SRAI .x27 .x27 63)
  have pc127 : s127.pc = 4604 := by change s126.pc + 4 = _; rw [pc126]; rfl
  have step126 : GuardedRuns regions image s126 s127 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s126 126 (.base (.SRAI .x27 .x27 63)) (by decide) pc126 rfl)
    · rfl
    · rfl
  let s128 := execInstrBr s127 (.SD .x11 .x27 376)
  have pc128 : s128.pc = 4608 := by change s127.pc + 4 = _; rw [pc127]; rfl
  have step127 : GuardedRuns regions image s127 s128 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s127 127 (.base (.SD .x11 .x27 376)) (by decide) pc127 rfl)
    · change regions.permits image (s.getReg .x11 + 376#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 376#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 376#64) 8 then some s128 else none) = _
      rw [ok]; rfl
  let s129 := execInstrBr s128 (.SD .x11 .x28 384)
  have pc129 : s129.pc = 4612 := by change s128.pc + 4 = _; rw [pc128]; rfl
  have step128 : GuardedRuns regions image s128 s129 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s128 128 (.base (.SD .x11 .x28 384)) (by decide) pc128 rfl)
    · change regions.permits image (s.getReg .x11 + 384#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 384#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 384#64) 8 then some s129 else none) = _
      rw [ok]; rfl
  let s130 := execInstrBr s129 (.SRAI .x28 .x28 63)
  have pc130 : s130.pc = 4616 := by change s129.pc + 4 = _; rw [pc129]; rfl
  have step129 : GuardedRuns regions image s129 s130 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s129 129 (.base (.SRAI .x28 .x28 63)) (by decide) pc129 rfl)
    · rfl
    · rfl
  let s131 := execInstrBr s130 (.SD .x11 .x28 392)
  have pc131 : s131.pc = 4620 := by change s130.pc + 4 = _; rw [pc130]; rfl
  have step130 : GuardedRuns regions image s130 s131 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s130 130 (.base (.SD .x11 .x28 392)) (by decide) pc130 rfl)
    · change regions.permits image (s.getReg .x11 + 392#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 392#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 392#64) 8 then some s131 else none) = _
      rw [ok]; rfl
  let s132 := execInstrBr s131 (.SD .x11 .x29 400)
  have pc132 : s132.pc = 4624 := by change s131.pc + 4 = _; rw [pc131]; rfl
  have step131 : GuardedRuns regions image s131 s132 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s131 131 (.base (.SD .x11 .x29 400)) (by decide) pc131 rfl)
    · change regions.permits image (s.getReg .x11 + 400#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 400#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 400#64) 8 then some s132 else none) = _
      rw [ok]; rfl
  let s133 := execInstrBr s132 (.SRAI .x29 .x29 63)
  have pc133 : s133.pc = 4628 := by change s132.pc + 4 = _; rw [pc132]; rfl
  have step132 : GuardedRuns regions image s132 s133 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s132 132 (.base (.SRAI .x29 .x29 63)) (by decide) pc132 rfl)
    · rfl
    · rfl
  let s134 := execInstrBr s133 (.SD .x11 .x29 408)
  have pc134 : s134.pc = 4632 := by change s133.pc + 4 = _; rw [pc133]; rfl
  have step133 : GuardedRuns regions image s133 s134 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s133 133 (.base (.SD .x11 .x29 408)) (by decide) pc133 rfl)
    · change regions.permits image (s.getReg .x11 + 408#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 408#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 408#64) 8 then some s134 else none) = _
      rw [ok]; rfl
  let s135 := execInstrBr s134 (.SD .x11 .x30 416)
  have pc135 : s135.pc = 4636 := by change s134.pc + 4 = _; rw [pc134]; rfl
  have step134 : GuardedRuns regions image s134 s135 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s134 134 (.base (.SD .x11 .x30 416)) (by decide) pc134 rfl)
    · change regions.permits image (s.getReg .x11 + 416#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 416#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 416#64) 8 then some s135 else none) = _
      rw [ok]; rfl
  let s136 := execInstrBr s135 (.SRAI .x30 .x30 63)
  have pc136 : s136.pc = 4640 := by change s135.pc + 4 = _; rw [pc135]; rfl
  have step135 : GuardedRuns regions image s135 s136 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s135 135 (.base (.SRAI .x30 .x30 63)) (by decide) pc135 rfl)
    · rfl
    · rfl
  let s137 := execInstrBr s136 (.SD .x11 .x30 424)
  have pc137 : s137.pc = 4644 := by change s136.pc + 4 = _; rw [pc136]; rfl
  have step136 : GuardedRuns regions image s136 s137 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s136 136 (.base (.SD .x11 .x30 424)) (by decide) pc136 rfl)
    · change regions.permits image (s.getReg .x11 + 424#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 424#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 424#64) 8 then some s137 else none) = _
      rw [ok]; rfl
  let s138 := execInstrBr s137 (.SD .x11 .x31 432)
  have pc138 : s138.pc = 4648 := by change s137.pc + 4 = _; rw [pc137]; rfl
  have step137 : GuardedRuns regions image s137 s138 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s137 137 (.base (.SD .x11 .x31 432)) (by decide) pc137 rfl)
    · change regions.permits image (s.getReg .x11 + 432#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 432#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 432#64) 8 then some s138 else none) = _
      rw [ok]; rfl
  let s139 := execInstrBr s138 (.SRAI .x31 .x31 63)
  have pc139 : s139.pc = 4652 := by change s138.pc + 4 = _; rw [pc138]; rfl
  have step138 : GuardedRuns regions image s138 s139 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s138 138 (.base (.SRAI .x31 .x31 63)) (by decide) pc138 rfl)
    · rfl
    · rfl
  let s140 := execInstrBr s139 (.SD .x11 .x31 440)
  have pc140 : s140.pc = 4656 := by change s139.pc + 4 = _; rw [pc139]; rfl
  have step139 : GuardedRuns regions image s139 s140 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s139 139 (.base (.SD .x11 .x31 440)) (by decide) pc139 rfl)
    · change regions.permits image (s.getReg .x11 + 440#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 440#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 440#64) 8 then some s140 else none) = _
      rw [ok]; rfl
  let s141 := execInstrBr s140 (.ADD .x10 .x10 .x6)
  have pc141 : s141.pc = 4660 := by change s140.pc + 4 = _; rw [pc140]; rfl
  have step140 : GuardedRuns regions image s140 s141 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s140 140 (.base (.ADD .x10 .x10 .x6)) (by decide) pc140 rfl)
    · rfl
    · rfl
  let s142 := execInstrBr s141 (.LD .x1 .x10 8)
  have pc142 : s142.pc = 4664 := by change s141.pc + 4 = _; rw [pc141]; rfl
  have step141 : GuardedRuns regions image s141 s142 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s141 141 (.base (.LD .x1 .x10 8)) (by decide) pc141 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s142 else none) = _
      rw [ok]; rfl
  let s143 := execInstrBr s142 (.ADD .x10 .x10 .x6)
  have pc143 : s143.pc = 4668 := by change s142.pc + 4 = _; rw [pc142]; rfl
  have step142 : GuardedRuns regions image s142 s143 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s142 142 (.base (.ADD .x10 .x10 .x6)) (by decide) pc142 rfl)
    · rfl
    · rfl
  let s144 := execInstrBr s143 (.LD .x2 .x10 8)
  have pc144 : s144.pc = 4672 := by change s143.pc + 4 = _; rw [pc143]; rfl
  have step143 : GuardedRuns regions image s143 s144 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s143 143 (.base (.LD .x2 .x10 8)) (by decide) pc143 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s144 else none) = _
      rw [ok]; rfl
  let s145 := execInstrBr s144 (.ADD .x10 .x10 .x6)
  have pc145 : s145.pc = 4676 := by change s144.pc + 4 = _; rw [pc144]; rfl
  have step144 : GuardedRuns regions image s144 s145 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s144 144 (.base (.ADD .x10 .x10 .x6)) (by decide) pc144 rfl)
    · rfl
    · rfl
  let s146 := execInstrBr s145 (.LD .x3 .x10 8)
  have pc146 : s146.pc = 4680 := by change s145.pc + 4 = _; rw [pc145]; rfl
  have step145 : GuardedRuns regions image s145 s146 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s145 145 (.base (.LD .x3 .x10 8)) (by decide) pc145 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s146 else none) = _
      rw [ok]; rfl
  let s147 := execInstrBr s146 (.ADD .x10 .x10 .x6)
  have pc147 : s147.pc = 4684 := by change s146.pc + 4 = _; rw [pc146]; rfl
  have step146 : GuardedRuns regions image s146 s147 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s146 146 (.base (.ADD .x10 .x10 .x6)) (by decide) pc146 rfl)
    · rfl
    · rfl
  let s148 := execInstrBr s147 (.LD .x4 .x10 8)
  have pc148 : s148.pc = 4688 := by change s147.pc + 4 = _; rw [pc147]; rfl
  have step147 : GuardedRuns regions image s147 s148 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s147 147 (.base (.LD .x4 .x10 8)) (by decide) pc147 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s148 else none) = _
      rw [ok]; rfl
  let s149 := execInstrBr s148 (.ADD .x10 .x10 .x6)
  have pc149 : s149.pc = 4692 := by change s148.pc + 4 = _; rw [pc148]; rfl
  have step148 : GuardedRuns regions image s148 s149 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s148 148 (.base (.ADD .x10 .x10 .x6)) (by decide) pc148 rfl)
    · rfl
    · rfl
  let s150 := execInstrBr s149 (.LD .x5 .x10 8)
  have pc150 : s150.pc = 4696 := by change s149.pc + 4 = _; rw [pc149]; rfl
  have step149 : GuardedRuns regions image s149 s150 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s149 149 (.base (.LD .x5 .x10 8)) (by decide) pc149 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s150 else none) = _
      rw [ok]; rfl
  let s151 := execInstrBr s150 (.ADD .x10 .x10 .x6)
  have pc151 : s151.pc = 4700 := by change s150.pc + 4 = _; rw [pc150]; rfl
  have step150 : GuardedRuns regions image s150 s151 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s150 150 (.base (.ADD .x10 .x10 .x6)) (by decide) pc150 rfl)
    · rfl
    · rfl
  let s152 := execInstrBr s151 (.LD .x7 .x10 8)
  have pc152 : s152.pc = 4704 := by change s151.pc + 4 = _; rw [pc151]; rfl
  have step151 : GuardedRuns regions image s151 s152 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s151 151 (.base (.LD .x7 .x10 8)) (by decide) pc151 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s152 else none) = _
      rw [ok]; rfl
  let s153 := execInstrBr s152 (.ADD .x10 .x10 .x6)
  have pc153 : s153.pc = 4708 := by change s152.pc + 4 = _; rw [pc152]; rfl
  have step152 : GuardedRuns regions image s152 s153 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s152 152 (.base (.ADD .x10 .x10 .x6)) (by decide) pc152 rfl)
    · rfl
    · rfl
  let s154 := execInstrBr s153 (.LD .x8 .x10 8)
  have pc154 : s154.pc = 4712 := by change s153.pc + 4 = _; rw [pc153]; rfl
  have step153 : GuardedRuns regions image s153 s154 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s153 153 (.base (.LD .x8 .x10 8)) (by decide) pc153 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s154 else none) = _
      rw [ok]; rfl
  let s155 := execInstrBr s154 (.ADD .x10 .x10 .x6)
  have pc155 : s155.pc = 4716 := by change s154.pc + 4 = _; rw [pc154]; rfl
  have step154 : GuardedRuns regions image s154 s155 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s154 154 (.base (.ADD .x10 .x10 .x6)) (by decide) pc154 rfl)
    · rfl
    · rfl
  let s156 := execInstrBr s155 (.LD .x9 .x10 8)
  have pc156 : s156.pc = 4720 := by change s155.pc + 4 = _; rw [pc155]; rfl
  have step155 : GuardedRuns regions image s155 s156 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s155 155 (.base (.LD .x9 .x10 8)) (by decide) pc155 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s156 else none) = _
      rw [ok]; rfl
  let s157 := execInstrBr s156 (.ADD .x10 .x10 .x6)
  have pc157 : s157.pc = 4724 := by change s156.pc + 4 = _; rw [pc156]; rfl
  have step156 : GuardedRuns regions image s156 s157 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s156 156 (.base (.ADD .x10 .x10 .x6)) (by decide) pc156 rfl)
    · rfl
    · rfl
  let s158 := execInstrBr s157 (.LD .x12 .x10 8)
  have pc158 : s158.pc = 4728 := by change s157.pc + 4 = _; rw [pc157]; rfl
  have step157 : GuardedRuns regions image s157 s158 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s157 157 (.base (.LD .x12 .x10 8)) (by decide) pc157 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s158 else none) = _
      rw [ok]; rfl
  let s159 := execInstrBr s158 (.ADD .x10 .x10 .x6)
  have pc159 : s159.pc = 4732 := by change s158.pc + 4 = _; rw [pc158]; rfl
  have step158 : GuardedRuns regions image s158 s159 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s158 158 (.base (.ADD .x10 .x10 .x6)) (by decide) pc158 rfl)
    · rfl
    · rfl
  let s160 := execInstrBr s159 (.LD .x13 .x10 8)
  have pc160 : s160.pc = 4736 := by change s159.pc + 4 = _; rw [pc159]; rfl
  have step159 : GuardedRuns regions image s159 s160 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s159 159 (.base (.LD .x13 .x10 8)) (by decide) pc159 rfl)
    · change regions.permits image (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64).toNat 8 false = true
      rw [src, dim]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 = true := by
        rw [src, dim]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64) 8 then some s160 else none) = _
      rw [ok]; rfl
  let s161 := execInstrBr s160 (.SD .x11 .x1 448)
  have pc161 : s161.pc = 4740 := by change s160.pc + 4 = _; rw [pc160]; rfl
  have step160 : GuardedRuns regions image s160 s161 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s160 160 (.base (.SD .x11 .x1 448)) (by decide) pc160 rfl)
    · change regions.permits image (s.getReg .x11 + 448#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 448#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 448#64) 8 then some s161 else none) = _
      rw [ok]; rfl
  let s162 := execInstrBr s161 (.SRAI .x1 .x1 63)
  have pc162 : s162.pc = 4744 := by change s161.pc + 4 = _; rw [pc161]; rfl
  have step161 : GuardedRuns regions image s161 s162 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s161 161 (.base (.SRAI .x1 .x1 63)) (by decide) pc161 rfl)
    · rfl
    · rfl
  let s163 := execInstrBr s162 (.SD .x11 .x1 456)
  have pc163 : s163.pc = 4748 := by change s162.pc + 4 = _; rw [pc162]; rfl
  have step162 : GuardedRuns regions image s162 s163 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s162 162 (.base (.SD .x11 .x1 456)) (by decide) pc162 rfl)
    · change regions.permits image (s.getReg .x11 + 456#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 456#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 456#64) 8 then some s163 else none) = _
      rw [ok]; rfl
  let s164 := execInstrBr s163 (.SD .x11 .x2 464)
  have pc164 : s164.pc = 4752 := by change s163.pc + 4 = _; rw [pc163]; rfl
  have step163 : GuardedRuns regions image s163 s164 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s163 163 (.base (.SD .x11 .x2 464)) (by decide) pc163 rfl)
    · change regions.permits image (s.getReg .x11 + 464#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 464#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 464#64) 8 then some s164 else none) = _
      rw [ok]; rfl
  let s165 := execInstrBr s164 (.SRAI .x2 .x2 63)
  have pc165 : s165.pc = 4756 := by change s164.pc + 4 = _; rw [pc164]; rfl
  have step164 : GuardedRuns regions image s164 s165 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s164 164 (.base (.SRAI .x2 .x2 63)) (by decide) pc164 rfl)
    · rfl
    · rfl
  let s166 := execInstrBr s165 (.SD .x11 .x2 472)
  have pc166 : s166.pc = 4760 := by change s165.pc + 4 = _; rw [pc165]; rfl
  have step165 : GuardedRuns regions image s165 s166 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s165 165 (.base (.SD .x11 .x2 472)) (by decide) pc165 rfl)
    · change regions.permits image (s.getReg .x11 + 472#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 472#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 472#64) 8 then some s166 else none) = _
      rw [ok]; rfl
  let s167 := execInstrBr s166 (.SD .x11 .x3 480)
  have pc167 : s167.pc = 4764 := by change s166.pc + 4 = _; rw [pc166]; rfl
  have step166 : GuardedRuns regions image s166 s167 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s166 166 (.base (.SD .x11 .x3 480)) (by decide) pc166 rfl)
    · change regions.permits image (s.getReg .x11 + 480#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 480#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 480#64) 8 then some s167 else none) = _
      rw [ok]; rfl
  let s168 := execInstrBr s167 (.SRAI .x3 .x3 63)
  have pc168 : s168.pc = 4768 := by change s167.pc + 4 = _; rw [pc167]; rfl
  have step167 : GuardedRuns regions image s167 s168 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s167 167 (.base (.SRAI .x3 .x3 63)) (by decide) pc167 rfl)
    · rfl
    · rfl
  let s169 := execInstrBr s168 (.SD .x11 .x3 488)
  have pc169 : s169.pc = 4772 := by change s168.pc + 4 = _; rw [pc168]; rfl
  have step168 : GuardedRuns regions image s168 s169 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s168 168 (.base (.SD .x11 .x3 488)) (by decide) pc168 rfl)
    · change regions.permits image (s.getReg .x11 + 488#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 488#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 488#64) 8 then some s169 else none) = _
      rw [ok]; rfl
  let s170 := execInstrBr s169 (.SD .x11 .x4 496)
  have pc170 : s170.pc = 4776 := by change s169.pc + 4 = _; rw [pc169]; rfl
  have step169 : GuardedRuns regions image s169 s170 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s169 169 (.base (.SD .x11 .x4 496)) (by decide) pc169 rfl)
    · change regions.permits image (s.getReg .x11 + 496#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 496#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 496#64) 8 then some s170 else none) = _
      rw [ok]; rfl
  let s171 := execInstrBr s170 (.SRAI .x4 .x4 63)
  have pc171 : s171.pc = 4780 := by change s170.pc + 4 = _; rw [pc170]; rfl
  have step170 : GuardedRuns regions image s170 s171 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s170 170 (.base (.SRAI .x4 .x4 63)) (by decide) pc170 rfl)
    · rfl
    · rfl
  let s172 := execInstrBr s171 (.SD .x11 .x4 504)
  have pc172 : s172.pc = 4784 := by change s171.pc + 4 = _; rw [pc171]; rfl
  have step171 : GuardedRuns regions image s171 s172 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s171 171 (.base (.SD .x11 .x4 504)) (by decide) pc171 rfl)
    · change regions.permits image (s.getReg .x11 + 504#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 504#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 504#64) 8 then some s172 else none) = _
      rw [ok]; rfl
  let s173 := execInstrBr s172 (.SD .x11 .x5 512)
  have pc173 : s173.pc = 4788 := by change s172.pc + 4 = _; rw [pc172]; rfl
  have step172 : GuardedRuns regions image s172 s173 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s172 172 (.base (.SD .x11 .x5 512)) (by decide) pc172 rfl)
    · change regions.permits image (s.getReg .x11 + 512#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 512#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 512#64) 8 then some s173 else none) = _
      rw [ok]; rfl
  let s174 := execInstrBr s173 (.SRAI .x5 .x5 63)
  have pc174 : s174.pc = 4792 := by change s173.pc + 4 = _; rw [pc173]; rfl
  have step173 : GuardedRuns regions image s173 s174 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s173 173 (.base (.SRAI .x5 .x5 63)) (by decide) pc173 rfl)
    · rfl
    · rfl
  let s175 := execInstrBr s174 (.SD .x11 .x5 520)
  have pc175 : s175.pc = 4796 := by change s174.pc + 4 = _; rw [pc174]; rfl
  have step174 : GuardedRuns regions image s174 s175 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s174 174 (.base (.SD .x11 .x5 520)) (by decide) pc174 rfl)
    · change regions.permits image (s.getReg .x11 + 520#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 520#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 520#64) 8 then some s175 else none) = _
      rw [ok]; rfl
  let s176 := execInstrBr s175 (.SD .x11 .x7 528)
  have pc176 : s176.pc = 4800 := by change s175.pc + 4 = _; rw [pc175]; rfl
  have step175 : GuardedRuns regions image s175 s176 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s175 175 (.base (.SD .x11 .x7 528)) (by decide) pc175 rfl)
    · change regions.permits image (s.getReg .x11 + 528#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 528#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 528#64) 8 then some s176 else none) = _
      rw [ok]; rfl
  let s177 := execInstrBr s176 (.SRAI .x7 .x7 63)
  have pc177 : s177.pc = 4804 := by change s176.pc + 4 = _; rw [pc176]; rfl
  have step176 : GuardedRuns regions image s176 s177 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s176 176 (.base (.SRAI .x7 .x7 63)) (by decide) pc176 rfl)
    · rfl
    · rfl
  let s178 := execInstrBr s177 (.SD .x11 .x7 536)
  have pc178 : s178.pc = 4808 := by change s177.pc + 4 = _; rw [pc177]; rfl
  have step177 : GuardedRuns regions image s177 s178 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s177 177 (.base (.SD .x11 .x7 536)) (by decide) pc177 rfl)
    · change regions.permits image (s.getReg .x11 + 536#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 536#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 536#64) 8 then some s178 else none) = _
      rw [ok]; rfl
  let s179 := execInstrBr s178 (.SD .x11 .x8 544)
  have pc179 : s179.pc = 4812 := by change s178.pc + 4 = _; rw [pc178]; rfl
  have step178 : GuardedRuns regions image s178 s179 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s178 178 (.base (.SD .x11 .x8 544)) (by decide) pc178 rfl)
    · change regions.permits image (s.getReg .x11 + 544#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 544#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 544#64) 8 then some s179 else none) = _
      rw [ok]; rfl
  let s180 := execInstrBr s179 (.SRAI .x8 .x8 63)
  have pc180 : s180.pc = 4816 := by change s179.pc + 4 = _; rw [pc179]; rfl
  have step179 : GuardedRuns regions image s179 s180 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s179 179 (.base (.SRAI .x8 .x8 63)) (by decide) pc179 rfl)
    · rfl
    · rfl
  let s181 := execInstrBr s180 (.SD .x11 .x8 552)
  have pc181 : s181.pc = 4820 := by change s180.pc + 4 = _; rw [pc180]; rfl
  have step180 : GuardedRuns regions image s180 s181 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s180 180 (.base (.SD .x11 .x8 552)) (by decide) pc180 rfl)
    · change regions.permits image (s.getReg .x11 + 552#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 552#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 552#64) 8 then some s181 else none) = _
      rw [ok]; rfl
  let s182 := execInstrBr s181 (.SD .x11 .x9 560)
  have pc182 : s182.pc = 4824 := by change s181.pc + 4 = _; rw [pc181]; rfl
  have step181 : GuardedRuns regions image s181 s182 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s181 181 (.base (.SD .x11 .x9 560)) (by decide) pc181 rfl)
    · change regions.permits image (s.getReg .x11 + 560#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 560#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 560#64) 8 then some s182 else none) = _
      rw [ok]; rfl
  let s183 := execInstrBr s182 (.SRAI .x9 .x9 63)
  have pc183 : s183.pc = 4828 := by change s182.pc + 4 = _; rw [pc182]; rfl
  have step182 : GuardedRuns regions image s182 s183 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s182 182 (.base (.SRAI .x9 .x9 63)) (by decide) pc182 rfl)
    · rfl
    · rfl
  let s184 := execInstrBr s183 (.SD .x11 .x9 568)
  have pc184 : s184.pc = 4832 := by change s183.pc + 4 = _; rw [pc183]; rfl
  have step183 : GuardedRuns regions image s183 s184 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s183 183 (.base (.SD .x11 .x9 568)) (by decide) pc183 rfl)
    · change regions.permits image (s.getReg .x11 + 568#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 568#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 568#64) 8 then some s184 else none) = _
      rw [ok]; rfl
  let s185 := execInstrBr s184 (.SD .x11 .x12 576)
  have pc185 : s185.pc = 4836 := by change s184.pc + 4 = _; rw [pc184]; rfl
  have step184 : GuardedRuns regions image s184 s185 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s184 184 (.base (.SD .x11 .x12 576)) (by decide) pc184 rfl)
    · change regions.permits image (s.getReg .x11 + 576#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 576#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 576#64) 8 then some s185 else none) = _
      rw [ok]; rfl
  let s186 := execInstrBr s185 (.SRAI .x12 .x12 63)
  have pc186 : s186.pc = 4840 := by change s185.pc + 4 = _; rw [pc185]; rfl
  have step185 : GuardedRuns regions image s185 s186 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s185 185 (.base (.SRAI .x12 .x12 63)) (by decide) pc185 rfl)
    · rfl
    · rfl
  let s187 := execInstrBr s186 (.SD .x11 .x12 584)
  have pc187 : s187.pc = 4844 := by change s186.pc + 4 = _; rw [pc186]; rfl
  have step186 : GuardedRuns regions image s186 s187 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s186 186 (.base (.SD .x11 .x12 584)) (by decide) pc186 rfl)
    · change regions.permits image (s.getReg .x11 + 584#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 584#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 584#64) 8 then some s187 else none) = _
      rw [ok]; rfl
  let s188 := execInstrBr s187 (.SD .x11 .x13 592)
  have pc188 : s188.pc = 4848 := by change s187.pc + 4 = _; rw [pc187]; rfl
  have step187 : GuardedRuns regions image s187 s188 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s187 187 (.base (.SD .x11 .x13 592)) (by decide) pc187 rfl)
    · change regions.permits image (s.getReg .x11 + 592#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 592#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 592#64) 8 then some s188 else none) = _
      rw [ok]; rfl
  let s189 := execInstrBr s188 (.SRAI .x13 .x13 63)
  have pc189 : s189.pc = 4852 := by change s188.pc + 4 = _; rw [pc188]; rfl
  have step188 : GuardedRuns regions image s188 s189 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s188 188 (.base (.SRAI .x13 .x13 63)) (by decide) pc188 rfl)
    · rfl
    · rfl
  let s190 := execInstrBr s189 (.SD .x11 .x13 600)
  have pc190 : s190.pc = 4856 := by change s189.pc + 4 = _; rw [pc189]; rfl
  have step189 : GuardedRuns regions image s189 s190 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s189 189 (.base (.SD .x11 .x13 600)) (by decide) pc189 rfl)
    · change regions.permits image (s.getReg .x11 + 600#64).toNat 8 true = true
      rw [dst]
      rw [layout]
      interval_cases n <;> decide
    · have ok : accessValid (s.getReg .x11 + 600#64) 8 = true := by
        rw [dst]
        have h : n ≤ 38 := by omega
        interval_cases n <;> decide
      change (if accessValid (s.getReg .x11 + 600#64) 8 then some s190 else none) = _
      rw [ok]; rfl
  let s191 := execInstrBr s190 (.ADDI .x5 .x0 1)
  have pc191 : s191.pc = 4860 := by change s190.pc + 4 = _; rw [pc190]; rfl
  have step190 : GuardedRuns regions image s190 s191 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s190 190 (.base (.ADDI .x5 .x0 1)) (by decide) pc190 rfl)
    · rfl
    · rfl
  let s192 := execInstrBr s191 (.ADDI .x10 .x0 0)
  have pc192 : s192.pc = 4864 := by change s191.pc + 4 = _; rw [pc191]; rfl
  have step191 : GuardedRuns regions image s191 s192 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s191 191 (.base (.ADDI .x10 .x0 0)) (by decide) pc191 rfl)
    · rfl
    · rfl
  have steps := step0.thenDo step1 |>.thenDo step2 |>.thenDo step3 |>.thenDo step4 |>.thenDo step5 |>.thenDo step6 |>.thenDo step7 |>.thenDo step8 |>.thenDo step9 |>.thenDo step10 |>.thenDo step11 |>.thenDo step12 |>.thenDo step13 |>.thenDo step14 |>.thenDo step15 |>.thenDo step16 |>.thenDo step17 |>.thenDo step18 |>.thenDo step19 |>.thenDo step20 |>.thenDo step21 |>.thenDo step22 |>.thenDo step23 |>.thenDo step24 |>.thenDo step25 |>.thenDo step26 |>.thenDo step27 |>.thenDo step28 |>.thenDo step29 |>.thenDo step30 |>.thenDo step31 |>.thenDo step32 |>.thenDo step33 |>.thenDo step34 |>.thenDo step35 |>.thenDo step36 |>.thenDo step37 |>.thenDo step38 |>.thenDo step39 |>.thenDo step40 |>.thenDo step41 |>.thenDo step42 |>.thenDo step43 |>.thenDo step44 |>.thenDo step45 |>.thenDo step46 |>.thenDo step47 |>.thenDo step48 |>.thenDo step49 |>.thenDo step50 |>.thenDo step51 |>.thenDo step52 |>.thenDo step53 |>.thenDo step54 |>.thenDo step55 |>.thenDo step56 |>.thenDo step57 |>.thenDo step58 |>.thenDo step59 |>.thenDo step60 |>.thenDo step61 |>.thenDo step62 |>.thenDo step63 |>.thenDo step64 |>.thenDo step65 |>.thenDo step66 |>.thenDo step67 |>.thenDo step68 |>.thenDo step69 |>.thenDo step70 |>.thenDo step71 |>.thenDo step72 |>.thenDo step73 |>.thenDo step74 |>.thenDo step75 |>.thenDo step76 |>.thenDo step77 |>.thenDo step78 |>.thenDo step79 |>.thenDo step80 |>.thenDo step81 |>.thenDo step82 |>.thenDo step83 |>.thenDo step84 |>.thenDo step85 |>.thenDo step86 |>.thenDo step87 |>.thenDo step88 |>.thenDo step89 |>.thenDo step90 |>.thenDo step91 |>.thenDo step92 |>.thenDo step93 |>.thenDo step94 |>.thenDo step95 |>.thenDo step96 |>.thenDo step97 |>.thenDo step98 |>.thenDo step99 |>.thenDo step100 |>.thenDo step101 |>.thenDo step102 |>.thenDo step103 |>.thenDo step104 |>.thenDo step105 |>.thenDo step106 |>.thenDo step107 |>.thenDo step108 |>.thenDo step109 |>.thenDo step110 |>.thenDo step111 |>.thenDo step112 |>.thenDo step113 |>.thenDo step114 |>.thenDo step115 |>.thenDo step116 |>.thenDo step117 |>.thenDo step118 |>.thenDo step119 |>.thenDo step120 |>.thenDo step121 |>.thenDo step122 |>.thenDo step123 |>.thenDo step124 |>.thenDo step125 |>.thenDo step126 |>.thenDo step127 |>.thenDo step128 |>.thenDo step129 |>.thenDo step130 |>.thenDo step131 |>.thenDo step132 |>.thenDo step133 |>.thenDo step134 |>.thenDo step135 |>.thenDo step136 |>.thenDo step137 |>.thenDo step138 |>.thenDo step139 |>.thenDo step140 |>.thenDo step141 |>.thenDo step142 |>.thenDo step143 |>.thenDo step144 |>.thenDo step145 |>.thenDo step146 |>.thenDo step147 |>.thenDo step148 |>.thenDo step149 |>.thenDo step150 |>.thenDo step151 |>.thenDo step152 |>.thenDo step153 |>.thenDo step154 |>.thenDo step155 |>.thenDo step156 |>.thenDo step157 |>.thenDo step158 |>.thenDo step159 |>.thenDo step160 |>.thenDo step161 |>.thenDo step162 |>.thenDo step163 |>.thenDo step164 |>.thenDo step165 |>.thenDo step166 |>.thenDo step167 |>.thenDo step168 |>.thenDo step169 |>.thenDo step170 |>.thenDo step171 |>.thenDo step172 |>.thenDo step173 |>.thenDo step174 |>.thenDo step175 |>.thenDo step176 |>.thenDo step177 |>.thenDo step178 |>.thenDo step179 |>.thenDo step180 |>.thenDo step181 |>.thenDo step182 |>.thenDo step183 |>.thenDo step184 |>.thenDo step185 |>.thenDo step186 |>.thenDo step187 |>.thenDo step188 |>.thenDo step189 |>.thenDo step190 |>.thenDo step191
  have halted := steps.halt_success (fetch_of_code image s192 192 (.base .ECALL) (by decide) pc192 rfl)
    rfl rfl 0
  have done : execute image 193 s (some regions) =
      { exit := .success, state := s192, cycles := 193 } := halted
  unfold regions at done
  dsimp only
  rw [done]
  refine ⟨rfl, ?_, rfl⟩
  have keep (j : Nat) (lo : 28 ≤ j) (hi : j < n) :
      s140.getMem (word (source n j)) = s.getMem (word (source n j)) := by
    change ((((((((((((((((((((((((((((((((((((((((((((((((((((((((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8#64))).setMem (s.getReg .x11 + 8#64) ((s.getMem (s.getReg .x10 + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 16#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 24#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 32#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 40#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 48#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 56#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 64#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 72#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 80#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 88#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 96#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 104#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 112#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 120#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 128#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 136#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 144#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 152#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 160#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 168#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 176#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 184#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 192#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 200#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 208#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 216#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 224#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 232#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 240#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 248#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 256#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 264#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 272#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 280#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 288#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 296#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 304#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 312#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 320#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 328#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 336#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 344#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 352#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 360#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 368#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 376#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 384#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 392#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 400#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 408#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 416#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 424#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 432#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 440#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).getMem (word (source n j)) = _
    rw [src, dst, dim]
    simp only [read_write]
    interval_cases n <;> interval_cases j <;> rfl
  intro i
  let v := (if i.val < 28 then s else s140).getMem (word (source n i.val))
  trans (v, v.sshiftRight 63)
  · let finalMem := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8#64))).setMem (s.getReg .x11 + 8#64) ((s.getMem (s.getReg .x10 + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 16#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 24#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 32#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 40#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 48#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 56#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 64#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 72#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 80#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 88#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 96#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 104#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 112#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 120#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 128#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 136#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 144#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 152#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 160#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 168#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 176#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 184#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 192#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 200#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 208#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 216#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 224#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 232#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 240#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 248#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 256#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 264#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 272#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 280#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 288#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 296#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 304#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 312#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 320#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 328#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 336#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 344#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 352#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 360#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 368#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 376#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 384#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 392#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 400#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 408#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 416#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 424#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 432#64) (s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 440#64) ((s.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 448#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 456#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 464#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 472#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 480#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 488#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 496#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 504#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 512#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 520#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 528#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 536#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 544#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 552#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 560#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 568#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 576#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 584#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63)).setMem (s.getReg .x11 + 592#64) (s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64))).setMem (s.getReg .x11 + 600#64) ((s140.getMem (s.getReg .x10 + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + (s.getReg .x12 <<< 3) + 8#64)).sshiftRight 63))
    change (finalMem.getMem (word (destination n (i.val*2))), finalMem.getMem (word (destination n (i.val*2+1)))) = _
    unfold finalMem v
    rw [src, dst, dim]
    rw [offsetWord n (i.val*2), offsetWord n (i.val*2+1), viaCursor]
    simp only [read_write, BitVec.add_right_inj]
    generalize hrow : i.val = j
    have bound : j < 38 := by omega
    interval_cases j <;> rfl
  · have eq : v = s.getMem (word (source n i.val)) := by
      unfold v
      split
      · rfl
      · exact keep i.val (by omega) i.isLt
    rw [eq]

theorem run {p n : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 38)
    (input : RiscvDimensionInput p basis) :
    let result := execute image 193 (riscvDimensionInitial p image basis 105632 687194767360 10)
      (some (dimensionRegions p n image 105632 687194767360 10))
    result.exit = .success ∧ riscvDimensionOutput p n 687194767360 10 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 193 := by
  let initial := riscvDimensionInitial p image basis 105632 687194767360 10
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := copy initial pos hn hp rfl rfl (congrArg word base) rfl
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have positivePrecision : 0 < p := by omega
  have ow : outputLimbs p 687194767360 10 = 2 := by interval_cases p <;> decide
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.add_zero, base]
  have low := congrArg Prod.fst (outputs i)
  have high := congrArg Prod.snd (outputs i)
  simp only [destination] at low high
  simp only [destination, Nat.mul_zero, Nat.add_zero]
  rw [low, high, extend]
  have eq := (Starter.initial_firstColumn image basis hn (by omega) 105632 i)
  refine (congrArg BitVec.toInt eq).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have bits : 2 ^ riscvDimensionEntryBits p ≤ 67108864 := by interval_cases p <;> decide
  have small := entry.trans_le bits
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy

