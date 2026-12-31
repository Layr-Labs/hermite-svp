import Submission.W6.W6ExecEuclidB1

/-!
# Wave-6 Step-Reduced Euclid Insertion — Part B2: `rrz_decode_q128`, `rrz_z_upd`, Row Update Loops
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecEuclid

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell HermiteSVP.W6.ExecLocal
open NormalizedQuotientSafety (ReadWrite)


/-- O(1) 2-level table for `blkEuclid128[1011..1330]` (eliminates 175× deep list walks). -/
private def b2C0 : List Instr := [.LUI (.x8) 0x00098#20, .ADDI (.x8) (.x8) 0x8b8#12, .ADD (.x8) (.x28) (.x8), .LD (.x8) (.x8) 0x050#12, .BEQ (.x8) (.x0) 0x00b8#13, .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x058#12, .LD (.x9) (.x28) 0x040#12, .BLT (.x2) (.x9) 0x00a0#13, .LD (.x6) (.x7) 0xff8#12, .ADDI (.x10) (.x5) 0x000#12, .ADDI (.x11) (.x0) 0x000#12, .ADDI (.x12) (.x0) 0x002#12, .BLT (.x3) (.x12) 0x0030#13, .LD (.x13) (.x7) 0x008#12, .SLLI (.x13) (.x13) 0x20#6, .OR (.x10) (.x10) (.x13), .ADDI (.x12) (.x0) 0x003#12, .BLT (.x3) (.x12) 0x001c#13, .LD (.x11) (.x7) 0x010#12, .ADDI (.x12) (.x0) 0x004#12, .BLT (.x3) (.x12) 0x0010#13, .LD (.x13) (.x7) 0x018#12, .SLLI (.x13) (.x13) 0x20#6, .OR (.x11) (.x11) (.x13), .BEQ (.x6) (.x0) 0x0014#13, .SLTU (.x12) (.x0) (.x10), .SUB (.x10) (.x0) (.x10), .SUB (.x11) (.x0) (.x11), .SUB (.x11) (.x11) (.x12)]
private def b2C1 : List Instr := [.MUL (.x12) (.x10) (.x8), .MULHU (.x13) (.x10) (.x8), .MUL (.x14) (.x11) (.x8), .ADD (.x13) (.x13) (.x14), .SUB (.x14) (.x2) (.x9), .SLLI (.x14) (.x14) 0x04#6, .LUI (.x15) 0x00097#20, .ADDI (.x15) (.x15) 0xcb8#12, .ADD (.x15) (.x28) (.x15), .ADD (.x15) (.x15) (.x14), .LD (.x16) (.x15) 0x000#12, .LD (.x17) (.x15) 0x008#12, .ADD (.x16) (.x16) (.x12), .SLTU (.x14) (.x16) (.x12), .ADD (.x17) (.x17) (.x13), .ADD (.x17) (.x17) (.x14), .SD (.x15) (.x16) 0x000#12, .SD (.x15) (.x17) 0x008#12, .LUI (.x31) 0x00098#20, .ADDI (.x31) (.x31) 0x8b8#12, .ADD (.x31) (.x28) (.x31), .SD (.x31) (.x0) 0x060#12, .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x060#12, .LD (.x3) (.x28) 0x030#12, .BGE (.x2) (.x3) 0x0150#13, .LUI (.x7) 0x0452e#20, .ADDI (.x7) (.x7) 0x500#12, .SLLI (.x7) (.x7) 0x0c#6, .ADD (.x18) (.x29) (.x7)]
private def b2C2 : List Instr := [.LUI (.x4) 0x00098#20, .ADDI (.x4) (.x4) 0x8b8#12, .ADD (.x4) (.x28) (.x4), .LD (.x4) (.x4) 0x058#12, .SLLI (.x4) (.x4) 0x0a#6, .ADD (.x4) (.x4) (.x2), .ADDI (.x5) (.x0) 0x0a8#12, .MUL (.x4) (.x4) (.x5), .LUI (.x6) 0x19c80#20, .ADDI (.x6) (.x6) 0x2a0#12, .ADD (.x19) (.x29) (.x6), .ADD (.x19) (.x19) (.x4), .LUI (.x7) 0x04515#20, .ADDI (.x7) (.x7) 0x800#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x010#12, .ADD (.x20) (.x29) (.x7), .JAL (.x1) 0x1fd638#21, .LUI (.x28) 0x0452e#20, .ADDI (.x28) (.x28) 0x780#12, .SLLI (.x28) (.x28) 0x0c#6, .ADDI (.x28) (.x28) 0x050#12, .ADD (.x28) (.x29) (.x28), .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x060#12, .LUI (.x5) 0x00022#20, .ADDI (.x5) (.x5) 0x6a0#12, .MUL (.x4) (.x2) (.x5), .LUI (.x6) 0x044ea#20, .ADDI (.x6) (.x6) 0x800#12]
private def b2C3 : List Instr := [.SLLI (.x6) (.x6) 0x0c#6, .ADD (.x18) (.x29) (.x6), .ADD (.x18) (.x18) (.x4), .LUI (.x7) 0x04515#20, .ADDI (.x7) (.x7) 0x800#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x010#12, .ADD (.x19) (.x29) (.x7), .LUI (.x7) 0x0451d#20, .ADDI (.x7) (.x7) 0x180#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x020#12, .ADD (.x20) (.x29) (.x7), .JAL (.x1) 0x1fd6a8#21, .LUI (.x28) 0x0452e#20, .ADDI (.x28) (.x28) 0x780#12, .SLLI (.x28) (.x28) 0x0c#6, .ADDI (.x28) (.x28) 0x050#12, .ADD (.x28) (.x29) (.x28), .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x060#12, .LUI (.x5) 0x00022#20, .ADDI (.x5) (.x5) 0x6a0#12, .MUL (.x4) (.x2) (.x5), .LUI (.x6) 0x044ea#20, .ADDI (.x6) (.x6) 0x800#12, .SLLI (.x6) (.x6) 0x0c#6, .ADD (.x20) (.x29) (.x6), .ADD (.x20) (.x20) (.x4), .LUI (.x7) 0x0451d#20]
private def b2C4 : List Instr := [.ADDI (.x7) (.x7) 0x180#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x020#12, .ADD (.x18) (.x29) (.x7), .JAL (.x1) 0x1fd538#21, .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x060#12, .ADDI (.x2) (.x2) 0x001#12, .LUI (.x31) 0x00098#20, .ADDI (.x31) (.x31) 0x8b8#12, .ADD (.x31) (.x28) (.x31), .SD (.x31) (.x2) 0x060#12, .JAL (.x0) 0x1ffea0#21, .LUI (.x31) 0x00098#20, .ADDI (.x31) (.x31) 0x8b8#12, .ADD (.x31) (.x28) (.x31), .SD (.x31) (.x0) 0x060#12, .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x060#12, .LUI (.x3) 0x00098#20, .ADDI (.x3) (.x3) 0x8b8#12, .ADD (.x3) (.x28) (.x3), .LD (.x3) (.x3) 0x058#12, .BGE (.x2) (.x3) 0x0144#13, .LUI (.x7) 0x0452e#20, .ADDI (.x7) (.x7) 0x500#12, .SLLI (.x7) (.x7) 0x0c#6, .ADD (.x18) (.x29) (.x7)]
private def b2C5 : List Instr := [.SLLI (.x4) (.x3) 0x0a#6, .ADD (.x4) (.x4) (.x2), .LUI (.x5) 0x00045#20, .ADDI (.x5) (.x5) 0xa18#12, .MUL (.x4) (.x4) (.x5), .LUI (.x6) 0x24480#20, .ADDI (.x6) (.x6) 0x2a0#12, .ADD (.x19) (.x29) (.x6), .ADD (.x19) (.x19) (.x4), .LUI (.x7) 0x04515#20, .ADDI (.x7) (.x7) 0x800#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x010#12, .ADD (.x20) (.x29) (.x7), .JAL (.x1) 0x1fd4c4#21, .LUI (.x28) 0x0452e#20, .ADDI (.x28) (.x28) 0x780#12, .SLLI (.x28) (.x28) 0x0c#6, .ADDI (.x28) (.x28) 0x050#12, .ADD (.x28) (.x29) (.x28), .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x060#12, .LUI (.x5) 0x00067#20, .ADDI (.x5) (.x5) 0x018#12, .MUL (.x4) (.x2) (.x5), .LUI (.x6) 0x044f2#20, .ADDI (.x6) (.x6) 0x200#12, .SLLI (.x6) (.x6) 0x0c#6, .ADD (.x18) (.x29) (.x6), .ADD (.x18) (.x18) (.x4)]
private def b2C6 : List Instr := [.LUI (.x7) 0x04515#20, .ADDI (.x7) (.x7) 0x800#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x010#12, .ADD (.x19) (.x29) (.x7), .LUI (.x7) 0x0451d#20, .ADDI (.x7) (.x7) 0x180#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x020#12, .ADD (.x20) (.x29) (.x7), .JAL (.x1) 0x1fd534#21, .LUI (.x28) 0x0452e#20, .ADDI (.x28) (.x28) 0x780#12, .SLLI (.x28) (.x28) 0x0c#6, .ADDI (.x28) (.x28) 0x050#12, .ADD (.x28) (.x29) (.x28), .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x060#12, .LUI (.x5) 0x00067#20, .ADDI (.x5) (.x5) 0x018#12, .MUL (.x4) (.x2) (.x5), .LUI (.x6) 0x044f2#20, .ADDI (.x6) (.x6) 0x200#12, .SLLI (.x6) (.x6) 0x0c#6, .ADD (.x20) (.x29) (.x6), .ADD (.x20) (.x20) (.x4), .LUI (.x7) 0x0451d#20, .ADDI (.x7) (.x7) 0x180#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x020#12]
private def b2C7 : List Instr := [.ADD (.x18) (.x29) (.x7), .JAL (.x1) 0x1fd3c4#21, .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x060#12, .ADDI (.x2) (.x2) 0x001#12, .LUI (.x31) 0x00098#20, .ADDI (.x31) (.x31) 0x8b8#12, .ADD (.x31) (.x28) (.x31), .SD (.x31) (.x2) 0x060#12, .JAL (.x0) 0x1ffea0#21, .LUI (.x7) 0x0452e#20, .ADDI (.x7) (.x7) 0x500#12, .SLLI (.x7) (.x7) 0x0c#6, .ADD (.x18) (.x29) (.x7), .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x058#12, .ADDI (.x2) (.x2) 0x001#12, .LUI (.x5) 0x00045#20, .ADDI (.x5) (.x5) 0xa18#12, .MUL (.x4) (.x2) (.x5), .LUI (.x6) 0x044c6#20, .ADDI (.x6) (.x6) 0xd00#12, .SLLI (.x6) (.x6) 0x0c#6, .ADD (.x19) (.x29) (.x6), .ADD (.x19) (.x19) (.x4), .LUI (.x7) 0x04515#20, .ADDI (.x7) (.x7) 0x800#12, .SLLI (.x7) (.x7) 0x0c#6]
private def b2C8 : List Instr := [.ADDI (.x7) (.x7) 0x010#12, .ADD (.x20) (.x29) (.x7), .JAL (.x1) 0x1fd374#21, .LUI (.x28) 0x0452e#20, .ADDI (.x28) (.x28) 0x780#12, .SLLI (.x28) (.x28) 0x0c#6, .ADDI (.x28) (.x28) 0x050#12, .ADD (.x28) (.x29) (.x28), .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x058#12, .LUI (.x5) 0x00067#20, .ADDI (.x5) (.x5) 0x018#12, .MUL (.x4) (.x2) (.x5), .LUI (.x6) 0x044f2#20, .ADDI (.x6) (.x6) 0x200#12, .SLLI (.x6) (.x6) 0x0c#6, .ADD (.x18) (.x29) (.x6), .ADD (.x18) (.x18) (.x4), .LUI (.x7) 0x04515#20, .ADDI (.x7) (.x7) 0x800#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x010#12, .ADD (.x19) (.x29) (.x7), .LUI (.x7) 0x0451d#20, .ADDI (.x7) (.x7) 0x180#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x020#12, .ADD (.x20) (.x29) (.x7), .JAL (.x1) 0x1fd3e4#21, .LUI (.x28) 0x0452e#20]
private def b2C9 : List Instr := [.ADDI (.x28) (.x28) 0x780#12, .SLLI (.x28) (.x28) 0x0c#6, .ADDI (.x28) (.x28) 0x050#12, .ADD (.x28) (.x29) (.x28), .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x058#12, .LUI (.x5) 0x00067#20, .ADDI (.x5) (.x5) 0x018#12, .MUL (.x4) (.x2) (.x5), .LUI (.x6) 0x044f2#20, .ADDI (.x6) (.x6) 0x200#12, .SLLI (.x6) (.x6) 0x0c#6, .ADD (.x20) (.x29) (.x6), .ADD (.x20) (.x20) (.x4), .LUI (.x7) 0x0451d#20, .ADDI (.x7) (.x7) 0x180#12, .SLLI (.x7) (.x7) 0x0c#6, .ADDI (.x7) (.x7) 0x020#12, .ADD (.x18) (.x29) (.x7), .JAL (.x1) 0x1fd274#21, .LUI (.x2) 0x00098#20, .ADDI (.x2) (.x2) 0x8b8#12, .ADD (.x2) (.x28) (.x2), .LD (.x2) (.x2) 0x058#12, .ADDI (.x2) (.x2) 0xfff#12, .LUI (.x31) 0x00098#20, .ADDI (.x31) (.x31) 0x8b8#12, .ADD (.x31) (.x28) (.x31), .SD (.x31) (.x2) 0x058#12, .JAL (.x0) 0x1ff928#21]
private def b2Chunk : Nat → List Instr
  | 0 => b2C0 | 1 => b2C1 | 2 => b2C2 | 3 => b2C3 | 4 => b2C4
  | 5 => b2C5 | 6 => b2C6 | 7 => b2C7 | 8 => b2C8 | _ => b2C9
private def b2All : List Instr :=
  b2C0 ++ b2C1 ++ b2C2 ++ b2C3 ++ b2C4 ++ b2C5 ++ b2C6 ++ b2C7 ++ b2C8 ++ b2C9
private theorem b2_len : blkEuclid128.length = 1587 := by decide +kernel
private theorem b2_all_eq : (blkEuclid128.drop 1011).take 320 = b2All := by decide +kernel
private theorem b2_c_len :
    b2C0.length = 32 ∧ b2C1.length = 32 ∧ b2C2.length = 32 ∧ b2C3.length = 32 ∧ b2C4.length = 32 ∧
    b2C5.length = 32 ∧ b2C6.length = 32 ∧ b2C7.length = 32 ∧ b2C8.length = 32 ∧ b2C9.length = 32 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
private theorem b2_app_get? {α : Type} (a b : List α) (n j : Nat) (ha : a.length = n) :
    (a ++ b)[j]? = if j < n then a[j]? else b[j - n]? := by
  split_ifs with h
  · rw [List.getElem?_append_left (by omega)]
  · rw [List.getElem?_append_right (by omega), ha]
private theorem b2_all_getElem? (j : Nat) (hj : j < 320) :
    b2All[j]? = (b2Chunk (j / 32))[j % 32]? := by
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := b2_c_len
  unfold b2All
  simp only [List.append_assoc]
  rw [b2_app_get? b2C0 _ 32 _ h0]; split_ifs with c0
  · rw [show j / 32 = 0 by omega, show j % 32 = j by omega]; rfl
  rw [b2_app_get? b2C1 _ 32 _ h1]; split_ifs with c1
  · rw [show j / 32 = 1 by omega, show j % 32 = j - 32 by omega]; rfl
  rw [b2_app_get? b2C2 _ 32 _ h2]; split_ifs with c2
  · rw [show j / 32 = 2 by omega, show j % 32 = j - 32 - 32 by omega]; rfl
  rw [b2_app_get? b2C3 _ 32 _ h3]; split_ifs with c3
  · rw [show j / 32 = 3 by omega, show j % 32 = j - 32 - 32 - 32 by omega]; rfl
  rw [b2_app_get? b2C4 _ 32 _ h4]; split_ifs with c4
  · rw [show j / 32 = 4 by omega, show j % 32 = j - 32 - 32 - 32 - 32 by omega]; rfl
  rw [b2_app_get? b2C5 _ 32 _ h5]; split_ifs with c5
  · rw [show j / 32 = 5 by omega, show j % 32 = j - 32 - 32 - 32 - 32 - 32 by omega]; rfl
  rw [b2_app_get? b2C6 _ 32 _ h6]; split_ifs with c6
  · rw [show j / 32 = 6 by omega, show j % 32 = j - 32 - 32 - 32 - 32 - 32 - 32 by omega]; rfl
  rw [b2_app_get? b2C7 _ 32 _ h7]; split_ifs with c7
  · rw [show j / 32 = 7 by omega, show j % 32 = j - 32 - 32 - 32 - 32 - 32 - 32 - 32 by omega]; rfl
  rw [b2_app_get? b2C8 _ 32 _ h8]; split_ifs with c8
  · rw [show j / 32 = 8 by omega, show j % 32 = j - 32 - 32 - 32 - 32 - 32 - 32 - 32 - 32 by omega]; rfl
  rw [show j / 32 = 9 by omega, show j % 32 = j - 32 - 32 - 32 - 32 - 32 - 32 - 32 - 32 - 32 by omega]; rfl
private theorem b2_code_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 4647 + k)
    (hk1 : 1011 ≤ k) (hk2 : k < 1331) (op : Instr)
    (hop : (b2Chunk ((k - 1011) / 32))[(k - 1011) % 32]? = some op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  have hk_lt : k < blkEuclid128.length := by rw [b2_len]; omega
  apply w6_code_euclid128_at cfg idx k hidx hk_lt op
  have h1 : blkEuclid128[k]? = some blkEuclid128[k] := List.getElem?_eq_getElem hk_lt
  have h2 : blkEuclid128[k]? = ((blkEuclid128.drop 1011).take 320)[k - 1011]? := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 1011 + (k - 1011) = k by omega]
  rw [b2_all_eq, b2_all_getElem? (k - 1011) (by omega), hop] at h2
  exact Option.some.inj (h1.symm.trans h2)
private theorem b2_slice_eq (off len : Nat) (h1 : 1011 ≤ off) (h2 : off + len ≤ 1331)
    (ops : List Instr) (h : (b2All.drop (off - 1011)).take len = ops) :
    (blkEuclid128.drop off).take len = ops := by
  rw [← h, ← b2_all_eq, List.drop_take, List.drop_drop, List.take_take,
      show 1011 + (off - 1011) = off by omega, show min len (320 - (off - 1011)) = len by omega]


/-- Pure-ALU slices for `rrz_decode_q128`, `rrz_z_upd`, `rrz_ub_loop`, `rrz_un_loop`, `rrz_piv`. -/
private def rrz_q_init : List Instr := [.ADDI .x10 .x5 (BitVec.ofNat 12 0), .ADDI .x11 .x0 (BitVec.ofNat 12 0), .ADDI .x12 .x0 (BitVec.ofNat 12 2)]
private theorem rrz_q_init_eq : (blkEuclid128.drop 1023).take 3 = rrz_q_init := b2_slice_eq 1023 3 (by decide) (by decide) rrz_q_init (by decide +kernel)
private def rrz_q_l1 : List Instr := [.SLLI .x13 .x13 (BitVec.ofNat 6 32), .OR .x10 .x10 .x13, .ADDI .x12 .x0 (BitVec.ofNat 12 3)]
private theorem rrz_q_l1_eq : (blkEuclid128.drop 1028).take 3 = rrz_q_l1 := b2_slice_eq 1028 3 (by decide) (by decide) rrz_q_l1 (by decide +kernel)
private def rrz_q_l3 : List Instr := [.SLLI .x13 .x13 (BitVec.ofNat 6 32), .OR .x11 .x11 .x13]
private theorem rrz_q_l3_eq : (blkEuclid128.drop 1036).take 2 = rrz_q_l3 := b2_slice_eq 1036 2 (by decide) (by decide) rrz_q_l3 (by decide +kernel)
private def rrz_q_neg : List Instr := [.SLTU .x12 .x0 .x10, .SUB .x10 .x0 .x10, .SUB .x11 .x0 .x11, .SUB .x11 .x11 .x12]
private theorem rrz_q_neg_eq : (blkEuclid128.drop 1039).take 4 = rrz_q_neg := b2_slice_eq 1039 4 (by decide) (by decide) rrz_q_neg (by decide +kernel)
private def rrz_q_mul_addr : List Instr := [.MUL .x12 .x10 .x8, .MULHU .x13 .x10 .x8, .MUL .x14 .x11 .x8, .ADD .x13 .x13 .x14, .SUB .x14 .x2 .x9, .SLLI .x14 .x14 (BitVec.ofNat 6 4), .LUI .x15 (BitVec.ofNat 20 151), .ADDI .x15 .x15 (BitVec.ofNat 12 3256), .ADD .x15 .x28 .x15, .ADD .x15 .x15 .x14]
private theorem rrz_q_mul_addr_eq : (blkEuclid128.drop 1043).take 10 = rrz_q_mul_addr := b2_slice_eq 1043 10 (by decide) (by decide) rrz_q_mul_addr (by decide +kernel)
private def rrz_q_add : List Instr := [.ADD .x16 .x16 .x12, .SLTU .x14 .x16 .x12, .ADD .x17 .x17 .x13, .ADD .x17 .x17 .x14]
private theorem rrz_q_add_eq : (blkEuclid128.drop 1055).take 4 = rrz_q_add := b2_slice_eq 1055 4 (by decide) (by decide) rrz_q_add (by decide +kernel)
private def rrz_ub_p0 : List Instr := [.LUI .x7 (BitVec.ofNat 20 17710), .ADDI .x7 .x7 (BitVec.ofNat 12 1280), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7]
private theorem rrz_ub_p0_eq : (blkEuclid128.drop 1071).take 4 = rrz_ub_p0 := b2_slice_eq 1071 4 (by decide) (by decide) rrz_ub_p0 (by decide +kernel)
private def rrz_ub_p1 : List Instr := [.SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168), .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672), .ADD .x19 .x29 .x6, .ADD .x19 .x19 .x4, .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x20 .x29 .x7]
private theorem rrz_ub_p1_eq : (blkEuclid128.drop 1079).take 13 = rrz_ub_p1 := b2_slice_eq 1079 13 (by decide) (by decide) rrz_ub_p1 (by decide +kernel)
private def rrz_ub_p2 : List Instr := [.LUI .x5 (BitVec.ofNat 20 34), .ADDI .x5 .x5 (BitVec.ofNat 12 1696), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17642), .ADDI .x6 .x6 (BitVec.ofNat 12 2048), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4, .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x19 .x29 .x7, .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x20 .x29 .x7]
private theorem rrz_ub_p2_eq : (blkEuclid128.drop 1102).take 18 = rrz_ub_p2 := b2_slice_eq 1102 18 (by decide) (by decide) rrz_ub_p2 (by decide +kernel)
private def rrz_ub_p3 : List Instr := [.LUI .x5 (BitVec.ofNat 20 34), .ADDI .x5 .x5 (BitVec.ofNat 12 1696), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17642), .ADDI .x6 .x6 (BitVec.ofNat 12 2048), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4, .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x18 .x29 .x7]
private theorem rrz_ub_p3_eq : (blkEuclid128.drop 1130).take 13 = rrz_ub_p3 := b2_slice_eq 1130 13 (by decide) (by decide) rrz_ub_p3 (by decide +kernel)
private def rrz_un_p0 : List Instr := [.LUI .x7 (BitVec.ofNat 20 17710), .ADDI .x7 .x7 (BitVec.ofNat 12 1280), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7, .SLLI .x4 .x3 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672), .ADD .x19 .x29 .x6, .ADD .x19 .x19 .x4, .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x20 .x29 .x7]
private theorem rrz_un_p0_eq : (blkEuclid128.drop 1167).take 18 = rrz_un_p0 := b2_slice_eq 1167 18 (by decide) (by decide) rrz_un_p0 (by decide +kernel)
private def rrz_un_p1 : List Instr := [.LUI .x5 (BitVec.ofNat 20 103), .ADDI .x5 .x5 (BitVec.ofNat 12 24), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17650), .ADDI .x6 .x6 (BitVec.ofNat 12 512), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4, .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x19 .x29 .x7, .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x20 .x29 .x7]
private theorem rrz_un_p1_eq : (blkEuclid128.drop 1195).take 18 = rrz_un_p1 := b2_slice_eq 1195 18 (by decide) (by decide) rrz_un_p1 (by decide +kernel)
private def rrz_un_p2 : List Instr := [.LUI .x5 (BitVec.ofNat 20 103), .ADDI .x5 .x5 (BitVec.ofNat 12 24), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17650), .ADDI .x6 .x6 (BitVec.ofNat 12 512), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4, .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x18 .x29 .x7]
private theorem rrz_un_p2_eq : (blkEuclid128.drop 1223).take 13 = rrz_un_p2 := b2_slice_eq 1223 13 (by decide) (by decide) rrz_un_p2 (by decide +kernel)
private def rrz_piv_p0 : List Instr := [.LUI .x7 (BitVec.ofNat 20 17710), .ADDI .x7 .x7 (BitVec.ofNat 12 1280), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7]
private theorem rrz_piv_p0_eq : (blkEuclid128.drop 1247).take 4 = rrz_piv_p0 := b2_slice_eq 1247 4 (by decide) (by decide) rrz_piv_p0 (by decide +kernel)
private def rrz_piv_p1 : List Instr := [.ADDI .x2 .x2 (BitVec.ofNat 12 1), .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17606), .ADDI .x6 .x6 (BitVec.ofNat 12 3328), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x19 .x29 .x6, .ADD .x19 .x19 .x4, .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x20 .x29 .x7]
private theorem rrz_piv_p1_eq : (blkEuclid128.drop 1255).take 14 = rrz_piv_p1 := b2_slice_eq 1255 14 (by decide) (by decide) rrz_piv_p1 (by decide +kernel)
private def rrz_piv_p2 : List Instr := [.LUI .x5 (BitVec.ofNat 20 103), .ADDI .x5 .x5 (BitVec.ofNat 12 24), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17650), .ADDI .x6 .x6 (BitVec.ofNat 12 512), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4, .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x19 .x29 .x7, .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x20 .x29 .x7]
private theorem rrz_piv_p2_eq : (blkEuclid128.drop 1279).take 18 = rrz_piv_p2 := b2_slice_eq 1279 18 (by decide) (by decide) rrz_piv_p2 (by decide +kernel)
private def rrz_piv_p3 : List Instr := [.LUI .x5 (BitVec.ofNat 20 103), .ADDI .x5 .x5 (BitVec.ofNat 12 24), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17650), .ADDI .x6 .x6 (BitVec.ofNat 12 512), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4, .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x18 .x29 .x7]
private theorem rrz_piv_p3_eq : (blkEuclid128.drop 1307).take 13 = rrz_piv_p3 := b2_slice_eq 1307 13 (by decide) (by decide) rrz_piv_p3 (by decide +kernel)

/-! ## Section 5B.3: Conditional 128-Bit `z[j - pos] += g_val * q` (`rrz_z_upd_at`, `5658..5708`) -/

theorem rrz_eu_z_addr_eq (heap j pos : Nat) (hpos : pos ≤ j) :
    (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EUCLID_OFF) +
      ((BitVec.ofNat 64 j - BitVec.ofNat 64 pos) <<< 4) = w6EuZAddr heap (j - pos) 0 := by
  have hsub : BitVec.ofNat 64 j - BitVec.ofNat 64 pos = BitVec.ofNat 64 (j - pos) := by
    conv_lhs => rw [show j = (j - pos) + pos by omega]
    rw [BitVec.ofNat_add, add_sub_cancel_right]
  rw [hsub, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 4 = BitVec.ofNat 64 16 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold w6EuZAddr w6Addr; congr 1; omega

theorem rrz_eu_z_addr_hi (heap idx : Nat) :
    w6EuZAddr heap idx 0 + signExtend12 (BitVec.ofNat 12 8) = w6EuZAddr heap idx 1 := by
  rw [signExtend12_ofNat_small (by decide : 8 < 2048)]
  unfold w6EuZAddr w6Addr; rw [← BitVec.ofNat_add]; congr 1

theorem rrz_digit32_val_1 (d0 : Word) : Digit32.value [d0] = d0.toNat := by
  simp [Digit32.value]

theorem rrz_digit32_val_2 (d0 d1 : Word) :
    Digit32.value [d0, d1] = d0.toNat + d1.toNat * 2 ^ 32 := by
  simp [Digit32.value, Digit32.base]; ring

theorem rrz_digit32_val_3 (d0 d1 d2 : Word) :
    Digit32.value [d0, d1, d2] = (d0.toNat + d1.toNat * 2 ^ 32) + d2.toNat * 2 ^ 64 := by
  simp [Digit32.value, Digit32.base]; ring

theorem rrz_digit32_val_4 (d0 d1 d2 d3 : Word) :
    Digit32.value [d0, d1, d2, d3] = (d0.toNat + d1.toNat * 2 ^ 32) + (d2.toNat + d3.toNat * 2 ^ 32) * 2 ^ 64 := by
  simp [Digit32.value, Digit32.base]; ring

private theorem rrz_list_eq_1 {α : Type} (xs : List α) (h : xs.length = 1) :
    xs = [xs[0]'(by omega)] := by
  rcases xs with _ | ⟨a, _ | _⟩ <;> simp at h ⊢

private theorem rrz_list_eq_2 {α : Type} (xs : List α) (h : xs.length = 2) :
    xs = [xs[0]'(by omega), xs[1]'(by omega)] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at h ⊢

private theorem rrz_list_eq_3 {α : Type} (xs : List α) (h : xs.length = 3) :
    xs = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega)] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at h ⊢

private theorem rrz_list_eq_4 {α : Type} (xs : List α) (h : xs.length = 4) :
    xs = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h ⊢

/-- Decodes 1..4 32-bit limbs of `CellReduction64.quotient` (`5673 → 5685`) into `(x10 = lo64, x11 = hi64)`. -/
theorem rrz_decode_q128_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5673)
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hlen4 : Digit32Cell.usedLength s (CellReduction64.quotient.pointer (w6Heap cfg p k a b)) ≤ 4)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 (Digit32Cell.usedLength s (CellReduction64.quotient.pointer (w6Heap cfg p k a b))))
    (hx7 : s.getReg .x7 = CellReduction64.quotient.pointer (w6Heap cfg p k a b))
    (hx10 : s.getReg .x10 = s.getMem (CellReduction64.quotient.wordAddress (w6Heap cfg p k a b) 2))
    (hx11 : s.getReg .x11 = 0#64)
    (hx12 : s.getReg .x12 = 2#64) :
    let heap := w6Heap cfg p k a b
    let ws := Digit32Cell.words s (CellReduction64.quotient.pointer heap)
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5685 ∧
      t.mem = s.mem ∧
      (t.getReg .x11).toNat * 2 ^ 64 + (t.getReg .x10).toNat = Digit32.value ws ∧
      (∀ r, r = .x2 ∨ r = .x6 ∨ r = .x8 ∨ r = .x9 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      st ≤ 13 ∧ cy ≤ 13 := by
  intro heap ws
  let regs := some (w6ExtRegs cfg p k S a b)
  obtain ⟨hrw_q, _, _, _, ha3, ha4, ha5, hlen1, _, _, _, _, hws_len, hlimbs, _, _⟩ :=
    quot_cell_read_facts hs hkp hp hreal
  set len := Digit32Cell.usedLength s (CellReduction64.quotient.pointer heap)
  change len ≤ 4 at hlen4
  change 1 ≤ len at hlen1
  change s.getReg .x3 = BitVec.ofNat 64 len at hx3
  change ws.length = len at hws_len
  change ∀ (i : Nat) (hi : i < len), s.getMem (CellReduction64.quotient.wordAddress heap (i + 2)) = ws[i]'(by omega) ∧ (ws[i]'(by omega)).toNat < 2 ^ 32 at hlimbs
  have hlen_cases : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 := by omega
  rcases hlen_cases with hlv | hlv | hlv | hlv
  · -- len = 1
    have hws_len' : ws.length = 1 := hws_len.trans hlv
    have hx3' : s.getReg .x3 = BitVec.ofNat 64 1 := hx3.trans (congrArg (BitVec.ofNat 64) hlv)
    have hlim0 : s.getMem (CellReduction64.quotient.wordAddress heap 2) = ws[0]'(by omega) := (hlimbs 0 (by omega)).1
    have hdv : Digit32.value ws = (ws[0]'(by omega)).toNat := by
      conv_lhs => rw [rrz_list_eq_1 ws hws_len']
      exact rrz_digit32_val_1 _
    have c1 := w6_step_blt_lt (regions := regs) (target := 5685) (by decide) .x3 .x12 _
      (b2_code_at cfg 5673 1026 rfl (by decide) (by decide) _ rfl) s hpc
      (by rw [hx3', hx12]; decide) (by decide)
    refine ⟨s.setPC (pcAt 5685), 1, 1, c1, rfl, mem_setPC _ _, ?_, fun r _ => getReg_setPC _ _ _, by decide, by decide⟩
    rw [getReg_setPC, getReg_setPC, hx11, hx10, hlim0, hdv]; simp
  · -- len = 2
    have hws_len' : ws.length = 2 := hws_len.trans hlv
    have hx3' : s.getReg .x3 = BitVec.ofNat 64 2 := hx3.trans (congrArg (BitVec.ofNat 64) hlv)
    have hlim0 : s.getMem (CellReduction64.quotient.wordAddress heap 2) = ws[0]'(by omega) := (hlimbs 0 (by omega)).1
    have hdv : Digit32.value ws = (ws[0]'(by omega)).toNat + (ws[1]'(by omega)).toNat * 2 ^ 32 := by
      conv_lhs => rw [rrz_list_eq_2 ws hws_len']
      exact rrz_digit32_val_2 _ _
    have c1 := w6_step_blt_ge (regions := regs) (by decide) .x3 .x12 _
      (b2_code_at cfg 5673 1026 rfl (by decide) (by decide) _ rfl) s hpc (by rw [hx3', hx12]; decide)
    have c2 := w6_step_ld (regions := regs) (by decide) .x13 .x7 _
      (b2_code_at cfg 5674 1027 rfl (by decide) (by decide) _ rfl) (s.setPC (pcAt 5674)) rfl
      (addr := CellReduction64.quotient.wordAddress heap 3) (val := ws[1]'(by omega))
      (by rw [getReg_setPC, hx7]; exact ha3) (hrw_q 3 (by decide)) (by rw [getMem_setPC]; exact (hlimbs 1 (by omega)).1)
    let u1 := ((s.setPC (pcAt 5674)).setReg .x13 (ws[1]'(by omega))).setPC (pcAt 5675)
    have c3 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5675)
      rrz_q_l1 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1028 3 (by rw [b2_len]; decide) _ rrz_q_l1_eq) (by decide) u1 rfl
    obtain ⟨u2, hu2_def⟩ : ∃ u2 : State, u2 = (AluFast.execAluList u1 rrz_q_l1).setPC (pcAt 5678) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u1 rrz_q_l1).setPC (pcAt 5678)) _ _ at c3; rw [← hu2_def] at c3
    have hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 2 := by
      rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x3 (by decide)]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx3']
    have hu2_12 : u2.getReg .x12 = 3#64 := by
      rw [hu2_def]; simp only [rrz_q_l1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        getReg_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte]; decide
    have hu2_10 : u2.getReg .x10 = (ws[0]'(by omega)) ||| ((ws[1]'(by omega)) <<< 32) := by
      rw [hu2_def]; simp only [rrz_q_l1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 32).toNat = 32 from rfl]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx10]
      change s.getMem (CellReduction64.quotient.wordAddress heap 2) ||| (ws[1]'(by omega)) <<< 32 = _
      rw [hlim0]
    have hu2_11 : u2.getReg .x11 = 0#64 := by
      rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x11 (by decide)]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx11]
    have c4 := w6_step_blt_lt (regions := regs) (target := 5685) (by decide) .x3 .x12 _
      (b2_code_at cfg 5678 1031 rfl (by decide) (by decide) _ rfl) u2 (by rw [hu2_def, pc_setPC])
      (by rw [hu2_3, hu2_12]; decide) (by decide)
    have hcy_l1 : AluFast.aluCycles rrz_q_l1 = 3 := by decide
    refine ⟨u2.setPC (pcAt 5685), _, _, ((c1.trans c2).trans c3).trans c4, rfl,
      by rw [mem_setPC, hu2_def, mem_setPC, AluFast.mem_execAluList]; simp only [u1, mem_setPC, mem_setReg_eq],
      ?_, fun r hr => by
        rw [getReg_setPC, hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      by simp [rrz_q_l1], by rw [hcy_l1]; omega⟩
    rw [getReg_setPC, getReg_setPC, hu2_11, hu2_10, hdv,
      limb32_pair_or (hlimbs 0 (by omega)).2 (hlimbs 1 (by omega)).2]; simp
  · -- len = 3
    have hws_len' : ws.length = 3 := hws_len.trans hlv
    have hx3' : s.getReg .x3 = BitVec.ofNat 64 3 := hx3.trans (congrArg (BitVec.ofNat 64) hlv)
    have hlim0 : s.getMem (CellReduction64.quotient.wordAddress heap 2) = ws[0]'(by omega) := (hlimbs 0 (by omega)).1
    have hdv : Digit32.value ws = ((ws[0]'(by omega)).toNat + (ws[1]'(by omega)).toNat * 2 ^ 32) + (ws[2]'(by omega)).toNat * 2 ^ 64 := by
      conv_lhs => rw [rrz_list_eq_3 ws hws_len']
      exact rrz_digit32_val_3 _ _ _
    have c1 := w6_step_blt_ge (regions := regs) (by decide) .x3 .x12 _
      (b2_code_at cfg 5673 1026 rfl (by decide) (by decide) _ rfl) s hpc (by rw [hx3', hx12]; decide)
    have c2 := w6_step_ld (regions := regs) (by decide) .x13 .x7 _
      (b2_code_at cfg 5674 1027 rfl (by decide) (by decide) _ rfl) (s.setPC (pcAt 5674)) rfl
      (addr := CellReduction64.quotient.wordAddress heap 3) (val := ws[1]'(by omega))
      (by rw [getReg_setPC, hx7]; exact ha3) (hrw_q 3 (by decide)) (by rw [getMem_setPC]; exact (hlimbs 1 (by omega)).1)
    let u1 := ((s.setPC (pcAt 5674)).setReg .x13 (ws[1]'(by omega))).setPC (pcAt 5675)
    have c3 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5675)
      rrz_q_l1 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1028 3 (by rw [b2_len]; decide) _ rrz_q_l1_eq) (by decide) u1 rfl
    obtain ⟨u2, hu2_def⟩ : ∃ u2 : State, u2 = (AluFast.execAluList u1 rrz_q_l1).setPC (pcAt 5678) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u1 rrz_q_l1).setPC (pcAt 5678)) _ _ at c3; rw [← hu2_def] at c3
    have hu2_mem : u2.mem = s.mem := by rw [hu2_def, mem_setPC, AluFast.mem_execAluList]; simp only [u1, mem_setPC, mem_setReg_eq]
    have hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 3 := by
      rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x3 (by decide)]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx3']
    have hu2_7 : u2.getReg .x7 = CellReduction64.quotient.pointer heap := by
      rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x7 (by decide)]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx7, heap]
    have hu2_12 : u2.getReg .x12 = 3#64 := by
      rw [hu2_def]; simp only [rrz_q_l1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        getReg_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte]; decide
    have hu2_10 : u2.getReg .x10 = (ws[0]'(by omega)) ||| ((ws[1]'(by omega)) <<< 32) := by
      rw [hu2_def]; simp only [rrz_q_l1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 32).toNat = 32 from rfl]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx10]
      change s.getMem (CellReduction64.quotient.wordAddress heap 2) ||| (ws[1]'(by omega)) <<< 32 = _
      rw [hlim0]
    have c4 := w6_step_blt_ge (regions := regs) (by decide) .x3 .x12 _
      (b2_code_at cfg 5678 1031 rfl (by decide) (by decide) _ rfl) u2 (by rw [hu2_def, pc_setPC]) (by rw [hu2_3, hu2_12]; decide)
    have c5 := w6_step_ld (regions := regs) (by decide) .x11 .x7 _
      (b2_code_at cfg 5679 1032 rfl (by decide) (by decide) _ rfl) (u2.setPC (pcAt 5679)) rfl
      (addr := CellReduction64.quotient.wordAddress heap 4) (val := ws[2]'(by omega))
      (by rw [getReg_setPC, hu2_7]; exact ha4) (hrw_q 4 (by decide))
      (by rw [getMem_setPC, rrz_getMem_of_mem_eq hu2_mem]; exact (hlimbs 2 (by omega)).1)
    let u3 := ((u2.setPC (pcAt 5679)).setReg .x11 (ws[2]'(by omega))).setPC (pcAt 5680)
    have c6 := w6_step_addi (regions := regs) (by decide) .x12 .x0 _
      (b2_code_at cfg 5680 1033 rfl (by decide) (by decide) _ rfl) u3 rfl (val := 4#64) (by rw [getReg_x0]; decide)
    let u4 := (u3.setReg .x12 4#64).setPC (pcAt 5681)
    have c7 := w6_step_blt_lt (regions := regs) (target := 5685) (by decide) .x3 .x12 _
      (b2_code_at cfg 5681 1034 rfl (by decide) (by decide) _ rfl) u4 rfl
      (by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_3]; decide) (by decide)
    have hcy_l1 : AluFast.aluCycles rrz_q_l1 = 3 := by decide
    refine ⟨u4.setPC (pcAt 5685), _, _, (((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7, rfl,
      by simp only [u4, u3, mem_setPC, mem_setReg_eq, hu2_mem], ?_, fun r hr => by
        have hnu2 : u2.getReg r = s.getReg r := by
          rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hnu2],
      by simp [rrz_q_l1], by rw [hcy_l1]; omega⟩
    simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_10]
    rw [hdv, limb32_pair_or (hlimbs 0 (by omega)).2 (hlimbs 1 (by omega)).2]; ring
  · -- len = 4
    have hws_len' : ws.length = 4 := hws_len.trans hlv
    have hx3' : s.getReg .x3 = BitVec.ofNat 64 4 := hx3.trans (congrArg (BitVec.ofNat 64) hlv)
    have hlim0 : s.getMem (CellReduction64.quotient.wordAddress heap 2) = ws[0]'(by omega) := (hlimbs 0 (by omega)).1
    have hdv : Digit32.value ws =
        ((ws[0]'(by omega)).toNat + (ws[1]'(by omega)).toNat * 2 ^ 32) +
        ((ws[2]'(by omega)).toNat + (ws[3]'(by omega)).toNat * 2 ^ 32) * 2 ^ 64 := by
      conv_lhs => rw [rrz_list_eq_4 ws hws_len']
      exact rrz_digit32_val_4 _ _ _ _
    have c1 := w6_step_blt_ge (regions := regs) (by decide) .x3 .x12 _
      (b2_code_at cfg 5673 1026 rfl (by decide) (by decide) _ rfl) s hpc (by rw [hx3', hx12]; decide)
    have c2 := w6_step_ld (regions := regs) (by decide) .x13 .x7 _
      (b2_code_at cfg 5674 1027 rfl (by decide) (by decide) _ rfl) (s.setPC (pcAt 5674)) rfl
      (addr := CellReduction64.quotient.wordAddress heap 3) (val := ws[1]'(by omega))
      (by rw [getReg_setPC, hx7]; exact ha3) (hrw_q 3 (by decide)) (by rw [getMem_setPC]; exact (hlimbs 1 (by omega)).1)
    let u1 := ((s.setPC (pcAt 5674)).setReg .x13 (ws[1]'(by omega))).setPC (pcAt 5675)
    have c3 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5675)
      rrz_q_l1 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1028 3 (by rw [b2_len]; decide) _ rrz_q_l1_eq) (by decide) u1 rfl
    obtain ⟨u2, hu2_def⟩ : ∃ u2 : State, u2 = (AluFast.execAluList u1 rrz_q_l1).setPC (pcAt 5678) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u1 rrz_q_l1).setPC (pcAt 5678)) _ _ at c3; rw [← hu2_def] at c3
    have hu2_mem : u2.mem = s.mem := by rw [hu2_def, mem_setPC, AluFast.mem_execAluList]; simp only [u1, mem_setPC, mem_setReg_eq]
    have hu2_3 : u2.getReg .x3 = BitVec.ofNat 64 4 := by
      rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x3 (by decide)]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx3']
    have hu2_7 : u2.getReg .x7 = CellReduction64.quotient.pointer heap := by
      rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x7 (by decide)]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx7, heap]
    have hu2_12 : u2.getReg .x12 = 3#64 := by
      rw [hu2_def]; simp only [rrz_q_l1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        getReg_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte]; decide
    have hu2_10 : u2.getReg .x10 = (ws[0]'(by omega)) ||| ((ws[1]'(by omega)) <<< 32) := by
      rw [hu2_def]; simp only [rrz_q_l1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 32).toNat = 32 from rfl]
      simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx10]
      change s.getMem (CellReduction64.quotient.wordAddress heap 2) ||| (ws[1]'(by omega)) <<< 32 = _
      rw [hlim0]
    have c4 := w6_step_blt_ge (regions := regs) (by decide) .x3 .x12 _
      (b2_code_at cfg 5678 1031 rfl (by decide) (by decide) _ rfl) u2 (by rw [hu2_def, pc_setPC]) (by rw [hu2_3, hu2_12]; decide)
    have c5 := w6_step_ld (regions := regs) (by decide) .x11 .x7 _
      (b2_code_at cfg 5679 1032 rfl (by decide) (by decide) _ rfl) (u2.setPC (pcAt 5679)) rfl
      (addr := CellReduction64.quotient.wordAddress heap 4) (val := ws[2]'(by omega))
      (by rw [getReg_setPC, hu2_7]; exact ha4) (hrw_q 4 (by decide))
      (by rw [getMem_setPC, rrz_getMem_of_mem_eq hu2_mem]; exact (hlimbs 2 (by omega)).1)
    let u3 := ((u2.setPC (pcAt 5679)).setReg .x11 (ws[2]'(by omega))).setPC (pcAt 5680)
    have c6 := w6_step_addi (regions := regs) (by decide) .x12 .x0 _
      (b2_code_at cfg 5680 1033 rfl (by decide) (by decide) _ rfl) u3 rfl (val := 4#64) (by rw [getReg_x0]; decide)
    let u4 := (u3.setReg .x12 4#64).setPC (pcAt 5681)
    have c7 := w6_step_blt_ge (regions := regs) (by decide) .x3 .x12 _
      (b2_code_at cfg 5681 1034 rfl (by decide) (by decide) _ rfl) u4 rfl
      (by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_3]; decide)
    have c8 := w6_step_ld (regions := regs) (by decide) .x13 .x7 _
      (b2_code_at cfg 5682 1035 rfl (by decide) (by decide) _ rfl) (u4.setPC (pcAt 5682)) rfl
      (addr := CellReduction64.quotient.wordAddress heap 5) (val := ws[3]'(by omega))
      (by simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_7]; exact ha5) (hrw_q 5 (by decide))
      (by simp only [u4, u3, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hu2_mem]; exact (hlimbs 3 (by omega)).1)
    let u5 := ((u4.setPC (pcAt 5682)).setReg .x13 (ws[3]'(by omega))).setPC (pcAt 5683)
    have c9 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5683)
      rrz_q_l3 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1036 2 (by rw [b2_len]; decide) _ rrz_q_l3_eq) (by decide) u5 rfl
    obtain ⟨u6, hu6_def⟩ : ∃ u6 : State, u6 = (AluFast.execAluList u5 rrz_q_l3).setPC (pcAt 5685) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u5 rrz_q_l3).setPC (pcAt 5685)) _ _ at c9; rw [← hu6_def] at c9
    have hu6_10 : u6.getReg .x10 = (ws[0]'(by omega)) ||| ((ws[1]'(by omega)) <<< 32) := by
      rw [hu6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x10 (by decide)]
      simp only [u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_10]
    have hu6_11 : u6.getReg .x11 = (ws[2]'(by omega)) ||| ((ws[3]'(by omega)) <<< 32) := by
      rw [hu6_def]; simp only [rrz_q_l3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 32).toNat = 32 from rfl]
      simp only [u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hcy_l1 : AluFast.aluCycles rrz_q_l1 = 3 := by decide
    have hcy_l3 : AluFast.aluCycles rrz_q_l3 = 2 := by decide
    refine ⟨u6, _, _, (((((((c1.trans c2).trans c3).trans c4).trans c5).trans c6).trans c7).trans c8).trans c9,
      by rw [hu6_def, pc_setPC],
      by rw [hu6_def, mem_setPC, AluFast.mem_execAluList]; simp only [u5, u4, u3, mem_setPC, mem_setReg_eq, hu2_mem],
      ?_, fun r hr => by
        rw [hu6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
        have hnu2 : u2.getReg r = s.getReg r := by
          rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp only [u5, u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hnu2],
      by simp [rrz_q_l1, rrz_q_l3], by rw [hcy_l1, hcy_l3]; omega⟩
    rw [hu6_10, hu6_11, hdv,
      limb32_pair_or (hlimbs 0 (by omega)).2 (hlimbs 1 (by omega)).2,
      limb32_pair_or (hlimbs 2 (by omega)).2 (hlimbs 3 (by omega)).2]; ring

/-- `rrz_z_upd_at` (`5658 → 5708`): if `g_val ≠ 0 ∧ pos ≤ j`, updates `z[j - pos] += g_val * q` in exact 128-bit arithmetic. -/
theorem rrz_z_upd_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (pos j g_val : Nat) (hpos : pos < 1024) (hj : j < 1024) (hg_lt : g_val < 2 ^ 63)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5658)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hx7 : s.getReg .x7 = CellReduction64.quotient.pointer (w6Heap cfg p k a b))
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 (Digit32Cell.usedLength s (CellReduction64.quotient.pointer (w6Heap cfg p k a b))))
    (hx5 : s.getReg .x5 = s.getMem (CellReduction64.quotient.wordAddress (w6Heap cfg p k a b) 2))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hPos : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_CUR_POS) = BitVec.ofNat 64 pos)
    (hJ : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_J) = BitVec.ofNat 64 j)
    (hG : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_GVAL) = BitVec.ofNat 64 g_val)
    (hSafe : g_val ≠ 0 → pos ≤ j →
      j - pos < 192 ∧
      |vals CellReduction64.quotient| < 2 ^ 126 ∧
      |vals CellReduction64.quotient * (g_val : Int)| < 2 ^ 127 ∧
      |readEuZ128 s (w6Heap cfg p k a b) (j - pos) + (g_val : Int) * vals CellReduction64.quotient| < 2 ^ 127) :
    let heap := w6Heap cfg p k a b
    let q := vals CellReduction64.quotient
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5708 ∧
      Realizes t heap vals ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ idx < 192, readEuZ128 t heap idx =
        if g_val ≠ 0 ∧ pos ≤ j ∧ idx = j - pos then readEuZ128 s heap idx + (g_val : Int) * q
        else readEuZ128 s heap idx) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES →
        (g_val ≠ 0 ∧ pos ≤ j → off ≠ W6_EUCLID_OFF + (j - pos) * 16 ∧ off ≠ W6_EUCLID_OFF + (j - pos) * 16 + 8) →
        t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 60 ∧ cy ≤ 70 := by
  intro heap q
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have cG := w6_eu_ld_es hs hkp hp 5658 ES_GVAL .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (b2_code_at cfg 5658 1011 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5659 1012 rfl (by decide) (by decide) _ rfl)
    (b2_code_at cfg 5660 1013 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5661 1014 rfl (by decide) (by decide) _ rfl)
    s hpc hx28 (BitVec.ofNat 64 g_val) hG
  let u1 := (s.setReg .x8 (BitVec.ofNat 64 g_val)).setPC (pcAt 5662)
  by_cases hg0 : g_val = 0
  · have cBr := w6_step_beq_eq (regions := regs) (target := 5708) (by decide) .x8 .x0 _
      (b2_code_at cfg 5662 1015 rfl (by decide) (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0, hg0]) (by decide)
    refine ⟨u1.setPC (pcAt 5708), 5, 5, cG.trans cBr, rfl,
      realizes_of_memory hreal (by simp only [u1, mem_setPC, mem_setReg_eq]),
      fun slot _ => by simp only [u1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl|rfl|rfl <;> simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun idx _ => by rw [if_neg (by omega)]; unfold readEuZ128; simp only [u1, getMem_setPC, getMem_setReg],
      fun off _ _ => by simp only [u1, getMem_setPC, getMem_setReg], by decide, by decide⟩
  · have hg_bv_ne : BitVec.ofNat 64 g_val ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
    have cBr1 := w6_step_beq_ne (regions := regs) (by decide) .x8 .x0 _
      (b2_code_at cfg 5662 1015 rfl (by decide) (by decide) _ rfl) u1 rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact hg_bv_ne)
    have cJ := w6_eu_ld_es hs hkp hp 5663 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5663 1016 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5664 1017 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5665 1018 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5666 1019 rfl (by decide) (by decide) _ rfl)
      (u1.setPC (pcAt 5663)) rfl
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 j) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hJ)
    let u2 := ((u1.setPC (pcAt 5663)).setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 5667)
    have cPos := w6_step_ld (regions := regs) (by decide) .x9 .x28 _
      (b2_code_at cfg 5667 1020 rfl (by decide) (by decide) _ rfl) u2 rfl
      (addr := w6CtrlAddr heap CTRL_CUR_POS) (val := BitVec.ofNat 64 pos)
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]; exact w6_ctrl_addr_eq heap CTRL_CUR_POS (by decide))
      (hs.w6_rw hkp hp (off := CTRL_CUR_POS * 8) (by decide) (by decide))
      (by simp only [u2, u1, getMem_setPC, getMem_setReg]; exact hPos)
    let u3 := (u2.setReg .x9 (BitVec.ofNat 64 pos)).setPC (pcAt 5668)
    by_cases hjp : j < pos
    · have cBr2 := w6_step_blt_lt (regions := regs) (target := 5708) (by decide) .x2 .x9 _
        (b2_code_at cfg 5668 1021 rfl (by decide) (by decide) _ rfl) u3 rfl
        (by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_true hjp) (by decide)
      refine ⟨u3.setPC (pcAt 5708), 11, 11, (((cG.trans cBr1).trans cJ).trans cPos).trans cBr2, rfl,
        realizes_of_memory hreal (by simp only [u3, u2, u1, mem_setPC, mem_setReg_eq]),
        fun slot _ => by simp only [u3, u2, u1, getMem_setPC, getMem_setReg],
        fun r hr => by rcases hr with rfl|rfl|rfl <;> simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        fun idx _ => by rw [if_neg (by omega)]; unfold readEuZ128; simp only [u3, u2, u1, getMem_setPC, getMem_setReg],
        fun off _ _ => by simp only [u3, u2, u1, getMem_setPC, getMem_setReg], by decide, by decide⟩
    · have hpos_le : pos ≤ j := by omega
      obtain ⟨hidx_lt, hq126, hqg127, hz127⟩ := hSafe hg0 hpos_le
      have cBr2 := w6_step_blt_ge (regions := regs) (by decide) .x2 .x9 _
        (b2_code_at cfg 5668 1021 rfl (by decide) (by decide) _ rfl) u3 rfl
        (by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_false hjp)
      obtain ⟨hrw_q, _, ha1, _, _, _, _, _, _, _, hsgnBit, hsgn_iff, _, _, _, hq_val⟩ :=
        quot_cell_read_facts hs hkp hp hreal
      have hlen4 : Digit32Cell.usedLength s (CellReduction64.quotient.pointer heap) ≤ 4 :=
        eu_usedLength_le_of_abs hreal (by change 0 < 1; decide) (by decide) (lt_trans hq126 (by decide))
      have cSgn := w6_step_ld (regions := regs) (by decide) .x6 .x7 _
        (b2_code_at cfg 5669 1022 rfl (by decide) (by decide) _ rfl) (u3.setPC (pcAt 5669)) rfl
        (addr := CellReduction64.quotient.wordAddress heap 1)
        (val := s.getMem (CellReduction64.quotient.wordAddress heap 1))
        (by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx7]; exact ha1)
        (hrw_q 1 (by decide)) (by simp only [u3, u2, u1, getMem_setPC, getMem_setReg])
      let u4 := ((u3.setPC (pcAt 5669)).setReg .x6 (s.getMem (CellReduction64.quotient.wordAddress heap 1))).setPC (pcAt 5670)
      have cInit := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5670)
        rrz_q_init (by decide) (AluFast.w6_code_slice_euclid128 cfg 1023 3 (by rw [b2_len]; decide) _ rrz_q_init_eq) (by decide) u4 rfl
      obtain ⟨u5, hu5_def⟩ : ∃ u5 : State, u5 = (AluFast.execAluList u4 rrz_q_init).setPC (pcAt 5673) := ⟨_, rfl⟩
      change Cps _ _ _ ((AluFast.execAluList u4 rrz_q_init).setPC (pcAt 5673)) _ _ at cInit; rw [← hu5_def] at cInit
      have hu5_mem : u5.mem = s.mem := by rw [hu5_def, mem_setPC, AluFast.mem_execAluList]; simp only [u4, u3, u2, u1, mem_setPC, mem_setReg_eq]
      have hu5_real : Realizes u5 heap vals := realizes_of_memory hreal hu5_mem
      have hu5_len_eq : Digit32Cell.usedLength u5 (CellReduction64.quotient.pointer heap) =
          Digit32Cell.usedLength s (CellReduction64.quotient.pointer heap) := by
        unfold Digit32Cell.usedLength; exact congrArg BitVec.toNat (rrz_getMem_of_mem_eq hu5_mem _)
      have hu5_keep : ∀ r, r = .x2 ∨ r = .x3 ∨ r = .x6 ∨ r = .x7 ∨ r = .x8 ∨ r = .x9 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 →
          u5.getReg r = u4.getReg r := fun r hr => by
        rw [hu5_def, getReg_setPC]
        exact AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
      obtain ⟨u6, stD, cyD, cDec, hu6_pc, hu6_mem, hu6_val, hu6_keep, hstD, hcyD⟩ :=
        rrz_decode_q128_at hs hkp hp u5 vals (by rw [hu5_def, pc_setPC]) hu5_real (by rw [hu5_len_eq]; exact hlen4)
          (by rw [hu5_keep .x3 (by decide), hu5_len_eq]; simp only [u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx3, heap])
          (by rw [hu5_keep .x7 (by decide)]; simp only [u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx7, heap])
          (by rw [rrz_getMem_of_mem_eq hu5_mem, hu5_def]
              simp only [rrz_q_init, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
                reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048), BitVec.add_zero]
              simp only [u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx5])
          (by rw [hu5_def]; simp only [rrz_q_init, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
                getReg_x0, reduceCtorEq, ↓reduceIte]; decide)
          (by rw [hu5_def]; simp only [rrz_q_init, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
                getReg_x0, reduceCtorEq, ↓reduceIte]; decide)
      have hws_eq : Digit32Cell.words u5 (CellReduction64.quotient.pointer heap) =
          Digit32Cell.words s (CellReduction64.quotient.pointer heap) := by
        unfold Digit32Cell.words Digit32Cell.usedLength
        have h1 : ∀ (a : Word) (n : Nat), u5.readWords a n = s.readWords a n := by
          intro a n; induction n generalizing a with
          | zero => rfl
          | succ n ih => simp only [MachineState.readWords, rrz_getMem_of_mem_eq hu5_mem, ih]
        rw [rrz_getMem_of_mem_eq hu5_mem, h1]
      rw [hws_eq] at hu6_val
      have hmag_lt : (Digit32.value (Digit32Cell.words s (CellReduction64.quotient.pointer heap)) : Int) < 2 ^ 126 := by
        have := abs_lt.mp hq126; dsimp only [heap]; rw [hq_val] at this; split_ifs at this <;> omega
      have hs128_mag : AluFast.s128 (u6.getReg .x11) (u6.getReg .x10) =
          (Digit32.value (Digit32Cell.words s (CellReduction64.quotient.pointer heap)) : Int) := by
        apply s128_eq_of_mod (by omega)
        have hcast : ((u6.getReg .x11).toNat : Int) * 2 ^ 64 + ((u6.getReg .x10).toNat : Int) =
            (Digit32.value (Digit32Cell.words s (CellReduction64.quotient.pointer heap)) : Int) := by exact_mod_cast hu6_val
        rw [hcast, sub_self, Int.zero_emod]
      have hu6_6 : u6.getReg .x6 = s.getMem (CellReduction64.quotient.wordAddress heap 1) := by
        rw [hu6_keep .x6 (Or.inr (Or.inl rfl)), hu5_keep .x6 (by decide)]
        simp only [u4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hu6_other : u6.getReg .x2 = BitVec.ofNat 64 j ∧ u6.getReg .x8 = BitVec.ofNat 64 g_val ∧
          u6.getReg .x9 = BitVec.ofNat 64 pos ∧ u6.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
          u6.getReg .x29 = BitVec.ofNat 64 heap ∧ u6.getReg .x30 = s.getReg .x30 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hu6_keep .x2 (by decide), hu5_keep .x2 (by decide)]; simp only [u4, u3, u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · rw [hu6_keep .x8 (by decide), hu5_keep .x8 (by decide)]; simp only [u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · rw [hu6_keep .x9 (by decide), hu5_keep .x9 (by decide)]; simp only [u4, u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · rw [hu6_keep .x28 (by decide), hu5_keep .x28 (by decide)]; simp only [u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]
        · rw [hu6_keep .x29 (by decide), hu5_keep .x29 (by decide)]; simp only [u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]
        · rw [hu6_keep .x30 (by decide), hu5_keep .x30 (by decide)]; simp only [u4, u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      -- Sign apply (5685..5690)
      have hSgn : ∃ u7 stS cyS,
          Cps (w6Image cfg) regs u6 u7 stS cyS ∧ u7.pc = pcAt 5690 ∧ u7.mem = s.mem ∧
          AluFast.s128 (u7.getReg .x11) (u7.getReg .x10) = q ∧
          (∀ r, r = .x2 ∨ r = .x8 ∨ r = .x9 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → u7.getReg r = u6.getReg r) ∧
          stS ≤ 5 ∧ cyS ≤ 5 := by
        rcases hsgnBit with hs0 | hs1
        · have hsf : Digit32Cell.sign s (CellReduction64.quotient.pointer heap) = false := hsgn_iff.mpr hs0
          have cS := w6_step_beq_eq (regions := regs) (target := 5690) (by decide) .x6 .x0 _
            (b2_code_at cfg 5685 1038 rfl (by decide) (by decide) _ rfl) u6 hu6_pc
            (by rw [hu6_6, hs0, getReg_x0]) (by decide)
          refine ⟨u6.setPC (pcAt 5690), 1, 1, cS, rfl, by rw [mem_setPC, hu6_mem, hu5_mem],
            by rw [getReg_setPC, getReg_setPC, hs128_mag]; dsimp only [q, heap]; rw [hq_val, hsf]; rfl,
            fun r _ => getReg_setPC _ _ _, by decide, by decide⟩
        · have hst : Digit32Cell.sign s (CellReduction64.quotient.pointer heap) = true := by
            cases hsb : Digit32Cell.sign s (CellReduction64.quotient.pointer heap)
            · exfalso; have := hsgn_iff.mp hsb; rw [hs1] at this; exact absurd this (by decide)
            · rfl
          have cS := w6_step_beq_ne (regions := regs) (by decide) .x6 .x0 _
            (b2_code_at cfg 5685 1038 rfl (by decide) (by decide) _ rfl) u6 hu6_pc
            (by rw [hu6_6, hs1, getReg_x0]; decide)
          have cNeg := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5686)
            rrz_q_neg (by decide) (AluFast.w6_code_slice_euclid128 cfg 1039 4 (by rw [b2_len]; decide) _ rrz_q_neg_eq) (by decide)
            (u6.setPC (pcAt 5686)) rfl
          obtain ⟨u7, hu7_def⟩ : ∃ u7 : State, u7 = (AluFast.execAluList (u6.setPC (pcAt 5686)) rrz_q_neg).setPC (pcAt 5690) := ⟨_, rfl⟩
          change Cps _ _ _ ((AluFast.execAluList (u6.setPC (pcAt 5686)) rrz_q_neg).setPC (pcAt 5690)) _ _ at cNeg
          rw [← hu7_def] at cNeg
          have hu7_10 : u7.getReg .x10 = 0#64 - u6.getReg .x10 := by
            rw [hu7_def]; simp only [rrz_q_neg, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
              getReg_x0, reduceCtorEq, ↓reduceIte]
          have hu7_11 : u7.getReg .x11 = (0#64 - u6.getReg .x11) - (if BitVec.ult 0#64 (u6.getReg .x10) then 1#64 else 0#64) := by
            rw [hu7_def]; simp only [rrz_q_neg, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
              getReg_x0, reduceCtorEq, ↓reduceIte]
          have hcy_neg : AluFast.aluCycles rrz_q_neg = 4 := by decide
          refine ⟨u7, _, _, cS.trans cNeg, by rw [hu7_def, pc_setPC],
            by rw [hu7_def, mem_setPC, AluFast.mem_execAluList, mem_setPC, hu6_mem, hu5_mem],
            ?_, fun r hr => by
              rw [hu7_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> decide), getReg_setPC],
            by simp [rrz_q_neg], by simp [hcy_neg]⟩
          rw [hu7_11, hu7_10, s128_neg_exact (by rw [hs128_mag]; exact abs_lt.mpr ⟨by omega, by omega⟩), hs128_mag]; dsimp only [q, heap]; rw [hq_val, hst]; rfl
      obtain ⟨u7, stS, cyS, cSgnAll, hu7_pc, hu7_mem, hu7_s128, hu7_keep, hstS, hcyS⟩ := hSgn
      -- Multiply q * g_val + compute z address (5690..5699)
      have cMul := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5690)
        rrz_q_mul_addr (by decide) (AluFast.w6_code_slice_euclid128 cfg 1043 10 (by rw [b2_len]; decide) _ rrz_q_mul_addr_eq) (by decide) u7 hu7_pc
      obtain ⟨u8, hu8_def⟩ : ∃ u8 : State, u8 = (AluFast.execAluList u7 rrz_q_mul_addr).setPC (pcAt 5700) := ⟨_, rfl⟩
      change Cps _ _ _ ((AluFast.execAluList u7 rrz_q_mul_addr).setPC (pcAt 5700)) _ _ at cMul; rw [← hu8_def] at cMul
      have hu8_mem : u8.mem = s.mem := by rw [hu8_def, mem_setPC, AluFast.mem_execAluList, hu7_mem]
      have hu7_2 : u7.getReg .x2 = BitVec.ofNat 64 j := (hu7_keep .x2 (by decide)).trans hu6_other.1
      have hu7_8 : u7.getReg .x8 = BitVec.ofNat 64 g_val := (hu7_keep .x8 (by decide)).trans hu6_other.2.1
      have hu7_9 : u7.getReg .x9 = BitVec.ofNat 64 pos := (hu7_keep .x9 (by decide)).trans hu6_other.2.2.1
      have hu7_28 : u7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hu7_keep .x28 (by decide)).trans hu6_other.2.2.2.1
      have hu8_12 : u8.getReg .x12 = u7.getReg .x10 * BitVec.ofNat 64 g_val := by
        rw [hu8_def]; simp only [rrz_q_mul_addr, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
          reduceCtorEq, ↓reduceIte, hu7_8]
      have hu8_13 : u8.getReg .x13 = rv64_mulhu (u7.getReg .x10) (BitVec.ofNat 64 g_val) + u7.getReg .x11 * BitVec.ofNat 64 g_val := by
        rw [hu8_def]; simp only [rrz_q_mul_addr, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
          reduceCtorEq, ↓reduceIte, hu7_8]
      have hu8_15 : u8.getReg .x15 = w6EuZAddr heap (j - pos) 0 := by
        rw [hu8_def]; simp only [rrz_q_mul_addr, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
          reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 4).toNat = 4 from rfl, w6_euclid_off_const, hu7_2, hu7_9, hu7_28]
        exact rrz_eu_z_addr_eq heap j pos hpos_le
      have hu8_prod : AluFast.s128 (u8.getReg .x13) (u8.getReg .x12) = (g_val : Int) * q := by
        rw [hu8_13, hu8_12]
        have hg_tn : (BitVec.ofNat 64 g_val).toNat = g_val := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [s128_mul_pos64_exact (by omega) (by rw [hu7_s128, hg_tn]; exact hqg127), hu7_s128, hg_tn, mul_comm]
      -- Load z, add 128-bit, store z (5700..5708)
      have hrw_z0 : ReadWrite (w6Image cfg) regs (w6EuZAddr heap (j - pos) 0) :=
        hs.w6_rw hkp hp (rrz_eu_z_ok hidx_lt (by decide : 0 < 2)).1 (rrz_eu_z_ok hidx_lt (by decide : 0 < 2)).2
      have hrw_z1 : ReadWrite (w6Image cfg) regs (w6EuZAddr heap (j - pos) 1) :=
        hs.w6_rw hkp hp (rrz_eu_z_ok hidx_lt (by decide : 1 < 2)).1 (rrz_eu_z_ok hidx_lt (by decide : 1 < 2)).2
      set zlo := s.getMem (w6EuZAddr heap (j - pos) 0)
      set zhi := s.getMem (w6EuZAddr heap (j - pos) 1)
      have cLz0 := w6_step_ld (regions := regs) (by decide) .x16 .x15 _
        (b2_code_at cfg 5700 1053 rfl (by decide) (by decide) _ rfl) u8 (by rw [hu8_def, pc_setPC])
        (addr := w6EuZAddr heap (j - pos) 0) (val := zlo)
        (by rw [hu8_15, signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
        hrw_z0 (rrz_getMem_of_mem_eq hu8_mem _)
      let u9 := (u8.setReg .x16 zlo).setPC (pcAt 5701)
      have cLz1 := w6_step_ld (regions := regs) (by decide) .x17 .x15 _
        (b2_code_at cfg 5701 1054 rfl (by decide) (by decide) _ rfl) u9 rfl
        (addr := w6EuZAddr heap (j - pos) 1) (val := zhi)
        (by simp only [u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu8_15]; exact rrz_eu_z_addr_hi heap (j - pos))
        hrw_z1 (by simp only [u9, getMem_setPC, getMem_setReg, rrz_getMem_of_mem_eq hu8_mem]; rfl)
      let u10 := (u9.setReg .x17 zhi).setPC (pcAt 5702)
      have cAdd := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5702)
        rrz_q_add (by decide) (AluFast.w6_code_slice_euclid128 cfg 1055 4 (by rw [b2_len]; decide) _ rrz_q_add_eq) (by decide) u10 rfl
      obtain ⟨u11, hu11_def⟩ : ∃ u11 : State, u11 = (AluFast.execAluList u10 rrz_q_add).setPC (pcAt 5706) := ⟨_, rfl⟩
      change Cps _ _ _ ((AluFast.execAluList u10 rrz_q_add).setPC (pcAt 5706)) _ _ at cAdd; rw [← hu11_def] at cAdd
      have hu11_mem : u11.mem = s.mem := by rw [hu11_def, mem_setPC, AluFast.mem_execAluList]; simp only [u10, u9, mem_setPC, mem_setReg_eq, hu8_mem]
      have hu11_15 : u11.getReg .x15 = w6EuZAddr heap (j - pos) 0 := by
        rw [hu11_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x15 (by decide)]
        simp only [u10, u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu8_15]
      have hu11_16 : u11.getReg .x16 = zlo + u8.getReg .x12 := by
        rw [hu11_def]; simp only [rrz_q_add, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
          reduceCtorEq, ↓reduceIte]
        simp only [u10, u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hu11_17 : u11.getReg .x17 = (zhi + u8.getReg .x13) + (if BitVec.ult (zlo + u8.getReg .x12) (u8.getReg .x12) then 1#64 else 0#64) := by
        rw [hu11_def]; simp only [rrz_q_add, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
          reduceCtorEq, ↓reduceIte]
        simp only [u10, u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      have hu11_sum : AluFast.s128 (u11.getReg .x17) (u11.getReg .x16) = readEuZ128 s heap (j - pos) + (g_val : Int) * q := by
        rw [hu11_17, hu11_16, s128_add_exact (by rw [hu8_prod]; exact hz127), hu8_prod]; rfl
      have cSz0 := w6_step_sd (regions := regs) (by decide) .x15 .x16 _
        (b2_code_at cfg 5706 1059 rfl (by decide) (by decide) _ rfl) u11 (by rw [hu11_def, pc_setPC])
        (addr := w6EuZAddr heap (j - pos) 0) (val := u11.getReg .x16)
        (by rw [hu11_15, signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]) hrw_z0 rfl
      let u12 := (u11.setMem (w6EuZAddr heap (j - pos) 0) (u11.getReg .x16)).setPC (pcAt 5707)
      have cSz1 := w6_step_sd (regions := regs) (by decide) .x15 .x17 _
        (b2_code_at cfg 5707 1060 rfl (by decide) (by decide) _ rfl) u12 rfl
        (addr := w6EuZAddr heap (j - pos) 1) (val := u11.getReg .x17)
        (by simp only [u12, getReg_setPC, getReg_setMem, hu11_15]; exact rrz_eu_z_addr_hi heap (j - pos)) hrw_z1
        (by simp only [u12, getReg_setPC, getReg_setMem])
      let uFin := (u12.setMem (w6EuZAddr heap (j - pos) 1) (u11.getReg .x17)).setPC (pcAt 5708)
      have hok_j0 := (rrz_eu_z_ok hidx_lt (by decide : 0 < 2)).1
      have hok_j1 := (rrz_eu_z_ok hidx_lt (by decide : 1 < 2)).1
      have hne_01 : w6EuZAddr heap (j - pos) 0 ≠ w6EuZAddr heap (j - pos) 1 :=
        w6Addr_ne_of_ne hsp hok_j0 hok_j1 (by omega)
      have hreal_u12 : Realizes u12 heap vals := by
        have hr1 : Realizes (u11.setMem (w6Addr heap (W6_EUCLID_OFF + (j - pos) * 16 + 0 * 8)) (u11.getReg .x16)) heap vals :=
          realizes_of_setMem_w6Addr hsp hok_j0 (realizes_of_memory hreal hu11_mem)
        exact realizes_of_memory hr1 (by simp only [u12, mem_setPC, w6EuZAddr])
      have hreal_uFin : Realizes uFin heap vals := by
        have hr2 : Realizes (u12.setMem (w6Addr heap (W6_EUCLID_OFF + (j - pos) * 16 + 1 * 8)) (u11.getReg .x17)) heap vals :=
          realizes_of_setMem_w6Addr hsp hok_j1 hreal_u12
        exact realizes_of_memory hr2 (by simp only [uFin, mem_setPC, w6EuZAddr])
      have hcy_init : AluFast.aluCycles rrz_q_init = 3 := by decide
      have hcy_mul : AluFast.aluCycles rrz_q_mul_addr = 13 := by decide
      have hcy_add : AluFast.aluCycles rrz_q_add = 4 := by decide
      refine ⟨uFin, _, _, ((((((((((((cG.trans cBr1).trans cJ).trans cPos).trans cBr2).trans cSgn).trans cInit).trans cDec).trans cSgnAll).trans cMul).trans cLz0).trans cLz1).trans cAdd).trans (cSz0.trans cSz1),
        rfl,
        hreal_uFin,
        fun slot hsl => by
          have hne_s1 : slotAddress heap slot ≠ w6EuZAddr heap (j - pos) 1 := w6Addr_ne_slot hsp hok_j1 hsl
          have hne_s0 : slotAddress heap slot ≠ w6EuZAddr heap (j - pos) 0 := w6Addr_ne_slot hsp hok_j0 hsl
          simp only [uFin, u12, getMem_setPC]
          rw [getMem_setMem_ne _ _ _ _ hne_s1, getMem_setPC, getMem_setMem_ne _ _ _ _ hne_s0,
            rrz_getMem_of_mem_eq hu11_mem],
        fun r hr => by
          simp only [uFin, u12, getReg_setPC, getReg_setMem]
          rw [hu11_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
          have hu8_r : u8.getReg r = u7.getReg r := by
            rw [hu8_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)]
          have h10_r : u10.getReg r = u8.getReg r := by
            rcases hr with rfl|rfl|rfl <;> simp only [u10, u9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
          rw [h10_r, hu8_r, hu7_keep r (by rcases hr with rfl|rfl|rfl <;> decide)]
          rcases hr with rfl|rfl|rfl
          · exact hu6_other.2.2.2.1.trans hx28.symm
          · exact hu6_other.2.2.2.2.1.trans hx29.symm
          · exact hu6_other.2.2.2.2.2,
        fun idx hidx => by
          by_cases heq : idx = j - pos
          · subst heq
            rw [if_pos ⟨hg0, hpos_le, rfl⟩]; unfold readEuZ128
            simp only [uFin, u12, getMem_setPC, MachineState.getMem_setMem_eq]
            rw [getMem_setMem_ne _ _ _ _ hne_01, getMem_setPC, MachineState.getMem_setMem_eq]
            exact hu11_sum
          · rw [if_neg (by omega)]; unfold readEuZ128
            have hok_i0 := (rrz_eu_z_ok hidx (by decide : 0 < 2)).1
            have hok_i1 := (rrz_eu_z_ok hidx (by decide : 1 < 2)).1
            have hn00 : w6EuZAddr heap idx 0 ≠ w6EuZAddr heap (j - pos) 0 :=
              w6Addr_ne_of_ne hsp hok_i0 hok_j0 (by omega)
            have hn01 : w6EuZAddr heap idx 0 ≠ w6EuZAddr heap (j - pos) 1 :=
              w6Addr_ne_of_ne hsp hok_i0 hok_j1 (by omega)
            have hn10 : w6EuZAddr heap idx 1 ≠ w6EuZAddr heap (j - pos) 0 :=
              w6Addr_ne_of_ne hsp hok_i1 hok_j0 (by omega)
            have hn11 : w6EuZAddr heap idx 1 ≠ w6EuZAddr heap (j - pos) 1 :=
              w6Addr_ne_of_ne hsp hok_i1 hok_j1 (by omega)
            simp only [uFin, u12, getMem_setPC]
            rw [getMem_setMem_ne _ _ _ _ hn11, getMem_setPC, getMem_setMem_ne _ _ _ _ hn10,
              getMem_setMem_ne _ _ _ _ hn01, getMem_setPC, getMem_setMem_ne _ _ _ _ hn00,
              rrz_getMem_of_mem_eq hu11_mem, rrz_getMem_of_mem_eq hu11_mem]
        ,
        fun off hoff hne => by
          obtain ⟨hne0, hne1⟩ := hne ⟨hg0, hpos_le⟩
          have hn1 : w6Addr heap off ≠ w6EuZAddr heap (j - pos) 1 := w6Addr_ne_of_ne hsp hoff hok_j1 (by omega)
          have hn0 : w6Addr heap off ≠ w6EuZAddr heap (j - pos) 0 := w6Addr_ne_of_ne hsp hoff hok_j0 (by omega)
          simp only [uFin, u12, getMem_setPC]
          rw [getMem_setMem_ne _ _ _ _ hn1, getMem_setPC, getMem_setMem_ne _ _ _ _ hn0,
            rrz_getMem_of_mem_eq hu11_mem],
        by simp [rrz_q_init, rrz_q_mul_addr, rrz_q_add]; omega,
        by rw [hcy_init, hcy_mul, hcy_add]; omega⟩


/-! ## Section 5B.4: Row Update Loops (`rrz_ub_loop`, `rrz_un_loop`, `rrz_upd_piv`) -/

theorem rrz_ub_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (j n c : Nat) (hj : j < 1024) (hn : n ≤ 1024) (hc : c ≤ n)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5712)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hJ : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_J) = BitVec.ofNat 64 j)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 c)
    (hq_bd : |vals CellReduction64.quotient| < (2 : Int) ^ (32 * 64))
    (hSafe : ∀ idx, c ≤ idx → idx < n →
      |vals (CellStaging64.activeBasis idx)| < (2 : Int) ^ (32 * 17618) ∧
      |vals (CellStaging64.basis j idx)| < (2 : Int) ^ (32 * 19) ∧
      |vals (CellStaging64.activeBasis idx) - vals CellReduction64.quotient * vals (CellStaging64.basis j idx)| < (2 : Int) ^ (32 * 17618)) :
    let heap := w6Heap cfg p k a b
    let q := vals CellReduction64.quotient
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5801 ∧
      Realizes t heap vals' ∧
      RrzHeapEq vals' (rrzUpdBasisFrom vals j n c q) ∧
      vals' CellReduction64.quotient = q ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 600000 * (n - c) + 6 ∧ cy ≤ 600000 * (n - c) + 6 := by
  intro heap q
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have hpl_q : CellReduction64.quotient.placed := by change 0 < 1; decide
  have hpl_w1 : (CellReduction64.wide 1).placed := by change 1 < 4; decide
  have hpl_w2 : (CellReduction64.wide 2).placed := by change 2 < 4; decide
  generalize hrem : n - c = rem
  induction rem generalizing c s vals with
  | zero =>
    have hcn : c = n := by omega
    have cK := w6_eu_ld_es hs hkp hp 5712 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5712 1065 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5713 1066 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5714 1067 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5715 1068 rfl (by decide) (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 c) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5716)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (b2_code_at cfg 5716 1069 rfl (by decide) (by decide) _ rfl) u1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hctrlN)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 5717)
    have cBr := w6_step_bge_ge (regions := regs) (target := 5801) (by decide) .x2 .x3 _
      (b2_code_at cfg 5717 1070 rfl (by decide) (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega))
      (by decide)
    have hveq : rrzUpdBasisFrom vals j n c (vals CellReduction64.quotient) = vals := by
      funext cell; cases cell with
      | mk kd idx => cases kd <;> simp only [rrzUpdBasisFrom]; split_ifs <;> omega
    refine ⟨u2.setPC (pcAt 5801), 6, 6, vals, (cK.trans cN).trans cBr, rfl,
      realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]),
      fun cell _ _ => by rw [hveq], rfl,
      fun slot _ => by simp only [u2, u1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl|rfl|rfl <;> simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], le_rfl, le_rfl⟩
  | succ rem' ih =>
    have hclt : c < n := by omega
    have hpl_bj : (CellStaging64.basis j c).placed := by change 1024 * j + c < 1024 * 1024; omega
    have hpl_ab : (CellStaging64.activeBasis c).placed := by change c < 1024; omega
    obtain ⟨hab_bd, hbj_bd, hres_bd⟩ := hSafe c le_rfl hclt
    have cK := w6_eu_ld_es hs hkp hp 5712 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5712 1065 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5713 1066 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5714 1067 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5715 1068 rfl (by decide) (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 c) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5716)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (b2_code_at cfg 5716 1069 rfl (by decide) (by decide) _ rfl) u1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hctrlN)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 5717)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (b2_code_at cfg 5717 1070 rfl (by decide) (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_true hclt)
    -- Step 1: wide 1 := quotient * basis[j, c] (5718..5744)
    have cP0 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5718)
      rrz_ub_p0 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1071 4 (by rw [b2_len]; decide) _ rrz_ub_p0_eq) (by decide) (u2.setPC (pcAt 5718)) rfl
    obtain ⟨u3, hu3_def⟩ : ∃ u3 : State, u3 = (AluFast.execAluList (u2.setPC (pcAt 5718)) rrz_ub_p0).setPC (pcAt 5722) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList (u2.setPC (pcAt 5718)) rrz_ub_p0).setPC (pcAt 5722)) _ _ at cP0; rw [← hu3_def] at cP0
    have hu3_mem : u3.mem = s.mem := by rw [hu3_def, mem_setPC, AluFast.mem_execAluList]; simp only [u2, u1, mem_setPC, mem_setReg_eq]
    have hu3_2 : u3.getReg .x2 = BitVec.ofNat 64 c := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu3_18 : u3.getReg .x18 = CellReduction64.quotient.pointer heap := by
      rw [hu3_def]; simp only [rrz_ub_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, quot_const,
        show (u2.setPC (pcAt 5718)).getReg .x29 = BitVec.ofNat 64 heap from by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]]
      exact eu_ptr_quot_bv heap
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]
    have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]
    have hu3_30 : u3.getReg .x30 = s.getReg .x30 := by
      rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have cJ := w6_eu_ld_es hs hkp hp 5722 ES_J .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5722 1075 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5723 1076 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5724 1077 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5725 1078 rfl (by decide) (by decide) _ rfl)
      u3 (by rw [hu3_def, pc_setPC]) hu3_28 (BitVec.ofNat 64 j) ((rrz_getMem_of_mem_eq hu3_mem _).trans hJ)
    let u3b := (u3.setReg .x4 (BitVec.ofNat 64 j)).setPC (pcAt 5726)
    have cP1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5726)
      rrz_ub_p1 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1079 13 (by rw [b2_len]; decide) _ rrz_ub_p1_eq) (by decide) u3b rfl
    obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList u3b rrz_ub_p1).setPC (pcAt 5739) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u3b rrz_ub_p1).setPC (pcAt 5739)) _ _ at cP1; rw [← hu4_def] at cP1
    have hu4_mem : u4.mem = s.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList]; simp only [u3b, mem_setPC, mem_setReg_eq, hu3_mem]
    have hu4_18 : u4.getReg .x18 = CellReduction64.quotient.pointer heap := by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide)]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_18]
    have hu4_19 : u4.getReg .x19 = (CellStaging64.basis j c).pointer heap := by
      rw [hu4_def]; simp only [rrz_ub_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        getReg_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_2, hu3_29]
      rw [show (BitVec.ofNat 6 10).toNat = 10 from rfl]; exact eu_ptr_basis_bv heap j c hj (by omega)
    have hu4_20 : u4.getReg .x20 = (CellReduction64.wide 1).pointer heap := by
      rw [hu4_def]; simp only [rrz_ub_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_29]; exact eu_ptr_wide_bv heap 1
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_29]
    have hu4_30 : u4.getReg .x30 = s.getReg .x30 := by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
      simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_30]
    have hu4_real : Realizes u4 heap vals := realizes_of_memory hreal hu4_mem
    have hql_le : Digit32Cell.usedLength u4 (CellReduction64.quotient.pointer heap) ≤ 64 :=
      eu_usedLength_le_of_abs hu4_real hpl_q (by decide) hq_bd
    obtain ⟨u5, stM, cyM, cMul, hu5_pc, hu5_real, hu5_ctrl, hu5_28, hu5_29, hu5_30, hu5_fr, hstM, hcyM⟩ :=
      w6_eu_mul_base hs hkp hp 5739 (BitVec.ofNat 21 2086456) u4 vals
        CellReduction64.quotient (CellStaging64.basis j c) (CellReduction64.wide 1) 64 19
        (by decide) (b2_code_at cfg 5739 1092 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5740 1093 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5741 1094 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5742 1095 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5743 1096 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5744 1097 rfl (by decide) (by decide) _ rfl)
        (by rw [hu4_def, pc_setPC]) (by decide) hu4_29 hu4_real hpl_q hpl_bj hpl_w1 (by decide) (fun h => by cases congrArg Cell.kind h)
        hu4_18 hu4_19 hu4_20 hql_le (hu4_real _ hpl_bj).1.fits (by decide)
    have hu5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (rrz_getMem_of_mem_eq hu4_mem _)
    let v1 := CellHeap64.assign vals (CellReduction64.wide 1) (vals CellReduction64.quotient * vals (CellStaging64.basis j c))
    -- Step 2: wide 2 := activeBasis[c] - wide 1 (5745..5772)
    have cK2 := w6_eu_ld_es hs hkp hp 5745 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5745 1098 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5746 1099 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5747 1100 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5748 1101 rfl (by decide) (by decide) _ rfl)
      u5 hu5_pc hu5_28 (BitVec.ofNat 64 c) ((hu5_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u5b := (u5.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5749)
    have cP2 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5749)
      rrz_ub_p2 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1102 18 (by rw [b2_len]; decide) _ rrz_ub_p2_eq) (by decide) u5b rfl
    obtain ⟨u6, hu6_def⟩ : ∃ u6 : State, u6 = (AluFast.execAluList u5b rrz_ub_p2).setPC (pcAt 5767) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u5b rrz_ub_p2).setPC (pcAt 5767)) _ _ at cP2; rw [← hu6_def] at cP2
    have hu6_mem : u6.mem = u5.mem := by rw [hu6_def, mem_setPC, AluFast.mem_execAluList]; simp only [u5b, mem_setPC, mem_setReg_eq]
    have hu5b_2 : u5b.getReg .x2 = BitVec.ofNat 64 c := by simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu5b_29 : u5b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_29, heap]
    have hu6_18 : u6.getReg .x18 = (CellStaging64.activeBasis c).pointer heap := by
      rw [hu6_def]; simp only [rrz_ub_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_basis_stride_const, act_basis_base_const, hu5b_29, hu5b_2]
      exact eu_ptr_act_basis_bv heap c
    have hu6_19 : u6.getReg .x19 = (CellReduction64.wide 1).pointer heap := by
      rw [hu6_def]; simp only [rrz_ub_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const, hu5b_29]; exact eu_ptr_wide_bv heap 1
    have hu6_20 : u6.getReg .x20 = (CellReduction64.wide 2).pointer heap := by
      rw [hu6_def]; simp only [rrz_ub_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hu5b_29]; exact eu_ptr_wide_bv heap 2
    have hu6_29 : u6.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu5b_29
    have hu6_30 : u6.getReg .x30 = s.getReg .x30 := by
      rw [hu6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
      simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_30.trans hu4_30
    have hu6_real : Realizes u6 heap v1 := realizes_of_memory hu5_real hu6_mem
    have hw1_len : Digit32Cell.usedLength u6 ((CellReduction64.wide 1).pointer heap) ≤ 17618 := by
      apply eu_usedLength_le_of_abs hu6_real hpl_w1 (by decide)
      simp only [v1, CellHeap64.assign, ↓reduceIte, abs_mul]
      calc |vals CellReduction64.quotient| * |vals (CellStaging64.basis j c)|
          < (2 : Int) ^ (32 * 64) * (2 : Int) ^ (32 * 19) := mul_lt_mul'' hq_bd hbj_bd (abs_nonneg _) (abs_nonneg _)
        _ ≤ (2 : Int) ^ (32 * 17618) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨u7, stS, cyS, cSub, hu7_pc, hu7_real, hu7_ctrl, hu7_28, hu7_29, hu7_30, hu7_fr, hstS, hcyS⟩ :=
      w6_eu_addsub_base hs hkp hp 5767 (BitVec.ofNat 21 2086568) true u6 v1
        (CellStaging64.activeBasis c) (CellReduction64.wide 1) (CellReduction64.wide 2) 17618
        (by decide) (b2_code_at cfg 5767 1120 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5768 1121 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5769 1122 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5770 1123 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5771 1124 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5772 1125 rfl (by decide) (by decide) _ rfl)
        (by rw [hu6_def, pc_setPC]) (by decide) hu6_29 hu6_real hpl_ab hpl_w1 hpl_w2 (fun h => by cases congrArg Cell.kind h) (by decide)
        hu6_18 hu6_19 hu6_20 (hu6_real _ hpl_ab).1.fits hw1_len (by decide)
    have hu7_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u7.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu7_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu6_mem _).trans (hu5_w6 off hoff))
    let newVal := vals (CellStaging64.activeBasis c) - vals CellReduction64.quotient * vals (CellStaging64.basis j c)
    let v2 := CellHeap64.assign v1 (CellReduction64.wide 2) newVal
    have hv2_real : Realizes u7 heap v2 := by
      have hv1_ab : v1 (CellStaging64.activeBasis c) = vals (CellStaging64.activeBasis c) := by
        unfold v1 CellHeap64.assign; rw [if_neg (fun h => by cases congrArg Cell.kind h)]
      have hv1_w1 : v1 (CellReduction64.wide 1) = vals CellReduction64.quotient * vals (CellStaging64.basis j c) := by
        simp only [v1, CellHeap64.assign, ↓reduceIte]
      simpa only [↓reduceIte, hv1_ab, hv1_w1] using hu7_real
    -- Step 3: activeBasis[c] := wide 2 (5773..5790) + inc & loop back (5791..5800)
    have cK3 := w6_eu_ld_es hs hkp hp 5773 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5773 1126 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5774 1127 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5775 1128 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5776 1129 rfl (by decide) (by decide) _ rfl)
      u7 hu7_pc hu7_28 (BitVec.ofNat 64 c) ((hu7_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u7b := (u7.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5777)
    have cP3 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5777)
      rrz_ub_p3 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1130 13 (by rw [b2_len]; decide) _ rrz_ub_p3_eq) (by decide) u7b rfl
    obtain ⟨u8, hu8_def⟩ : ∃ u8 : State, u8 = (AluFast.execAluList u7b rrz_ub_p3).setPC (pcAt 5790) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u7b rrz_ub_p3).setPC (pcAt 5790)) _ _ at cP3; rw [← hu8_def] at cP3
    have hu8_mem : u8.mem = u7.mem := by rw [hu8_def, mem_setPC, AluFast.mem_execAluList]; simp only [u7b, mem_setPC, mem_setReg_eq]
    have hu7b_2 : u7b.getReg .x2 = BitVec.ofNat 64 c := by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu7b_29 : u7b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29, heap]
    have hu8_18 : u8.getReg .x18 = (CellReduction64.wide 2).pointer heap := by
      rw [hu8_def]; simp only [rrz_ub_p3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hu7b_29]; exact eu_ptr_wide_bv heap 2
    have hu8_20 : u8.getReg .x20 = (CellStaging64.activeBasis c).pointer heap := by
      rw [hu8_def]; simp only [rrz_ub_p3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_basis_stride_const, act_basis_base_const, hu7b_29, hu7b_2]
      exact eu_ptr_act_basis_bv heap c
    have hu8_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u8.getReg r = u7b.getReg r := fun r hr => by
      rw [hu8_def, getReg_setPC]; exact AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)
    have hu8_real : Realizes u8 heap v2 := realizes_of_memory hv2_real hu8_mem
    have hw2_len : Digit32Cell.usedLength u8 ((CellReduction64.wide 2).pointer heap) ≤ 17618 :=
      eu_usedLength_le_of_abs hu8_real hpl_w2 (by decide) (by simpa only [v2, CellHeap64.assign, ↓reduceIte] using hres_bd)
    obtain ⟨u9, stCp, cyCp, cCp, hu9_pc, hu9_real, hu9_ctrl, hu9_reg, hu9_fr, hstCp, hcyCp⟩ :=
      w6_eu_copy hs hkp hp 5790 (BitVec.ofNat 21 2086200) u8 v2 (CellReduction64.wide 2) (CellStaging64.activeBasis c)
        (by decide) (b2_code_at cfg 5790 1143 rfl (by decide) (by decide) _ rfl) (by rw [hu8_def, pc_setPC]) (by decide)
        hu8_real hpl_w2 hpl_ab hu8_18 hu8_20 hw2_len
    have hu9_28 : u9.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hu9_reg .x28 (Or.inl rfl)).trans ((hu8_keep .x28 (Or.inl rfl)).trans (by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28, heap]))
    have hu9_29 : u9.getReg .x29 = BitVec.ofNat 64 heap :=
      (hu9_reg .x29 (Or.inr (Or.inl rfl))).trans ((hu8_keep .x29 (Or.inr (Or.inl rfl))).trans hu7b_29)
    have hu9_30 : u9.getReg .x30 = s.getReg .x30 :=
      (hu9_reg .x30 (Or.inr (Or.inr rfl))).trans ((hu8_keep .x30 (Or.inr (Or.inr rfl))).trans (by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_30.trans hu6_30))
    have hu9_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u9.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu9_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu8_mem _).trans (hu7_w6 off hoff))
    have cK4 := w6_eu_ld_es hs hkp hp 5791 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5791 1144 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5792 1145 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5793 1146 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5794 1147 rfl (by decide) (by decide) _ rfl)
      u9 hu9_pc hu9_28 (BitVec.ofNat 64 c) ((hu9_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u10 := (u9.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5795)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (b2_code_at cfg 5795 1148 rfl (by decide) (by decide) _ rfl) u10 rfl
      (val := BitVec.ofNat 64 (c + 1)) (by simp only [u10, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_add1_bv (by omega))
    let u11 := (u10.setReg .x2 (BitVec.ofNat 64 (c + 1))).setPC (pcAt 5796)
    have cSd := w6_eu_sd_es hs hkp hp 5796 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5796 1149 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5797 1150 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5798 1151 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5799 1152 rfl (by decide) (by decide) _ rfl)
      u11 rfl (by simp only [u11, u10, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu9_28, heap])
      (BitVec.ofNat 64 (c + 1)) (by simp only [u11, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    let u12 := ((u11.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (c + 1))).setPC (pcAt 5800)
    have cJmp := w6_step_jal_x0 (regions := regs) (target := 5712) (by decide) (BitVec.ofNat 21 2096800)
      (b2_code_at cfg 5800 1153 rfl (by decide) (by decide) _ rfl) u12 rfl (by decide)
    let uNext := u12.setPC (pcAt 5712)
    let v3 := CellHeap64.assign v2 (CellStaging64.activeBasis c) newVal
    have hv3_real : Realizes uNext heap v3 :=
      realizes_of_memory (rrz_realizes_of_setMem_euScr (s := u11.setReg .x31 baseAddr) (v := BitVec.ofNat 64 (c + 1)) ES_K2 hsp (by decide)
        (realizes_of_memory (by simpa only [v2, CellHeap64.assign, ↓reduceIte] using hu9_real)
          (by simp only [u11, u10, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, u12, mem_setPC])
    have hv3_q : v3 CellReduction64.quotient = vals CellReduction64.quotient := by
      simp only [v3, v2, v1, CellHeap64.assign, CellStaging64.activeBasis, CellReduction64.wide,
        CellReduction64.quotient, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
    have hv3_ab : ∀ idx, c + 1 ≤ idx → v3 (CellStaging64.activeBasis idx) = vals (CellStaging64.activeBasis idx) := fun idx hidx => by
      simp only [v3, v2, v1, CellHeap64.assign, CellStaging64.activeBasis, CellReduction64.wide,
        Cell.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte, if_neg (by omega : idx ≠ c)]
    have hv3_bj : ∀ idx, v3 (CellStaging64.basis j idx) = vals (CellStaging64.basis j idx) := fun idx => by
      simp only [v3, v2, v1, CellHeap64.assign, CellStaging64.activeBasis, CellReduction64.wide, CellStaging64.basis,
        Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
    have huN_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uNext, u12, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      simp only [u11, u10, getMem_setPC, getMem_setReg]; exact hu9_w6 off hoff
    obtain ⟨t, stR, cyR, vFin, cRest, ht_pc, ht_real, ht_heq, ht_q, ht_ctrl, ht_reg, ht_w6, hstR, hcyR⟩ :=
      ih (c + 1) (by omega) uNext v3 rfl
        (by simp only [uNext, u12, u11, u10, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu9_28, heap])
        (by simp only [uNext, u12, u11, u10, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu9_29, heap])
        hv3_real
        ((huN_w6 (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega)).trans hctrlN)
        ((huN_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide)) (by unfold ES_J ES_K2; omega)).trans hJ)
        (by simp only [uNext, u12, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        (by rw [hv3_q]; exact hq_bd)
        (fun idx hi1 hi2 => by rw [hv3_q, hv3_ab idx hi1, hv3_bj idx]; exact hSafe idx (by omega) hi2) (by omega)
    have hfin_eq : RrzHeapEq vFin (rrzUpdBasisFrom vals j n c (vals CellReduction64.quotient)) := fun cell hw hq => by
      rw [ht_heq cell hw hq, hv3_q]
      cases cell with
      | mk kd idx =>
        cases kd <;> simp only [rrzUpdBasisFrom, v3, v2, v1, CellHeap64.assign, CellStaging64.activeBasis,
          CellStaging64.basis, CellReduction64.wide, Cell.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
        · split_ifs <;> first | rfl | omega | (subst_vars; rfl)
        · exact absurd rfl hw
    have hcy_all : AluFast.aluCycles rrz_ub_p0 = 4 ∧ AluFast.aluCycles rrz_ub_p1 = 14 ∧
        AluFast.aluCycles rrz_ub_p2 = 19 ∧ AluFast.aluCycles rrz_ub_p3 = 14 := ⟨by decide, by decide, by decide, by decide⟩
    have hlen_all : rrz_ub_p0.length = 4 ∧ rrz_ub_p1.length = 13 ∧ rrz_ub_p2.length = 18 ∧ rrz_ub_p3.length = 13 := ⟨rfl, rfl, rfl, rfl⟩
    dsimp only [heap] at hw2_len
    refine ⟨t, _, _, vFin,
      (((((((((((((cK.trans cN).trans cBr).trans cP0).trans cJ).trans cP1).trans cMul).trans cK2).trans cP2).trans cSub).trans cK3).trans cP3).trans cCp).trans
        (((cK4.trans cInc).trans (cSd.trans cJmp)).trans cRest)),
      ht_pc, ht_real, hfin_eq, ht_q.trans hv3_q,
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, u12, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [u11, u10, getMem_setPC, getMem_setReg]
        rw [hu9_ctrl slot hsl, rrz_getMem_of_mem_eq hu8_mem, hu7_ctrl slot hsl, rrz_getMem_of_mem_eq hu6_mem,
          hu5_ctrl slot hsl, rrz_getMem_of_mem_eq hu4_mem]),
      fun r hr => (ht_reg r hr).trans (by
        rcases hr with rfl|rfl|rfl <;> simp only [uNext, u12, u11, u10, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · exact hu9_28.trans hx28.symm
        · exact hu9_29.trans hx29.symm
        · exact hu9_30),
      fun off hoff hne => (ht_w6 off hoff hne).trans (huN_w6 off hoff hne),
      by omega, by omega⟩

theorem rrz_un_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (j r : Nat) (hj : j < 1024) (hr : r ≤ j)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5805)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hJ : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_J) = BitVec.ofNat 64 j)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 r)
    (hq_bd : |vals CellReduction64.quotient| < (2 : Int) ^ (32 * 64))
    (hSafe : ∀ idx, r ≤ idx → idx < j →
      |vals (CellStaging64.activeNu idx)| < (2 : Int) ^ (32 * 52737) ∧
      |vals (CellStaging64.nu j idx)| < (2 : Int) ^ (32 * 35137) ∧
      |vals (CellStaging64.activeNu idx) - vals CellReduction64.quotient * vals (CellStaging64.nu j idx)| < (2 : Int) ^ (32 * 52737)) :
    let heap := w6Heap cfg p k a b
    let q := vals CellReduction64.quotient
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5894 ∧
      Realizes t heap vals' ∧
      RrzHeapEq vals' (rrzUpdNuFrom vals j r q) ∧
      vals' CellReduction64.quotient = q ∧
      ControlFrame s t heap ∧
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → t.getReg reg = s.getReg reg) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 35000000 * (j - r) + 9 ∧ cy ≤ 35000000 * (j - r) + 9 := by
  intro heap q
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  have hpl_q : CellReduction64.quotient.placed := by change 0 < 1; decide
  have hpl_w1 : (CellReduction64.wide 1).placed := by change 1 < 4; decide
  have hpl_w2 : (CellReduction64.wide 2).placed := by change 2 < 4; decide
  generalize hrem : j - r = rem
  induction rem generalizing r s vals with
  | zero =>
    have hrj : r = j := by omega
    have cK := w6_eu_ld_es hs hkp hp 5805 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5805 1158 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5806 1159 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5807 1160 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5808 1161 rfl (by decide) (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 r) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 5809)
    have cJ := w6_eu_ld_es hs hkp hp 5809 ES_J .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5809 1162 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5810 1163 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5811 1164 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5812 1165 rfl (by decide) (by decide) _ rfl)
      u1 rfl (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 j) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hJ)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 j)).setPC (pcAt 5813)
    have cBr := w6_step_bge_ge (regions := regs) (target := 5894) (by decide) .x2 .x3 _
      (b2_code_at cfg 5813 1166 rfl (by decide) (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega))
      (by decide)
    have hveq : rrzUpdNuFrom vals j r (vals CellReduction64.quotient) = vals := by
      funext cell; cases cell with
      | mk kd idx => cases kd <;> simp only [rrzUpdNuFrom]; split_ifs <;> omega
    refine ⟨u2.setPC (pcAt 5894), 9, 9, vals, (cK.trans cJ).trans cBr, rfl,
      realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]),
      fun cell _ _ => by rw [hveq], rfl,
      fun slot _ => by simp only [u2, u1, getMem_setPC, getMem_setReg],
      fun reg hreg => by rcases hreg with rfl|rfl|rfl <;> simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], le_rfl, le_rfl⟩
  | succ rem' ih =>
    have hrlt : r < j := by omega
    have hpl_nj : (CellStaging64.nu j r).placed := by change 1024 * j + r < 1024 * 1024; omega
    have hpl_an : (CellStaging64.activeNu r).placed := by change r < 1024; omega
    obtain ⟨han_bd, hnj_bd, hres_bd⟩ := hSafe r le_rfl hrlt
    have cK := w6_eu_ld_es hs hkp hp 5805 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5805 1158 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5806 1159 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5807 1160 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5808 1161 rfl (by decide) (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 r) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 5809)
    have cJ := w6_eu_ld_es hs hkp hp 5809 ES_J .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5809 1162 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5810 1163 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5811 1164 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5812 1165 rfl (by decide) (by decide) _ rfl)
      u1 rfl (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 j) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hJ)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 j)).setPC (pcAt 5813)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (b2_code_at cfg 5813 1166 rfl (by decide) (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_true hrlt)
    -- Step 1: wide 1 := quotient * nu[j, r] (5814..5837)
    have cP0 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5814)
      rrz_un_p0 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1167 18 (by rw [b2_len]; decide) _ rrz_un_p0_eq) (by decide) (u2.setPC (pcAt 5814)) rfl
    obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList (u2.setPC (pcAt 5814)) rrz_un_p0).setPC (pcAt 5832) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList (u2.setPC (pcAt 5814)) rrz_un_p0).setPC (pcAt 5832)) _ _ at cP0; rw [← hu4_def] at cP0
    have hu4_mem : u4.mem = s.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList]; simp only [u2, u1, mem_setPC, mem_setReg_eq]
    have hu2_2 : (u2.setPC (pcAt 5814)).getReg .x2 = BitVec.ofNat 64 r := by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu2_3 : (u2.setPC (pcAt 5814)).getReg .x3 = BitVec.ofNat 64 j := by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu2_29 : (u2.setPC (pcAt 5814)).getReg .x29 = BitVec.ofNat 64 heap := by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]
    have hu4_18 : u4.getReg .x18 = CellReduction64.quotient.pointer heap := by
      rw [hu4_def]; simp only [rrz_un_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, quot_const, hu2_29]; exact eu_ptr_quot_bv heap
    have hu4_19 : u4.getReg .x19 = (CellStaging64.nu j r).pointer heap := by
      rw [hu4_def]; simp only [rrz_un_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const, hu2_29, hu2_3, hu2_2]
      rw [show (BitVec.ofNat 6 10).toNat = 10 from rfl]; exact eu_ptr_nu_bv heap j r hj (by omega)
    have hu4_20 : u4.getReg .x20 = (CellReduction64.wide 1).pointer heap := by
      rw [hu4_def]; simp only [rrz_un_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const, hu2_29]; exact eu_ptr_wide_bv heap 1
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu2_29
    have hu4_30 : u4.getReg .x30 = s.getReg .x30 := by
      rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]; simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu4_real : Realizes u4 heap vals := realizes_of_memory hreal hu4_mem
    have hql_le : Digit32Cell.usedLength u4 (CellReduction64.quotient.pointer heap) ≤ 64 :=
      eu_usedLength_le_of_abs hu4_real hpl_q (by decide) hq_bd
    obtain ⟨u5, stM, cyM, cMul, hu5_pc, hu5_real, hu5_ctrl, hu5_28, hu5_29, hu5_30, hu5_fr, hstM, hcyM⟩ :=
      w6_eu_mul_base hs hkp hp 5832 (BitVec.ofNat 21 2086084) u4 vals
        CellReduction64.quotient (CellStaging64.nu j r) (CellReduction64.wide 1) 64 35137
        (by decide) (b2_code_at cfg 5832 1185 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5833 1186 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5834 1187 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5835 1188 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5836 1189 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5837 1190 rfl (by decide) (by decide) _ rfl)
        (by rw [hu4_def, pc_setPC]) (by decide) hu4_29 hu4_real hpl_q hpl_nj hpl_w1 (by decide) (fun h => by cases congrArg Cell.kind h)
        hu4_18 hu4_19 hu4_20 hql_le (hu4_real _ hpl_nj).1.fits (by decide)
    have hu5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (rrz_getMem_of_mem_eq hu4_mem _)
    let v1 := CellHeap64.assign vals (CellReduction64.wide 1) (vals CellReduction64.quotient * vals (CellStaging64.nu j r))
    -- Step 2: wide 2 := activeNu[r] - wide 1 (5838..5865)
    have cK2 := w6_eu_ld_es hs hkp hp 5838 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5838 1191 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5839 1192 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5840 1193 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5841 1194 rfl (by decide) (by decide) _ rfl)
      u5 hu5_pc hu5_28 (BitVec.ofNat 64 r) ((hu5_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u5b := (u5.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 5842)
    have cP1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5842)
      rrz_un_p1 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1195 18 (by rw [b2_len]; decide) _ rrz_un_p1_eq) (by decide) u5b rfl
    obtain ⟨u6, hu6_def⟩ : ∃ u6 : State, u6 = (AluFast.execAluList u5b rrz_un_p1).setPC (pcAt 5860) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u5b rrz_un_p1).setPC (pcAt 5860)) _ _ at cP1; rw [← hu6_def] at cP1
    have hu6_mem : u6.mem = u5.mem := by rw [hu6_def, mem_setPC, AluFast.mem_execAluList]; simp only [u5b, mem_setPC, mem_setReg_eq]
    have hu5b_2 : u5b.getReg .x2 = BitVec.ofNat 64 r := by simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu5b_29 : u5b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_29, heap]
    have hu6_18 : u6.getReg .x18 = (CellStaging64.activeNu r).pointer heap := by
      rw [hu6_def]; simp only [rrz_un_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_nu_stride_const, act_nu_base_const, hu5b_29, hu5b_2]
      exact eu_ptr_act_nu_bv heap r
    have hu6_19 : u6.getReg .x19 = (CellReduction64.wide 1).pointer heap := by
      rw [hu6_def]; simp only [rrz_un_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const, hu5b_29]; exact eu_ptr_wide_bv heap 1
    have hu6_20 : u6.getReg .x20 = (CellReduction64.wide 2).pointer heap := by
      rw [hu6_def]; simp only [rrz_un_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hu5b_29]; exact eu_ptr_wide_bv heap 2
    have hu6_29 : u6.getReg .x29 = BitVec.ofNat 64 heap := by
      rw [hu6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu5b_29
    have hu6_30 : u6.getReg .x30 = s.getReg .x30 := by
      rw [hu6_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
      simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu5_30.trans hu4_30
    have hu6_real : Realizes u6 heap v1 := realizes_of_memory hu5_real hu6_mem
    have hw1_len : Digit32Cell.usedLength u6 ((CellReduction64.wide 1).pointer heap) ≤ 52737 := by
      apply eu_usedLength_le_of_abs hu6_real hpl_w1 (by decide)
      simp only [v1, CellHeap64.assign, ↓reduceIte, abs_mul]
      calc |vals CellReduction64.quotient| * |vals (CellStaging64.nu j r)|
          < (2 : Int) ^ (32 * 64) * (2 : Int) ^ (32 * 35137) := mul_lt_mul'' hq_bd hnj_bd (abs_nonneg _) (abs_nonneg _)
        _ ≤ (2 : Int) ^ (32 * 52737) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    obtain ⟨u7, stS, cyS, cSub, hu7_pc, hu7_real, hu7_ctrl, hu7_28, hu7_29, hu7_30, hu7_fr, hstS, hcyS⟩ :=
      w6_eu_addsub_base hs hkp hp 5860 (BitVec.ofNat 21 2086196) true u6 v1
        (CellStaging64.activeNu r) (CellReduction64.wide 1) (CellReduction64.wide 2) 52737
        (by decide) (b2_code_at cfg 5860 1213 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5861 1214 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5862 1215 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5863 1216 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5864 1217 rfl (by decide) (by decide) _ rfl)
        (b2_code_at cfg 5865 1218 rfl (by decide) (by decide) _ rfl)
        (by rw [hu6_def, pc_setPC]) (by decide) hu6_29 hu6_real hpl_an hpl_w1 hpl_w2 (fun h => by cases congrArg Cell.kind h) (by decide)
        hu6_18 hu6_19 hu6_20 (hu6_real _ hpl_an).1.fits hw1_len (by decide)
    have hu7_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u7.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu7_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu6_mem _).trans (hu5_w6 off hoff))
    let newVal := vals (CellStaging64.activeNu r) - vals CellReduction64.quotient * vals (CellStaging64.nu j r)
    let v2 := CellHeap64.assign v1 (CellReduction64.wide 2) newVal
    have hv2_real : Realizes u7 heap v2 := by
      have hv1_an : v1 (CellStaging64.activeNu r) = vals (CellStaging64.activeNu r) := by
        unfold v1 CellHeap64.assign; rw [if_neg (fun h => by cases congrArg Cell.kind h)]
      have hv1_w1 : v1 (CellReduction64.wide 1) = vals CellReduction64.quotient * vals (CellStaging64.nu j r) := by
        simp only [v1, CellHeap64.assign, ↓reduceIte]
      simpa only [↓reduceIte, hv1_an, hv1_w1] using hu7_real
    -- Step 3: activeNu[r] := wide 2 (5866..5883) + inc & loop back (5884..5893)
    have cK3 := w6_eu_ld_es hs hkp hp 5866 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5866 1219 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5867 1220 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5868 1221 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5869 1222 rfl (by decide) (by decide) _ rfl)
      u7 hu7_pc hu7_28 (BitVec.ofNat 64 r) ((hu7_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u7b := (u7.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 5870)
    have cP2 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5870)
      rrz_un_p2 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1223 13 (by rw [b2_len]; decide) _ rrz_un_p2_eq) (by decide) u7b rfl
    obtain ⟨u8, hu8_def⟩ : ∃ u8 : State, u8 = (AluFast.execAluList u7b rrz_un_p2).setPC (pcAt 5883) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u7b rrz_un_p2).setPC (pcAt 5883)) _ _ at cP2; rw [← hu8_def] at cP2
    have hu8_mem : u8.mem = u7.mem := by rw [hu8_def, mem_setPC, AluFast.mem_execAluList]; simp only [u7b, mem_setPC, mem_setReg_eq]
    have hu7b_2 : u7b.getReg .x2 = BitVec.ofNat 64 r := by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu7b_29 : u7b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_29, heap]
    have hu8_18 : u8.getReg .x18 = (CellReduction64.wide 2).pointer heap := by
      rw [hu8_def]; simp only [rrz_un_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hu7b_29]; exact eu_ptr_wide_bv heap 2
    have hu8_20 : u8.getReg .x20 = (CellStaging64.activeNu r).pointer heap := by
      rw [hu8_def]; simp only [rrz_un_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_nu_stride_const, act_nu_base_const, hu7b_29, hu7b_2]
      exact eu_ptr_act_nu_bv heap r
    have hu8_keep : ∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → u8.getReg reg = u7b.getReg reg := fun reg hreg => by
      rw [hu8_def, getReg_setPC]; exact AluFast.getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl|rfl|rfl <;> decide)
    have hu8_real : Realizes u8 heap v2 := realizes_of_memory hv2_real hu8_mem
    have hw2_len : Digit32Cell.usedLength u8 ((CellReduction64.wide 2).pointer heap) ≤ 52737 :=
      eu_usedLength_le_of_abs hu8_real hpl_w2 (by decide) (by simpa only [v2, CellHeap64.assign, ↓reduceIte] using hres_bd)
    obtain ⟨u9, stCp, cyCp, cCp, hu9_pc, hu9_real, hu9_ctrl, hu9_reg, hu9_fr, hstCp, hcyCp⟩ :=
      w6_eu_copy hs hkp hp 5883 (BitVec.ofNat 21 2085828) u8 v2 (CellReduction64.wide 2) (CellStaging64.activeNu r)
        (by decide) (b2_code_at cfg 5883 1236 rfl (by decide) (by decide) _ rfl) (by rw [hu8_def, pc_setPC]) (by decide)
        hu8_real hpl_w2 hpl_an hu8_18 hu8_20 hw2_len
    have hu9_28 : u9.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hu9_reg .x28 (Or.inl rfl)).trans ((hu8_keep .x28 (Or.inl rfl)).trans (by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu7_28, heap]))
    have hu9_29 : u9.getReg .x29 = BitVec.ofNat 64 heap :=
      (hu9_reg .x29 (Or.inr (Or.inl rfl))).trans ((hu8_keep .x29 (Or.inr (Or.inl rfl))).trans hu7b_29)
    have hu9_30 : u9.getReg .x30 = s.getReg .x30 :=
      (hu9_reg .x30 (Or.inr (Or.inr rfl))).trans ((hu8_keep .x30 (Or.inr (Or.inr rfl))).trans (by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu7_30.trans hu6_30))
    have hu9_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u9.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu9_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu8_mem _).trans (hu7_w6 off hoff))
    have cK4 := w6_eu_ld_es hs hkp hp 5884 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5884 1237 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5885 1238 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5886 1239 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5887 1240 rfl (by decide) (by decide) _ rfl)
      u9 hu9_pc hu9_28 (BitVec.ofNat 64 r) ((hu9_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u10 := (u9.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 5888)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (b2_code_at cfg 5888 1241 rfl (by decide) (by decide) _ rfl) u10 rfl
      (val := BitVec.ofNat 64 (r + 1)) (by simp only [u10, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_add1_bv (by omega))
    let u11 := (u10.setReg .x2 (BitVec.ofNat 64 (r + 1))).setPC (pcAt 5889)
    have cSd := w6_eu_sd_es hs hkp hp 5889 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (b2_code_at cfg 5889 1242 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5890 1243 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5891 1244 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5892 1245 rfl (by decide) (by decide) _ rfl)
      u11 rfl (by simp only [u11, u10, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu9_28, heap])
      (BitVec.ofNat 64 (r + 1)) (by simp only [u11, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    let u12 := ((u11.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (r + 1))).setPC (pcAt 5893)
    have cJmp := w6_step_jal_x0 (regions := regs) (target := 5805) (by decide) (BitVec.ofNat 21 2096800)
      (b2_code_at cfg 5893 1246 rfl (by decide) (by decide) _ rfl) u12 rfl (by decide)
    let uNext := u12.setPC (pcAt 5805)
    let v3 := CellHeap64.assign v2 (CellStaging64.activeNu r) newVal
    have hv3_real : Realizes uNext heap v3 :=
      realizes_of_memory (rrz_realizes_of_setMem_euScr (s := u11.setReg .x31 baseAddr) (v := BitVec.ofNat 64 (r + 1)) ES_K2 hsp (by decide)
        (realizes_of_memory (by simpa only [v2, CellHeap64.assign, ↓reduceIte] using hu9_real)
          (by simp only [u11, u10, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, u12, mem_setPC])
    have hv3_q : v3 CellReduction64.quotient = vals CellReduction64.quotient := by
      simp only [v3, v2, v1, CellHeap64.assign, CellStaging64.activeNu, CellReduction64.wide,
        CellReduction64.quotient, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
    have hv3_an : ∀ idx, r + 1 ≤ idx → v3 (CellStaging64.activeNu idx) = vals (CellStaging64.activeNu idx) := fun idx hidx => by
      simp only [v3, v2, v1, CellHeap64.assign, CellStaging64.activeNu, CellReduction64.wide,
        Cell.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte, if_neg (by omega : idx ≠ r)]
    have hv3_nj : ∀ idx, v3 (CellStaging64.nu j idx) = vals (CellStaging64.nu j idx) := fun idx => by
      simp only [v3, v2, v1, CellHeap64.assign, CellStaging64.activeNu, CellReduction64.wide, CellStaging64.nu,
        Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
    have huN_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uNext, u12, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      simp only [u11, u10, getMem_setPC, getMem_setReg]; exact hu9_w6 off hoff
    obtain ⟨t, stR, cyR, vFin, cRest, ht_pc, ht_real, ht_heq, ht_q, ht_ctrl, ht_reg, ht_w6, hstR, hcyR⟩ :=
      ih (r + 1) (by omega) uNext v3 rfl
        (by simp only [uNext, u12, u11, u10, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu9_28, heap])
        (by simp only [uNext, u12, u11, u10, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu9_29, heap])
        hv3_real
        ((huN_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide)) (by unfold ES_J ES_K2; omega)).trans hJ)
        (by simp only [uNext, u12, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
        (by rw [hv3_q]; exact hq_bd)
        (fun idx hi1 hi2 => by rw [hv3_q, hv3_an idx hi1, hv3_nj idx]; exact hSafe idx (by omega) hi2) (by omega)
    have hfin_eq : RrzHeapEq vFin (rrzUpdNuFrom vals j r (vals CellReduction64.quotient)) := fun cell hw hq => by
      rw [ht_heq cell hw hq, hv3_q]
      cases cell with
      | mk kd idx =>
        cases kd <;> simp only [rrzUpdNuFrom, v3, v2, v1, CellHeap64.assign, CellStaging64.activeNu,
          CellStaging64.nu, CellReduction64.wide, Cell.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
        · split_ifs <;> first | rfl | omega | (subst_vars; rfl)
        · exact absurd rfl hw
    have hcy_all : AluFast.aluCycles rrz_un_p0 = 19 ∧ AluFast.aluCycles rrz_un_p1 = 19 ∧ AluFast.aluCycles rrz_un_p2 = 14 :=
      ⟨by decide, by decide, by decide⟩
    have hlen_all : rrz_un_p0.length = 18 ∧ rrz_un_p1.length = 18 ∧ rrz_un_p2.length = 13 := ⟨rfl, rfl, rfl⟩
    dsimp only [heap] at hw2_len
    refine ⟨t, _, _, vFin,
      ((((((((((cK.trans cJ).trans cBr).trans cP0).trans cMul).trans cK2).trans cP1).trans cSub).trans cK3).trans cP2).trans cCp).trans
        (((cK4.trans cInc).trans (cSd.trans cJmp)).trans cRest),
      ht_pc, ht_real, hfin_eq, ht_q.trans hv3_q,
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, u12, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [u11, u10, getMem_setPC, getMem_setReg]
        rw [hu9_ctrl slot hsl, rrz_getMem_of_mem_eq hu8_mem, hu7_ctrl slot hsl, rrz_getMem_of_mem_eq hu6_mem,
          hu5_ctrl slot hsl, rrz_getMem_of_mem_eq hu4_mem]),
      fun reg hreg => (ht_reg reg hreg).trans (by
        rcases hreg with rfl|rfl|rfl <;> simp only [uNext, u12, u11, u10, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · exact hu9_28.trans hx28.symm
        · exact hu9_29.trans hx29.symm
        · exact hu9_30),
      fun off hoff hne => (ht_w6 off hoff hne).trans (huN_w6 off hoff hne),
      by omega, by omega⟩

/-- `rrz_piv_at` (`5894 → 5968`): updates pivot `activeNu[j] -= quotient * D[j+1]`. -/
theorem rrz_piv_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (j : Nat) (hj : j < 1024)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5894)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hJ : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_J) = BitVec.ofNat 64 j)
    (hq_bd : |vals CellReduction64.quotient| < (2 : Int) ^ (32 * 64))
    (hD_bd : |vals (CellReduction64.determinant (j + 1))| < (2 : Int) ^ (32 * 35137))
    (hres_bd : |vals (CellStaging64.activeNu j) - vals CellReduction64.quotient * vals (CellReduction64.determinant (j + 1))| < (2 : Int) ^ (32 * 52737)) :
    let heap := w6Heap cfg p k a b
    let q := vals CellReduction64.quotient
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5968 ∧
      Realizes t heap vals' ∧
      RrzHeapEq vals' (CellHeap64.assign vals (CellStaging64.activeNu j)
        (vals (CellStaging64.activeNu j) - q * vals (CellReduction64.determinant (j + 1)))) ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 35000000 ∧ cy ≤ 35000000 := by
  intro heap q
  let regs := some (w6ExtRegs cfg p k S a b)
  have hpl_q : CellReduction64.quotient.placed := by change 0 < 1; decide
  have hpl_det : (CellReduction64.determinant (j + 1)).placed := by change j + 1 < 1025; omega
  have hpl_an : (CellStaging64.activeNu j).placed := by change j < 1024; omega
  have hpl_w1 : (CellReduction64.wide 1).placed := by change 1 < 4; decide
  have hpl_w2 : (CellReduction64.wide 2).placed := by change 2 < 4; decide
  -- Step 1: wide 1 := quotient * D[j+1] (5894..5921)
  have cP0 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5894)
    rrz_piv_p0 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1247 4 (by rw [b2_len]; decide) _ rrz_piv_p0_eq) (by decide) s hpc
  obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (AluFast.execAluList s rrz_piv_p0).setPC (pcAt 5898) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList s rrz_piv_p0).setPC (pcAt 5898)) _ _ at cP0; rw [← hu1_def] at cP0
  have hu1_mem : u1.mem = s.mem := by rw [hu1_def, mem_setPC, AluFast.mem_execAluList]
  have hu1_18 : u1.getReg .x18 = CellReduction64.quotient.pointer heap := by
    rw [hu1_def]; simp only [rrz_piv_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, quot_const, hx29, heap]; exact eu_ptr_quot_bv heap
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide)]; exact hx28
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hx29
  have hu1_30 : u1.getReg .x30 = s.getReg .x30 := by
    rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
  have cJ1 := w6_eu_ld_es hs hkp hp 5898 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (b2_code_at cfg 5898 1251 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5899 1252 rfl (by decide) (by decide) _ rfl)
    (b2_code_at cfg 5900 1253 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5901 1254 rfl (by decide) (by decide) _ rfl)
    u1 (by rw [hu1_def, pc_setPC]) hu1_28 (BitVec.ofNat 64 j) ((rrz_getMem_of_mem_eq hu1_mem _).trans hJ)
  let u1b := (u1.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 5902)
  have cP1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5902)
    rrz_piv_p1 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1255 14 (by rw [b2_len]; decide) _ rrz_piv_p1_eq) (by decide) u1b rfl
  obtain ⟨u2, hu2_def⟩ : ∃ u2 : State, u2 = (AluFast.execAluList u1b rrz_piv_p1).setPC (pcAt 5916) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u1b rrz_piv_p1).setPC (pcAt 5916)) _ _ at cP1; rw [← hu2_def] at cP1
  have hu2_mem : u2.mem = s.mem := by rw [hu2_def, mem_setPC, AluFast.mem_execAluList]; simp only [u1b, mem_setPC, mem_setReg_eq, hu1_mem]
  have hu1b_2 : u1b.getReg .x2 = BitVec.ofNat 64 j := by simp only [u1b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu1b_29 : u1b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u1b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_29]
  have hu2_18 : u2.getReg .x18 = CellReduction64.quotient.pointer heap := by
    rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide)]
    simp only [u1b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_18]
  have hu2_19 : u2.getReg .x19 = (CellReduction64.determinant (j + 1)).pointer heap := by
    rw [hu2_def]; simp only [rrz_piv_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, signExtend12_ofNat_small (by decide : 1 < 2048),
      det_stride_const, det_base_const, hu1b_29, hu1b_2]; exact eu_ptr_det_bv heap j
  have hu2_20 : u2.getReg .x20 = (CellReduction64.wide 1).pointer heap := by
    rw [hu2_def]; simp only [rrz_piv_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const, hu1b_29]; exact eu_ptr_wide_bv heap 1
  have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu1b_29
  have hu2_30 : u2.getReg .x30 = s.getReg .x30 := by
    rw [hu2_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
    simp only [u1b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu1_30]
  have hu2_real : Realizes u2 heap vals := realizes_of_memory hreal hu2_mem
  have hql_le : Digit32Cell.usedLength u2 (CellReduction64.quotient.pointer heap) ≤ 64 :=
    eu_usedLength_le_of_abs hu2_real hpl_q (by decide) hq_bd
  obtain ⟨u3, stM, cyM, cMul, hu3_pc, hu3_real, hu3_ctrl, hu3_28, hu3_29, hu3_30, hu3_fr, hstM, hcyM⟩ :=
    w6_eu_mul_base hs hkp hp 5916 (BitVec.ofNat 21 2085748) u2 vals
      CellReduction64.quotient (CellReduction64.determinant (j + 1)) (CellReduction64.wide 1) 64 35137
      (by decide) (b2_code_at cfg 5916 1269 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5917 1270 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5918 1271 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5919 1272 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5920 1273 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5921 1274 rfl (by decide) (by decide) _ rfl)
      (by rw [hu2_def, pc_setPC]) (by decide) hu2_29 hu2_real hpl_q hpl_det hpl_w1 (by decide) (fun h => by cases congrArg Cell.kind h)
      hu2_18 hu2_19 hu2_20 hql_le (hu2_real _ hpl_det).1.fits (by decide)
  have hu3_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u3.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
    (hu3_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (rrz_getMem_of_mem_eq hu2_mem _)
  let v1 := CellHeap64.assign vals (CellReduction64.wide 1) (q * vals (CellReduction64.determinant (j + 1)))
  -- Step 2: wide 2 := activeNu[j] - wide 1 (5922..5949)
  have cJ2 := w6_eu_ld_es hs hkp hp 5922 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (b2_code_at cfg 5922 1275 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5923 1276 rfl (by decide) (by decide) _ rfl)
    (b2_code_at cfg 5924 1277 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5925 1278 rfl (by decide) (by decide) _ rfl)
    u3 hu3_pc hu3_28 (BitVec.ofNat 64 j) ((hu3_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide))).trans hJ)
  let u3b := (u3.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 5926)
  have cP2 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5926)
    rrz_piv_p2 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1279 18 (by rw [b2_len]; decide) _ rrz_piv_p2_eq) (by decide) u3b rfl
  obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList u3b rrz_piv_p2).setPC (pcAt 5944) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u3b rrz_piv_p2).setPC (pcAt 5944)) _ _ at cP2; rw [← hu4_def] at cP2
  have hu4_mem : u4.mem = u3.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList]; simp only [u3b, mem_setPC, mem_setReg_eq]
  have hu3b_2 : u3b.getReg .x2 = BitVec.ofNat 64 j := by simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu3b_29 : u3b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu3_29, heap]
  have hu4_18 : u4.getReg .x18 = (CellStaging64.activeNu j).pointer heap := by
    rw [hu4_def]; simp only [rrz_piv_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_nu_stride_const, act_nu_base_const, hu3b_29, hu3b_2]
    exact eu_ptr_act_nu_bv heap j
  have hu4_19 : u4.getReg .x19 = (CellReduction64.wide 1).pointer heap := by
    rw [hu4_def]; simp only [rrz_piv_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const, hu3b_29]; exact eu_ptr_wide_bv heap 1
  have hu4_20 : u4.getReg .x20 = (CellReduction64.wide 2).pointer heap := by
    rw [hu4_def]; simp only [rrz_piv_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hu3b_29]; exact eu_ptr_wide_bv heap 2
  have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu3b_29
  have hu4_30 : u4.getReg .x30 = s.getReg .x30 := by
    rw [hu4_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
    simp only [u3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu3_30.trans hu2_30
  have hu4_real : Realizes u4 heap v1 := realizes_of_memory hu3_real hu4_mem
  have hw1_len : Digit32Cell.usedLength u4 ((CellReduction64.wide 1).pointer heap) ≤ 52737 := by
    apply eu_usedLength_le_of_abs hu4_real hpl_w1 (by decide)
    simp only [v1, CellHeap64.assign, ↓reduceIte, abs_mul]
    calc |q| * |vals (CellReduction64.determinant (j + 1))|
        < (2 : Int) ^ (32 * 64) * (2 : Int) ^ (32 * 35137) := mul_lt_mul'' hq_bd hD_bd (abs_nonneg _) (abs_nonneg _)
      _ ≤ (2 : Int) ^ (32 * 52737) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨u5, stS, cyS, cSub, hu5_pc, hu5_real, hu5_ctrl, hu5_28, hu5_29, hu5_30, hu5_fr, hstS, hcyS⟩ :=
    w6_eu_addsub_base hs hkp hp 5944 (BitVec.ofNat 21 2085860) true u4 v1
      (CellStaging64.activeNu j) (CellReduction64.wide 1) (CellReduction64.wide 2) 52737
      (by decide) (b2_code_at cfg 5944 1297 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5945 1298 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5946 1299 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5947 1300 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5948 1301 rfl (by decide) (by decide) _ rfl)
      (b2_code_at cfg 5949 1302 rfl (by decide) (by decide) _ rfl)
      (by rw [hu4_def, pc_setPC]) (by decide) hu4_29 hu4_real hpl_an hpl_w1 hpl_w2 (fun h => by cases congrArg Cell.kind h) (by decide)
      hu4_18 hu4_19 hu4_20 (hu4_real _ hpl_an).1.fits hw1_len (by decide)
  have hu5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
    (hu5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu4_mem _).trans (hu3_w6 off hoff))
  let newVal := vals (CellStaging64.activeNu j) - q * vals (CellReduction64.determinant (j + 1))
  let v2 := CellHeap64.assign v1 (CellReduction64.wide 2) newVal
  have hv2_real : Realizes u5 heap v2 := by
    have hv1_an : v1 (CellStaging64.activeNu j) = vals (CellStaging64.activeNu j) := by
      unfold v1 CellHeap64.assign; rw [if_neg (fun h => by cases congrArg Cell.kind h)]
    have hv1_w1 : v1 (CellReduction64.wide 1) = q * vals (CellReduction64.determinant (j + 1)) := by
      simp only [v1, CellHeap64.assign, ↓reduceIte]
    simpa only [↓reduceIte, hv1_an, hv1_w1] using hu5_real
  -- Step 3: activeNu[j] := wide 2 (5950..5967)
  have cJ3 := w6_eu_ld_es hs hkp hp 5950 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (b2_code_at cfg 5950 1303 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5951 1304 rfl (by decide) (by decide) _ rfl)
    (b2_code_at cfg 5952 1305 rfl (by decide) (by decide) _ rfl) (b2_code_at cfg 5953 1306 rfl (by decide) (by decide) _ rfl)
    u5 hu5_pc hu5_28 (BitVec.ofNat 64 j) ((hu5_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide))).trans hJ)
  let u5b := (u5.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 5954)
  have cP3 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5954)
    rrz_piv_p3 (by decide) (AluFast.w6_code_slice_euclid128 cfg 1307 13 (by rw [b2_len]; decide) _ rrz_piv_p3_eq) (by decide) u5b rfl
  obtain ⟨u6, hu6_def⟩ : ∃ u6 : State, u6 = (AluFast.execAluList u5b rrz_piv_p3).setPC (pcAt 5967) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u5b rrz_piv_p3).setPC (pcAt 5967)) _ _ at cP3; rw [← hu6_def] at cP3
  have hu6_mem : u6.mem = u5.mem := by rw [hu6_def, mem_setPC, AluFast.mem_execAluList]; simp only [u5b, mem_setPC, mem_setReg_eq]
  have hu5b_2 : u5b.getReg .x2 = BitVec.ofNat 64 j := by simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu5b_29 : u5b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_29, heap]
  have hu6_18 : u6.getReg .x18 = (CellReduction64.wide 2).pointer heap := by
    rw [hu6_def]; simp only [rrz_piv_p3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hu5b_29]; exact eu_ptr_wide_bv heap 2
  have hu6_20 : u6.getReg .x20 = (CellStaging64.activeNu j).pointer heap := by
    rw [hu6_def]; simp only [rrz_piv_p3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_nu_stride_const, act_nu_base_const, hu5b_29, hu5b_2]
    exact eu_ptr_act_nu_bv heap j
  have hu6_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u6.getReg r = u5b.getReg r := fun r hr => by
    rw [hu6_def, getReg_setPC]; exact AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)
  have hu6_real : Realizes u6 heap v2 := realizes_of_memory hv2_real hu6_mem
  have hw2_len : Digit32Cell.usedLength u6 ((CellReduction64.wide 2).pointer heap) ≤ 52737 :=
    eu_usedLength_le_of_abs hu6_real hpl_w2 (by decide) (by simpa only [v2, CellHeap64.assign, ↓reduceIte] using hres_bd)
  obtain ⟨u7, stCp, cyCp, cCp, hu7_pc, hu7_real, hu7_ctrl, hu7_reg, hu7_fr, hstCp, hcyCp⟩ :=
    w6_eu_copy hs hkp hp 5967 (BitVec.ofNat 21 2085492) u6 v2 (CellReduction64.wide 2) (CellStaging64.activeNu j)
      (by decide) (b2_code_at cfg 5967 1320 rfl (by decide) (by decide) _ rfl) (by rw [hu6_def, pc_setPC]) (by decide)
      hu6_real hpl_w2 hpl_an hu6_18 hu6_20 hw2_len
  let v3 := CellHeap64.assign v2 (CellStaging64.activeNu j) newVal
  have hcy_all : AluFast.aluCycles rrz_piv_p0 = 4 ∧ AluFast.aluCycles rrz_piv_p1 = 15 ∧
      AluFast.aluCycles rrz_piv_p2 = 19 ∧ AluFast.aluCycles rrz_piv_p3 = 14 := ⟨by decide, by decide, by decide, by decide⟩
  have hlen_all : rrz_piv_p0.length = 4 ∧ rrz_piv_p1.length = 14 ∧ rrz_piv_p2.length = 18 ∧ rrz_piv_p3.length = 13 := ⟨rfl, rfl, rfl, rfl⟩
  dsimp only [heap] at hw2_len
  refine ⟨u7, _, _, v3,
    ((((((((cP0.trans cJ1).trans cP1).trans cMul).trans cJ2).trans cP2).trans cSub).trans cJ3).trans cP3).trans cCp,
    hu7_pc, by simpa only [v2, CellHeap64.assign, ↓reduceIte] using hu7_real,
    fun cell hw hq => by
      simp only [v3, v2, v1, CellHeap64.assign]
      split_ifs with h1 h2 h3
      · rfl
      · exfalso; exact hw (congrArg Cell.kind h2)
      · exfalso; exact hw (congrArg Cell.kind h3)
      · rfl,
    fun slot hsl => by
      rw [hu7_ctrl slot hsl, rrz_getMem_of_mem_eq hu6_mem, hu5_ctrl slot hsl, rrz_getMem_of_mem_eq hu4_mem,
        hu3_ctrl slot hsl, rrz_getMem_of_mem_eq hu2_mem],
    fun r hr => (hu7_reg r hr).trans ((hu6_keep r hr).trans (by
      rcases hr with rfl|rfl|rfl <;> simp only [u5b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      · exact hu5_28.trans hx28.symm
      · exact hu5_29.trans hx29.symm
      · exact hu5_30.trans hu4_30)),
    fun off hoff => (hu7_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu6_mem _).trans (hu5_w6 off hoff)),
    by omega, by omega⟩


end HermiteSVP.W6.ExecEuclid
