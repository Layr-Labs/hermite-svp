import Submission.Digit32FloorEntryBlocks

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace HermiteSVP.Lll.Digit32FloorEntry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution

theorem header_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (n : Read whole regions (s.getReg .x18-16)) (m : Read whole regions (s.getReg .x19-16))
    (sign : Read whole regions (s.getReg .x18-8))
    (write : ∀ off∈[0,8,16,24,32,40],Write whole regions (s.getReg .x17+BitVec.ofNat 64 off)) :
    Safe whole regions headerBlock s := by
  let s1 := execInstrBr s (.LD .x22 .x18 (-16))
  let s2 := execInstrBr s1 (.LD .x23 .x19 (-16))
  let s3 := execInstrBr s2 (.LD .x28 .x18 (-8))
  let s4 := execInstrBr s3 (.SLTU .x28 .x0 .x28)
  let s5 := execInstrBr s4 (.SD .x17 .x18 0)
  let s6 := execInstrBr s5 (.SD .x17 .x19 8)
  let s7 := execInstrBr s6 (.SD .x17 .x20 16)
  let s8 := execInstrBr s7 (.SD .x17 .x22 24)
  let s9 := execInstrBr s8 (.SD .x17 .x23 32)
  have h0 := load_ok whole regions s .x22 .x18 (-16)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using n)
  have p1 : s1.getReg .x19=s.getReg .x19 := rfl
  have h1 := load_ok whole regions s1 .x23 .x19 (-16)
    (by rw [p1];simpa [signExtend12,BitVec.sub_eq_add_neg] using m)
  have p2 : s2.getReg .x18=s.getReg .x18 := rfl
  have h2 := load_ok whole regions s2 .x28 .x18 (-8)
    (by rw [p2];simpa [signExtend12,BitVec.sub_eq_add_neg] using sign)
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.SLTU .x28 .x0 .x28) rfl
  have p4 : s4.getReg .x17=s.getReg .x17 := rfl
  have h4 := store_ok whole regions s4 .x17 .x18 0
    (by rw [p4];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 0 (by simp)))
  have p5 : s5.getReg .x17=s.getReg .x17 := rfl
  have h5 := store_ok whole regions s5 .x17 .x19 8
    (by rw [p5];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 8 (by simp)))
  have p6 : s6.getReg .x17=s.getReg .x17 := rfl
  have h6 := store_ok whole regions s6 .x17 .x20 16
    (by rw [p6];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 16 (by simp)))
  have p7 : s7.getReg .x17=s.getReg .x17 := rfl
  have h7 := store_ok whole regions s7 .x17 .x22 24
    (by rw [p7];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 24 (by simp)))
  have p8 : s8.getReg .x17=s.getReg .x17 := rfl
  have h8 := store_ok whole regions s8 .x17 .x23 32
    (by rw [p8];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 32 (by simp)))
  have p9 : s9.getReg .x17=s.getReg .x17 := rfl
  have h9 := store_ok whole regions s9 .x17 .x28 40
    (by rw [p9];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 40 (by simp)))
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,True.intro⟩

theorem compareSetup_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
 :
    Safe whole regions compareSetupBlock s := by
  let s1 := execInstrBr s (.SLLI .x4 .x22 3)
  let s2 := execInstrBr s1 (.ADD .x5 .x18 .x4)
  let s3 := execInstrBr s2 (.ADD .x6 .x19 .x4)
  let s4 := execInstrBr s3 (.ADDI .x5 .x5 (-8))
  let s5 := execInstrBr s4 (.ADDI .x6 .x6 (-8))
  have h0 := FixedMemorySafety.pure_ok whole regions s (.SLLI .x4 .x22 3) rfl
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADD .x5 .x18 .x4) rfl
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADD .x6 .x19 .x4) rfl
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.ADDI .x5 .x5 (-8)) rfl
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.ADDI .x6 .x6 (-8)) rfl
  have h5 := FixedMemorySafety.pure_ok whole regions s5 (.ADDI .x7 .x22 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,True.intro⟩

theorem small_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read : Read whole regions ((s.getReg .x18+(s.getReg .x22 <<< 3))-8)) :
    Safe whole regions smallBlock s := by
  let s1 := execInstrBr s (.SLLI .x4 .x22 3)
  let s2 := execInstrBr s1 (.ADD .x5 .x18 .x4)
  let s3 := execInstrBr s2 (.LD .x2 .x5 (-8))
  let s4 := execInstrBr s3 (.SLTU .x2 .x0 .x2)
  have h0 := FixedMemorySafety.pure_ok whole regions s (.SLLI .x4 .x22 3) rfl
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADD .x5 .x18 .x4) rfl
  have p2 : s2.getReg .x5=s.getReg .x18+(s.getReg .x22 <<< 3) := rfl
  have h2 := load_ok whole regions s2 .x2 .x5 (-8)
    (by rw [p2];simpa [signExtend12,BitVec.sub_eq_add_neg] using read)
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.SLTU .x2 .x0 .x2) rfl
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.AND .x2 .x2 .x28) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,True.intro⟩

theorem direct_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (write : Write whole regions (s.getReg .x20)) :
    Safe whole regions directBlock s := by
  let s1 := execInstrBr s (.SD .x20 .x2 0)
  let s2 := execInstrBr s1 (.ADDI .x31 .x0 1)
  have h0 := store_ok whole regions s .x20 .x2 0
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using write)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x31 .x0 1) rfl
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x19 .x20 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,True.intro⟩

theorem normalize_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (read : Read whole regions ((s.getReg .x19+(s.getReg .x23 <<< 3))-8))
    (write : ∀ off∈[64,72,80],Write whole regions (s.getReg .x17+BitVec.ofNat 64 off)) :
    Safe whole regions normalizeBlock s := by
  let s1 := execInstrBr s (.ADDI .x24 .x17 128)
  let s2 := execInstrBr s1 (.SD .x17 .x24 64)
  let s3 := execInstrBr s2 (.ADDI .x25 .x0 337)
  let s4 := execInstrBr s3 (.SLLI .x25 .x25 12)
  let s5 := execInstrBr s4 (.ADD .x25 .x25 .x17)
  let s6 := execInstrBr s5 (.ADDI .x25 .x25 (1544))
  let s7 := execInstrBr s6 (.SD .x17 .x25 72)
  let s8 := execInstrBr s7 (.ADDI .x26 .x0 675)
  let s9 := execInstrBr s8 (.SLLI .x26 .x26 12)
  let s10 := execInstrBr s9 (.ADD .x26 .x26 .x17)
  let s11 := execInstrBr s10 (.ADDI .x26 .x26 (-1144))
  let s12 := execInstrBr s11 (.SD .x17 .x26 80)
  let s13 := execInstrBr s12 (.SLLI .x4 .x23 3)
  let s14 := execInstrBr s13 (.ADD .x5 .x19 .x4)
  let s15 := execInstrBr s14 (.LD .x3 .x5 (-8))
  let s16 := execInstrBr s15 (.ADDI .x4 .x0 1)
  let s17 := execInstrBr s16 (.SLLI .x4 .x4 31)
  have h0 := FixedMemorySafety.pure_ok whole regions s (.ADDI .x24 .x17 128) rfl
  have p1 : s1.getReg .x17=s.getReg .x17 := rfl
  have h1 := store_ok whole regions s1 .x17 .x24 64
    (by rw [p1];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 64 (by simp)))
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x25 .x0 337) rfl
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.SLLI .x25 .x25 12) rfl
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.ADD .x25 .x25 .x17) rfl
  have h5 := FixedMemorySafety.pure_ok whole regions s5 (.ADDI .x25 .x25 (1544)) rfl
  have p6 : s6.getReg .x17=s.getReg .x17 := rfl
  have h6 := store_ok whole regions s6 .x17 .x25 72
    (by rw [p6];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 72 (by simp)))
  have h7 := FixedMemorySafety.pure_ok whole regions s7 (.ADDI .x26 .x0 675) rfl
  have h8 := FixedMemorySafety.pure_ok whole regions s8 (.SLLI .x26 .x26 12) rfl
  have h9 := FixedMemorySafety.pure_ok whole regions s9 (.ADD .x26 .x26 .x17) rfl
  have h10 := FixedMemorySafety.pure_ok whole regions s10 (.ADDI .x26 .x26 (-1144)) rfl
  have p11 : s11.getReg .x17=s.getReg .x17 := rfl
  have h11 := store_ok whole regions s11 .x17 .x26 80
    (by rw [p11];simpa [signExtend12,BitVec.sub_eq_add_neg] using (write 80 (by simp)))
  have h12 := FixedMemorySafety.pure_ok whole regions s12 (.SLLI .x4 .x23 3) rfl
  have h13 := FixedMemorySafety.pure_ok whole regions s13 (.ADD .x5 .x19 .x4) rfl
  have p14 : s14.getReg .x5=s.getReg .x19+(s.getReg .x23 <<< 3) := rfl
  have h14 := load_ok whole regions s14 .x3 .x5 (-8)
    (by rw [p14];simpa [signExtend12,BitVec.sub_eq_add_neg] using read)
  have h15 := FixedMemorySafety.pure_ok whole regions s15 (.ADDI .x4 .x0 1) rfl
  have h16 := FixedMemorySafety.pure_ok whole regions s16 (.SLLI .x4 .x4 31) rfl
  have h17 := FixedMemorySafety.pure_ok whole regions s17 (.ADDI .x10 .x0 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,h8.1,h8.2,h9.1,h9.2,h10.1,h10.2,h11.1,h11.2,h12.1,h12.2,h13.1,h13.2,h14.1,h14.2,h15.1,h15.2,h16.1,h16.2,h17.1,h17.2,True.intro⟩

theorem ready_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (write : Write whole regions (s.getReg .x17+48)) :
    Safe whole regions readyBlock s := by
  let s1 := execInstrBr s (.SD .x17 .x10 48)
  let s2 := execInstrBr s1 (.ADDI .x11 .x0 0)
  let s3 := execInstrBr s2 (.ADDI .x20 .x24 0)
  have h0 := store_ok whole regions s .x17 .x10 48
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using write)
  have h1 := FixedMemorySafety.pure_ok whole regions s1 (.ADDI .x11 .x0 0) rfl
  have h2 := FixedMemorySafety.pure_ok whole regions s2 (.ADDI .x20 .x24 0) rfl
  have h3 := FixedMemorySafety.pure_ok whole regions s3 (.ADDI .x21 .x22 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,True.intro⟩

end HermiteSVP.Lll.Digit32FloorEntry
