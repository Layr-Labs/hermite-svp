import Submission.Steps

namespace HermiteSVP.Unrolled

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

deriving instance DecidableEq for Instruction

/-- Dispatched first-column copy: a 5-instruction prologue, an 8-entry dispatch table,
the `(5, 9)` case with an 8x-unrolled main loop and one-row tail loop, and eight flat
one-row loops for the remaining `(input limbs, output limbs)` layouts. -/
def image : Image := ⟨[
  0x00850513, 0x02d60333, 0x00331313, 0x00469293,
  0x00e282b3, 0x04900393, 0x4a728863, 0x04800393,
  0x4e728e63, 0x03800393, 0x54728263, 0x03700393,
  0x58728463, 0x02700393, 0x5c728463, 0x02600393,
  0x60728263, 0x01600393, 0x62728e63, 0x01500393,
  0x66728863, 0x00465893, 0x48000913, 0x03288933,
  0x012588b3, 0x41158663, 0x00053483, 0x0095b023,
  0x00853483, 0x0095b423, 0x01053483, 0x0095b823,
  0x01853483, 0x0095bc23, 0x02053483, 0x0295b023,
  0x43f4d493, 0x0295b423, 0x0295b823, 0x0295bc23,
  0x0495b023, 0x00650533, 0x00053483, 0x0495b423,
  0x00853483, 0x0495b823, 0x01053483, 0x0495bc23,
  0x01853483, 0x0695b023, 0x02053483, 0x0695b423,
  0x43f4d493, 0x0695b823, 0x0695bc23, 0x0895b023,
  0x0895b423, 0x00650533, 0x00053483, 0x0895b823,
  0x00853483, 0x0895bc23, 0x01053483, 0x0a95b023,
  0x01853483, 0x0a95b423, 0x02053483, 0x0a95b823,
  0x43f4d493, 0x0a95bc23, 0x0c95b023, 0x0c95b423,
  0x0c95b823, 0x00650533, 0x00053483, 0x0c95bc23,
  0x00853483, 0x0e95b023, 0x01053483, 0x0e95b423,
  0x01853483, 0x0e95b823, 0x02053483, 0x0e95bc23,
  0x43f4d493, 0x1095b023, 0x1095b423, 0x1095b823,
  0x1095bc23, 0x00650533, 0x00053483, 0x1295b023,
  0x00853483, 0x1295b423, 0x01053483, 0x1295b823,
  0x01853483, 0x1295bc23, 0x02053483, 0x1495b023,
  0x43f4d493, 0x1495b423, 0x1495b823, 0x1495bc23,
  0x1695b023, 0x00650533, 0x00053483, 0x1695b423,
  0x00853483, 0x1695b823, 0x01053483, 0x1695bc23,
  0x01853483, 0x1895b023, 0x02053483, 0x1895b423,
  0x43f4d493, 0x1895b823, 0x1895bc23, 0x1a95b023,
  0x1a95b423, 0x00650533, 0x00053483, 0x1a95b823,
  0x00853483, 0x1a95bc23, 0x01053483, 0x1c95b023,
  0x01853483, 0x1c95b423, 0x02053483, 0x1c95b823,
  0x43f4d493, 0x1c95bc23, 0x1e95b023, 0x1e95b423,
  0x1e95b823, 0x00650533, 0x00053483, 0x1e95bc23,
  0x00853483, 0x2095b023, 0x01053483, 0x2095b423,
  0x01853483, 0x2095b823, 0x02053483, 0x2095bc23,
  0x43f4d493, 0x2295b023, 0x2295b423, 0x2295b823,
  0x2295bc23, 0x00650533, 0x00053483, 0x2495b023,
  0x00853483, 0x2495b423, 0x01053483, 0x2495b823,
  0x01853483, 0x2495bc23, 0x02053483, 0x2695b023,
  0x43f4d493, 0x2695b423, 0x2695b823, 0x2695bc23,
  0x2895b023, 0x00650533, 0x00053483, 0x2895b423,
  0x00853483, 0x2895b823, 0x01053483, 0x2895bc23,
  0x01853483, 0x2a95b023, 0x02053483, 0x2a95b423,
  0x43f4d493, 0x2a95b823, 0x2a95bc23, 0x2c95b023,
  0x2c95b423, 0x00650533, 0x00053483, 0x2c95b823,
  0x00853483, 0x2c95bc23, 0x01053483, 0x2e95b023,
  0x01853483, 0x2e95b423, 0x02053483, 0x2e95b823,
  0x43f4d493, 0x2e95bc23, 0x3095b023, 0x3095b423,
  0x3095b823, 0x00650533, 0x00053483, 0x3095bc23,
  0x00853483, 0x3295b023, 0x01053483, 0x3295b423,
  0x01853483, 0x3295b823, 0x02053483, 0x3295bc23,
  0x43f4d493, 0x3495b023, 0x3495b423, 0x3495b823,
  0x3495bc23, 0x00650533, 0x00053483, 0x3695b023,
  0x00853483, 0x3695b423, 0x01053483, 0x3695b823,
  0x01853483, 0x3695bc23, 0x02053483, 0x3895b023,
  0x43f4d493, 0x3895b423, 0x3895b823, 0x3895bc23,
  0x3a95b023, 0x00650533, 0x00053483, 0x3a95b423,
  0x00853483, 0x3a95b823, 0x01053483, 0x3a95bc23,
  0x01853483, 0x3c95b023, 0x02053483, 0x3c95b423,
  0x43f4d493, 0x3c95b823, 0x3c95bc23, 0x3e95b023,
  0x3e95b423, 0x00650533, 0x00053483, 0x3e95b823,
  0x00853483, 0x3e95bc23, 0x01053483, 0x4095b023,
  0x01853483, 0x4095b423, 0x02053483, 0x4095b823,
  0x43f4d493, 0x4095bc23, 0x4295b023, 0x4295b423,
  0x4295b823, 0x00650533, 0x00053483, 0x4295bc23,
  0x00853483, 0x4495b023, 0x01053483, 0x4495b423,
  0x01853483, 0x4495b823, 0x02053483, 0x4495bc23,
  0x43f4d493, 0x4695b023, 0x4695b423, 0x4695b823,
  0x4695bc23, 0x00650533, 0x48058593, 0xbf159ee3,
  0x04f58663, 0x00053483, 0x0095b023, 0x00853483,
  0x0095b423, 0x01053483, 0x0095b823, 0x01853483,
  0x0095bc23, 0x02053483, 0x0295b023, 0x43f4d493,
  0x0295b423, 0x0295b823, 0x0295bc23, 0x0495b023,
  0x00650533, 0x04858593, 0xfaf59ee3, 0x00100293,
  0x00000513, 0x00000073, 0x04f58463, 0x00053483,
  0x0095b023, 0x00853483, 0x0095b423, 0x01053483,
  0x0095b823, 0x01853483, 0x0095bc23, 0x43f4d493,
  0x0295b023, 0x0295b423, 0x0295b823, 0x0295bc23,
  0x0495b023, 0x00650533, 0x04858593, 0xfcf590e3,
  0x00100293, 0x00000513, 0x00000073, 0x04f58263,
  0x00053483, 0x0095b023, 0x00853483, 0x0095b423,
  0x01053483, 0x0095b823, 0x01853483, 0x0095bc23,
  0x43f4d493, 0x0295b023, 0x0295b423, 0x0295b823,
  0x0295bc23, 0x00650533, 0x04058593, 0xfcf592e3,
  0x00100293, 0x00000513, 0x00000073, 0x04f58063,
  0x00053483, 0x0095b023, 0x00853483, 0x0095b423,
  0x01053483, 0x0095b823, 0x43f4d493, 0x0095bc23,
  0x0295b023, 0x0295b423, 0x0295b823, 0x0295bc23,
  0x00650533, 0x04058593, 0xfcf594e3, 0x00100293,
  0x00000513, 0x00000073, 0x02f58e63, 0x00053483,
  0x0095b023, 0x00853483, 0x0095b423, 0x01053483,
  0x0095b823, 0x43f4d493, 0x0095bc23, 0x0295b023,
  0x0295b423, 0x0295b823, 0x00650533, 0x03858593,
  0xfcf596e3, 0x00100293, 0x00000513, 0x00000073,
  0x02f58c63, 0x00053483, 0x0095b023, 0x00853483,
  0x0095b423, 0x43f4d493, 0x0095b823, 0x0095bc23,
  0x0295b023, 0x0295b423, 0x0295b823, 0x00650533,
  0x03858593, 0xfcf598e3, 0x00100293, 0x00000513,
  0x00000073, 0x02f58a63, 0x00053483, 0x0095b023,
  0x00853483, 0x0095b423, 0x43f4d493, 0x0095b823,
  0x0095bc23, 0x0295b023, 0x0295b423, 0x00650533,
  0x03058593, 0xfcf59ae3, 0x00100293, 0x00000513,
  0x00000073, 0x02f58863, 0x00053483, 0x0095b023,
  0x43f4d493, 0x0095b423, 0x0095b823, 0x0095bc23,
  0x0295b023, 0x0295b423, 0x00650533, 0x03058593,
  0xfcf59ce3, 0x00100293, 0x00000513, 0x00000073,
  0x02f58663, 0x00053483, 0x0095b023, 0x43f4d493,
  0x0095b423, 0x0095b823, 0x0095bc23, 0x0295b023,
  0x00650533, 0x02858593, 0xfcf59ee3, 0x00100293,
  0x00000513, 0x00000073,
], []⟩

set_option maxRecDepth 100000 in
theorem image_length : image.code.length = 446 := by decide +kernel

/-! ## Instruction templates

Every code block of the image is described by a function from the offset inside the block to the
instruction it must decode to. The proofs below are phrased against these templates, and each
template is matched to the literal code words by kernel evaluation. -/

/-- Number of instructions per copied row: `mi` loads, `mi` stores, the sign extension,
`mo - mi` padding stores and the source-pointer advance. -/
def rowLen (mi mo : Nat) : Nat := mi + mo + 2

/-- One row. `off` is the byte offset of this row's output inside the current block. -/
def rowInstr (mi mo off t : Nat) : Instruction :=
  if t < 2 * mi then
    if t % 2 = 0 then .base (.LD .x9 .x10 (BitVec.ofNat 12 (8 * (t / 2))))
    else .base (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * (t / 2))))
  else if t = 2 * mi then .base (.SRAI .x9 .x9 63)
  else if t < mi + mo + 1 then
    .base (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * (t - mi - 1))))
  else .base (.ADD .x10 .x10 .x6)

/-- A guarded loop: a `beq` guard, `U` unrolled rows, the output-pointer advance and the back
branch. -/
def loopLen (mi mo U : Nat) : Nat := U * rowLen mi mo + 3

def loopInstr (mi mo U : Nat) (er : Reg) (t : Nat) : Instruction :=
  if t = 0 then .base (.BEQ .x11 er (BitVec.ofNat 13 (4 * (U * rowLen mi mo + 3))))
  else if t ≤ U * rowLen mi mo then
    rowInstr mi mo (8 * mo * ((t - 1) / rowLen mi mo)) ((t - 1) % rowLen mi mo)
  else if t = U * rowLen mi mo + 1 then
    .base (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * U)))
  else .base (.BNE .x11 er (BitVec.ofInt 13 (-((4 * (U * rowLen mi mo + 1) : Nat) : Int))))

def haltInstr (t : Nat) : Instruction :=
  if t = 0 then .base (.ADDI .x5 .x0 1)
  else if t = 1 then .base (.ADDI .x10 .x0 0)
  else .base .ECALL

/-- Computation of the end of the 16-row blocks: `x17 := x11 + 128 * mo * (k / 16)`. -/
def bigSetup (mo t : Nat) : Instruction :=
  if t = 0 then .base (.SRLI .x17 .x12 4)
  else if t = 1 then .base (.ADDI .x18 .x0 (BitVec.ofNat 12 (128 * mo)))
  else if t = 2 then .base (.MUL .x18 .x17 .x18)
  else .base (.ADD .x17 .x11 .x18)

/-- The five instructions before the dispatch table. -/
def prologueInstr (t : Nat) : Instruction :=
  match t with
  | 0 => .base (.ADDI .x10 .x10 8)
  | 1 => .base (.MUL .x6 .x12 .x13)
  | 2 => .base (.SLLI .x6 .x6 3)
  | 3 => .base (.SLLI .x5 .x13 4)
  | _ => .base (.ADD .x5 .x5 .x14)

/-- Layouts handled by a flat one-row loop, in dispatch order. -/
def flatInput (i : Nat) : Nat := [4, 4, 3, 3, 2, 2, 1, 1].getD i 0
def flatOutput (i : Nat) : Nat := [9, 8, 8, 7, 7, 6, 6, 5].getD i 0
def flatStart (i : Nat) : Nat := [306, 327, 347, 366, 384, 401, 417, 432].getD i 0
def flatKey (i : Nat) : Nat := 16 * flatInput i + flatOutput i

/-- The dispatch table: entry `i` loads its key and branches to the flat case. -/
def dispatchInstr (t : Nat) : Instruction :=
  if t % 2 = 0 then .base (.ADDI .x7 .x0 (BitVec.ofNat 12 (flatKey (t / 2))))
  else .base (.BEQ .x5 .x7 (BitVec.ofNat 13 (4 * (flatStart (t / 2) - (5 + t)))))

/-- `block b len f`: the code words at indices `b .. b + len - 1` decode to `f 0 .. f (len - 1)`. -/
def CodeAt (b len : Nat) (f : Nat → Instruction) : Prop :=
  ∀ t < len, (image.code[b + t]?).bind decodeInstruction = some (f t)

theorem fetch_at {s : State} {b len t : Nat} {f : Nat → Instruction}
    (code : CodeAt b len f) (ht : t < len) (pc : s.pc = word (4096 + 4 * (b + t))) :
    fetch image s = some (f t) := by
  have decoded := code t ht
  have bounded : b + t < 2 ^ 40 := by
    by_cases h : b + t < image.code.length
    · rw [image_length] at h
      omega
    · rw [List.getElem?_eq_none (by omega)] at decoded
      simp at decoded
  exact fetch_of_code image s (b + t) (f t) bounded pc decoded

theorem codeAt_mono {b len len' : Nat} {f : Nat → Instruction} (h : CodeAt b len f)
    (le : len' ≤ len) : CodeAt b len' f :=
  fun t ht => h t (by omega)

theorem codeAt_shift {b len : Nat} {f : Nat → Instruction} (h : CodeAt b len f) (a : Nat)
    (ha : a ≤ len) : CodeAt (b + a) (len - a) (fun t => f (a + t)) := by
  intro t ht
  have := h (a + t) (by omega)
  rwa [show b + (a + t) = b + a + t by omega] at this

theorem codeAt_append {b l1 l2 : Nat} {f g : Nat → Instruction}
    (h1 : CodeAt b l1 f) (h2 : CodeAt (b + l1) l2 g) :
    CodeAt b (l1 + l2) (fun t => if t < l1 then f t else g (t - l1)) := by
  intro t ht
  by_cases lt : t < l1
  · simp only [lt, ite_true]; exact h1 t lt
  · simp only [lt, ite_false]
    have := h2 (t - l1) (by omega)
    rwa [show b + l1 + (t - l1) = b + t by omega] at this



instance (b len : Nat) (f : Nat → Instruction) : Decidable (CodeAt b len f) := by
  unfold CodeAt; infer_instance

/-! ## The image matches its templates -/

theorem code_prologue : CodeAt 0 5 prologueInstr := by decide +kernel
theorem code_dispatch : CodeAt 5 16 dispatchInstr := by decide +kernel
theorem code_big_setup : CodeAt 21 4 (bigSetup 9) := by decide +kernel
theorem code_big_main : CodeAt 25 (loopLen 5 9 16) (loopInstr 5 9 16 .x17) := by decide +kernel
theorem code_big_tail : CodeAt 284 (loopLen 5 9 1) (loopInstr 5 9 1 .x15) := by decide +kernel
theorem code_big_halt : CodeAt 303 3 haltInstr := by decide +kernel
theorem code_flat_loop : ∀ i < 8, CodeAt (flatStart i) (loopLen (flatInput i) (flatOutput i) 1)
    (loopInstr (flatInput i) (flatOutput i) 1 .x15) := by decide +kernel
theorem code_flat_halt : ∀ i < 8, CodeAt (flatStart i + loopLen (flatInput i) (flatOutput i) 1) 3
    haltInstr := by decide +kernel

end HermiteSVP.Unrolled
