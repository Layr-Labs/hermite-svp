import Submission.Input
import Submission.Layout
import Submission.SignExtend
import Submission.FirstColumn
import OutputCapacity

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace HermiteSVP.FirstColumn

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter

private def col0 {k : Nat} (basis : Basis k) (i : Fin k) : Int :=
  basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩

private def InMem (p k : Nat) (basis : Basis k) (s : State) : Prop :=
  ∀ (i : Fin k) (t : Nat), t < inputLimbs p →
    s.getMem (word (src p k i.val t)) = signedLimb (col0 basis i) t

private def OutMem (p k a b : Nat) (basis : Basis k) (s : State) (written : Fin k → Nat → Prop) : Prop :=
  ∀ (i : Fin k) (u : Nat), u < outputLimbs p a b → written i u →
    s.getMem (word (dst p k a b i.val u)) = signedLimb (col0 basis i) u

private def rowWritten (k i t : Nat) (r : Fin k) (u : Nat) : Prop :=
  r.val < i ∨ (r.val = i ∧ u < t)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem encoded_ne {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have heq := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
  exact h heq

private theorem word_src_ne_dst {p k i i' t u : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (hi : i < k) (hi' : i' < k) (ht : t < inputLimbs p)
    (hu : u < outputLimbs p (2^149) 1) :
    word (src p k i t) ≠ word (dst p k (2^149) 1 i' u) :=
  encoded_ne (src_lt hk hkp hp hi ht) (dst_lt hk hkp hp hi' hu)
    (src_ne_dst hk hkp hp hi hi' ht hu)

private theorem word_dst_ne_dst {p k i i' u u' : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (hi : i < k) (hi' : i' < k) (hu : u < outputLimbs p (2^149) 1)
    (hu' : u' < outputLimbs p (2^149) 1) (h : (i, u) ≠ (i', u')) :
    word (dst p k (2^149) 1 i u) ≠ word (dst p k (2^149) 1 i' u') :=
  encoded_ne (dst_lt hk hkp hp hi hu) (dst_lt hk hkp hp hi' hu')
    (dst_ne_dst hi hi' hu hu' h)

private theorem rowWritten_step {k i t : Nat} :
    (fun (r : Fin k) u => rowWritten k i t r u ∨ (r.val = i ∧ u = t)) = rowWritten k i (t + 1) := by
  funext r u
  apply propext
  simp only [rowWritten]
  omega

private theorem outMem_store {p k i u : Nat} {basis : Basis k} {s : State}
    {written : Fin k → Nat → Prop} (h : OutMem p k (2^149) 1 basis s written)
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512) (hi : i < k)
    (hu : u < outputLimbs p (2^149) 1) (v : Word)
    (hv : v = signedLimb (col0 basis ⟨i, hi⟩) u)
    (hne : ∀ r u', written r u' → (r.val, u') ≠ (i, u)) :
    OutMem p k (2^149) 1 basis (s.setMem (word (dst p k (2^149) 1 i u)) v)
      (fun r u' => written r u' ∨ (r.val = i ∧ u' = u)) := by
  intro r u' hu' hr
  rw [readMem_writeMem]
  by_cases heq : (r.val, u') = (i, u)
  · have hri : r.val = i := congrArg Prod.fst heq
    have huu : u' = u := congrArg Prod.snd heq
    subst hri
    subst huu
    rw [if_pos rfl, hv]
  · rw [if_neg]
    · have heq' : ¬ (r.val = i ∧ u' = u) := by
        intro hc
        exact heq (Prod.ext hc.1 hc.2)
      exact h r u' hu' (hr.resolve_right heq')
    · apply word_dst_ne_dst hk hkp hp r.isLt hi hu' hu
      exact heq

private theorem inMem_store {p k i u : Nat} {basis : Basis k} {s : State}
    (h : InMem p k basis s) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (hi : i < k) (hu : u < outputLimbs p (2^149) 1) (v : Word) :
    InMem p k basis (s.setMem (word (dst p k (2^149) 1 i u)) v) := by
  intro r t ht
  rw [readMem_writeMem, if_neg]
  · exact h r t ht
  · exact word_src_ne_dst hk hkp hp r.isLt hi ht hu

private theorem outMem_mono {p k a b : Nat} {basis : Basis k} {s : State}
    {w w' : Fin k → Nat → Prop} (h : OutMem p k a b basis s w)
    (hw : ∀ r u, w' r u → w r u) : OutMem p k a b basis s w' :=
  fun r u hu hr => h r u hu (hw r u hr)

/-- State at the branch ending the copy loop; `t` counts copied limbs. -/
private structure CopyState (p k : Nat) (basis : Basis k) (s : State) (i t : Nat) : Prop where
  pc : s.pc = if t < inputLimbs p then word (4096 + 4*8) else word (4096 + 4*14)
  s1 : s.getReg .x9 = word (src p k i 0)
  a0 : s.getReg .x10 = word (dst p k (2^149) 1 i 0)
  a1 : s.getReg .x11 = word (k - i)
  s2 : s.getReg .x18 = word (stride p k)
  a2 : s.getReg .x12 = word k
  a3 : s.getReg .x13 = word (inputLimbs p)
  a4 : s.getReg .x14 = word (outputLimbs p (2^149) 1)
  s3 : s.getReg .x19 = word (src p k i t)
  s4 : s.getReg .x20 = word (dst p k (2^149) 1 i t)
  s0 : s.getReg .x8 = word (inputLimbs p - t)
  inMem : InMem p k basis s
  outMem : OutMem p k (2^149) 1 basis s (rowWritten k i t)

private theorem decrement {n i : Nat} (hi : i < n) :
    word (n - i) + signExtend12 (-1) = word (n - (i + 1)) := by
  unfold word
  rw [show n - i = (n - (i + 1)) + 1 by omega, BitVec.ofNat_add]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl,
    BitVec.add_zero]

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem add_zero_word (a : Nat) : word a + signExtend12 (0 : BitVec 12) = word a := by
  rw [show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]

private theorem advance_word {a : Nat} : word a + signExtend12 (8 : BitVec 12) = word (a + 8) := by
  unfold word
  rw [show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

private theorem src_step (p k i t : Nat) : src p k i t + 8 = src p k i (t + 1) := by
  unfold src
  ring

private theorem dst_step (p k a b i u : Nat) : dst p k a b i u + 8 = dst p k a b i (u + 1) := by
  unfold dst
  ring

private theorem src_mem {p k i t : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (hi : i < k) (ht : t < inputLimbs p) : src p k i t + 8 ≤ MEMORY_BYTES := by
  have h := src_upper hk hi ht
  have hb : inputBytes p k ≤ 6291464 := inputBytes_le (k := k) (p := p) (by omega) hp
  unfold src riscvDimensionOutputBase DIMENSION_INPUT_BASE at *
  unfold MEMORY_BYTES
  omega

private theorem src_align (p k i t : Nat) : src p k i t % 8 = 0 := by
  unfold src DIMENSION_INPUT_BASE
  omega

private theorem dst_mem {p k i u : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512)
    (hi : i < k) (hu : u < outputLimbs p (2^149) 1) :
    dst p k (2^149) 1 i u + 8 ≤ MEMORY_BYTES := by
  have h := dst_upper (a := (2^149)) (b := 1) hi hu
  have hiB : inputBytes p k ≤ 6291464 := inputBytes_le (k := k) (p := p) (by omega) hp
  have hoB : outputBytes p k (2^149) 1 ≤ 20480 := outputBytes_le (k := k) (p := p) (by omega) hp
  unfold dst riscvDimensionOutputBase DIMENSION_INPUT_BASE at *
  unfold MEMORY_BYTES
  omega

private theorem dst_align (p k a b i u : Nat) : dst p k a b i u % 8 = 0 := by
  unfold dst riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE
  omega

private theorem bne_pc (s : State) (a b : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE a b off)).pc =
      if s.getReg a != s.getReg b then s.pc + signExtend13 off else s.pc + 4 := by
  simp only [execInstrBr]
  split <;> rfl

private theorem bne_getReg (s : State) (a b : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE a b off)).getReg r = s.getReg r := by
  simp only [execInstrBr]
  split <;> rfl

private theorem bne_mem (s : State) (a b : Reg) (off : BitVec 13) :
    (execInstrBr s (.BNE a b off)).mem = s.mem := by
  simp only [execInstrBr]
  split <;> rfl


-- Setup: compute the input row stride and initialize the cursors.
def u1 (s : State) : State := execInstrBr s (.SLLI .x18 .x13 3)
def u2 (s : State) : State := execInstrBr (u1 s) (.MUL .x18 .x12 .x18)
def u3 (s : State) : State := execInstrBr (u2 s) (.ADDI .x9 .x10 8)
def u4 (s : State) : State := execInstrBr (u3 s) (.ADDI .x10 .x11 0)
def u5 (s : State) : State := execInstrBr (u4 s) (.ADDI .x11 .x12 0)

-- Row prologue.
def r1 (s : State) : State := execInstrBr s (.ADDI .x19 .x9 0)
def r2 (s : State) : State := execInstrBr (r1 s) (.ADDI .x20 .x10 0)
def r3 (s : State) : State := execInstrBr (r2 s) (.ADDI .x8 .x13 0)

-- Copy loop body.
def c1 (s : State) : State := execInstrBr s (.LD .x7 .x19 0)
def c2 (s : State) : State := execInstrBr (c1 s) (.SD .x20 .x7 0)
def c3 (s : State) : State := execInstrBr (c2 s) (.ADDI .x19 .x19 8)
def c4 (s : State) : State := execInstrBr (c3 s) (.ADDI .x20 .x20 8)
def c5 (s : State) : State := execInstrBr (c4 s) (.ADDI .x8 .x8 (-1))
def c6 (s : State) : State := execInstrBr (c5 s) (.BNE .x8 .x0 (-20))

-- Sign extraction after the copy loop.
def g1 (s : State) : State := execInstrBr s (.LD .x7 .x19 (-8))
def g2 (s : State) : State := execInstrBr (g1 s) (.SRAI .x21 .x7 63)
def g3 (s : State) : State := execInstrBr (g2 s) (.SUB .x22 .x14 .x13)

-- Fill loop body.
def f0 (s : State) : State := execInstrBr s (.BEQ .x22 .x0 20)
def f1 (s : State) : State := execInstrBr (f0 s) (.SD .x20 .x21 0)
def f2 (s : State) : State := execInstrBr (f1 s) (.ADDI .x20 .x20 8)
def f3 (s : State) : State := execInstrBr (f2 s) (.ADDI .x22 .x22 (-1))
def f4 (s : State) : State := execInstrBr (f3 s) (.JAL .x0 (-16))

-- Row completion.
def d1 (s : State) : State := execInstrBr s (.ADD .x9 .x9 .x18)
def d2 (s : State) : State := execInstrBr (d1 s) (.ADDI .x10 .x20 0)
def d3 (s : State) : State := execInstrBr (d2 s) (.ADDI .x11 .x11 (-1))
def d4 (s : State) : State := execInstrBr (d3 s) (.BNE .x11 .x0 (-80))

-- Halt sequence.
def h1 (s : State) : State := execInstrBr s (.ADDI .x5 .x0 1)
def h2 (s : State) : State := execInstrBr (h1 s) (.ADDI .x10 .x0 0)



private theorem c5_preserved (s : State) :
    (c5 s).getReg .x9 = s.getReg .x9 ∧
    (c5 s).getReg .x10 = s.getReg .x10 ∧
    (c5 s).getReg .x11 = s.getReg .x11 ∧
    (c5 s).getReg .x18 = s.getReg .x18 ∧
    (c5 s).getReg .x12 = s.getReg .x12 ∧
    (c5 s).getReg .x13 = s.getReg .x13 ∧
    (c5 s).getReg .x14 = s.getReg .x14 := by
  simp [c5, c4, c3, c2, c1, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem]

private theorem c5_x19 (s : State) : (c5 s).getReg .x19 = (c3 s).getReg .x19 := by
  simp [c5, c4, c3, c2, c1, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem]

private theorem c5_x20 (s : State) : (c5 s).getReg .x20 = (c4 s).getReg .x20 := by
  simp [c5, c4, c3, c2, c1, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem]

private theorem c2_x19 (s : State) : (c2 s).getReg .x19 = s.getReg .x19 := by
  simp [c2, c1, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem]

private theorem c3_x20 (s : State) : (c3 s).getReg .x20 = s.getReg .x20 := by
  simp [c3, c2, c1, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem]

private theorem c4_x8 (s : State) : (c4 s).getReg .x8 = s.getReg .x8 := by
  simp [c4, c3, c2, c1, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem]

private theorem copy_run {p k i t : Nat} {basis : Basis k} {s : State}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512) (hi : i < k) (ht : t < inputLimbs p)
    (row : CopyState p k basis s i t) :
    GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (c6 s) 6 6 := by
  have pc : s.pc = word (4096 + 4*8) := row.pc.trans (if_pos ht)
  have at1 : (c1 s).pc = word (4096 + 4*9) := by
    rw [show (c1 s).pc = s.pc + 4 from rfl, pc]; rfl
  have at2 : (c2 s).pc = word (4096 + 4*10) := by
    rw [show (c2 s).pc = (c1 s).pc + 4 from rfl, at1]; rfl
  have at3 : (c3 s).pc = word (4096 + 4*11) := by
    rw [show (c3 s).pc = (c2 s).pc + 4 from rfl, at2]; rfl
  have at4 : (c4 s).pc = word (4096 + 4*12) := by
    rw [show (c4 s).pc = (c3 s).pc + 4 from rfl, at3]; rfl
  have at5 : (c5 s).pc = word (4096 + 4*13) := by
    rw [show (c5 s).pc = (c4 s).pc + 4 from rfl, at4]; rfl
  have hsrc : s.getReg .x19 + signExtend12 (0 : BitVec 12) = word (src p k i t) := by
    rw [row.s3, add_zero_word]
  have hdst : s.getReg .x20 + signExtend12 (0 : BitVec 12) = word (dst p k (2^149) 1 i t) := by
    rw [row.s4, add_zero_word]
  have huOut : t < outputLimbs p (2^149) 1 := lt_of_lt_of_le ht (inputLimbs_le_outputLimbs p)
  have loadOK : accessValid (s.getReg .x19 + signExtend12 (0 : BitVec 12)) 8 = true := by
    rw [hsrc]
    exact access_word (src_mem hk hkp hp hi ht) (src_align p k i t)
  have storeOK : accessValid ((c1 s).getReg .x20 + signExtend12 (0 : BitVec 12)) 8 = true := by
    have heq : (c1 s).getReg .x20 + signExtend12 (0 : BitVec 12) = word (dst p k (2^149) 1 i t) := by
      change s.getReg .x20 + signExtend12 (0 : BitVec 12) = _
      exact hdst
    rw [heq]
    exact access_word (dst_mem hk hkp hp hi huOut) (dst_align p k (2^149) 1 i t)
  have loaded : (c1 s).getReg .x7 = signedLimb (col0 basis ⟨i, hi⟩) t := by
    change s.getMem (s.getReg .x19 + signExtend12 (0 : BitVec 12)) = _
    rw [hsrc, row.inMem ⟨i, hi⟩ t ht]
  have load : GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (c1 s) 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code program s 8 (.base (.LD .x7 .x19 0)) (by decide) pc rfl)
    · change (dimensionRegions p k program spaceBound (2^149) 1).permits program
        (s.getReg .x19 + signExtend12 (0 : BitVec 12)).toNat 8 false = true
      rw [hsrc]
      exact source_permitted hk hkp hp spaceBound (2^149) 1 hi ht
    change (if accessValid (s.getReg .x19 + signExtend12 (0 : BitVec 12)) 8 then some (c1 s) else none) = _
    rw [loadOK]
    rfl
  have store : GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program (c1 s) (c2 s) 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code program (c1 s) 9 (.base (.SD .x20 .x7 0)) (by decide) at1 rfl)
    · change (dimensionRegions p k program spaceBound (2^149) 1).permits program
        ((c1 s).getReg .x20 + signExtend12 (0 : BitVec 12)).toNat 8 true = true
      have heq : (c1 s).getReg .x20 + signExtend12 (0 : BitVec 12) = word (dst p k (2^149) 1 i t) := by
        change s.getReg .x20 + signExtend12 (0 : BitVec 12) = _
        exact hdst
      rw [heq]
      exact destination_permitted hk hkp hp spaceBound (2^149) 1 hi huOut (outputBytes_le (by omega) hp)
    change (if accessValid ((c1 s).getReg .x20 + signExtend12 (0 : BitVec 12)) 8 then some (c2 s) else none) = _
    rw [storeOK]
    rfl
  have advSrc : GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program (c2 s) (c3 s) 1 1 :=
    GuardedRuns.ordinary (fetch_of_code program (c2 s) 10 (.base (.ADDI .x19 .x19 8)) (by decide) at2 rfl) rfl rfl
  have advDst : GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program (c3 s) (c4 s) 1 1 :=
    GuardedRuns.ordinary (fetch_of_code program (c3 s) 11 (.base (.ADDI .x20 .x20 8)) (by decide) at3 rfl) rfl rfl
  have countDown : GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program (c4 s) (c5 s) 1 1 :=
    GuardedRuns.ordinary (fetch_of_code program (c4 s) 12 (.base (.ADDI .x8 .x8 (-1))) (by decide) at4 rfl) rfl rfl
  have branch : GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program (c5 s) (c6 s) 1 1 :=
    GuardedRuns.ordinary (fetch_of_code program (c5 s) 13 (.base (.BNE .x8 .x0 (-20))) (by decide) at5 rfl) rfl rfl
  exact load.thenDo store |>.thenDo advSrc |>.thenDo advDst |>.thenDo countDown |>.thenDo branch

private theorem c6_preserved (s : State) (r : Reg)
    (hr : r ≠ .x7 ∧ r ≠ .x8 ∧ r ≠ .x19 ∧ r ≠ .x20) :
    (c6 s).getReg r = s.getReg r := by
  change (execInstrBr (c5 s) (.BNE .x8 .x0 (-20))).getReg r = _
  rw [bne_getReg]
  cases r <;> simp_all [c5, c4, c3, c2, c1, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setMem, MachineState.setPC]

private theorem c6_source (s : State) : (c6 s).getReg .x19 = s.getReg .x19 + (8#64) := by
  change (execInstrBr (c5 s) (.BNE .x8 .x0 (-20))).getReg .x19 = _
  rw [bne_getReg, c5_x19]
  change (c2 s).getReg .x19 + signExtend12 (8#12) = _
  rw [c2_x19]
  rfl

private theorem c6_destination (s : State) : (c6 s).getReg .x20 = s.getReg .x20 + (8#64) := by
  change (execInstrBr (c5 s) (.BNE .x8 .x0 (-20))).getReg .x20 = _
  rw [bne_getReg, c5_x20]
  change (c3 s).getReg .x20 + signExtend12 (8#12) = _
  rw [c3_x20]
  rfl

private theorem c5_counter (s : State) : (c5 s).getReg .x8 = s.getReg .x8 + signExtend12 (-1) := by
  change (c4 s).getReg .x8 + signExtend12 (-1) = _
  rw [c4_x8]

private theorem c6_counter (s : State) : (c6 s).getReg .x8 = s.getReg .x8 + signExtend12 (-1) := by
  change (execInstrBr (c5 s) (.BNE .x8 .x0 (-20))).getReg .x8 = _
  rw [bne_getReg, c5_counter]

private theorem c5_pc (s : State) : (c5 s).pc = s.pc + 20#64 := by
  change ((((s.pc + 4#64) + 4#64) + 4#64) + 4#64) + 4#64 = _
  bv_omega

private theorem mem_addi (s : State) (rd rs : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.ADDI rd rs imm)).getMem a = s.getMem a := by
  cases rd <;> rfl

private theorem mem_ld (s : State) (rd rs : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.LD rd rs imm)).getMem a = s.getMem a := by
  cases rd <;> rfl

private theorem mem_sd (s : State) (rs1 rs2 : Reg) (imm : BitVec 12) (a : Word) :
    (execInstrBr s (.SD rs1 rs2 imm)).getMem a =
      if a = s.getReg rs1 + signExtend12 imm then s.getReg rs2 else s.getMem a := by
  simp [execInstrBr, MachineState.getMem, MachineState.setMem, MachineState.setPC]

private theorem mem_bne (s : State) (rs1 rs2 : Reg) (imm : BitVec 13) (a : Word) :
    (execInstrBr s (.BNE rs1 rs2 imm)).getMem a = s.getMem a := by
  simp only [execInstrBr]
  split <;> rfl

private theorem c1_reg20 (s : State) : (c1 s).getReg .x20 = s.getReg .x20 := rfl
private theorem c1_reg7 (s : State) : (c1 s).getReg .x7 = s.getMem (s.getReg .x19) := by
  change s.getMem (s.getReg .x19 + 0#64) = _
  rw [BitVec.add_zero]

private theorem c6_memory_at (s : State) (a : Word) :
    (c6 s).getMem a = if a = s.getReg .x20 then s.getMem (s.getReg .x19) else s.getMem a := by
  rw [c6, mem_bne, c5, mem_addi, c4, mem_addi, c3, mem_addi, c2, mem_sd,
    c1_reg20, c1_reg7, c1, mem_ld]
  change (if a = s.getReg .x20 + 0#64 then s.getMem (s.getReg .x19) else s.getMem a) = _
  rw [BitVec.add_zero]

private theorem c6_memory (s : State) :
    (c6 s).getMem = (s.setMem (s.getReg .x20) (s.getMem (s.getReg .x19))).getMem := by
  funext a
  rw [c6_memory_at, readMem_writeMem]

private theorem copy_invariant {p k i t : Nat} {basis : Basis k} {s : State}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512) (hi : i < k) (ht : t < inputLimbs p)
    (row : CopyState p k basis s i t) :
    CopyState p k basis (c6 s) i (t + 1) := by
  have hu : t < outputLimbs p (2^149) 1 := ht.trans_le (inputLimbs_le_outputLimbs p)
  have counter : (c5 s).getReg .x8 = word (inputLimbs p - (t+1)) := by
    rw [c5_counter, row.s0, decrement ht]
  have at5 : (c5 s).pc = word 4148 := by
    rw [c5_pc, row.pc, if_pos ht]
    decide
  have nextPC : (c6 s).pc = if t+1 < inputLimbs p then word 4128 else word 4152 := by
    change (execInstrBr (c5 s) (.BNE .x8 .x0 (-20))).pc = _
    rw [bne_pc, counter, show (c5 s).getReg .x0 = 0#64 from rfl]
    by_cases more : t+1 < inputLimbs p
    · have hne : word (inputLimbs p - (t+1)) ≠ 0#64 :=
        encoded_ne (by have := inputLimbs_le hp; omega) (by decide) (by omega)
      rw [if_pos (by simp [hne] : (word (inputLimbs p - (t+1)) != 0#64) = true), if_pos more, at5]
      decide
    · have hz : inputLimbs p - (t+1) = 0 := by omega
      rw [hz, if_neg (by decide : ¬ (word 0 != 0#64) = true), if_neg more, at5]
      decide
  have memory : (c6 s).getMem =
      (s.setMem (word (dst p k (2^149) 1 i t)) (signedLimb (col0 basis ⟨i,hi⟩) t)).getMem := by
    rw [c6_memory, row.s4, row.s3, row.inMem ⟨i,hi⟩ t ht]
  have inputs := inMem_store row.inMem hk hkp hp hi hu (signedLimb (col0 basis ⟨i,hi⟩) t)
  have outputs := outMem_store row.outMem hk hkp hp hi hu
    (signedLimb (col0 basis ⟨i,hi⟩) t) rfl
    (by
      intro r u hr heq
      have hri := congrArg Prod.fst heq
      have huu := congrArg Prod.snd heq
      simp only [rowWritten] at hr
      simp only [Prod.fst, Prod.snd] at hri huu
      omega)
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (c6_preserved s .x9 (by decide)).trans row.s1
  · exact (c6_preserved s .x10 (by decide)).trans row.a0
  · exact (c6_preserved s .x11 (by decide)).trans row.a1
  · exact (c6_preserved s .x18 (by decide)).trans row.s2
  · exact (c6_preserved s .x12 (by decide)).trans row.a2
  · exact (c6_preserved s .x13 (by decide)).trans row.a3
  · exact (c6_preserved s .x14 (by decide)).trans row.a4
  · rw [c6_source, row.s3]
    exact (advance_word (a := src p k i t)).trans (congrArg word (src_step p k i t))
  · rw [c6_destination, row.s4]
    exact (advance_word (a := dst p k (2^149) 1 i t)).trans (congrArg word (dst_step p k (2^149) 1 i t))
  · rw [c6_counter, row.s0, decrement ht]
  · intro r u hu
    rw [memory]
    exact inputs r u hu
  · intro r u hu hr
    rw [memory]
    apply outputs r u hu
    simp only [rowWritten] at hr ⊢
    omega

private theorem copy_step {p k i t : Nat} {basis : Basis k} {s : State}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512) (hi : i < k) (ht : t < inputLimbs p)
    (row : CopyState p k basis s i t) :
    ∃ next, GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s next 6 6 ∧
      CopyState p k basis next i (t + 1) := by
  exact ⟨c6 s, copy_run hk hkp hp hi ht row, copy_invariant hk hkp hp hi ht row⟩


private theorem copy_all {p k i : Nat} {basis : Basis k} {s : State}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 512) (hi : i < k)
    (row : CopyState p k basis s i 0) (t : Nat) (ht : t ≤ inputLimbs p) :
    ∃ finish, GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1)
      program s finish (6*t) (6*t) ∧ CopyState p k basis finish i t := by
  induction t with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, row⟩
  | succ t ih =>
    obtain ⟨mid, run, inv⟩ := ih (by omega)
    obtain ⟨finish, step, inv'⟩ := copy_step hk hkp hp hi (by omega) inv
    exact ⟨finish, by simpa only [Nat.mul_succ] using run.thenDo step, inv'⟩

private def saved (p k i : Nat) (s : State) : Prop :=
  s.getReg .x9 = word (src p k i 0) ∧
  s.getReg .x10 = word (dst p k (2^149) 1 i 0) ∧
  s.getReg .x11 = word (k-i) ∧
  s.getReg .x18 = word (stride p k) ∧
  s.getReg .x12 = word k ∧
  s.getReg .x13 = word (inputLimbs p) ∧
  s.getReg .x14 = word (outputLimbs p (2^149) 1)

private def savedReg (r : Reg) : Prop :=
  r = .x9 ∨ r = .x10 ∨ r = .x11 ∨ r = .x18 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14

private theorem saved_transfer {p k i : Nat} {s t : State} (h : saved p k i s)
    (regs : ∀ r, savedReg r → t.getReg r = s.getReg r) : saved p k i t := by
  rcases h with ⟨h9,h10,h11,h18,h12,h13,h14⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact (regs _ (by simp [savedReg])).trans h9
                  | exact (regs _ (by simp [savedReg])).trans h10
                  | exact (regs _ (by simp [savedReg])).trans h11
                  | exact (regs _ (by simp [savedReg])).trans h18
                  | exact (regs _ (by simp [savedReg])).trans h12
                  | exact (regs _ (by simp [savedReg])).trans h13
                  | exact (regs _ (by simp [savedReg])).trans h14

private theorem copy_saved {p k i t : Nat} {basis : Basis k} {s : State}
    (h : CopyState p k basis s i t) : saved p k i s :=
  ⟨h.s1,h.a0,h.a1,h.s2,h.a2,h.a3,h.a4⟩

private structure AtRow (p k : Nat) (basis : Basis k) (i : Nat) (s : State) : Prop where
  pc : s.pc = if i < k then word 4116 else word 4200
  regs : saved p k i s
  input : InMem p k basis s
  output : OutMem p k (2^149) 1 basis s (rowWritten k i 0)

private theorem r3_pc (s : State) : (r3 s).pc = s.pc + 12#64 := by
  change ((s.pc+4#64)+4#64)+4#64 = _
  bv_omega
private theorem r3_memory (s : State) : (r3 s).getMem = s.getMem := by
  funext a
  rw [r3, mem_addi, r2, mem_addi, r1, mem_addi]
private theorem r3_preserved (s : State) (r : Reg) (h : savedReg r) :
    (r3 s).getReg r = s.getReg r := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [r3,r2,r1,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
private theorem r3_source (s : State) : (r3 s).getReg .x19 = s.getReg .x9 := by
  simp [r3,r2,r1,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
private theorem r3_destination (s : State) : (r3 s).getReg .x20 = s.getReg .x10 := by
  simp [r3,r2,r1,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
private theorem r3_count (s : State) : (r3 s).getReg .x8 = s.getReg .x13 := by
  simp [r3,r2,r1,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

private theorem row_prologue {p k i : Nat} {basis : Basis k} {s : State}
    (hk : 0<k) (hkp : k≤p) (hi : i<k) (row : AtRow p k basis i s) :
    GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (r3 s) 3 3 ∧
      CopyState p k basis (r3 s) i 0 := by
  have pc : s.pc = word 4116 := row.pc.trans (if_pos hi)
  have pc1 : (r1 s).pc = word 4120 := by change s.pc+4 = _; rw [pc]; rfl
  have pc2 : (r2 s).pc = word 4124 := by change (r1 s).pc+4 = _; rw [pc1]; rfl
  have run1 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program s 5 (.base (.ADDI .x19 .x9 0)) (by decide) pc rfl) rfl rfl
  have run2 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (r1 s) 6 (.base (.ADDI .x20 .x10 0)) (by decide) pc1 rfl) rfl rfl
  have run3 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (r2 s) 7 (.base (.ADDI .x8 .x13 0)) (by decide) pc2 rfl) rfl rfl
  refine ⟨run1.thenDo run2 |>.thenDo run3, ?_⟩
  have keep := saved_transfer row.regs (r3_preserved s)
  rcases keep with ⟨h9,h10,h11,h18,h12,h13,h14⟩
  refine ⟨?_,h9,h10,h11,h18,h12,h13,h14,?_,?_,?_,?_,?_⟩
  · rw [r3_pc, pc, if_pos (inputLimbs_pos (by omega))]; decide
  · exact (r3_source s).trans row.regs.1
  · exact (r3_destination s).trans row.regs.2.1
  · simpa using (r3_count s).trans row.regs.2.2.2.2.2.1
  · intro r t ht; rw [r3_memory]; exact row.input r t ht
  · intro r t ht hw; rw [r3_memory]; exact row.output r t ht hw


private theorem word_sub {a b : Nat} (h : b ≤ a) : word a - word b = word (a-b) := by
  calc
    word a - word b = (word (a-b) + word b) - word b := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
    _ = _ := BitVec.add_sub_cancel _ _

private theorem input_slot_fits {p k : Nat} {basis : Basis k} (input : RiscvDimensionInput p basis)
    (i : Fin k) : |col0 basis i| < (2:Int)^(64*inputLimbs p-1) := by
  have room : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p :=
    (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
  have h := input.2 i ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have bound := h.trans_le (Nat.pow_le_pow_right (by decide) (show riscvDimensionEntryBits p ≤ 64*inputLimbs p-1 by omega))
  rw [← Int.natCast_natAbs]
  exact_mod_cast bound

private structure FillState (p k : Nat) (basis : Basis k) (i u : Nat) (s : State) : Prop where
  pc : s.pc = word 4164
  regs : saved p k i s
  cursor : s.getReg .x20 = word (dst p k (2^149) 1 i u)
  count : s.getReg .x22 = word (outputLimbs p (2^149) 1 - u)
  sign : ∀ hi : i<k, s.getReg .x21 = signFill (col0 basis ⟨i,hi⟩)
  input : InMem p k basis s
  output : OutMem p k (2^149) 1 basis s (rowWritten k i u)

private theorem g3_pc (s : State) : (g3 s).pc = s.pc + 12#64 := by
  change ((s.pc+4#64)+4#64)+4#64 = _
  bv_omega
private theorem g3_preserved (s : State) (r : Reg) (h : savedReg r) :
    (g3 s).getReg r = s.getReg r := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [g3,g2,g1,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
private theorem g3_cursor (s : State) : (g3 s).getReg .x20 = s.getReg .x20 := rfl
private theorem g3_count (s : State) : (g3 s).getReg .x22 = s.getReg .x14 - s.getReg .x13 := rfl
private theorem g3_sign (s : State) : (g3 s).getReg .x21 =
    (s.getMem (s.getReg .x19 + signExtend12 (-8))).sshiftRight 63 := rfl
private theorem g3_memory (s : State) : (g3 s).getMem = s.getMem := rfl

private theorem sign_setup {p k i : Nat} {basis : Basis k} {s : State}
    (hk : 0<k) (hkp : k≤p) (hp : p≤512) (hi : i<k)
    (input : RiscvDimensionInput p basis) (row : CopyState p k basis s i (inputLimbs p)) :
    GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (g3 s) 3 3 ∧
    FillState p k basis i (inputLimbs p) (g3 s) := by
  have iwpos := inputLimbs_pos (show 0<p by omega)
  have pc : s.pc = word 4152 := by simpa using row.pc
  have addr : s.getReg .x19 + signExtend12 (-8) = word (src p k i (inputLimbs p-1)) := by
    rw [row.s3]
    have hsrc : src p k i (inputLimbs p) = src p k i (inputLimbs p-1) + 8 := by
      rw [src_step]; congr 1; omega
    rw [hsrc]
    unfold word
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    change word (src p k i (inputLimbs p-1)) + (0#64) = _
    rw [BitVec.add_zero]
  have allowed := source_permitted hk hkp hp spaceBound (2^149) 1 hi (show inputLimbs p - 1 < inputLimbs p by omega)
  have valid := access_word (src_mem hk hkp hp hi (show inputLimbs p - 1 < inputLimbs p by omega))
    (src_align p k i (inputLimbs p-1))
  have run1 : GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (g1 s) 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code program s 14 (.base (.LD .x7 .x19 (-8))) (by decide) pc rfl)
    · change (dimensionRegions p k program spaceBound (2^149) 1).permits program
        (s.getReg .x19+signExtend12 (-8)).toNat 8 false = true
      rw [addr]; exact allowed
    change (if accessValid (s.getReg .x19+signExtend12 (-8)) 8 then some (g1 s) else none) = _
    rw [addr,valid]; rfl
  have pc1 : (g1 s).pc = word 4156 := by change s.pc+4=_; rw [pc]; rfl
  have pc2 : (g2 s).pc = word 4160 := by change (g1 s).pc+4=_; rw [pc1]; rfl
  have run2 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (g1 s) 15 (.base (.SRAI .x21 .x7 63)) (by decide) pc1 rfl) rfl rfl
  have run3 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (g2 s) 16 (.base (.SUB .x22 .x14 .x13)) (by decide) pc2 rfl) rfl rfl
  refine ⟨run1.thenDo run2 |>.thenDo run3, ?_⟩
  refine ⟨?_,saved_transfer (copy_saved row) (g3_preserved s),?_,?_,?_,?_,?_⟩
  · rw [g3_pc,pc]; decide
  · exact (g3_cursor s).trans row.s4
  · rw [g3_count,row.a4,row.a3,word_sub (inputLimbs_le_outputLimbs p)]
  · intro hi'
    rw [g3_sign,addr,row.inMem ⟨i,hi'⟩ (inputLimbs p-1) (by omega)]
    exact sshift_top_sign iwpos (input_slot_fits input ⟨i,hi'⟩)
  · intro r t ht; rw [g3_memory]; exact row.inMem r t ht
  · intro r t ht hw; rw [g3_memory]; exact row.outMem r t ht hw


private theorem beq_pc (s : State) (r1 r2 : Reg) (off : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 off)).pc =
      if s.getReg r1 == s.getReg r2 then s.pc+signExtend13 off else s.pc+4 := by
  simp only [execInstrBr]; split <;> rfl
private theorem beq_reg (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ r1 r2 off)).getReg r = s.getReg r := by
  simp only [execInstrBr]; split <;> rfl
private theorem beq_mem (s : State) (r1 r2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BEQ r1 r2 off)).getMem a = s.getMem a := by
  simp only [execInstrBr]; split <;> rfl
private theorem jal0_reg (s : State) (off : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 off)).getReg r = s.getReg r := rfl
private theorem jal0_mem (s : State) (off : BitVec 21) (a : Word) :
    (execInstrBr s (.JAL .x0 off)).getMem a = s.getMem a := rfl

private theorem f0_reg (s : State) (r : Reg) : (f0 s).getReg r = s.getReg r :=
  beq_reg s .x22 .x0 20 r
private theorem f0_memory (s : State) : (f0 s).getMem = s.getMem := by
  funext a; exact beq_mem s .x22 .x0 20 a
private theorem f4_preserved (s : State) (r : Reg) (h : r ≠ .x20 ∧ r ≠ .x22) :
    (f4 s).getReg r = s.getReg r := by
  rw [f4,jal0_reg]
  have ht : (f3 s).getReg r = (f0 s).getReg r := by
    cases r <;> simp_all [f3,f2,f1,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.setMem]
  exact ht.trans (f0_reg s r)
private theorem f4_cursor (s : State) : (f4 s).getReg .x20 = s.getReg .x20+8#64 := by
  rw [f4,jal0_reg]
  have ht : (f3 s).getReg .x20 = (f0 s).getReg .x20+8#64 := by
    simp [f3,f2,f1,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.setMem,signExtend12]
  rw [ht,f0_reg]
private theorem f4_count (s : State) : (f4 s).getReg .x22 = s.getReg .x22+signExtend12 (-1) := by
  rw [f4,jal0_reg]
  have ht : (f3 s).getReg .x22 = (f0 s).getReg .x22+signExtend12 (-1) := by
    simp [f3,f2,f1,execInstrBr,MachineState.getReg,MachineState.setReg,
      MachineState.setPC,MachineState.setMem]
  rw [ht,f0_reg]
private theorem f4_memory_at (s : State) (a : Word) :
    (f4 s).getMem a = if a=s.getReg .x20 then s.getReg .x21 else s.getMem a := by
  rw [f4,jal0_mem,f3,mem_addi,f2,mem_addi,f1,mem_sd,f0_reg,f0_reg,f0_memory]
  change (if a=s.getReg .x20+0#64 then s.getReg .x21 else s.getMem a)=_
  rw [BitVec.add_zero]
private theorem f4_memory (s : State) :
    (f4 s).getMem = (s.setMem (s.getReg .x20) (s.getReg .x21)).getMem := by
  funext a; rw [f4_memory_at,readMem_writeMem]
private theorem f4_pc (s : State) : (f4 s).pc = (f0 s).pc - 4#64 := by
  change (((f0 s).pc+4#64)+4#64)+4#64+signExtend21 (-16) = _
  rw [show signExtend21 (-16) = 18446744073709551600#64 from rfl]
  bv_omega

private theorem fill_step {p k i u : Nat} {basis : Basis k} {s : State}
    (hk : 0<k) (hkp : k≤p) (hp : p≤512) (hi : i<k)
    (input : RiscvDimensionInput p basis) (low : inputLimbs p ≤ u)
    (hu : u < outputLimbs p (2^149) 1) (row : FillState p k basis i u s) :
    GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (f4 s) 5 5 ∧
      FillState p k basis i (u+1) (f4 s) := by
  have hne : word (outputLimbs p (2^149) 1-u) ≠ 0#64 :=
    encoded_ne (by have := outputLimbs_le hp; omega) (by decide) (by omega)
  have pc0 : (f0 s).pc = word 4168 := by
    rw [f0,beq_pc,row.count,show s.getReg .x0=0#64 from rfl]
    rw [if_neg (by simpa only [beq_iff_eq] using hne : ¬ (word (outputLimbs p (2^149) 1-u)==0#64)=true),row.pc]
    decide
  have pc1 : (f1 s).pc = word 4172 := by change (f0 s).pc+4=_;rw [pc0];rfl
  have pc2 : (f2 s).pc = word 4176 := by change (f1 s).pc+4=_;rw [pc1];rfl
  have pc3 : (f3 s).pc = word 4180 := by change (f2 s).pc+4=_;rw [pc2];rfl
  have addr : (f0 s).getReg .x20+signExtend12 (0#12)=word (dst p k (2^149) 1 i u) := by
    rw [f0_reg,row.cursor]
    change word (dst p k (2^149) 1 i u)+0#64=_
    rw [BitVec.add_zero]
  have run0 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program s 17 (.base (.BEQ .x22 .x0 20)) (by decide) row.pc rfl) rfl rfl
  have run1 : GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program (f0 s) (f1 s) 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code program (f0 s) 18 (.base (.SD .x20 .x21 0)) (by decide) pc0 rfl)
    · change (dimensionRegions p k program spaceBound (2^149) 1).permits program
        ((f0 s).getReg .x20+signExtend12 (0#12)).toNat 8 true=true
      rw [addr];exact destination_permitted hk hkp hp spaceBound (2^149) 1 hi hu (outputBytes_le (by omega) hp)
    change (if accessValid ((f0 s).getReg .x20+signExtend12 (0#12)) 8 then some (f1 s) else none)=_
    rw [addr,access_word (dst_mem hk hkp hp hi hu) (dst_align p k (2^149) 1 i u)];rfl
  have run2 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (f1 s) 19 (.base (.ADDI .x20 .x20 8)) (by decide) pc1 rfl) rfl rfl
  have run3 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (f2 s) 20 (.base (.ADDI .x22 .x22 (-1))) (by decide) pc2 rfl) rfl rfl
  have run4 := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (f3 s) 21 (.base (.JAL .x0 (-16))) (by decide) pc3 rfl) rfl rfl
  have hword : s.getReg .x21 = signedLimb (col0 basis ⟨i,hi⟩) u :=
    (row.sign hi).trans (signedLimb_high (inputLimbs_pos (by omega)) low (input_slot_fits input ⟨i,hi⟩)).symm
  have memory : (f4 s).getMem = (s.setMem (word (dst p k (2^149) 1 i u))
      (signedLimb (col0 basis ⟨i,hi⟩) u)).getMem := by rw [f4_memory,row.cursor,hword]
  have inputs := inMem_store row.input hk hkp hp hi hu (signedLimb (col0 basis ⟨i,hi⟩) u)
  have outputs := outMem_store row.output hk hkp hp hi hu
    (signedLimb (col0 basis ⟨i,hi⟩) u) rfl
    (by intro r t hr heq; have hri:=congrArg Prod.fst heq;have htu:=congrArg Prod.snd heq
        simp only [rowWritten] at hr; simp only [Prod.fst,Prod.snd] at hri htu;omega)
  refine ⟨run0.thenDo run1 |>.thenDo run2 |>.thenDo run3 |>.thenDo run4, ?_⟩
  refine ⟨?_,saved_transfer row.regs ?_,?_,?_,?_,?_,?_⟩
  · rw [f4_pc,pc0];decide
  · intro r hr;apply f4_preserved;rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [f4_cursor,row.cursor]
    exact (advance_word (a:=dst p k (2^149) 1 i u)).trans (congrArg word (dst_step p k (2^149) 1 i u))
  · rw [f4_count,row.count,decrement hu]
  · intro hi';exact (f4_preserved s .x21 (by decide)).trans (row.sign hi')
  · intro r t ht;rw [memory];exact inputs r t ht
  · intro r t ht hw;rw [memory];apply outputs r t ht;simp only [rowWritten] at hw ⊢;omega

private theorem fill_all {p k i u : Nat} {basis : Basis k} {s : State}
    (hk : 0<k) (hkp : k≤p) (hp : p≤512) (hi : i<k)
    (input : RiscvDimensionInput p basis) (low : inputLimbs p ≤ u)
    (row : FillState p k basis i u s) (t : Nat) (ht : u+t ≤ outputLimbs p (2^149) 1) :
    ∃ finish, GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1)
      program s finish (5*t) (5*t) ∧ FillState p k basis i (u+t) finish := by
  induction t with
  | zero => exact ⟨s,GuardedRuns.zero _ _ _,by simpa using row⟩
  | succ t ih =>
    obtain ⟨mid,run,inv⟩:=ih (by omega)
    obtain ⟨step,inv'⟩:=fill_step hk hkp hp hi input (by omega) (by omega) inv
    exact ⟨f4 mid,by simpa only [Nat.mul_succ] using run.thenDo step,by simpa [Nat.add_assoc] using inv'⟩


private structure AtDone (p k : Nat) (basis : Basis k) (i : Nat) (s : State) : Prop where
  pc : s.pc = word 4184
  regs : saved p k i s
  cursor : s.getReg .x20 = word (dst p k (2^149) 1 i (outputLimbs p (2^149) 1))
  input : InMem p k basis s
  output : OutMem p k (2^149) 1 basis s (rowWritten k i (outputLimbs p (2^149) 1))

private theorem fill_done {p k i : Nat} {basis : Basis k} {s : State}
    (row : FillState p k basis i (outputLimbs p (2^149) 1) s) :
    GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (f0 s) 1 1 ∧
      AtDone p k basis i (f0 s) := by
  have count : s.getReg .x22=0#64 := by simpa using row.count
  have run := GuardedRuns.ordinary (regions := dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program s 17 (.base (.BEQ .x22 .x0 20)) (by decide) row.pc rfl) rfl rfl
  refine ⟨run,?_,saved_transfer row.regs (fun r _ => f0_reg s r),
    (f0_reg s .x20).trans row.cursor,?_,?_⟩
  · rw [f0,beq_pc,count,show s.getReg .x0=0#64 from rfl,if_pos (by decide),row.pc];decide
  · intro r t ht;rw [f0_memory];exact row.input r t ht
  · intro r t ht hw;rw [f0_memory];exact row.output r t ht hw

private theorem d3_preserved (s : State) (r : Reg)
    (h : r=.x18 ∨ r=.x12 ∨ r=.x13 ∨ r=.x14) : (d3 s).getReg r=s.getReg r := by
  rcases h with rfl|rfl|rfl|rfl <;>
    simp [d3,d2,d1,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC]
private theorem d3_source (s : State) : (d3 s).getReg .x9=s.getReg .x9+s.getReg .x18 := rfl
private theorem d3_destination (s : State) : (d3 s).getReg .x10=s.getReg .x20 := by
  change s.getReg .x20+0#64=_;rw [BitVec.add_zero]
private theorem d3_count (s : State) : (d3 s).getReg .x11=s.getReg .x11+signExtend12 (-1) := rfl
private theorem d3_pc (s : State) : (d3 s).pc=s.pc+12#64 := by
  change ((s.pc+4#64)+4#64)+4#64=_;bv_omega
private theorem d4_reg (s : State) (r : Reg) : (d4 s).getReg r=(d3 s).getReg r :=
  bne_getReg (d3 s) .x11 .x0 (-80) r
private theorem d4_memory (s : State) : (d4 s).getMem=s.getMem := by
  funext a
  rw [d4,mem_bne,d3,mem_addi,d2,mem_addi]
  rfl
private theorem src_next (p k i : Nat) : src p k i 0 + stride p k=src p k (i+1) 0 := by
  unfold src stride;ring
private theorem dst_next (p k i : Nat) :
    dst p k (2^149) 1 i (outputLimbs p (2^149) 1)=dst p k (2^149) 1 (i+1) 0 := by
  unfold dst;ring

private theorem row_advance {p k i : Nat} {basis : Basis k} {s : State}
    (hkp : k≤p) (hp : p≤512) (hi : i<k) (row : AtDone p k basis i s) :
    GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (d4 s) 4 4 ∧
      AtRow p k basis (i+1) (d4 s) := by
  have pc1 : (d1 s).pc=word 4188 := by change s.pc+4=_;rw [row.pc];rfl
  have pc2 : (d2 s).pc=word 4192 := by change (d1 s).pc+4=_;rw [pc1];rfl
  have pc3 : (d3 s).pc=word 4196 := by rw [d3_pc,row.pc];decide
  have run1:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program s 22 (.base (.ADD .x9 .x9 .x18)) (by decide) row.pc rfl) rfl rfl
  have run2:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (d1 s) 23 (.base (.ADDI .x10 .x20 0)) (by decide) pc1 rfl) rfl rfl
  have run3:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (d2 s) 24 (.base (.ADDI .x11 .x11 (-1))) (by decide) pc2 rfl) rfl rfl
  have run4:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (d3 s) 25 (.base (.BNE .x11 .x0 (-80))) (by decide) pc3 rfl) rfl rfl
  have counter : (d3 s).getReg .x11=word (k-(i+1)) := by
    rw [d3_count,row.regs.2.2.1,decrement hi]
  refine ⟨run1.thenDo run2 |>.thenDo run3 |>.thenDo run4,?_,?_,?_,?_⟩
  · rw [d4,bne_pc,counter,show (d3 s).getReg .x0=0#64 from rfl]
    by_cases more : i+1<k
    · have hne : word (k-(i+1))≠0#64 := encoded_ne (by omega) (by decide) (by omega)
      rw [if_pos (by simpa only [bne_iff_ne] using hne),if_pos more,pc3];decide
    · have hz : k-(i+1)=0 := by omega
      rw [hz,if_neg (by decide : ¬(word 0 != 0#64)=true),if_neg more,pc3];decide
  · rcases row.regs with ⟨h9,h10,h11,h18,h12,h13,h14⟩
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [d4_reg,d3_source,h9,h18,← BitVec.ofNat_add,src_next]
    · rw [d4_reg,d3_destination,row.cursor,dst_next]
    · rw [d4_reg,counter]
    · exact (d4_reg s .x18).trans ((d3_preserved s .x18 (by simp)).trans h18)
    · exact (d4_reg s .x12).trans ((d3_preserved s .x12 (by simp)).trans h12)
    · exact (d4_reg s .x13).trans ((d3_preserved s .x13 (by simp)).trans h13)
    · exact (d4_reg s .x14).trans ((d3_preserved s .x14 (by simp)).trans h14)
  · intro r t ht;rw [d4_memory];exact row.input r t ht
  · intro r t ht hw;rw [d4_memory];apply row.output r t ht;simp only [rowWritten] at hw ⊢;omega

private def rowCost (p : Nat) : Nat := 11+inputLimbs p+5*outputLimbs p (2^149) 1

private theorem whole_row {p k i : Nat} {basis : Basis k} {s : State}
    (hk : 0<k) (hkp : k≤p) (hp : p≤512) (hi : i<k)
    (input : RiscvDimensionInput p basis) (row : AtRow p k basis i s) :
    ∃ finish, GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1)
      program s finish (rowCost p) (rowCost p) ∧ AtRow p k basis (i+1) finish := by
  obtain ⟨prologue,copyStart⟩:=row_prologue hk hkp hi row
  obtain ⟨copied,copyRun,copyEnd⟩:=copy_all hk hkp hp hi copyStart (inputLimbs p) le_rfl
  obtain ⟨signRun,fillStart⟩:=sign_setup hk hkp hp hi input copyEnd
  have widths:=inputLimbs_le_outputLimbs p
  obtain ⟨filled,fillRun,fillEnd⟩:=fill_all hk hkp hp hi input le_rfl fillStart
    (outputLimbs p (2^149) 1-inputLimbs p) (by omega)
  have fillEnd' : FillState p k basis i (outputLimbs p (2^149) 1) filled := by
    convert fillEnd using 1 <;> omega
  obtain ⟨doneRun,doneState⟩:=fill_done fillEnd'
  obtain ⟨advanceRun,nextRow⟩:=row_advance hkp hp hi doneState
  refine ⟨d4 (f0 filled),?_,nextRow⟩
  have combined:=prologue.thenDo copyRun |>.thenDo signRun |>.thenDo fillRun
    |>.thenDo doneRun |>.thenDo advanceRun
  convert combined using 1 <;> unfold rowCost <;> omega

private theorem all_rows {p k : Nat} {basis : Basis k} {s : State}
    (hk : 0<k) (hkp : k≤p) (hp : p≤512) (input : RiscvDimensionInput p basis)
    (row : AtRow p k basis 0 s) (i : Nat) (hi : i≤k) :
    ∃ finish, GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1)
      program s finish (i*rowCost p) (i*rowCost p) ∧ AtRow p k basis i finish := by
  induction i with
  | zero => exact ⟨s,by simpa only [Nat.zero_mul] using GuardedRuns.zero (dimensionRegions p k program spaceBound (2^149) 1) program s,row⟩
  | succ i ih =>
    obtain ⟨mid,run,inv⟩:=ih (by omega)
    obtain ⟨finish,step,inv'⟩:=whole_row hk hkp hp (by omega) input inv
    exact ⟨finish,by simpa only [Nat.succ_mul] using run.thenDo step,inv'⟩


private theorem u5_pc (s : State) : (u5 s).pc=s.pc+20#64 := by
  change ((((s.pc+4#64)+4#64)+4#64)+4#64)+4#64=_;bv_omega
private theorem u5_memory (s : State) : (u5 s).getMem=s.getMem := rfl
private theorem u5_regs (s : State) :
    (u5 s).getReg .x9=s.getReg .x10+8#64 ∧
    (u5 s).getReg .x10=s.getReg .x11 ∧
    (u5 s).getReg .x11=s.getReg .x12 ∧
    (u5 s).getReg .x18=s.getReg .x12*(s.getReg .x13 <<< 3) ∧
    (u5 s).getReg .x12=s.getReg .x12 ∧
    (u5 s).getReg .x13=s.getReg .x13 ∧
    (u5 s).getReg .x14=s.getReg .x14 := by
  simp [u5,u4,u3,u2,u1,execInstrBr,MachineState.getReg,MachineState.setReg,
    MachineState.setPC,signExtend12]
private theorem setup_run (p k : Nat) (s : State) (pc : s.pc=word 4096) :
    GuardedRuns (dimensionRegions p k program spaceBound (2^149) 1) program s (u5 s) 5 6 := by
  have pc1 : (u1 s).pc=word 4100 := by change s.pc+4=_;rw [pc];rfl
  have pc2 : (u2 s).pc=word 4104 := by change (u1 s).pc+4=_;rw [pc1];rfl
  have pc3 : (u3 s).pc=word 4108 := by change (u2 s).pc+4=_;rw [pc2];rfl
  have pc4 : (u4 s).pc=word 4112 := by change (u3 s).pc+4=_;rw [pc3];rfl
  have run1:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program s 0 (.base (.SLLI .x18 .x13 3)) (by decide) pc rfl) rfl rfl
  have run2:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (u1 s) 1 (.base (.MUL .x18 .x12 .x18)) (by decide) pc1 rfl) rfl rfl
  have run3:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (u2 s) 2 (.base (.ADDI .x9 .x10 8)) (by decide) pc2 rfl) rfl rfl
  have run4:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (u3 s) 3 (.base (.ADDI .x10 .x11 0)) (by decide) pc3 rfl) rfl rfl
  have run5:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (u4 s) 4 (.base (.ADDI .x11 .x12 0)) (by decide) pc4 rfl) rfl rfl
  exact run1.thenDo run2 |>.thenDo run3 |>.thenDo run4 |>.thenDo run5

private def initial {k : Nat} (p : Nat) (basis : Basis k) : State :=
  riscvDimensionInitial p program basis spaceBound (2^149) 1

private theorem initial_input {p k : Nat} (hkp : k≤p) (hp : p≤512) (basis : Basis k) :
    InMem p k basis (initial p basis) := by
  intro i t ht
  have h:=dimensionInitial_limb (by omega : p≤1024) hkp program basis spaceBound (2^149) 1 i
    ⟨0,Nat.zero_lt_of_lt i.isLt⟩ t ht
  simpa only [initial,src,col0,Nat.add_zero] using h

private theorem setup_state {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤512) (basis : Basis k) :
    AtRow p k basis 0 (u5 (initial p basis)) := by
  have regs:=u5_regs (initial p basis)
  refine ⟨?_,?_,?_,?_⟩
  · rw [u5_pc,show (initial p basis).pc=word 4096 from rfl,if_pos hk];decide
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · rw [regs.1]
      change word DIMENSION_INPUT_BASE+word 8=word (src p k 0 0)
      rw [← BitVec.ofNat_add]
      congr 1
      simp [src]
    · rw [regs.2.1]
      change word (riscvDimensionOutputBase p k)=word (dst p k (2^149) 1 0 0)
      simp [dst]
    · rw [regs.2.2.1]
      change word k=word (k-0)
      simp
    · rw [regs.2.2.2.1]
      change word k*(word (inputLimbs p) <<< 3)=word (stride p k)
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      change word k*(word (inputLimbs p)*word 8)=word (stride p k)
      rw [← BitVec.ofNat_mul,← BitVec.ofNat_mul]
      apply congrArg word
      unfold stride
      ring
    · exact regs.2.2.2.2.1
    · exact regs.2.2.2.2.2.1
    · exact regs.2.2.2.2.2.2
  · intro i t ht;rw [u5_memory];exact initial_input hkp hp basis i t ht
  · intro i t ht hw;simp [rowWritten] at hw

private theorem decodeSigned_congr {w : Nat} {f g : Nat→BitVec 64}
    (h : ∀ i, i<w → f i=g i) : decodeSigned w f=decodeSigned w g := by
  induction w generalizing f g with
  | zero => rfl
  | succ w ih =>
    cases w with
    | zero => simp only [decodeSigned,h 0 (by omega)]
    | succ w =>
      simp only [decodeSigned]
      rw [h 0 (by omega),ih (f:=fun i=>f (i+1)) (g:=fun i=>g (i+1)) (by intro i hi;apply h;omega)]

private theorem rows_output {p k : Nat} {basis : Basis k} {s : State}
    (hk : 0<k) (hkp : k≤p) (hp : p≤512) (input : RiscvDimensionInput p basis)
    (h : OutMem p k (2^149) 1 basis s (rowWritten k k 0)) :
    riscvDimensionOutput p k (2^149) 1 s = fun i : Fin k=>basis i ⟨0,hk⟩ := by
  funext i
  unfold riscvDimensionOutput
  apply Eq.trans (decodeSigned_congr (g:=signedLimb (basis i ⟨0,hk⟩)) ?_)
  · exact hermite_output_roundTrip hk hkp (by omega) (by decide) input
      (RiscvChallenge.firstColumn_short hk hkp hp basis input).2.2 i
  · intro t ht
    exact h i t ht (Or.inl i.isLt)

private theorem cycle_estimate {p k : Nat} (hkp : k≤p) (hp : p≤512) :
    9+k*rowCost p≤cycleBound := by
  have cost : rowCost p≤39 := by
    unfold rowCost
    have := inputLimbs_le hp
    have := outputLimbs_le hp
    omega
  have total : k*rowCost p≤512*39:=Nat.mul_le_mul (by omega) cost
  unfold cycleBound
  omega

/-- The multi-limb column gatherer succeeds on every admitted input. -/
theorem run {p k : Nat} (basis : Basis k) (hk : 0<k) (hkp : k≤p) (hp : p≤512)
    (input : RiscvDimensionInput p basis) :
    let result:=execute program cycleBound (riscvDimensionInitial p program basis spaceBound (2^149) 1)
      (some (dimensionRegions p k program spaceBound (2^149) 1))
    result.exit=.success ∧ riscvDimensionOutput p k (2^149) 1 result.state=
      (fun i : Fin k=>basis i ⟨0,hk⟩) ∧ result.cycles≤cycleBound := by
  obtain ⟨finish,rows,done⟩:=all_rows hk hkp hp input (setup_state hk hkp hp basis) k le_rfl
  have entry:=setup_run p k (initial p basis) rfl
  have pc : finish.pc=word 4200 := by simpa using done.pc
  have pc1 : (h1 finish).pc=word 4204 := by change finish.pc+4=_;rw [pc];rfl
  have pc2 : (h2 finish).pc=word 4208 := by change (h1 finish).pc+4=_;rw [pc1];rfl
  have run1:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program finish 26 (.base (.ADDI .x5 .x0 1)) (by decide) pc rfl) rfl rfl
  have run2:=GuardedRuns.ordinary (regions:=dimensionRegions p k program spaceBound (2^149) 1)
    (fetch_of_code program (h1 finish) 27 (.base (.ADDI .x10 .x0 0)) (by decide) pc1 rfl) rfl rfl
  have runAll:=entry.thenDo rows |>.thenDo run1 |>.thenDo run2
  have halted:=runAll.halt_success
    (fetch_of_code program (h2 finish) 28 (.base .ECALL) (by decide) pc2 rfl)
    rfl rfl (cycleBound-(8+k*rowCost p))
  have enough:=cycle_estimate hkp hp
  have equation : cycleBound=(5+k*rowCost p+1+1)+(cycleBound-(8+k*rowCost p)+1) := by omega
  have resultEq : execute program cycleBound (initial p basis)
      (some (dimensionRegions p k program spaceBound (2^149) 1)) =
      {exit:=.success,state:=h2 finish,cycles:=9+k*rowCost p} := by
    calc
      _ = execute program ((5+k*rowCost p+1+1)+(cycleBound-(8+k*rowCost p)+1))
          (initial p basis) (some (dimensionRegions p k program spaceBound (2^149) 1)) :=
        congrArg (fun fuel=>execute program fuel (initial p basis)
          (some (dimensionRegions p k program spaceBound (2^149) 1))) equation
      _ = _ := by
        have hc : 6+k*rowCost p+1+1+1=9+k*rowCost p := by omega
        change execute program ((5+k*rowCost p+1+1)+(cycleBound-(8+k*rowCost p)+1))
          (initial p basis) (some (dimensionRegions p k program spaceBound (2^149) 1)) =
          {exit:=.success,state:=h2 finish,cycles:=6+k*rowCost p+1+1+1} at halted
        rw [hc] at halted
        exact halted
  dsimp only
  change (execute program cycleBound (initial p basis) (some (dimensionRegions p k program spaceBound (2^149) 1))).exit=.success ∧
    riscvDimensionOutput p k (2^149) 1 (execute program cycleBound (initial p basis)
      (some (dimensionRegions p k program spaceBound (2^149) 1))).state =
      (fun i : Fin k=>basis i ⟨0,hk⟩) ∧
    (execute program cycleBound (initial p basis) (some (dimensionRegions p k program spaceBound (2^149) 1))).cycles≤cycleBound
  rw [resultEq]
  refine ⟨rfl,?_,enough⟩
  apply rows_output hk hkp hp input
  intro r t ht hw
  change finish.getMem (word (dst p k (2^149) 1 r.val t))=_
  exact done.output r t ht hw

end HermiteSVP.FirstColumn
