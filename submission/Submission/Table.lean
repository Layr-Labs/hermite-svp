import RiscvArtifact

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvZkvm.Rv64

abbrev limit : Nat := 16
abbrev image := RiscvArtifact.image

def entry (n : Nat) := 2*(limit-n)
def body (n : Nat) := 2*(limit-1)+n*n+2*n-8
def pcAt (pos : Nat) := BitVec.ofNat 64 (4096+4*pos)

private def baseDecode (i : Nat) : Option Instr := do
  let .base op ← (image.code[i]?).bind decodeInstruction | none
  return op

private theorem decoding {i : Nat} {op : Instr} (h : baseDecode i = some op) :
    (image.code[i]?).bind decodeInstruction = some (.base op) := by
  unfold baseDecode at h
  cases e : (image.code[i]?).bind decodeInstruction with
  | none => simp [e] at h
  | some x => cases x <;> simp [e] at h; subst op; rfl

def li (n : Nat) := Instr.ADDI .x6 .x0 (BitVec.ofNat 12 n)
def branch (n : Nat) := Instr.BEQ .x12 .x6 (BitVec.ofNat 13 (4*(body n - (entry n+1))))
def load (n i : Nat) := Instr.LD .x7 .x10 (BitVec.ofNat 12 (8*(1+n*i)))
def store (i : Nat) := Instr.SD .x11 .x7 (BitVec.ofNat 12 (8*i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
private theorem checked : ∀ n : Fin (limit+1), 2 ≤ n.val →
  baseDecode (entry n) = some (li n) ∧ baseDecode (entry n+1) = some (branch n) ∧
  pcAt (entry n+1) + signExtend13 (BitVec.ofNat 13 (4*(body n - (entry n+1)))) = pcAt (body n) ∧
  signExtend12 (BitVec.ofNat 12 n.val) = BitVec.ofNat 64 n.val ∧
  baseDecode (body n + 2*n) = some (.ADDI .x5 .x0 1) ∧
  baseDecode (body n + 2*n+1) = some (.ADDI .x10 .x0 0) ∧
  baseDecode (body n + 2*n+2) = some .ECALL ∧
  ∀ i : Fin n.val, baseDecode (body n + 2*i) = some (load n i) ∧
    baseDecode (body n + 2*i+1) = some (store i) ∧
    signExtend12 (BitVec.ofNat 12 (8*(1+n.val*i))) = BitVec.ofNat 64 (8*(1+n.val*i)) ∧
    signExtend12 (BitVec.ofNat 12 (8*i.val)) = BitVec.ofNat 64 (8*i.val) := by decide

theorem dispatch_words (n : Nat) (lo : 2 ≤ n) (hi : n ≤ limit) :
    (image.code[entry n]?).bind decodeInstruction = some (.base (li n)) ∧
    (image.code[entry n+1]?).bind decodeInstruction = some (.base (branch n)) ∧
    pcAt (entry n+1) + signExtend13 (BitVec.ofNat 13 (4*(body n - (entry n+1)))) = pcAt (body n) ∧
    signExtend12 (BitVec.ofNat 12 n) = BitVec.ofNat 64 n := by
  obtain ⟨a,b,c,d,_⟩ := checked ⟨n,by omega⟩ lo
  exact ⟨decoding a, decoding b,c,d⟩

theorem row_words (n i : Nat) (lo : 2 ≤ n) (hi : n ≤ limit) (row : i < n) :
    (image.code[body n + 2*i]?).bind decodeInstruction = some (.base (load n i)) ∧
    (image.code[body n + 2*i+1]?).bind decodeInstruction = some (.base (store i)) ∧
    signExtend12 (BitVec.ofNat 12 (8*(1+n*i))) = BitVec.ofNat 64 (8*(1+n*i)) ∧
    signExtend12 (BitVec.ofNat 12 (8*i)) = BitVec.ofNat 64 (8*i) := by
  have good := checked ⟨n,by omega⟩ lo
  obtain ⟨a,b,c,d⟩ := good.2.2.2.2.2.2.2 ⟨i,row⟩
  exact ⟨decoding a, decoding b,c,d⟩

theorem halt_words (n : Nat) (lo : 2 ≤ n) (hi : n ≤ limit) :
    (image.code[body n + 2*n]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) ∧
    (image.code[body n + 2*n+1]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) ∧
    (image.code[body n + 2*n+2]?).bind decodeInstruction = some (.base .ECALL) := by
  obtain ⟨_,_,_,_,a,b,c,_⟩ := checked ⟨n,by omega⟩ lo
  exact ⟨decoding a, decoding b, decoding c⟩

end HermiteSVP.FirstColumnCopy
