import Submission.Table

namespace HermiteSVP.PairLayout
open Riscv RiscvZkvm.Rv64
private abbrev image := FirstColumnCopy.image
private abbrev codeAt (p : Nat) := (image.code[p]?).bind decodeInstruction

private theorem largeWord {n p : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (atP : p < blockLength n) :
    image.code[body n+p]?=(block n)[p]? := by
  have hp : p < (block n).length := by simpa only [block_size, if_neg (by omega : ¬ n < 426)] using atP
  have beq := prefix_len (k:=n) (by omega)
  have hh : FirstColumnCopy.header.length = 10 := rfl
  have ht : FirstColumnCopy.table.length = 3072 := List.length_ofFn
  change (FirstColumnCopy.header ++ (FirstColumnCopy.table ++ _))[body n+p]? = _
  rw [List.getElem?_append_right (by omega),hh,List.getElem?_append_right (by omega),ht]
  change (([_,_] ++ header) ++ blocks.flatten)[_]? = _
  rw [List.getElem?_append_right (by change 6 ≤ _; omega)]
  change blocks.flatten[body n+p-10-3072-6]?=(block n)[p]?
  rw [show body n + p - 10 - 3072 - 6 = body n -3088+p by omega, in_blocks hi hp]

private def baseDecode (w : BitVec 32) : Option Instr := do
  let .base i ← decodeInstruction w | none
  return i
private theorem dec {w : BitVec 32} {op : Instr} (h : baseDecode w=some op) : decodeInstruction w=some (.base op) := by
  unfold baseDecode at h; cases e:decodeInstruction w with | none => simp [e] at h | some a => cases a <;> simp [e] at h; subst op;rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem decode_imms : ∀ k : Fin 512,
    baseDecode (load (offset k))=some (.LD .x5 .x10 (offset k)) ∧
    baseDecode (store (offset k) 7)=some (.SD .x9 .x7 (offset k)) ∧
    baseDecode (store (offset k) 5)=some (.SD .x9 .x5 (offset k)) := by decide

private theorem pairWord {n k j : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (hk : k<n/2) (hj : j<5) :
    image.code[body n +5+5*k+j]?=some (pairOp n k j) := by
  have len : (rows n).length=5*(n/2) := List.length_ofFn
  rw [show body n+5+5*k+j=body n+(5+(5*k+j)) by omega, largeWord lo hi (by unfold blockLength;omega),block,if_neg (by omega)]
  rw [List.getElem?_append_left (by rw [List.length_append,List.length_append];change 5+(5*k+j)<5+_+_;omega)]
  rw [List.getElem?_append_left (by rw [List.length_append];change 5+(5*k+j)<5+_;omega)]
  rw [List.getElem?_append_right (by change 5≤_; omega), show setup.length=5 by rfl,show 5+(5*k+j)-5=5*k+j by omega]
  rw [rows,List.getElem?_ofFn,dif_pos (by omega)]
  simp only [show (5*k+j)/5=k by omega,show (5*k+j)%5=j by omega]

theorem pair_fetch {n k : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (hk : k<n/2) :
    codeAt (body n+5+5*k) = some (.base (.LD .x7 .x10 (-2048))) ∧
    codeAt (body n+5+5*k+1) = some (.base (.LD .x5 .x10 (offset n))) ∧
    codeAt (body n+5+5*k+2) = some (.base (.SD .x9 .x7 (offset (2*k)))) ∧
    codeAt (body n+5+5*k+3) = some (.base (.SD .x9 .x5 (offset (2*k+1)))) ∧
    codeAt (body n+5+5*k+4) = some (.base (.ADD .x10 .x10 .x6)) := by
  unfold codeAt
  have first := pairWord lo hi hk (by decide : 0<5)
  simp only [Nat.add_zero] at first
  rw [first,pairWord lo hi hk (by decide : 1<5),pairWord lo hi hk (by decide : 2<5),
    pairWord lo hi hk (by decide : 3<5),pairWord lo hi hk (by decide : 4<5)]
  simp only [pairOp, Option.bind_some]
  exact ⟨rfl, dec (decode_imms ⟨n,by omega⟩).1, dec (decode_imms ⟨2*k,by omega⟩).2.1,dec (decode_imms ⟨2*k+1,by omega⟩).2.2,show decodeInstruction 0x00650533=some (.base (.ADD .x10 .x10 .x6)) from rfl⟩

private theorem extraWord {n j : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (hj : j<(extra n).length) :
    image.code[body n +5+5*(n/2)+j]?=(extra n)[j]? := by
  have len : (rows n).length=5*(n/2) := List.length_ofFn
  have ext : (extra n).length=2*(n%2) := by unfold extra; split <;> simp_all <;> omega
  rw [show body n+5+5*(n/2)+j=body n+(5+5*(n/2)+j) by omega,largeWord lo hi (by unfold blockLength;omega),block,if_neg (by omega)]
  rw [List.getElem?_append_left (by rw [List.length_append,List.length_append];change 5+5*(n/2)+j<5+_+_;omega)]
  rw [List.getElem?_append_right (by rw [List.length_append];change 5+_≤_;omega),List.length_append,show setup.length=5 by rfl,len,Nat.add_sub_cancel_left]

theorem odd_fetch {n : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (odd : n%2=1) :
    codeAt (body n+5+5*(n/2))=some (.base (.LD .x7 .x10 (-2048))) ∧
    codeAt (body n+5+5*(n/2)+1)=some (.base (.SD .x9 .x7 (offset (n-1)))) := by
  have ext : extra n=[0x80053383,store (offset (n-1)) 7] := by unfold extra;rw [if_neg (by omega)]
  have first := extraWord (j:=0) lo hi (by rw [ext]; exact Nat.zero_lt_succ 1)
  simp only [Nat.add_zero] at first
  unfold codeAt; rw [first, extraWord (j:=1) lo hi (by rw [ext]; exact (by decide : 1<2)),ext]
  exact ⟨rfl,dec (decode_imms ⟨n-1,by omega⟩).2.1⟩

theorem setupWord {n j : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (hj : j<5) :
    image.code[body n+j]?=setup[j]? := by
  have len:=show setup.length=5 by rfl
  rw [largeWord lo hi (by unfold blockLength;omega),block,if_neg (by omega),
    List.getElem?_append_left (by rw [List.length_append,List.length_append];omega), List.getElem?_append_left (by rw [List.length_append];omega),List.getElem?_append_left (by omega)]

theorem finishWord {n j : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (hj : j<3) :
    image.code[body n+5+5*(n/2)+2*(n%2)+j]?=finish[j]? := by
  have len : (rows n).length=5*(n/2) := List.length_ofFn
  have ext : (extra n).length=2*(n%2) := by unfold extra;split <;> simp_all <;> omega
  rw [show body n+5+5*(n/2)+2*(n%2)+j=body n+(5+5*(n/2)+2*(n%2)+j) by omega,
    largeWord lo hi (by unfold blockLength;omega),block,if_neg (by omega),
    List.getElem?_append_right (by rw [List.length_append,List.length_append,len,ext,show setup.length=5 by rfl];omega),
    List.length_append,List.length_append,len,ext,show setup.length=5 by rfl,Nat.add_sub_cancel_left]

end HermiteSVP.PairLayout
