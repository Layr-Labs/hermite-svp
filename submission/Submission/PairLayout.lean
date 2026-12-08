import RiscvArtifact

namespace HermiteSVP.PairLayout

open Riscv RiscvZkvm.Rv64

/-- Entry for the large-dimensional programs. All smaller inputs enter the
  general suffix program at word one with the byte stride already initialized. -/
def blockLength (n : Nat) := 8 + 5*(n/2) + 2*(n%2)
def body : Nat → Nat | 0 => 3088 | k+1 => body k + (if k < 426 then 0 else blockLength k)
def entry (n : Nat) := if n < 426 then 1 else body n
abbrev header : List (BitVec 32) := [0x00361313,0x00610433,0x00043403,0x00040067]
abbrev setup : List (BitVec 32) := [0x00131313,0x00011537,0x80850513,0x010014b7,0x80048493]
abbrev finish : List (BitVec 32) := [0x00100293,0x00000513,0x00000073]
def offset (n : Nat) := BitVec.ofInt 12 (8*(n:Int)-2048)
def load (imm : BitVec 12) : BitVec 32 := imm ++ 10#5 ++ 3#3 ++ 5#5 ++ 3#7
def store (imm : BitVec 12) (rs : BitVec 5) : BitVec 32 :=
  imm.extractLsb' 5 7 ++ rs ++ 9#5 ++ 3#3 ++ imm.extractLsb' 0 5 ++ 35#7
def pairOp (n k part : Nat) : BitVec 32 :=
  match part with
  | 0 => 0x80053383
  | 1 => load (offset n)
  | 2 => store (offset (2*k)) 7
  | 3 => store (offset (2*k+1)) 5
  | _ => 0x00650533

def rows (n : Nat) : List (BitVec 32) := List.ofFn (n:=5*(n/2)) fun i => pairOp n (i.val/5) (i.val%5)
def extra (n : Nat) : List (BitVec 32) := if n%2=0 then [] else [0x80053383,store (offset (n-1)) 7]
def block (n : Nat) := if n < 426 then [] else setup ++ rows n ++ extra n ++ finish
def blocks := List.ofFn (n:=512) fun n => block n.val

theorem block_size (n : Nat) : (block n).length = if n < 426 then 0 else blockLength n := by
  unfold block blockLength; split
  · rfl
  · simp only [List.length_append,rows,List.length_ofFn];unfold extra; split <;> simp_all [setup,finish] <;> omega

theorem prefix_len {k : Nat} (hk : k ≤ 512) : 3088+(blocks.take k).flatten.length = body k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have inside : k < blocks.length := by simp only [blocks,List.length_ofFn];omega
    rw [List.take_succ_eq_append_getElem inside,List.flatten_append,List.length_append,←Nat.add_assoc,ih (by omega)]
    simp only [blocks,List.getElem_ofFn,List.flatten_cons,List.flatten_nil,List.append_nil,block_size,body]

private theorem in_flatten {α : Type} (ls : List (List α)) (i : Nat) (inside : i<ls.length) (p : Nat) (hp : p<ls[i].length) :
    ls.flatten[(ls.take i).flatten.length+p]?=ls[i][p]? := by
  have whole:=congrArg List.flatten (List.take_append_drop i ls)
  rw [List.flatten_append,List.drop_eq_getElem_cons inside,List.flatten_cons] at whole
  rw [←whole,List.getElem?_append_right (by omega)];simp only [Nat.add_sub_cancel_left];rw [List.getElem?_append_left hp]

/-- Select an instruction in the consecutive dimension-specific program blocks. -/
theorem in_blocks {n p : Nat} (hn : n ≤ 511) (hp : p < (block n).length) :
    blocks.flatten[body n -3088+p]?=(block n)[p]? := by
  have eq:=prefix_len (k:=n) (by omega)
  rw [show body n -3088 = (blocks.take n).flatten.length by omega,
    in_flatten _ _ (by simp only [blocks,List.length_ofFn];omega) _ (by simpa only [blocks,List.getElem_ofFn] using hp)]
  simp only [blocks,List.getElem_ofFn]

abbrev N := BitVec.ofNat 64
def pcAt (p : Nat) := N (4096+4*p)
theorem plusPC (p : Nat) : pcAt p+4#64=pcAt (p+1) := by
  change N _ + N 4 = N _; rw [←BitVec.ofNat_add];apply congrArg N;omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem body_bound {n : Nat} (hi : n ≤ 511) : body n < 200000 := by
  have upper : ∀ n : Fin 512, body n.val < 200000 := by decide
  exact upper ⟨n,by omega⟩

end HermiteSVP.PairLayout
