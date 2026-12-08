import RiscvArtifact

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvZkvm.Rv64 RiscvZkvm.Interpreter
abbrev limit := 128
abbrev image := RiscvArtifact.image
abbrev N := BitVec.ofNat 64
def pcAt (p : Nat) := N (4096+4*p)
def source (n i : Nat) := 65536+8*(1+n*i)
def page (n i : Nat) := (source n i+2048)/4096
def prior (n i : Nat) := if i=0 then 16 else page n (i-1)
def afterPages (n : Nat) := prior n n-16
def len (n : Nat) := 2*n+afterPages n+3
def body : Nat → Nat | 0 => 4 | n+1 => body n+len n
def row (n i : Nat) := body n+2*i+(prior n i-16)
def newPage (n i : Nat) := prior n i≠page n i
instance (n i : Nat) : Decidable (newPage n i) := inferInstanceAs (Decidable (_≠_))
def regAt (n i : Nat) := N (4096*prior n i)
def pageReg (n i : Nat) := N (4096*page n i)
def off (n i : Nat) := BitVec.ofInt 12 ((source n i : Int) - 4096*(page n i))
def sdOff (i : Nat) := BitVec.ofNat 12 (8*i)
def pageOp (n i : Nat) := Instr.LUI .x10 (BitVec.ofNat 20 (page n i))
def loadOp (n i : Nat) := Instr.LD .x7 .x10 (off n i)
def storeOp (i : Nat) := Instr.SD .x11 .x7 (sdOff i)
def reloads (n i : Nat) := if newPage n i then 1 else 0
def isLui (n i : Nat) : Prop := newPage n i → (image.code[row n i]?).bind decodeInstruction = some (.base (pageOp n i))
private def baseDecode (w : BitVec 32) : Option Instr := do
  let .base i ← decodeInstruction w | none
  return i
private theorem dec {w : BitVec 32} {op : Instr} (h : baseDecode w=some op) : decodeInstruction w=some (.base op) := by
  unfold baseDecode at h;cases e:decodeInstruction w with | none => simp [e] at h | some a => cases a <;> simp [e] at h;subst op;rfl
private def encLoad (d : BitVec 12) : BitVec 32 := d ++ 10#5 ++ 3#3 ++ 7#5 ++ 3#7
private def encStore (d : BitVec 12) : BitVec 32 := d.extractLsb' 5 7 ++ 7#5 ++ 11#5 ++ 3#3 ++ d.extractLsb' 0 5 ++ 35#7
private def encLui (p : Nat) : BitVec 32 := BitVec.ofNat 20 p ++ 10#5 ++ 55#7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 9000 in
private theorem loadChecked : ∀ k : BitVec 12, baseDecode (encLoad k)=some (.LD .x7 .x10 k) := by decide
private theorem storeChecked : ∀ i : Fin 128, baseDecode (encStore (sdOff i))=some (storeOp i) := by decide
private theorem luiChecked : ∀ k : Fin 64, baseDecode (encLui k.val)=some (.LUI .x10 (BitVec.ofNat 20 k.val)) := by decide

private def block (n : Nat) : List (BitVec 32) :=
  (List.ofFn (n:=n) fun i =>
    (if newPage n i then [encLui (page n i)] else []) ++ [encLoad (off n i), encStore (sdOff i)]).flatten ++ [0x00100293,0x513,0x73]
private def bulk : List (BitVec 32) := (List.ofFn (n:=129) fun n => block n.val).flatten
private def header : List (BitVec 32) := [0x361313, 0x610333, 0x33403, 0x40067]
set_option maxRecDepth 75000 in
set_option maxHeartbeats 20000000 in
private theorem code_eq : image.code = header ++ bulk := by rfl
private theorem atBlock {α : Type} (ls : List (List α)) (i : Nat) (inside : i<ls.length) (p : Nat) (hp : p < ls[i].length) :
    ls.flatten[(ls.take i).flatten.length+p]? = ls[i][p]? := by
  have whole := congrArg List.flatten (List.take_append_drop i ls)
  rw [List.flatten_append,List.drop_eq_getElem_cons inside,List.flatten_cons] at whole
  rw [←whole,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left];rw [List.getElem?_append_left hp]

private def rowOps (n i : Nat) := (if newPage n i then [encLui (page n i)] else []) ++ [encLoad (off n i),encStore (sdOff i)]
private def rows (n : Nat) := List.ofFn (n:=n) fun j => rowOps n j.val
private def blocks := List.ofFn (n:=129) fun n => block n.val

private theorem priorEq (n i : Nat) : prior n (i+1)=page n i := by simp [prior]
private theorem pagesStep {n i : Nat} (hi : n≤128) : 16≤prior n i ∧ prior n i ≤ page n i ∧ page n i≤prior n i+1 := by
  cases i with
  | zero => simp [prior,page,source]
  | succ i => rw [priorEq];unfold page source;rw [Nat.mul_succ];omega

private theorem rowLength (n i : Nat) : (rowOps n i).length=reloads n i+2 := by unfold rowOps reloads;split <;> simp
private theorem rowCount {n : Nat} (hi : n ≤ 128) (k : Nat) (hk : k≤n) : ((rows n).take k).flatten.length=2*k+(prior n k-16) := by
  induction k with
  | zero => simp [prior]
  | succ k ih =>
    have inside : k < (rows n).length := by simp [rows];omega
    rw [List.take_succ_eq_append_getElem inside,List.flatten_append,List.length_append,ih (by omega)]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,rows,List.getElem_ofFn,rowLength,priorEq]
    have info:=pagesStep (i:=k) hi;by_cases eq : prior n k=page n k <;> simp [reloads,newPage,eq] <;> omega

private theorem blockLen {n : Nat} (hi : n≤128) : (block n).length=len n := by
  have count:=rowCount hi n (le_refl n)
  rw [List.take_of_length_le (by simp [rows])] at count
  change ((rows n).flatten ++ _).length=_;rw [List.length_append,count];rfl
private theorem beforeBlock (n : Nat) (hn : n≤129) : 4+(blocks.take n).flatten.length=body n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have inside : n < blocks.length := by simp only [blocks,List.length_ofFn];omega
    rw [List.take_succ_eq_append_getElem inside,List.flatten_append,List.length_append]
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,blocks,List.getElem_ofFn,body]
    rw [blockLen (by omega),←ih (by omega)];change 4+((blocks.take n).flatten.length+len n)=_;omega

private theorem codeInBlock {n p : Nat} (hn : n≤128) (hp : p<len n) : image.code[body n+p]?=(block n)[p]? := by
  rw [code_eq,← beforeBlock n (by omega),List.getElem?_append_right (by change 4≤_;omega)]
  have hd : header.length=4 := rfl
  rw [hd,show 4+(blocks.take n).flatten.length+p-4=(blocks.take n).flatten.length+p by omega]
  change blocks.flatten[_]?=_
  have h:=atBlock blocks n (by simp only [blocks,List.length_ofFn];omega) p (by simpa only [blocks,List.getElem_ofFn,blockLen hn] using hp)
  simpa only [blocks,List.getElem_ofFn] using h

private theorem rowCode {n i p : Nat} (hn : n≤128) (hi : i<n) (hp : p<(rowOps n i).length) :
    image.code[row n i+p]?=(rowOps n i)[p]? := by
  have c:=rowCount hn i hi.le
  have found := atBlock (rows n) i (by simp [rows];omega) p (by simpa [rows] using hp)
  rw [c] at found
  simp only [rows,List.getElem_ofFn] at found
  have fit : 2*i+(prior n i-16)+p < (rows n).flatten.length := by
    have hsome : (rowOps n i)[p]? = some ((rowOps n i)[p]) := List.getElem?_eq_getElem hp
    exact (List.getElem?_eq_some_iff.mp (found.trans hsome)).choose
  have size := blockLen hn
  change ((rows n).flatten ++ _).length = _ at size
  rw [List.length_append] at size
  change (rows n).flatten.length+3 = _ at size
  rw [row,show body n+2*i+(prior n i-16)+p=body n+(2*i+(prior n i-16)+p) by omega,codeInBlock hn (by omega)]
  change ((rows n).flatten ++ _)[_]?=_;rw [List.getElem?_append_left fit];exact found

private theorem pageBound {n i : Nat} (hn : n≤128) (hi : i≤n) : page n i < 64 := by
  have h:=Nat.mul_le_mul hn (hi.trans hn);unfold page source;omega

private theorem luiMeaning : ∀ k : Fin 64,
    (((BitVec.ofNat 20 k.val).zeroExtend 32 <<< 12).signExtend 64) = N (4096*k.val) := by decide

theorem loadPage {n i : Nat} (hn : n≤128) (hi : i<n) (changed : newPage n i) :
    (image.code[row n i]?).bind decodeInstruction = some (.base (pageOp n i)) ∧
    (((BitVec.ofNat 20 (page n i)).zeroExtend 32 <<< 12).signExtend 64) = pageReg n i := by
  have h := pageBound hn hi.le
  have w := rowCode (p:=0) hn hi (by simp [rowOps,changed]);simp [rowOps,changed] at w
  exact ⟨by rw [w];exact dec (luiChecked ⟨_,h⟩),luiMeaning ⟨_,h⟩⟩

theorem loadStore {n i : Nat} (hn : n≤128) (hi : i<n) :
    (image.code[row n i+reloads n i]?).bind decodeInstruction=some (.base (loadOp n i)) ∧
    (image.code[row n i+reloads n i+1]?).bind decodeInstruction=some (.base (storeOp i)) := by
  obtain ⟨hw1,hw2⟩ : image.code[row n i+reloads n i]?=some (encLoad (off n i)) ∧
      image.code[row n i+reloads n i+1]?=some (encStore (sdOff i)) := by
    have w1:=rowCode (p:=reloads n i) hn hi (by rw [rowLength];omega)
    have w2:=rowCode (p:=reloads n i+1) hn hi (by rw [rowLength];omega)
    rw [Nat.add_assoc] ;by_cases changed : newPage n i <;> simpa [rowOps,reloads,changed] using And.intro w1 w2
  rw [hw1,hw2];exact ⟨dec (loadChecked _),dec (storeChecked ⟨i,by omega⟩)⟩

theorem loadAddress (n i : Nat) : pageReg n i + signExtend12 (off n i) = N (source n i) := by
  have lo : -(2048 : Int) ≤ ((source n i : Nat):Int)-4096*(page n i) := by unfold page;omega
  have hi : ((source n i : Nat):Int)-4096*(page n i) < 2048 := by unfold page;omega
  change N (4096*page n i)+BitVec.ofInt 64 ((off n i).toInt)=_
  rw [off,BitVec.toInt_ofInt_eq_self (by decide) lo hi]
  unfold N; rw [← BitVec.ofInt_natCast,←BitVec.ofInt_natCast,←BitVec.ofInt_add];apply congrArg (BitVec.ofInt 64);push_cast;omega

theorem storeAddress {i : Nat} (hi : i<128) : signExtend12 (sdOff i) = N (8*i) := by
  have checked : ∀ j : Fin 128, signExtend12 (sdOff j)=N (8*j.val) := by decide
  exact checked ⟨_,hi⟩

theorem rowAdvance {n i : Nat} (hn : n≤128) : row n (i+1)=row n i+reloads n i+2 := by
  have h:=pagesStep (i:=i) hn;unfold row reloads newPage;rw [priorEq];by_cases eq : prior n i=page n i <;> simp [eq] <;> omega

theorem finish {n : Nat} (hn : n≤128) :
    (image.code[row n n]?).bind decodeInstruction=some (.base (.ADDI .x5 .x0 1)) ∧
    (image.code[row n n+1]?).bind decodeInstruction=some (.base (.ADDI .x10 .x0 0)) ∧
    (image.code[row n n+2]?).bind decodeInstruction=some (.base .ECALL) := by
  have size := rowCount hn n (le_refl n)
  rw [List.take_of_length_le (by simp [rows])] at size
  have tail (p : Nat) (hp : p<3) : image.code[row n n+p]? = ([0x00100293,0x513,0x73] : List (BitVec 32))[p]? := by
    rw [row,show body n+2*n+(prior n n-16)+p=body n+(2*n+(prior n n-16)+p) by omega,
      codeInBlock hn (by unfold len afterPages;omega)]
    change ((rows n).flatten ++ _)[_]?=_
    rw [List.getElem?_append_right (by omega),size];simp
  rw [show row n n=row n n+0 by omega,tail 0 (by decide),tail 1 (by decide),tail 2 (by decide)]
  exact ⟨rfl,rfl,rfl⟩

theorem bound {n i : Nat} (hn : n≤128) (hi:i≤n) : row n i+3<2^40 := by
  have checked : ∀ k : Fin 129, body k<20000 := by decide
  have b : body n < 20000 :=checked ⟨n,by omega⟩
  have a : prior n i<64 := by cases i with | zero => exact (by decide : 16<64) | succ j => rw [priorEq];exact pageBound hn (by omega)
  unfold row;omega

theorem cycleBound {n : Nat} (hn : n≤128) : 2*n+afterPages n+7 ≤ 295 := by
  have finite : ∀ i : Fin 129, 2*i.val+afterPages i+7 ≤ 295 := by decide
  exact finite ⟨n,by omega⟩

end HermiteSVP.FirstColumnCopy
