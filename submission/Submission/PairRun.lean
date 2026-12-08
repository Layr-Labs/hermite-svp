import Submission.PairFetch
import Submission.Input
import RiscvCandidate.Execution

namespace HermiteSVP.PairLayout

open Riscv RiscvCandidate RiscvZkvm.Rv64

private abbrev source (n i : Nat) := 65536 + 8 * (1 + n*i)
private abbrev dest (i : Nat) := 16777216 + 8*i
private abbrev cursor (n k : Nat) := 67592 + 16*n*k

private theorem ptr_lt (n i : Nat) (hi : n ≤ 511) (pos : i < n) :
    source n i + 8 < 16777216 ∧ dest i + 8 < 2^36 := by
  have bound := Nat.mul_le_mul hi (show i ≤ 511 by omega)
  dsimp [source,dest]; omega

private theorem valid {a : Nat} (align : a % 8 = 0) (small : a+8 < 2^36) :
    accessValid (N a) 8 = true := by
  have atNat : (N a).toNat = a := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  simp [accessValid,rangeValid,atNat,MEMORY_BYTES,align] <;> omega

private theorem word_ne {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : a ≠ b) : N a ≠ N b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem sign_offset {i : Nat} (hi : i ≤ 511) :
    signExtend12 (offset i) = BitVec.ofInt 64 (8*(i:Int)-2048) := by
  change BitVec.ofInt 64 ((BitVec.ofInt 12 _).toInt) = _
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

private theorem first_addr (n k : Nat) :
    N (cursor n k) + signExtend12 (0x800 : BitVec 12) = N (source n (2*k)) := by
  change BitVec.ofNat 64 (cursor n k) + signExtend12 0x800 = BitVec.ofNat 64 (source n (2*k))
  rw [←BitVec.ofInt_natCast, ←BitVec.ofInt_natCast, show signExtend12 0x800 = BitVec.ofInt 64 (-2048) by decide]
  rw [← BitVec.ofInt_add]; congr 1; simp only [cursor,source,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring

private theorem second_addr {n : Nat} (hi : n ≤ 511) (k : Nat) :
    N (cursor n k) + signExtend12 (offset n) = N (source n (2*k+1)) := by
  rw [sign_offset hi]
  unfold N; rw [←BitVec.ofInt_natCast 64 (cursor n k), ←BitVec.ofInt_natCast 64 (source n (2*k+1))]
  rw [← BitVec.ofInt_add]; congr 1; simp only [cursor,source,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring

private theorem out_addr {i : Nat} (hi : i ≤ 511) :
    N 16779264 + signExtend12 (offset i) = N (dest i) := by
  rw [sign_offset hi]; unfold N; rw [←BitVec.ofInt_natCast 64 16779264, ←BitVec.ofInt_natCast 64 (dest i)]
  rw [← BitVec.ofInt_add]; congr 1; simp only [dest,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; omega

private structure Copies {n : Nat} (f : Fin n → Word) (k : Nat) (s : State) : Prop where
  inputs : ∀ i : Fin n, s.getMem (N (source n i.val)) = f i
  outputs : ∀ i : Fin n, i.val < k → s.getMem (N (dest i.val)) = f i

private theorem after_write {n j : Nat} {f : Fin n → Word} {s z : State}
    (hi : n ≤ 511) (hj : j < n) (before : Copies f j s)
    (mem : ∀ a : Word, z.getMem a = if a = N (dest j) then f ⟨j,hj⟩ else s.getMem a) :
    Copies f (j+1) z := by
  constructor
  · intro i
    have srcBound := (ptr_lt _ _ hi i.isLt).1
    have dstBound := (ptr_lt _ _ hi hj).2
    have nd : N (source n i.val) ≠ N (dest j) := word_ne (by omega) (by omega) (by dsimp [dest]; omega)
    rw [mem,if_neg nd,before.inputs]
  · intro i h
    by_cases same : i.val = j
    · subst j; rw [mem, if_pos rfl]
    · have bi := (ptr_lt _ _ hi i.isLt).2
      have bj := (ptr_lt _ _ hi hj).2
      have nd : N (dest i.val) ≠ N (dest j) := word_ne (by omega) (by omega) (by dsimp [dest]; omega)
      rw [mem,if_neg nd,before.outputs i (by omega)]

private structure AtPair {n : Nat} (f : Fin n → Word) (k : Nat) (s : State) extends Copies f (2*k) s where
  stride : s.getReg .x6 = N (16*n)
  src : s.getReg .x10 = N (cursor n k)
  dst : s.getReg .x9 = N 16779264

private theorem mem_set (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b=a then v else s.getMem b := by
  simp [MachineState.getMem,MachineState.setMem]

private theorem pair {n k : Nat} {f : Fin n → Word} {s : State}
    (lo : 426 ≤ n) (hi : n ≤ 511) (hk : k < n/2) (row : AtPair f k s)
    (pc : s.pc = pcAt (body n+5+5*k)) :
    ∃ z, Runs FirstColumnCopy.image s z 5 5 ∧ AtPair f (k+1) z ∧ z.pc = pcAt (body n+5+5*(k+1)) := by
  let p := body n+5+5*k
  have bp := body_bound hi
  have b0 : 2*k < n := by omega
  have b1 : 2*k+1 < n := by omega
  obtain ⟨d0,d1,d2,d3,d4⟩ := pair_fetch lo hi hk
  let s1 := execInstrBr s (.LD .x7 .x10 0x800)
  let s2 := execInstrBr s1 (.LD .x5 .x10 (offset n))
  let s3 := execInstrBr s2 (.SD .x9 .x7 (offset (2*k)))
  let s4 := execInstrBr s3 (.SD .x9 .x5 (offset (2*k+1)))
  let z := execInstrBr s4 (.ADD .x10 .x10 .x6)
  have pc1 : s1.pc = pcAt (p+1) := by change s.pc+4#64 = _; rw [pc,plusPC]
  have pc2 : s2.pc = pcAt (p+2) := by change s1.pc+4#64 = _; rw [pc1,plusPC]
  have pc3 : s3.pc = pcAt (p+3) := by change s2.pc+4#64 = _; rw [pc2,plusPC]
  have pc4 : s4.pc = pcAt (p+4) := by change s3.pc+4#64 = _; rw [pc3,plusPC]
  have r0 : s.getReg .x10 + signExtend12 0x800 = N (source n (2*k)) := by rw [row.src,first_addr]
  have r1 : s1.getReg .x10 + signExtend12 (offset n) = N (source n (2*k+1)) := by
    change s.getReg .x10 + _ = _; rw [row.src,second_addr hi]
  have w0 : s2.getReg .x9 + signExtend12 (offset (2*k)) = N (dest (2*k)) := by
    change s.getReg .x9 + _ = _; rw [row.dst,out_addr (by omega)]
  have w1 : s3.getReg .x9 + signExtend12 (offset (2*k+1)) = N (dest (2*k+1)) := by
    change s.getReg .x9 + _ = _; rw [row.dst,out_addr (by omega)]
  have run0 : Runs FirstColumnCopy.image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code _ _ p _ (by dsimp [p]; omega) pc d0)
    change (if accessValid (s.getReg .x10+signExtend12 0x800) 8 then some s1 else none) = _
    rw [r0,valid (by dsimp [source]; omega) (by have := (ptr_lt _ _ hi b0).1; omega)]; rfl
  have run1 : Runs FirstColumnCopy.image s1 s2 1 1 := by
    apply Runs.ordinary (fetch_of_code _ _ (p+1) _ (by dsimp [p]; omega) pc1 d1)
    change (if accessValid (s1.getReg .x10+signExtend12 (offset n)) 8 then some s2 else none) = _
    rw [r1,valid (by dsimp [source]; omega) (by have := (ptr_lt _ _ hi b1).1; omega)]; rfl
  have run2 : Runs FirstColumnCopy.image s2 s3 1 1 := by
    apply Runs.ordinary (fetch_of_code _ _ (p+2) _ (by dsimp [p]; omega) pc2 d2)
    change (if accessValid (s2.getReg .x9+signExtend12 _) 8 then some s3 else none) = _
    rw [w0,valid (by dsimp [dest]; omega) (ptr_lt _ _ hi b0).2]; rfl
  have run3 : Runs FirstColumnCopy.image s3 s4 1 1 := by
    apply Runs.ordinary (fetch_of_code _ _ (p+3) _ (by dsimp [p]; omega) pc3 d3)
    change (if accessValid (s3.getReg .x9+signExtend12 _) 8 then some s4 else none) = _
    rw [w1,valid (by dsimp [dest]; omega) (ptr_lt _ _ hi b1).2]; rfl
  have run4 : Runs FirstColumnCopy.image s4 z 1 1 :=
    Runs.ordinary (fetch_of_code _ _ (p+4) _ (by dsimp [p]; omega) pc4 d4) rfl
  have loaded0 : s2.getReg .x7 = f ⟨2*k,b0⟩ := by
    change s.getMem (s.getReg .x10+signExtend12 0x800) = _; rw [r0]; exact row.inputs ⟨2*k,b0⟩
  have loaded1 : s3.getReg .x5 = f ⟨2*k+1,b1⟩ := by
    change s.getMem (s1.getReg .x10+signExtend12 (offset n)) = _; rw [r1]; exact row.inputs ⟨2*k+1,b1⟩
  have copied0 : Copies f (2*k+1) s3 := after_write hi b0 row.toCopies (fun a => by
    change (s.setMem (s2.getReg .x9+signExtend12 _) (s2.getReg .x7)).getMem a = _
    rw [mem_set,w0,loaded0])
  have copied1 : Copies f (2*(k+1)) z := by
    rw [show 2*(k+1) = 2*k+1+1 by omega]
    apply after_write hi b1 copied0; intro a
    change (s3.setMem (s3.getReg .x9+signExtend12 _) (s3.getReg .x5)).getMem a = _
    rw [mem_set,w1,loaded1]
  refine ⟨z, (((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4,
    ⟨copied1,row.stride,?_,row.dst⟩,?_⟩
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src,row.stride,←BitVec.ofNat_add]; apply congrArg N; dsimp [cursor]; ring
  · change s4.pc+4#64 = _; rw [pc4,plusPC]; apply congrArg pcAt; dsimp [p]; omega

private theorem odd_row {n : Nat} {f : Fin n → Word} {s : State}
    (lo : 426 ≤ n) (hi : n ≤ 511) (odd : n%2=1) (row : AtPair f (n/2) s)
    (pc : s.pc = pcAt (body n+5+5*(n/2))) :
    ∃ z, Runs FirstColumnCopy.image s z 2 2 ∧ Copies f n z ∧ z.pc = pcAt (body n+5+5*(n/2)+2) := by
  let p := body n+5+5*(n/2)
  have bp := body_bound hi
  have last : 2*(n/2)=n-1 := by omega
  have last_lt : n-1<n := by omega
  obtain ⟨d0,d1⟩ := odd_fetch lo hi odd
  let mid := execInstrBr s (.LD .x7 .x10 0x800)
  let z := execInstrBr mid (.SD .x9 .x7 (offset (n-1)))
  have pc1 : mid.pc=pcAt (p+1) := by change s.pc+4#64=_; rw [pc,plusPC]
  have read : s.getReg .x10+signExtend12 0x800 = N (source n (n-1)) := by rw [row.src,first_addr,last]
  have write : mid.getReg .x9+signExtend12 (offset (n-1)) = N (dest (n-1)) := by
    change s.getReg .x9+_=_; rw [row.dst,out_addr (by omega)]
  have load : Runs FirstColumnCopy.image s mid 1 1 := by
    apply Runs.ordinary (fetch_of_code _ _ p _ (by dsimp [p]; omega) pc d0)
    change (if accessValid (s.getReg .x10+signExtend12 0x800) 8 then some mid else none) = _
    rw [read,valid (by dsimp [source]; omega) (by have := (ptr_lt _ _ hi last_lt).1; omega)]; rfl
  have store : Runs FirstColumnCopy.image mid z 1 1 := by
    apply Runs.ordinary (fetch_of_code _ _ (p+1) _ (by dsimp [p]; omega) pc1 d1)
    change (if accessValid (mid.getReg .x9+signExtend12 _) 8 then some z else none) = _
    rw [write,valid (by dsimp [dest]; omega) (ptr_lt _ _ hi last_lt).2]; rfl
  refine ⟨z,load.thenDo store,?_,?_⟩
  · have before : Copies f (n-1) s := last ▸ row.toCopies
    have after := after_write (z:=z) hi last_lt before (fun a => by
      change (s.setMem (mid.getReg .x9+signExtend12 _) (s.getMem (s.getReg .x10+signExtend12 0x800))).getMem a = _
      rw [mem_set,write,read,row.inputs ⟨n-1,last_lt⟩])
    simpa only [show n-1+1=n by omega] using after
  · change mid.pc+4#64=_; rw [pc1,plusPC]

theorem runRows {n : Nat} (b : Basis n) (s : State) (lo : 426 ≤ n) (hi : n ≤ 511)
    (pc : s.pc=pcAt (body n+5)) (stride : s.getReg .x6=N (16*n)) (src : s.getReg .x10=N 67592)
    (dst : s.getReg .x9=N 16779264)
    (inputs : ∀ i : Fin n, s.getMem (N (65536+8*(1+n*i.val)))=BitVec.ofInt 64 (b i ⟨0,by omega⟩))
    (input : RiscvDimensionInput b) :
    ∃ z, Runs FirstColumnCopy.image s z (5*(n/2)+2*(n%2)) (5*(n/2)+2*(n%2)) ∧
      z.pc=pcAt (body n+5+5*(n/2)+2*(n%2)) ∧ riscvOutputAt (riscvDimensionOutputBase n) z =
        (fun i : Fin n => b i ⟨0,by omega⟩) := by
  let f := fun i : Fin n => BitVec.ofInt 64 (b i ⟨0,by omega⟩)
  have init : AtPair f 0 s := ⟨⟨inputs,fun _ h => False.elim (by omega)⟩,stride,by simpa [cursor] using src,dst⟩
  have iterate (k : Nat) (hk : k ≤ n/2) : ∃ z, Runs FirstColumnCopy.image s z (5*k) (5*k) ∧
      AtPair f k z ∧ z.pc=pcAt (body n+5+5*k) := by
    induction k with
    | zero => exact ⟨s,Runs.zero _ _,init,pc⟩
    | succ k ih =>
      obtain ⟨mid,prev,rows,atPC⟩ := ih (by omega)
      obtain ⟨z,new,complete,zPC⟩ := pair lo hi (by omega) rows atPC
      exact ⟨z,by simpa only [Nat.mul_succ] using prev.thenDo new,complete,zPC⟩
  obtain ⟨mid,pre,rows,atPC⟩ := iterate (n/2) (by omega)
  have completed : ∃ z, Runs FirstColumnCopy.image s z (5*(n/2)+2*(n%2)) (5*(n/2)+2*(n%2)) ∧
      Copies f n z ∧ z.pc=pcAt (body n+5+5*(n/2)+2*(n%2)) := by
    by_cases h : n%2=0
    · refine ⟨mid,by simpa [h] using pre,?_,by simpa [h] using atPC⟩
      simpa only [show 2*(n/2)=n by omega] using rows.toCopies
    · have odd : n%2=1 := by omega
      obtain ⟨z,tail,finished,zPC⟩ := odd_row lo hi odd rows atPC
      exact ⟨z,by simpa only [odd,Nat.mul_one] using pre.thenDo tail,finished,by simpa [odd] using zPC⟩
  obtain ⟨z,run,mem,endPC⟩ := completed
  refine ⟨z,run,endPC,?_⟩
  funext i
  have base : riscvDimensionOutputBase n = 16777216 := by simp [riscvDimensionOutputBase,riscvMaxDimension,show ¬ n≤8 by omega]
  change (readBuffer z (riscvDimensionOutputBase n+8*i.val) 8).toInt = _
  rw [base,Starter.readBuffer_word _ _ (by omega) (by have := (ptr_lt _ _ hi i.isLt).2; dsimp [dest] at this; omega)]
  rw [mem.outputs i i.isLt]
  have entry := input.2 i ⟨0, by omega⟩
  change (b i _).natAbs < 4294967296 at entry
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.PairLayout
