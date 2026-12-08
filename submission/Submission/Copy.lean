import Submission.Input
import Submission.Start
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64

private def destination (n row : Nat) := riscvDimensionOutputBase n + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (hn : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 8 ≤ MEMORY_BYTES := by
  have hprod := Nat.mul_le_mul (le_refl n) hi.le
  unfold source destination riscvDimensionOutputBase riscvOutputBase riscvMaxDimension MEMORY_BYTES
  by_cases hs : n ≤ 8
  · rw [if_pos hs]
    have := Nat.mul_le_mul hs hs
    omega
  · rw [if_neg hs]
    have := Nat.mul_le_mul hn hn
    omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination riscvDimensionOutputBase riscvOutputBase
  split <;> omega

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {n i j : Nat} (hn : n ≤ 1024) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds hn hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private structure Prefix (n k : Nat) (input : Fin n → Word) (s : State) : Prop where
  src : s.getReg .x10=regAt n k
  dst : s.getReg .x11=word (riscvDimensionOutputBase n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val))=input i
  outputs : ∀ i : Fin n, i.val<k → s.getMem (word (destination n i.val))=input i

private theorem prepare {n i : Nat} {input : Fin n → Word} {s : State} (hn : n≤128) (hi : i<n)
  (data : Prefix n i input s) (pc : s.pc=pcAt (row n i)) :
  ∃ t, Runs image s t (reloads n i) (reloads n i) ∧ t.pc=pcAt (row n i+reloads n i) ∧
    t.getReg .x10=pageReg n i ∧ t.getReg .x11=word (riscvDimensionOutputBase n) ∧ t.mem=s.mem := by
  by_cases changed : newPage n i
  · let t:=execInstrBr s (pageOp n i)
    obtain ⟨op,meaning⟩:=loadPage hn hi changed
    have h:=bound hn hi.le
    have step : Runs image s t 1 1 := Runs.ordinary (fetch_of_code image s _ _ (by omega) pc op) rfl
    rw [reloads,if_pos changed];refine ⟨t,step,?_,meaning,data.dst,rfl⟩
    change s.pc+4#64=_;rw [pc,plusPC]
  · rw [reloads,if_neg changed,Nat.add_zero];refine ⟨s,Runs.zero _ _,pc,?_,data.dst,rfl⟩
    have same : prior n i=page n i := by simpa [newPage] using changed
    rw [data.src,regAt,same];rfl

private theorem copy_row {n i : Nat} {input : Fin n → Word} {s : State} (hn : n≤128) (hi : i<n)
  (data : Prefix n i input s) (pc : s.pc=pcAt (row n i)) :
  ∃ t, Runs image s t (reloads n i+2) (reloads n i+2) ∧ t.pc=pcAt (row n (i+1)) ∧ Prefix n (i+1) input t := by
  obtain ⟨mid,reload,atLoad,base,dst,memory⟩:=prepare hn hi data pc
  obtain ⟨load,store⟩:=loadStore hn hi
  let s1:=execInstrBr mid (loadOp n i)
  let t:=execInstrBr s1 (storeOp i)
  have prog:=bound hn hi.le
  have bump : reloads n i ≤ 1 := by by_cases ch:newPage n i <;> simp [reloads,ch]
  have target : mid.getReg .x10+signExtend12 (off n i)=word (source n i) := by rw [base,loadAddress]
  have target' : s1.getReg .x11+signExtend12 (sdOff i)=word (destination n i) := by
    change mid.getReg .x11+signExtend12 (sdOff i)=_
    rw [dst,storeAddress (by omega),←BitVec.ofNat_add];rfl
  have nmax:n≤1024:=by omega
  obtain ⟨sep,within⟩:=address_bounds nmax hi hi
  have lOK : accessValid (mid.getReg .x10+signExtend12 (off n i)) 8=true := by
    rw [target];apply access_word (by omega);unfold source;omega
  have sOK : accessValid (s1.getReg .x11+signExtend12 (sdOff i)) 8=true := by
    rw [target'];exact access_word within (destination_aligned n i)
  have nextPC : s1.pc=pcAt (row n i+reloads n i+1) := by change mid.pc+4#64=_;rw [atLoad,plusPC]
  have r1 : Runs image mid s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image mid _ _ (by omega) atLoad load)
    change (if accessValid (mid.getReg .x10+signExtend12 (off n i)) 8 then some s1 else none)=_;rw [lOK];rfl
  have r2 : Runs image s1 t 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 _ _ (by omega) nextPC store)
    change (if accessValid (s1.getReg .x11+signExtend12 (sdOff i)) 8 then some t else none)=_;rw [sOK];rfl
  have midMem (a : Word) : mid.getMem a = s.getMem a := by change mid.mem a=s.mem a;rw [memory]
  have written (a : Word) : t.getMem a = if a=word (destination n i) then input ⟨i,hi⟩ else s.getMem a := by
    change (mid.setMem (s1.getReg .x11+signExtend12 (sdOff i)) (mid.getMem (mid.getReg .x10+signExtend12 (off n i)))).getMem a=_
    rw [readMem_writeMem,target,target',midMem,midMem,data.inputs ⟨i,hi⟩]
  refine ⟨t,reload.thenDo (r1.thenDo r2),?_,⟨?_,dst,?_,?_⟩⟩
  · change s1.pc+4#64=_;rw [nextPC,plusPC,rowAdvance hn]
  · exact base
  · intro j;rw [written,if_neg (read_write_separate nmax j.isLt hi),data.inputs]
  · intro j earlier;by_cases same : j.val=i
    · subst i;rw [written,if_pos rfl]
    · have bound := (address_bounds nmax hi j.isLt).2
      unfold MEMORY_BYTES at within bound
      have ne : word (destination n j.val) ≠ word (destination n i) := encoded_ne (by omega) (by omega) (by unfold destination;omega)
      rw [written,if_neg ne,data.outputs j (by omega)]

private def count (n k : Nat) := 2*k+(prior n k-16)
private theorem all_rows {n : Nat} {input : Fin n → Word} {s : State} (hn : n≤128)
    (data : Prefix n 0 input s) (pc : s.pc=pcAt (row n 0)) (k : Nat) (hk:k≤n) :
    ∃ t,Runs image s t (count n k) (count n k) ∧ t.pc=pcAt (row n k) ∧ Prefix n k input t := by
  induction k with
  | zero => exact ⟨s,Runs.zero _ _,pc,data⟩
  | succ k ih =>
    obtain ⟨mid,first,p,ready⟩:=ih (by omega)
    obtain ⟨t,second,q,done⟩:=copy_row hn (by omega) ready p
    have step:=rowAdvance (i:=k) hn
    have times : count n (k+1)=count n k+(reloads n k+2) := by unfold row at step;unfold count;omega
    exact ⟨t,times ▸ first.thenDo second,q,done⟩

theorem run {n : Nat} (basis : Basis n) (lo : 2≤n) (hi:n≤128) (input : RiscvDimensionInput basis)
    {fuel : Nat} (enough : 2*n+afterPages n+7 ≤ fuel) :
    let result:=execute image fuel (riscvDimensionInitial image basis)
    result.exit=.success ∧ riscvOutputAt (riscvDimensionOutputBase n) result.state=
      (fun j:Fin n => basis j ⟨0,Nat.zero_lt_of_lt j.isLt⟩) ∧ result.cycles=2*n+afterPages n+7 := by
  let s:=riscvDimensionInitial image basis
  let v : Fin n → Word := fun i => BitVec.ofInt 64 (basis i ⟨0,Nat.zero_lt_of_lt i.isLt⟩)
  obtain ⟨_,src,dst,_⟩:=Starter.initial_registers image basis
  obtain ⟨start,entry,pc,src',dst',memory⟩:=init basis hi
  have nmax:n≤1024:=by omega
  have state : Prefix n 0 v start := by
    refine ⟨src'.trans src,dst'.trans dst,?_,fun _ h => False.elim (by omega)⟩
    intro i;change start.mem _=_;rw [memory];exact Starter.initial_firstColumn image basis nmax i
  obtain ⟨last,run,atEnd,out⟩:=all_rows hi state pc n (le_refl n)
  obtain ⟨one,zero,sys⟩:=finish hi
  have prog:=bound hi (le_refl n)
  let h1:=execInstrBr last (.ADDI .x5 .x0 1)
  let h2:=execInstrBr h1 (.ADDI .x10 .x0 0)
  have p1:h1.pc=pcAt (row n n+1):=by change last.pc+4#64=_;rw [atEnd,plusPC]
  have p2:h2.pc=pcAt (row n n+2):=by change h1.pc+4#64=_;rw [p1,plusPC]
  have setup : Runs image last h1 1 1 := Runs.ordinary (fetch_of_code image last _ _ (by omega) atEnd one) rfl
  have status : Runs image h1 h2 1 1 := Runs.ordinary (fetch_of_code image h1 _ _ (by omega) p1 zero) rfl
  have steps:=entry.thenDo run |>.thenDo setup |>.thenDo status
  have term:=steps.halt_success (fetch_of_code image h2 _ _ (by omega) p2 sys) rfl rfl (fuel-(2*n+afterPages n+7))
  dsimp only
  rw [show fuel=(4+count n n+1+1)+(fuel-(2*n+afterPages n+7)+1) by unfold count afterPages;unfold afterPages at enough;omega,term]
  refine ⟨rfl,?_,by dsimp;unfold count afterPages;omega⟩
  funext i
  change (readBuffer _ (destination n i.val) 8).toInt = _
  have bounded:=(address_bounds nmax i.isLt i.isLt).2
  unfold MEMORY_BYTES at bounded
  rw [Starter.readBuffer_word _ _ (destination_aligned _ _) (by omega)]
  change (last.getMem (word (destination n i.val))).toInt=_
  rw [out.outputs i i.isLt];have magnitude:=input.2 i ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  change (basis i _).natAbs < 4294967296 at magnitude
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
