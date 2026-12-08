import Submission.Input
import Submission.Start
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64

private def source (n row : Nat) := riscvInputBase + 8 * (1 + n * row)
private def destination (n row : Nat) := riscvDimensionOutputBase n + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (hn : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 8 ≤ MEMORY_BYTES := by
  have hprod := Nat.mul_le_mul (le_refl n) hi.le
  unfold source destination riscvDimensionOutputBase riscvInputBase riscvOutputBase riscvMaxDimension MEMORY_BYTES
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
  src : s.getReg .x10 = word riscvInputBase
  dst : s.getReg .x11 = word (riscvDimensionOutputBase n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < k → s.getMem (word (destination n i.val)) = input i

private theorem copy_row {n i : Nat} {input : Fin n → Word} {s : State} (lo : 2 ≤ n) (hi : n ≤ limit)
    (idx : i < n) (row : Prefix n i input s) (pc : s.pc = pcAt (body n+2*i)) :
    ∃ t, Runs image s t 2 2 ∧ Prefix n (i+1) input t ∧ t.pc = pcAt (body n+2*(i+1)) := by
  have cap : limit ≤ 16 := by decide
  obtain ⟨read,write,readImm,writeImm⟩ := row_words n i lo hi idx
  let s1 := execInstrBr s (load n i)
  let t := execInstrBr s1 (store i)
  have p1 : s1.pc = pcAt (body n+2*i+1) := by change s.pc + 4 = _; rw [pc,pcPlus]
  have p2 : t.pc = pcAt (body n+2*(i+1)) := by change s1.pc + 4 = _; rw [p1,pcPlus]; congr 1
  have nmax : n ≤ 1024 := by omega
  have prog : body n+2*i+1 < 2^40 := by have h := Nat.mul_le_mul (hi.trans cap) (hi.trans cap); unfold body; omega
  have srcWord : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8*(1+n*i))) = word (source n i) := by
    rw [readImm,row.src,← BitVec.ofNat_add]; rfl
  have dst' : s1.getReg .x11 = word (riscvDimensionOutputBase n) := row.dst
  have target : s1.getReg .x11 + signExtend12 (BitVec.ofNat 12 (8*i)) = word (destination n i) := by
    rw [writeImm,dst',← BitVec.ofNat_add]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds nmax idx idx
  have loadOK : accessValid (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8*(1+n*i)))) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source riscvInputBase; omega
  have storeOK : accessValid (s1.getReg .x11 + signExtend12 (BitVec.ofNat 12 (8*i))) 8 = true := by
    rw [target]; exact access_word inMemory (destination_aligned _ _)
  have r1 : Runs image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s _ _ (by omega) pc read)
    change (if accessValid (s.getReg .x10 + signExtend12 _) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have r2 : Runs image s1 t 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 _ _ (by omega) p1 write)
    change (if accessValid (s1.getReg .x11 + signExtend12 _) 8 then some t else none) = _
    rw [storeOK]; rfl
  have stored (a : Word) : t.getMem a = if a = word (destination n i) then input ⟨i,idx⟩ else s.getMem a := by
    change (s.setMem (s1.getReg .x11+signExtend12 _) (s.getMem (s.getReg .x10+signExtend12 _))).getMem a = _
    rw [readMem_writeMem,target,srcWord,row.inputs ⟨i,idx⟩]
  refine ⟨t,r1.thenDo r2,⟨row.src,row.dst,?_,?_⟩,p2⟩
  · intro j; rw [stored, if_neg (read_write_separate nmax j.isLt idx),row.inputs]
  · intro j earlier; by_cases same : j.val=i
    · subst i; rw [stored,if_pos rfl]
    · have bound := (address_bounds nmax idx j.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have ne : word (destination n j.val) ≠ word (destination n i) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [stored,if_neg ne,row.outputs j (by omega)]

private theorem copy_rows {n : Nat} {input : Fin n → Word} {s : State} (lo : 2 ≤ n) (hi : n ≤ limit)
    (row : Prefix n 0 input s) (pc : s.pc = pcAt (body n)) (k : Nat) (hk : k ≤ n) :
    ∃ t, Runs image s t (2*k) (2*k) ∧ Prefix n k input t ∧ t.pc = pcAt (body n+2*k) := by
  induction k with
  | zero => exact ⟨s,Runs.zero _ _,row,by simpa using pc⟩
  | succ k ih =>
    obtain ⟨mid,old,row',p⟩ := ih (by omega)
    obtain ⟨t,new,row'',q⟩ := copy_row lo hi (by omega) row' p
    exact ⟨t,by simpa [Nat.mul_succ] using old.thenDo new,row'',q⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word) (lo : 2 ≤ n) (hi : n ≤ limit)
    (enough : 2*limit+5 ≤ fuel) (pc : s.pc = 0x1000) (src : s.getReg .x10 = word riscvInputBase)
    (dst : s.getReg .x11 = word (riscvDimensionOutputBase n)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s
    result.exit = .success ∧ (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      result.cycles = 2*limit+5 := by
  have cap : limit ≤ 16 := by decide
  have sum : n+(limit-n)=limit := by omega
  obtain ⟨start,entryRun,kept,firstPC⟩ := dispatch lo (limit-n) (by omega) s (by rw [sum];exact pc) count
  have row0 : Prefix n 0 input start := by
    refine ⟨kept.1.trans src, kept.2.1.trans dst, ?_,fun _ h => False.elim (by omega)⟩
    intro j; change start.mem _ = _; rw [kept.2.2.2];exact inputs j
  obtain ⟨last,run,row,after⟩ := copy_rows lo hi row0 firstPC n (le_refl n)
  obtain ⟨one,zero,exitWord⟩ := halt_words n lo hi
  have prog : body n+2*n+2 < 2^40 := by have h:=Nat.mul_le_mul (hi.trans cap) (hi.trans cap);unfold body;omega
  let h1 := execInstrBr last (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have hp1 : h1.pc = pcAt (body n+2*n+1) := by change last.pc+4 = _;rw [after,pcPlus]
  have hp2 : h2.pc = pcAt (body n+2*n+2) := by change h1.pc+4 = _;rw [hp1,pcPlus]
  have setHalt : Runs image last h1 1 1 := Runs.ordinary (fetch_of_code image last _ _ (by omega) after one) rfl
  have status : Runs image h1 h2 1 1 := Runs.ordinary (fetch_of_code image h1 _ _ (by omega) hp1 zero) rfl
  have steps := entryRun.thenDo run |>.thenDo setHalt |>.thenDo status
  have halted := steps.halt_success (fetch_of_code image h2 _ _ (by omega) hp2 exitWord) rfl rfl (fuel-(2*limit+5))
  dsimp only
  rw [show fuel = (2*(limit-n+1)+2*n+1+1)+(fuel-(2*limit+5)+1) by omega,halted]
  exact ⟨rfl,fun i => row.outputs i i.isLt,by dsimp;omega⟩

/-- First-column solver specialized to each dimension by the image's selector. -/
theorem run {n : Nat} (basis : Basis n) (lo : 2 ≤ n) (hi : n ≤ limit)
    (input : RiscvDimensionInput basis) {fuel : Nat} (enough : 2*limit+5 ≤ fuel) :
    let result := execute image fuel (riscvDimensionInitial image basis)
    result.exit = .success ∧ riscvOutputAt (riscvDimensionOutputBase n) result.state =
      (fun i : Fin n => basis i ⟨0,Nat.zero_lt_of_lt i.isLt⟩) ∧ result.cycles = 2*limit+5 := by
  obtain ⟨pc,src,dst,count⟩ := Starter.initial_registers image basis
  have cap : limit ≤ 16 := by decide
  have supported : SupportedDimension n := ⟨lo,by omega⟩
  obtain ⟨succeeded,outputs,cycles⟩ := execute_copy (riscvDimensionInitial image basis)
    (fun i => BitVec.ofInt 64 (basis i ⟨0,Nat.zero_lt_of_lt i.isLt⟩)) lo hi enough pc src dst count
    (Starter.initial_firstColumn image basis supported.2)
  refine ⟨succeeded,?_,cycles⟩
  funext i
  change (readBuffer _ (destination n i.val) 8).toInt = _
  have bounded := (address_bounds supported.2 i.isLt i.isLt).2
  unfold MEMORY_BYTES at bounded
  rw [Starter.readBuffer_word _ _ (destination_aligned _ _) (by omega), outputs]
  have entry := input.2 i ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  change (basis i _).natAbs < 4294967296 at entry
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
