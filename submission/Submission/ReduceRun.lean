import Submission.Input
import Submission.AreaRounds
import Submission.ReduceRound
import Submission.ChoiceRun
import Submission.ExactMinimum

namespace HermiteSVP.PlanarReduction

open Riscv RiscvCandidate RiscvZkvm.Rv64 ProgramInitialInput

private abbrev image := RiscvArtifact.image

/-- Read one input word through the exact byte-packing definition. -/
private theorem input_word {n : Nat} (basis : Basis n) (nle : n≤8) (index : Nat)
    (inside : index<1+n*n) :
    (riscvInitial image basis).getMem (BitVec.ofNat 64 (riscvInputBase+8*index))=
      (riscvInputWords basis)[index]?.getD 0 := by
  simp only [riscvInitial,MachineState.getMem_setReg]
  change BitVec.ofNat 64 _ = _
  apply Eq.trans ?_ (DimensionOne.from_bytes ((riscvInputWords basis)[index]?.getD 0))
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl
  intro j hj
  have jbound : j<8 := Finset.mem_range.mp hj
  have nbound : n*n≤64 := by nlinarith
  have address : (BitVec.ofNat 64 (riscvInputBase+8*index)).toNat=riscvInputBase+8*index := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold riscvInputBase;omega
  rw [address]
  have inRange : riscvInputBase≤riscvInputBase+8*index+j ∧
      riscvInputBase+8*index+j<riscvInputBase+8*(1+n*n) := by omega
  simp only [inRange]
  have offset : riscvInputBase+8*index+j-riscvInputBase=8*index+j := by omega
  rw [offset]
  have div : (8*index+j)/8=index := by omega
  have mod : (8*index+j)%8=j := by omega
  simp [riscvInputByte,div,mod]

private theorem input_entry {n : Nat} (basis : Basis n) (nle : n≤8) (i j : Fin n) :
    (riscvInitial image basis).getMem
      (BitVec.ofNat 64 (riscvInputBase+8*(1+n*i.val+j.val)))=BitVec.ofInt 64 (basis i j) := by
  rw [input_word basis nle _ (by have h:=entry_index i j;omega),input_words_entry]
  rfl

private theorem four_loads (B : Basis 2) (s0 : State) (pc0 : s0.pc = 0x1000)
    (src : s0.getReg .x10 = 65536#64) (dst : s0.getReg .x11 = 131072#64)
    (a : s0.getMem 65544#64 = w (B 0 0)) (b : s0.getMem 65552#64 = w (B 0 1))
    (c : s0.getMem 65560#64 = w (B 1 0)) (d : s0.getMem 65568#64 = w (B 1 1)) :
    ∃ s4, Runs image s0 s4 4 4 ∧ AtLoop (column B 0) (column B 1) s4 := by
  let s1 := execInstrBr s0 (.LD .x13 .x10 8)
  have pc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have i0 : Runs image s0 s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s0 0 (.base (.LD .x13 .x10 8)) (by decide) pc0 rfl)
    change (if accessValid (s0.getReg .x10 + signExtend12 8) 8 then some s1 else none) = _
    rw [show s0.getReg .x10 = 65536#64 from src]; rfl
  let s2 := execInstrBr s1 (.LD .x14 .x10 24)
  have pc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have i1 : Runs image s1 s2 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 1 (.base (.LD .x14 .x10 24)) (by decide) pc1 rfl)
    change (if accessValid (s1.getReg .x10 + signExtend12 24) 8 then some s2 else none) = _
    rw [show s1.getReg .x10 = 65536#64 from src]; rfl
  let s3 := execInstrBr s2 (.LD .x15 .x10 16)
  have pc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have i2 : Runs image s2 s3 1 1 := by
    apply Runs.ordinary (fetch_of_code image s2 2 (.base (.LD .x15 .x10 16)) (by decide) pc2 rfl)
    change (if accessValid (s2.getReg .x10 + signExtend12 16) 8 then some s3 else none) = _
    rw [show s2.getReg .x10 = 65536#64 from src]; rfl
  let s4 := execInstrBr s3 (.LD .x16 .x10 32)
  have pc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have i3 : Runs image s3 s4 1 1 := by
    apply Runs.ordinary (fetch_of_code image s3 3 (.base (.LD .x16 .x10 32)) (by decide) pc3 rfl)
    change (if accessValid (s3.getReg .x10 + signExtend12 32) 8 then some s4 else none) = _
    rw [show s3.getReg .x10 = 65536#64 from src]; rfl
  refine ⟨s4, i0.thenDo i1 |>.thenDo i2 |>.thenDo i3, ⟨⟨dst, ?_, ?_, ?_, ?_⟩, pc4⟩⟩
  · change s0.getMem (s0.getReg .x10 + 8#64) = _
    rw [show s0.getReg .x10 = 65536#64 from src]
    exact a
  · change s0.getMem (s1.getReg .x10 + 24#64) = _
    rw [show s1.getReg .x10 = 65536#64 from src]
    exact c
  · change s0.getMem (s2.getReg .x10 + 16#64) = _
    rw [show s2.getReg .x10 = 65536#64 from src]
    exact b
  · change s0.getMem (s3.getReg .x10 + 32#64) = _
    rw [show s3.getReg .x10 = 65536#64 from src]
    exact d

private theorem initial_loads (B : Basis 2) :
    let s0 := riscvDimensionInitial image B
    ∃ s4, Runs image s0 s4 4 4 ∧ AtLoop (column B 0) (column B 1) s4 :=
  four_loads B _ rfl rfl rfl (input_entry B (by decide) 0 0) (input_entry B (by decide) 0 1)
    (input_entry B (by decide) 1 0) (input_entry B (by decide) 1 1)

/-- A completed trace, including the instruction charged for `ECALL`. -/
private def Completes (B : Basis 2) (s : State) (bound : Nat) : Prop :=
  ∃ final steps cycles, Runs image s final steps cycles ∧ steps ≤ cycles ∧ cycles + 1 ≤ bound ∧
    fetch image final = some (.base .ECALL) ∧ final.getReg .x5 = 1 ∧ final.getReg .x10 = 0 ∧
    ScaledShortVector exactNumerator exactDenominator B (riscvOutputAt (riscvDimensionOutputBase 2) final) ∧
    Minimal B (riscvOutputAt (riscvDimensionOutputBase 2) final)

private theorem prepend {B : Basis 2} {a b : State} {steps cycles lower upper : Nat}
    (block : Runs image a b steps cycles) (charge : steps ≤ cycles)
    (rest : Completes B b lower) (bound : cycles + lower ≤ upper) : Completes B a upper := by
  obtain ⟨final, n, c, path, prices, cost, halt, args, status, short⟩ := rest
  exact ⟨final, steps+n, cycles+c, block.thenDo path, by omega, by omega, halt, args, status, short⟩

private theorem store_winner (B : Basis 2) (q : Point) (winnerBound : magnitude q < 2^35)
    (winnerShort : ScaledShortVector exactNumerator exactDenominator B q.vector ∧ Minimal B q.vector) (s : State) (pc : s.pc = 0x11c0) (dst : s.getReg .x11 = 131072#64)
    (qx : s.getReg .x13 = w q.x) (qy : s.getReg .x14 = w q.y) : Completes B s 5 := by
  let s1 := execInstrBr s (.SD .x11 .x13 0)
  let s2 := execInstrBr s1 (.SD .x11 .x14 8)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  let s4 := execInstrBr s3 (.ADDI .x10 .x0 0)
  have pc1 : s1.pc = 0x11c4 := by change s.pc + 4 = _; rw [pc]; rfl
  have pc2 : s2.pc = 0x11c8 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have pc3 : s3.pc = 0x11cc := by change s2.pc + 4 = _; rw [pc2]; rfl
  have pc4 : s4.pc = 0x11d0 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have storeX : Runs image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s 112 (.base (.SD .x11 .x13 0)) (by decide) pc rfl)
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some s1 else none) = some s1
    rw [dst]; rfl
  have storeY : Runs image s1 s2 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 113 (.base (.SD .x11 .x14 8)) (by decide) pc1 rfl)
    change (if accessValid (s.getReg .x11 + 8#64) 8 then some s2 else none) = some s2
    rw [dst]; rfl
  have args : Runs image s2 s3 1 1 := Runs.ordinary
    (fetch_of_code image s2 114 (.base (.ADDI .x5 .x0 1)) (by decide) pc2 rfl) rfl
  have status : Runs image s3 s4 1 1 := Runs.ordinary
    (fetch_of_code image s3 115 (.base (.ADDI .x10 .x0 0)) (by decide) pc3 rfl) rfl
  refine ⟨s4, 4, 4, storeX.thenDo storeY |>.thenDo args |>.thenDo status, by decide, by decide,
    fetch_of_code image s4 116 (.base .ECALL) (by decide) pc4 rfl, rfl, rfl, ?_⟩
  have memX : s4.getMem 131072#64 = w q.x := by
    change ((s.setMem (s.getReg .x11 + 0#64) (s.getReg .x13)).setMem
      (s.getReg .x11 + 8#64) (s.getReg .x14)).getMem 131072#64 = _
    rw [dst, qx, BitVec.add_zero, MachineState.getMem_setMem_ne (by decide), MachineState.getMem_setMem_eq]
  have memY : s4.getMem 131080#64 = w q.y := by
    change ((s.setMem (s.getReg .x11 + 0#64) (s.getReg .x13)).setMem
      (s.getReg .x11 + 8#64) (s.getReg .x14)).getMem 131080#64 = _
    rw [dst, qy, show 131072#64 + 8#64 = 131080#64 by decide, MachineState.getMem_setMem_eq]
  have signed (x : Int) (hx : |x| ≤ magnitude q) : (w x).toInt = x := by
    have hsize := winnerBound
    have limits := abs_lt.mp (lt_of_le_of_lt hx hsize)
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  have out : riscvOutputAt (riscvDimensionOutputBase 2) s4 = q.vector := by
    funext i; fin_cases i
    · change (readBuffer s4 131072 8).toInt = q.x
      rw [Starter.readBuffer_word _ _ (by decide) (by decide), memX, signed q.x (le_max_left _ _)]
    · change (readBuffer s4 131080 8).toInt = q.y
      rw [Starter.readBuffer_word _ _ (by decide) (by decide), memY, signed q.y (le_max_right _ _)]
  rw [out]; exact winnerShort

private theorem finish {B : Basis 2} {p q : Point} (v : Valid B p q) (done : ¬ Shrinks p q) (sp : Spans B p q)
    (s : State) (pc : s.pc = 0x10cc) (dst : s.getReg .x11 = 131072#64)
    (qx : s.getReg .x15 = w q.x) (qy : s.getReg .x16 = w q.y)
    (rx : s.getReg .x25 = w (remainder p q).x) (ry : s.getReg .x26 = w (remainder p q).y) : Completes B s 114 := by
  obtain ⟨next, steps, cycles, checked, prices, cost, resultPC, dst', x, y, bound⟩ := evaluate_choices v s pc dst qx qy rx ry
  have result := store_winner B (chosen q (remainder p q)) bound ⟨optimum_short v done, chosen_minimal v done sp⟩ next resultPC dst' x y
  exact prepend checked prices result (by omega)

/-- A valid loop entry with `k` remaining rounds and the four-vector selection complete in at most
`53*k + 109` cycles. -/
private theorem loop (B : Basis 2) (k : Nat) (p q : Point) (s : State) (v : Valid B p q)
    (entry : AtLoop p q s) (sp : Spans B p q) (fuel : AreaFuel B q k) : Completes B s (53*k + 109) := by
  induction k generalizing p q s with
  | zero => have := fuel.1; omega
  | succ k ih =>
    obtain ⟨next, steps, cycles, checked, prices, cost, post⟩ := round_step v entry
    by_cases shrinks : Shrinks p q
    · rw [if_pos shrinks] at post cost
      exact prepend checked prices (ih q (remainder p q) next (step_valid v shrinks) post (spans_step sp)
        (area_step v shrinks fuel)) (by omega)
    · rw [if_neg shrinks] at post cost
      obtain ⟨pc, dst, qx, qy, rx, ry⟩ := post
      exact prepend checked prices (finish v shrinks sp next pc dst qx qy rx ry) (by omega)

/-- Universal RV64 success, vector quality and total cycles for a planar input. -/
theorem run_exact (B : Basis 2) (input : RiscvDimensionInput B) :
    let result := execute image 2551 (riscvDimensionInitial image B)
    result.exit = .success ∧ ScaledShortVector exactNumerator exactDenominator B (riscvOutputAt (riscvDimensionOutputBase 2) result.state) ∧
      Minimal B (riscvOutputAt (riscvDimensionOutputBase 2) result.state) ∧ result.cycles ≤ 2551 := by
  obtain ⟨start, loads, entry⟩ := initial_loads B
  have v := initial_valid B input
  have rest := loop B 46 (column B 0) (column B 1) start v entry (spans_initial B) (area_initial v)
  obtain ⟨final, steps, cycles, trace, prices, cost, fetch, args, status, short⟩ :=
    prepend loads (by decide) rest (by decide : 4 + (53*46+109) ≤ 2551)
  have completed := trace.halt_success fetch args status (2551 - (steps+1))
  have fuel : steps + (2551 - (steps+1) + 1) = 2551 := by omega
  rw [fuel] at completed
  dsimp only
  rw [completed]; exact ⟨rfl, short.1, short.2, cost⟩

theorem run (B : Basis 2) (input : RiscvDimensionInput B) :
    let result := execute image 2551 (riscvDimensionInitial image B)
    result.exit = .success ∧ ScaledShortVector exactNumerator exactDenominator B (riscvOutputAt (riscvDimensionOutputBase 2) result.state) ∧
      result.cycles ≤ 2551 := by
  obtain ⟨success,short,_,time⟩ := run_exact B input; exact ⟨success,short,time⟩

end HermiteSVP.PlanarReduction
