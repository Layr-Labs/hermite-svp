import RiscvCandidate.MainEliminationCalls
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
namespace Elimination

def gramIndex (i j : Nat) : Nat := 128+8*i+j
def determinantIndex (k : Nat) : Nat := 192+k

theorem gramSlot_index (i j : Nat) : gramSlot i j=workSlot (gramIndex i j) := gramSlot_work i j
theorem determinantSlot_index (k : Nat) : determinantSlot k=workSlot (determinantIndex k) := determinantSlot_work k

theorem gramIndex_bound (i j : Nat) (hi : i<8) (hj : j<8) : gramIndex i j<192 := by
  unfold gramIndex;omega

theorem product_bound (a b : Int) (ha : a.natAbs≤2^304) (hb : b.natAbs≤2^304) :
    (a*b).natAbs≤2^608 := by
  rw [Int.natAbs_mul]
  calc a.natAbs*b.natAbs≤2^304*2^304:=Nat.mul_le_mul ha hb
       _ = 2^608 := by rw [←pow_add]

theorem numerator_bound (a b c d : Int)
    (ha : a.natAbs≤2^304) (hb : b.natAbs≤2^304)
    (hc : c.natAbs≤2^304) (hd : d.natAbs≤2^304) :
    (a*b-c*d).natAbs≤2^609 := by
  have first:=product_bound a b ha hb
  have second:=product_bound c d hc hd
  have sum:=Int.natAbs_sub_le (a*b) (c*d)
  have twice : 2^608+2^608=(2:Nat)^609 := by rw [pow_succ];omega
  omega

private theorem widen {a b : Nat} (small : a≤b) {x : Int} (bound : x.natAbs≤2^a) :
    x.natAbs≤2^b := bound.trans (Nat.pow_le_pow_right (by decide) small)

private theorem reg_after {start finish : State} {written : List Nat}
    (effect : WorkEffect start finish written) (reg : Reg) (saved : MainRegister reg)
    (value : BitVec 64) (equal : start.getReg reg=value) : finish.getReg reg=value :=
  (effect.main reg saved).trans equal

/-- The actual five arithmetic calls at PC116--156 update one live Gram cell.
The only scratch writes are the four formula temporaries and division's two
scratch slots. Matrix entries other than the destination remain unchanged. -/
theorem run_cell (state : State) (k i j : Nat) (a b c d previous : Int)
    (hk : k<8) (hi : i<8) (hj : j<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*116))
    (kreg : state.getReg .x19=BitVec.ofNat 64 k)
    (ireg : state.getReg .x20=BitVec.ofNat 64 i)
    (jreg : state.getReg .x21=BitVec.ofNat 64 j)
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop)
    (aStored : StoresInt state (workSlot (gramIndex k k)) a)
    (bStored : StoresInt state (workSlot (gramIndex i j)) b)
    (cStored : StoresInt state (workSlot (gramIndex i k)) c)
    (dStored : StoresInt state (workSlot (gramIndex k j)) d)
    (previousStored : StoresInt state (workSlot (determinantIndex k)) previous)
    (oneStored : StoresInt state (workSlot 282) 1)
    (ha : a.natAbs≤2^304) (hb : b.natAbs≤2^304)
    (hc : c.natAbs≤2^304) (hd : d.natAbs≤2^304)
    (hp : previous.natAbs≤2^304) (positive : 0<previous) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles≤113000000 ∧
      finish.pc=BitVec.ofNat 64 (4096+4*157) ∧
      StoresInt finish (workSlot (gramIndex i j)) ((a*b-c*d)/previous) ∧
      WorkEffect state finish [256,257,258,259,280,281,gramIndex i j] := by
  have gkk:=gramIndex_bound k k hk hk
  have gij:=gramIndex_bound i j hi hj
  have gik:=gramIndex_bound i k hi hk
  have gkj:=gramIndex_bound k j hk hj
  have dp : determinantIndex k<200 := by unfold determinantIndex;omega
  obtain ⟨s0,t0,c0,run0,cost0,result0⟩:=run_mulStage .productPivot state k i j
    256 (gramIndex k k) (gramIndex i j) a b rfl (by decide) pc kreg ireg jreg
    (temporarySlot_work 0) (gramSlot_index k k) (gramSlot_index i j) aStored bStored
    (by decide) (by omega) (by omega) (by omega) (by omega)
    (widen (by decide : 304≤610) ha) (widen (by decide : 304≤610) hb) sp
  obtain ⟨s1,t1,c1,run1,cost1,result1⟩:=run_mulStage .productCross s0 k i j
    257 (gramIndex i k) (gramIndex k j) c d rfl (by decide) result0.pc
    (reg_after result0.effect .x19 (by simp [MainRegister]) _ kreg)
    (reg_after result0.effect .x20 (by simp [MainRegister]) _ ireg)
    (reg_after result0.effect .x21 (by simp [MainRegister]) _ jreg)
    (temporarySlot_work 1) (gramSlot_index i k) (gramSlot_index k j)
    (result0.effect.frame _ (by omega) (by simp;omega) cStored)
    (result0.effect.frame _ (by omega) (by simp;omega) dStored)
    (by decide) (by omega) (by omega) (by omega) (by omega)
    (widen (by decide : 304≤610) hc) (widen (by decide : 304≤610) hd)
    (reg_after result0.effect .x2 (by simp [MainRegister]) _ sp)
  have effect01:=result0.effect.trans result1.effect
  obtain ⟨s2,t2,run2,cost2,result2⟩:=run_subStage .subtract s1 k i j
    258 256 257 (a*b) (c*d) rfl (by decide) result1.pc
    (reg_after effect01 .x19 (by simp [MainRegister]) _ kreg)
    (reg_after effect01 .x20 (by simp [MainRegister]) _ ireg)
    (reg_after effect01 .x21 (by simp [MainRegister]) _ jreg)
    (temporarySlot_work 2) (temporarySlot_work 0) (temporarySlot_work 1)
    (result1.effect.frame 256 (by decide) (by simp) result0.stored) result1.stored
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (widen (by decide : 608≤5506) (product_bound a b ha hb))
    (widen (by decide : 608≤5506) (product_bound c d hc hd))
    (reg_after effect01 .x2 (by simp [MainRegister]) _ sp)
  have effect012:=effect01.trans result2.effect
  obtain ⟨s3,t3,run3,cost3,result3⟩:=run_divStage .divide s2 k i j
    259 258 (determinantIndex k) (a*b-c*d) previous rfl (by decide) result2.pc
    (reg_after effect012 .x19 (by simp [MainRegister]) _ kreg)
    (reg_after effect012 .x20 (by simp [MainRegister]) _ ireg)
    (reg_after effect012 .x21 (by simp [MainRegister]) _ jreg)
    (temporarySlot_work 3) (temporarySlot_work 2) (determinantSlot_index k)
    result2.stored (effect012.frame _ (by omega) (by simp;omega) previousStored)
    (by decide) (by decide) (by omega) (by decide) (by omega)
    (widen (by decide : 609≤5506) (numerator_bound a b c d ha hb hc hd))
    (widen (by decide : 304≤5506) hp)
    (effect012.frame 282 (by decide) (by simp) oneStored) positive
    (reg_after effect012 .x2 (by simp [MainRegister]) _ sp)
  have effect0123:=effect012.trans result3.effect
  obtain ⟨finish,t4,run4,cost4,result4⟩:=run_copyStage .write s3 k i j
    (gramIndex i j) 259 ((a*b-c*d)/previous) rfl (by decide) result3.pc
    (reg_after effect0123 .x19 (by simp [MainRegister]) _ kreg)
    (reg_after effect0123 .x20 (by simp [MainRegister]) _ ireg)
    (reg_after effect0123 .x21 (by simp [MainRegister]) _ jreg)
    (gramSlot_index i j) (temporarySlot_work 3) result3.stored
    (by omega) (by decide) (by omega)
    (reg_after effect0123 .x2 (by simp [MainRegister]) _ sp)
  refine ⟨finish,t0+t1+t2+t3+t4,c0+c1+t2+t3+t4,
    (((run0.thenDo run1).thenDo run2).thenDo run3).thenDo run4,by omega,
    result4.pc,result4.stored,?_⟩
  exact effect0123.trans result4.effect

def GramValuesStored {n : Nat} (state : State) (values : Fin n→Fin n→Int) : Prop :=
  ∀ row col,StoresInt state (workSlot (gramIndex row.val col.val)) (values row col)

def cellUpdate {n : Nat} (values : Fin n→Fin n→Int) (row col : Fin n) (value : Int) : Fin n→Fin n→Int :=
  fun i j=>if i=row ∧ j=col then value else values i j

theorem cell_effect_grid {n : Nat} (hn : n≤8) {start finish : State}
    (values : Fin n→Fin n→Int) (row col : Fin n) (value : Int)
    (before : GramValuesStored start values)
    (after : StoresInt finish (workSlot (gramIndex row.val col.val)) value)
    (effect : WorkEffect start finish [256,257,258,259,280,281,gramIndex row.val col.val]) :
    GramValuesStored finish (cellUpdate values row col value) := by
  intro i j
  unfold cellUpdate
  split_ifs with equal
  · rcases equal with ⟨rfl,rfl⟩;exact after
  · apply effect.frame _ (by have := gramIndex_bound i.val j.val (by omega) (by omega);omega) ?_ (before i j)
    have different : gramIndex i.val j.val≠gramIndex row.val col.val := by
      intro same
      have ri : i.val=row.val := by unfold gramIndex at same;omega
      have cj : j.val=col.val := by unfold gramIndex at same;omega
      exact equal ⟨Fin.ext ri,Fin.ext cj⟩
    have bound:=gramIndex_bound i.val j.val (by omega) (by omega)
    simp only [List.mem_cons,List.not_mem_nil,not_or]
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,different,by simp⟩

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
