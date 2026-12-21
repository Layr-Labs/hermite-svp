import Submission.CellReductionSafety64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellReductionSafetyNative64
open CellHeap64 CellPlan64 CellLayout64 CellInitializerSafety64 CellReduction64 CellStaging64
open CellReductionSafety64 CellOperationSafety64 LLLBounds
open CellSafety64 (Digits)
open TargetOperandBounds (Fits)

variable {n : Nat} {values : Heap} {state : Core.State n n} {k : Fin n}

theorem active_basis_eq (view : Controller64.NativeView (activeProject values k.val) state) (l : Fin n) :
    values (activeBasis l.val)=B state k l := by
  simpa only [activeProject,activeCell,ite_true] using view.basis k l

theorem active_nu_eq (view : Controller64.NativeView (activeProject values k.val) state)
    (l : Fin n) (below : l.val < k.val) : values (activeNu l.val)=Nu state k l := by
  simpa only [activeProject,activeCell,ite_true] using view.coefficient k l below

theorem basis_eq (view : Controller64.NativeView (activeProject values k.val) state)
    (i l : Fin n) (other : i≠k) : values (basis i.val l.val)=B state i l := by
  have ne : i.val≠k.val := by intro eq;exact other (Fin.ext eq)
  simpa only [activeProject,activeCell,ne,ite_false] using view.basis i l

theorem nu_eq (view : Controller64.NativeView (activeProject values k.val) state)
    (i l : Fin n) (other : i≠k) (below : l.val < i.val) : values (nu i.val l.val)=Nu state i l := by
  have ne : i.val≠k.val := by intro eq;exact other (Fin.ext eq)
  simpa only [activeProject,activeCell,ne,ite_false] using view.coefficient i l below

theorem determinant_eq (view : Controller64.NativeView (activeProject values k.val) state)
    (i : Fin (n+1)) : values (determinant i.val)=D state i := view.determinant i

theorem determinant_bits {steps : Nat} (small : n≤16)
    (view : Controller64.NativeView (activeProject values k.val) state)
    (phase : TargetBounds.SizeBounds k (TargetOperandBounds.stageLimit16 steps) state)
    (gram : TargetBounds.GramGrowth n (dAt state)) (i : Fin (n+1)) :
    Fits (values (determinant i.val)) 2689 := by
  rw [determinant_eq view i]
  have positive := phase.positive i
  have bound := gram.power i.val (by omega)
  have bound : D state i≤(2:Int)^(168*i.val) := by
    simpa only [dAt,show i.val<n+1 from i.isLt,dite_eq_left,TargetBounds.A,←pow_mul] using bound
  unfold Fits
  rw [abs_of_pos positive]
  exact bound.trans_lt (pow_lt_pow_right₀ (by decide) (by omega))

theorem quotient_eq (view : Controller64.NativeView (activeProject values k.val) state)
    (j : Fin n) (before : j.val<k.val) : columnQuotient values j.val=Q state j k := by
  have deq := determinant_eq view j.succ
  have positive : 0≤values (determinant (j.val+1)) := by
    change values (determinant (j.val+1))=D state j.succ at deq
    rw [deq];exact Int.natCast_nonneg _
  have same : columnQuotient values j.val=Controller64.quotient (activeProject values k.val) k.val j.val := by
    simp only [Controller64.quotient,activeProject,activeCell,ite_eq_left rfl,Initializer64.Cell.toLayout]
    change _=(values (activeNu j.val)+values (activeNu j.val)+values (determinant (j.val+1))).fdiv
      (values (determinant (j.val+1))+values (determinant (j.val+1)))
    exact (Int.fdiv_eq_ediv_of_nonneg _ (by omega)).symm
  exact same.trans (view.quotient_eq _ _ j k before)

theorem prepared_q (view : Controller64.NativeView (activeProject values k.val) state)
    (j : Fin n) (before : j.val<k.val) : prepared values j.val quotient=Q state j k := by
  rw [prepared,quotient_value,guard_sum,guard_frame values j.val (determinant (j.val+1)) (by simp [determinant])]
  exact quotient_eq view j before

theorem column_safe {steps : Nat} (small : n≤16) (count : steps≤15)
    (view : Controller64.NativeView (activeProject values k.val) state)
    (phase : TargetBounds.SizeBounds k (TargetOperandBounds.stageLimit16 steps) state)
    (gram : TargetBounds.GramGrowth n (dAt state)) (j : Fin n) (before : j.val<k.val) :
    AllSafeEff (selectedCalls values n j.val) values := by
  have other : j≠k := by intro eq;subst j;omega
  have qBits : Fits (Q state j k) 1281 := by
    simpa only [Fits] using TargetOperandBounds.quotient_bound_16 count phase j before
  have abBits (l : Fin n) : Fits (values (activeBasis l.val)) 1370 := by
    rw [active_basis_eq view l]
    simpa only [Fits] using TargetOperandBounds.coordinate_bound_16 count phase l
  have bBits (l : Fin n) : Fits (values (basis j.val l.val)) 89 := by
    rw [basis_eq view j l other]
    simpa only [Fits,TargetBounds.coordinateLimit] using phase.otherCoordinates j other l
  have anBits (l : Fin n) (below : l.val < k.val) : Fits (values (activeNu l.val)) 3801 := by
    rw [active_nu_eq view l below]
    exact TargetOperandBounds.active_coefficient_16 small count phase gram l below
  have nuBits (l : Fin n) (below : l.val < j.val) : Fits (values (nu j.val l.val)) 2525 := by
    rw [nu_eq view j l other below]
    have h : Fits (Nu state j l) (168*(l.val+1)+5) := by
      simpa only [Fits,TargetBounds.boundaryNuLimit] using phase.otherCoefficients j other l below
    exact h.mono (by have := j.isLt;omega)
  have dBits : Fits (values (determinant (j.val+1))) 2689 := determinant_bits small view phase gram j.succ
  have positive : 0<values (determinant (j.val+1)) := by
    have eq := determinant_eq view j.succ
    change values (determinant (j.val+1))=D state j.succ at eq
    rw [eq];exact phase.positive j.succ
  refine CellReductionSafety64.column_safe values n j.val (by omega) (by have := j.isLt;omega)
    ⟨by decide,(anBits j before).mono (by decide)⟩ ⟨by decide,dBits.mono (by decide)⟩ positive
    ⟨by decide,?_⟩ ?_
  · rw [quotient_eq view j before];exact qBits.mono (by decide)
  · intro _take
    have frame (cell : Cell) (notWide : cell.kind≠.wide) (notQ : cell≠quotient) :=
      prepared_frame values j.val cell notWide notQ
    have qa := prepared_q view j before
    have ab (l : Nat) : prepared values j.val (activeBasis l)=values (activeBasis l) :=
      frame _ (by simp [activeBasis]) (by simp [activeBasis,quotient])
    have b (l : Nat) : prepared values j.val (basis j.val l)=values (basis j.val l) :=
      frame _ (by simp [basis]) (by simp [basis,quotient])
    have an (l : Nat) : prepared values j.val (activeNu l)=values (activeNu l) :=
      frame _ (by simp [activeNu]) (by simp [activeNu,quotient])
    have nu' (l : Nat) : prepared values j.val (nu j.val l)=values (nu j.val l) :=
      frame _ (by simp [nu]) (by simp [nu,quotient])
    have d : prepared values j.val (determinant (j.val+1))=values (determinant (j.val+1)) :=
      frame _ (by simp [determinant]) (by simp [determinant,quotient])
    constructor
    · rw [qa];exact ⟨by decide,qBits.mono (by decide)⟩
    · intro l hl;rw [b];exact ⟨by decide,(bBits ⟨l,hl⟩).mono (by decide)⟩
    · intro l hl;rw [ab];exact ⟨by decide,(abBits ⟨l,hl⟩).mono (by decide)⟩
    · intro l hl;rw [nu'];exact ⟨by decide,(nuBits ⟨l,by omega⟩ hl).mono (by decide)⟩
    · intro l hl;rw [an];exact ⟨by decide,(anBits ⟨l,by omega⟩ (show l < k.val by omega)).mono (by decide)⟩
    · rw [d];exact ⟨by decide,dBits.mono (by decide)⟩
    · intro l hl;rw [ab,qa,b]
      exact ⟨by decide,((abBits ⟨l,hl⟩).sub (qBits.mul (bBits ⟨l,hl⟩))).mono (by decide)⟩
    · intro l hl;rw [an,qa,nu']
      exact ⟨by decide,((anBits ⟨l,by omega⟩ (show l < k.val by omega)).sub (qBits.mul (nuBits ⟨l,by omega⟩ hl))).mono (by decide)⟩
    · rw [an,qa,d]
      exact ⟨by decide,((anBits j before).sub (qBits.mul dBits)).mono (by decide)⟩

end HermiteSVP.Lll.CellReductionSafetyNative64
