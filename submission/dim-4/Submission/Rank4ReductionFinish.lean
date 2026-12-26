import Submission.Rank4ReductionMachine
import Submission.Rank4History
import Submission.Rank4Potential
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ReductionStep.back_strict {k r q : Nat} {v v' w : Columns4}
    (h : ReductionStep k v v' w r q) (hq : q≤r) :
    prefixPot w r<prefixPot v r := by
  obtain ⟨i,j,l,eq,opt,cap⟩ := h.cvp
  have hr := h.rank_pos
  obtain ⟨j0,rfl⟩ : ∃ n, r=n+1 := ⟨r-1,by omega⟩
  have hshort : norm4 (v' (j0+1))<norm4 (v' j0) := by
    by_contra hn
    have e : normalInsertion v' (j0+1)=(j0+1,v') := by rw [normalInsertion,if_neg hn]
    rw [h.insertion] at e
    have ee := congrArg Prod.fst e
    simp only [Prod.fst] at ee
    omega
  have e : normalInsertion v' (j0+1)=normalInsertion (swapColumns v' j0) j0 := by
    rw [normalInsertion,if_pos hshort]
  have h1 := prefixPot_insert_le (swapColumns v' j0) j0 (j0+1)
  rw [← e,h.insertion] at h1
  change prefixPot w (j0+1)≤prefixPot (swapColumns v' j0) (j0+1) at h1
  have h2 : prefixPot (swapColumns v' j0) (j0+1)=prefixPot v' j0*lengthN v' (j0+1) := by
    rw [prefixPot, prefixPot_congr (fun a ha => swapColumns_other v' (by omega : a≠j0) (by omega : a≠j0+1))]
    simp only [lengthN,swapColumns_left]
  rw [h2] at h1
  have hp := prefixPot_pos h.postpositive (show j0≤k by have := h.rank_lt; omega)
  have hl : lengthN v' (j0+1)<lengthN v' j0 := by
    have := lengthN_cast v' (j0+1)
    have := lengthN_cast v' j0
    omega
  have hh : prefixPot v' j0*lengthN v' (j0+1)<prefixPot v' (j0+1) := by
    rw [prefixPot]
    exact Nat.mul_lt_mul_of_pos_left hl (by omega)
  have hv : prefixPot v' (j0+1)=prefixPot v (j0+1) := by
    apply prefixPot_congr
    intro a ha
    rw [eq,setColumn_other _ _ (by omega)]
  exact h1.trans_lt (hh.trans_eq hv)

def sumPotential (v : Columns4) : Nat := prefixPot v 1+prefixPot v 2+prefixPot v 3
def reductionMeasure (k : Nat) (v : Columns4) (r : Nat) : Nat := k*sumPotential v+(k-r)

theorem ReductionStep.measure_lt {k r q : Nat} {v v' w : Columns4}
    (h : ReductionStep k v v' w r q) :
    reductionMeasure k w q<reductionMeasure k v r := by
  have p1 := h.pot_mono 1
  have p2 := h.pot_mono 2
  have p3 := h.pot_mono 3
  have sm : sumPotential w≤sumPotential v := by unfold sumPotential; omega
  unfold reductionMeasure
  have hr := h.rank_pos
  have hrk := h.rank_lt
  have hq := h.next_pos
  have hqk := h.next_le
  by_cases hh : q≤r
  · have hs := h.back_strict hh
    have hr3 : r≤3 := by have := h.kmax; omega
    have sm' : sumPotential w<sumPotential v := by
      unfold sumPotential
      interval_cases r <;> omega
    have hm := Nat.mul_le_mul_left k (show sumPotential w+1≤sumPotential v by omega)
    rw [Nat.mul_add,Nat.mul_one] at hm
    omega
  · have hm := Nat.mul_le_mul_left k sm
    omega

def historyCost (rs : List Nat) : Nat := (rs.map macroBudget).sum
def endCost (k q : Nat) : Nat := if q<k then macroBudget q else 0

/-- Entire reduction phase: exact guarded machine execution up to a
    mathematically characterized exit, with a history of all successful
    ordinary insertions and one optional terminal visit. The well-founded
    measure is independent of the claimed cycle bound; the history can
    therefore subsequently be charged by an amortized contraction analysis. -/
theorem reduction_finish {p k : Nat} (hkp : k≤p) (hp : p≤4) {hk4 : k≤4}
    {B0 : Basis k} (hd : B0.det≠0) {s : State} {v : Columns4} {r : Nat}
    (ready : ReductionReady p k hk4 B0 s v r) :
    ∃ t w z q rs steps cycles,
      ReductionHistory k v r z q rs ∧ 0<q ∧ q≤k ∧
      steps≤historyCost rs+endCost k q ∧ cycles≤historyCost rs+endCost k q ∧
      GuardedRuns (initRegions p k) s t steps cycles ∧
      ReductionCore p k hk4 B0 t w ∧ ReductionTerminal p k t w := by
  obtain ⟨t,steps,cycles,hs,hc,e,more|done⟩ := reduction_macro hkp hp hd ready
  · obtain ⟨v',w,q,hstep,core,next,last⟩ := more
    have hq := hstep.next_pos
    have hqk := hstep.next_le
    by_cases hlt : q<k
    · have hmeasure := hstep.measure_lt
      obtain ⟨u,x,z,l,rs,st,cy,hist,hl,hlk,BS,BC,trace,core',exit⟩ :=
        reduction_finish hkp hp hd (next hlt)
      refine ⟨u,x,z,l,r::rs,steps+st,cycles+cy,ReductionHistory.cons hstep hist,hl,hlk,?_,?_,
        e.thenDo trace,core',exit⟩
      · simp only [historyCost,List.map_cons,List.sum_cons] at BS ⊢
        omega
      · simp only [historyCost,List.map_cons,List.sum_cons] at BC ⊢
        omega
    · have heq : q=k := by omega
      have hbudget : historyCost [r]+endCost k q=macroBudget r := by
        simp [historyCost,endCost,heq]
      exact ⟨t,w,w,q,[r],steps,cycles,
        ReductionHistory.cons hstep (ReductionHistory.nil w q),hq,hqk,
        by rw [hbudget]; exact hs,by rw [hbudget]; exact hc,e,core,last heq⟩
  · obtain ⟨w,core,exit⟩ := done
    have hbudget : historyCost []+endCost k r=macroBudget r := by
      simp only [historyCost,List.map_nil,List.sum_nil,endCost,if_pos ready.rank_lt,zero_add]
    exact ⟨t,w,v,r,[],steps,cycles,ReductionHistory.nil v r,ready.rank_pos,ready.rank_lt.le,
      by rw [hbudget]; exact hs,by rw [hbudget]; exact hc,e,core,exit⟩
termination_by reductionMeasure k v r

/-- From the official input ABI through sorted initialization, with all
    determinant, lattice, and scratch invariants established. -/
theorem reduction_initial {p k : Nat} (hk : 1<k) (hkp : k≤p) (hp : p≤4)
    (B0 : Basis k) (hB : RiscvDimensionInput p B0) :
    ∃ t v steps cycles, steps≤449 ∧ cycles≤449 ∧
      GuardedRuns (initRegions p k) (initState (p:=p) B0) t steps cycles ∧
      ReductionReady p k (by omega) B0 t v 1 := by
  have hk4 : k≤4 := by omega
  obtain ⟨s,c,hc,e,pc,h9,h12,h15,h11,⟨v,rec,perm,sorted,pos⟩,inp,m⟩ :=
    initial_sorted (by omega : 0<k) hkp hp B0 hB
  have heq := (active_padColumn hk4 B0)
  have eq : BasisEquivalent B0 (activeBasis hk4 v) := by
    rw [← heq]
    exact perm_active hk4 perm
  have pad := perm_padded perm (padded_padColumn B0)
  have hz : workWord s (initBase p k) 448=0#64 := by
    rw [m.read (off:=448) (by decide) (fun _ ho => sortWrites_bound hk4 ho) (by
      intro ho; have := List.mem_range.mp ho; omega)]
    exact initial_zero_scratch (by omega) hkp hp B0 (by decide)
  have core : ReductionCore p k hk4 B0 s v := ⟨eq,pad,rec,h15,h9,h11,h12,hz⟩
  obtain ⟨t,ex,pct,t8,t13,ft,mt⟩ := sorted_dispatch (by omega : 0<k) hkp hp pc h15 h9
  have ct := core.frame (ft .x15 (by decide)) (ft .x9 (by decide)) (ft .x11 (by decide)) (ft .x12 (by decide)) mt
  have red : prefixReduced v 1 := ⟨pos 0 (by omega),by omega,by omega⟩
  have totals := initial_sorted_budget (by omega : 0<k) hk4
  have hc' : 7+k*(8+9*k)+c≤446 := by omega
  have hs' : 6+k*(8+8*k)+c≤446 := by
    have hm := Nat.mul_le_mul_left k (show 8+8*k≤8+9*k by omega)
    omega
  exact ⟨t,v,6+k*(8+8*k)+c+3,7+k*(8+9*k)+c+3,by omega,by omega,e.thenDo ex,
    ⟨ct,by rw [pct,if_neg (by omega : k≠1)],by decide,hk,t8,t13,sorted,red⟩⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.reduction_finish
#print axioms HermiteSVP.Rank4Research.reduction_initial
