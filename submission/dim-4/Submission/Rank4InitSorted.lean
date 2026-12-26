import Submission.Rank4SortCorrect
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def sortBudget (k : Nat) : Nat := 2+(k-1)*(3+28*(k-1))

/-- The entire sorting phase from PC 22 to PC 34, including the rank-one
    bypass. No assumption on initial order or on distinct norms. -/
theorem sort_machine {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    {s : State} {v : Columns4} (pc : s.pc=pcAt 22)
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k))
    (h12 : s.getReg .x12=BitVec.ofNat 64 k) (hb : s.getReg .x15=initBase p k)
    (rec : RecordMatches s (initBase p k) k v) :
    ∃ t, ∃ c : Nat, c≤sortBudget k ∧ GuardedRuns (initRegions p k) s t c c ∧
      t.pc=pcAt 34 ∧ RFrame s t sortClobber ∧ MFrame s t (initBase p k) (sortWrites k) ∧
      RecordMatches t (initBase p k) k (bubblePasses v k (k-1)) ∧
      PermColumns k v (bubblePasses v k (k-1)) ∧ SortedColumns k (bubblePasses v k (k-1)) := by
  obtain ⟨u,e0,pc0,u13,f0,m0⟩ := sort_start (regions:=initRegions p k) hk (by omega) pc h12
  have r0 := rec.frame m0
  have perm := bubblePasses_perm (n:=k-1) hk v
  have sorted := bubble_sorted hk (by omega) v
  by_cases h : k=1
  · subst k
    exact ⟨u,2,by decide,e0,by simpa using pc0,f0,fun a _ => m0 a,r0,perm,sorted⟩
  · obtain ⟨t,c,hc,e1,pc1,f1,m1,r1⟩ := sort_passes (by omega : 1<k) hkp hp (k-1)
      (by omega) (by omega) (by rw [pc0,if_neg h]) ((f0 .x9 (by decide)).trans h9)
      u13 ((f0 .x15 (by decide)).trans hb) r0
    exact ⟨t,2+c,by unfold sortBudget; omega,e0.thenDo e1,pc1,f0.sameComp f1,
      (MFrame.sameComp (fun a _ => m0 a) m1),r1,perm,sorted⟩

theorem padColumn_pos {k : Nat} (hk : 0<k) (hk4 : k≤4) {B0 : Basis k}
    (hd : B0.det≠0) (j : Fin k) : 0<norm4 (padColumn B0 j.val) := by
  by_contra hn
  have hn0 := norm4_nonneg (padColumn B0 j.val)
  have he : norm4 (padColumn B0 j.val)=0 := by omega
  have hs : ∀ i<4, padEntry B0 i j.val=0 := by
    intro i hi
    have e0 := sq_nonneg (padEntry B0 0 j.val)
    have e1 := sq_nonneg (padEntry B0 1 j.val)
    have e2 := sq_nonneg (padEntry B0 2 j.val)
    have e3 := sq_nonneg (padEntry B0 3 j.val)
    simp only [padColumn,norm4,dot4] at he
    interval_cases i <;> nlinarith
  apply hd
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  have z := hs i.val (by omega : i.val<4)
  simpa only [padEntry,i.isLt,j.isLt,and_self,dif_pos,Fin.eta] using z

theorem PermColumns.positive {k : Nat} {v w : Columns4} (perm : PermColumns k v w)
    (pos : ∀ i<k, 0<norm4 (v i)) : ∀ i<k, 0<norm4 (w i) := by
  obtain ⟨e,he⟩ := perm
  intro i hi
  rw [show w i=v (e ⟨i,hi⟩).val from he ⟨i,hi⟩]
  exact pos _ (e ⟨i,hi⟩).isLt

/-- All input copying and sorting from the official ABI, through PC 34.
    A permutation of exact original columns certifies the initial basis,
    with positive squared norms, exact caches, and the original norm cap. -/
theorem initial_sorted {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (B0 : Basis k) (hB : RiscvDimensionInput p B0) :
    ∃ t, ∃ c : Nat, c≤sortBudget k ∧
      GuardedRuns (initRegions p k) (initState (p:=p) B0) t
        (6+k*(8+8*k)+c) (7+k*(8+9*k)+c) ∧
      t.pc=pcAt 34 ∧ t.getReg .x9=workAddr (initBase p k) (40*k) ∧
      t.getReg .x12=BitVec.ofNat 64 k ∧ t.getReg .x15=initBase p k ∧
      t.getReg .x11=BitVec.ofNat 64 (riscvDimensionOutputBase p k) ∧
      (∃ v : Columns4, RecordMatches t (initBase p k) k v ∧
        PermColumns k (padColumn B0) v ∧ SortedColumns k v ∧ ∀ j<k, 0<norm4 (v j)) ∧
      InputIntact (p:=p) B0 t ∧
      MFrame (initState (p:=p) B0) t (initBase p k) (sortWrites k) := by
  obtain ⟨u,e0,pc0,_,u9,u12,u15,u11,vec,norm,input,m0⟩ := initial_copy hk hkp hp B0 hB
  have records : RecordMatches u (initBase p k) k (padColumn B0) := fun j hj =>
    ⟨vec j hj,norm j hj,padColumn_cap hk hkp hp hB j⟩
  obtain ⟨t,c,hc,e1,pc1,f,m1,r1,perm,sorted⟩ := sort_machine hk hkp hp pc0 u9 u12 u15 records
  have pos := perm.positive (fun j hj => padColumn_pos hk (by omega) hB.1 ⟨j,hj⟩)
  have mf : MFrame (initState (p:=p) B0) u (initBase p k) (sortWrites k) := m0.weaken (by
    intro o ho
    apply List.mem_range.mpr
    have := colWrites_range (by omega : k≤4) ho
    omega)
  exact ⟨t,c,hc,e0.thenDo e1,pc1,(f .x9 (by decide)).trans u9,(f .x12 (by decide)).trans u12,
    (f .x15 (by decide)).trans u15,(f .x11 (by decide)).trans u11,⟨_,r1,perm,sorted,pos⟩,
    InputIntact.frame hk hkp hp input m1 (fun _ ho => sortWrites_bound (by omega) ho),
    mf.sameComp m1⟩

theorem initial_sorted_budget {k : Nat} (hk : 0<k) (hk4 : k≤4) :
    sortBudget k≤263 ∧ 7+k*(8+9*k)+sortBudget k≤446 := by
  interval_cases k <;> decide

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.sort_machine
#print axioms HermiteSVP.Rank4Research.padColumn_pos
#print axioms HermiteSVP.Rank4Research.initial_sorted
#print axioms HermiteSVP.Rank4Research.initial_sorted_budget
