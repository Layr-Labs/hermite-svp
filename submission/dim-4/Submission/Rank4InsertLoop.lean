import Submission.Rank4InsertTest
import Submission.Rank4InsertControl
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Mathematical insertion by exchanging the active column with the
    preceding column while its squared norm is strictly smaller. -/
def normalInsertion (v : Columns4) : Nat → Nat × Columns4
  | 0 => (0,v)
  | j+1 => if norm4 (v (j+1))<norm4 (v j) then normalInsertion (swapColumns v j) j else (j+1,v)

theorem normalInsertion_pos {v : Columns4} {r : Nat} : (normalInsertion v r).1≤r := by
  induction r generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [normalInsertion]
    split
    · exact (ih (v:=swapColumns v j)).trans (by omega)
    · exact Nat.le_refl _

theorem normalInsertion_perm {k : Nat} {r : Nat} (hr : r<k) (v : Columns4) :
    PermColumns k v (normalInsertion v r).2 := by
  induction r generalizing v with
  | zero => exact PermColumns.refl k v
  | succ j ih =>
    rw [normalInsertion]
    by_cases h : norm4 (v (j+1))<norm4 (v j)
    · rw [if_pos h]
      have hperm : PermColumns k v (swapColumns v j) := by
        simpa only [compareColumns,if_pos h] using compare_perm hr v
      exact hperm.trans (ih (by omega) _)
    · rw [if_neg h]; exact PermColumns.refl k v

def normalInsertCostBound (r : Nat) : Nat := 27*r+(if r=3 then 13 else 5)

theorem insertTestCost_lower {v : Columns4} {r : Nat} (hr : r<3) : insertTestCost v r=2 := by
  unfold insertTestCost; rw [if_neg (by omega)]

theorem insertTestPC_lower {v : Columns4} {r : Nat} (hr : r<3) : insertTestPC v r=pcAt 105 := by
  unfold insertTestPC; rw [if_neg (by omega)]

/-- Complete ordinary insertion from PC95 through every exchange and back
    to PC37 (next active target) or PC116 (output). The caller has already
    proved the rank-three test chooses insertion rather than termination.
    The number of exchanges is at most r, and the total cost is at most
    31*r+3 for r<3, 104 at rank three. The first j-1 columns are unaffected
    by a swap at j and the final record order is normalInsertion. -/
theorem insert_normal_aux {p k : Nat} (hkp : k≤p) (hp : p≤4) (r : Nat)
    (hr : 0<r) (hrk : r<k) (skip : Bool) (sk : skip=true → r<3)
    {s : State} {v : Columns4} (pc : s.pc=if skip then pcAt 105 else pcAt 95)
    (h8 : s.getReg .x8=workAddr (initBase p k) (40*r))
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k))
    (h13 : s.getReg .x13=BitVec.ofNat 64 r) (hb : s.getReg .x15=initBase p k)
    (rec : RecordMatches s (initBase p k) k v)
    (h20 : r=3 → s.getReg .x20=W64 (norm4 (v 2)))
    (test : insertTestPC v r=pcAt 105) :
    ∃ t, ∃ c : Nat, c≤normalInsertCostBound r-(if skip then 2 else 0) ∧ GuardedRuns (initRegions p k) s t c c ∧
      t.pc=(if (normalInsertion v r).1+1<k then pcAt 37 else pcAt 116) ∧
      t.getReg .x8=workAddr (initBase p k) (40*((normalInsertion v r).1+1)) ∧
      t.getReg .x13=BitVec.ofNat 64 ((normalInsertion v r).1+1) ∧
      RFrame s t sortClobber ∧ MFrame s t (initBase p k) (sortWrites k) ∧
      RecordMatches t (initBase p k) k (normalInsertion v r).2 := by
  induction r generalizing s v skip with
  | zero => omega
  | succ j ih =>
    have hk : 0<k := by omega
    let base := initBase p k
    have safe := initial_scratch_safe hk hkp hp
    let tc0 := if skip then 0 else insertTestCost v (j+1)
    have htest : ∃ u, GuardedRuns (initRegions p k) s u tc0 tc0 ∧ u.pc=pcAt 105 ∧
        RFrame s u [.x6,.x30,.x31] ∧ (∀ a, u.getMem a=s.getMem a) := by
      cases skip
      · obtain ⟨u,e,pcu,f,m⟩ := insert_test (regions:=initRegions p k) (by omega : k≤4) hr hrk (by simpa using pc) h8 h13 safe rec h20
        exact ⟨u,e,pcu.trans test,f,m⟩
      · exact ⟨s,GuardedRuns.zero _ _,by simpa using pc,fun _ _ => rfl,fun _ => rfl⟩
    obtain ⟨u,e0,pc0,f0,m0⟩ := htest
    have u8 : u.getReg .x8=workAddr base (40*(j+1)) := (f0 .x8 (by decide)).trans h8
    obtain ⟨w,c,hc,e1,pc1,w6,f1,m1,r1⟩ :=
      insert_pair_compare (regions:=initRegions p k) (by omega : k≤4) hrk pc0 u8 safe (rec.frame m0)
    have f01 : RFrame s w sortClobber :=
      (f0.weaken (by intro q hq; simp [sortClobber] at hq ⊢; tauto)).sameComp
        (f1.weaken (by intro q hq; simp [pairClobber,sortClobber] at hq ⊢; tauto))
    have m01 : MFrame s w base (sortWrites k) := MFrame.sameComp (fun a _ => m0 a) m1
    have w8 := (f1 .x8 (by decide)).trans u8
    have w13 : w.getReg .x13=BitVec.ofNat 64 (j+1) := (f1 .x13 (by decide)).trans ((f0 .x13 (by decide)).trans h13)
    have w9 := (f01 .x9 (by decide)).trans h9
    have wb := (f01 .x15 (by decide)).trans hb
    have tc := insertTestCost_le v (j+1)
    have htc : tc0 ≤ insertTestCost v (j+1) := by cases skip <;> simp [tc0]
    have hsmall : j+1<3 → insertTestCost v (j+1)=2 := insertTestCost_lower
    by_cases hs : norm4 (v (j+1))<norm4 (v j)
    · have hpc1 : w.pc=pcAt 110 := by simpa only [if_pos hs] using pc1
      have c24 : c=24 := by simpa only [if_pos hs] using hc
      have rs : RecordMatches w base k (swapColumns v j) := by simpa only [compareColumns,if_pos hs] using r1
      obtain ⟨z,e2,pc2,z8,z13,f2,m2⟩ := insert_swap_ret hk hkp hp hrk hpc1 w6 w13 wb
      have fwz : RFrame w z sortClobber := f2.weaken (by intro q hq; simp [sortClobber] at hq ⊢; tauto)
      have f02 := f01.sameComp fwz
      have m02 : MFrame s z base (sortWrites k) := m01.sameComp (fun a _ => m2 a)
      have rz := rs.frame m2
      have z9 := (f02 .x9 (by decide)).trans h9
      have zb := (f02 .x15 (by decide)).trans hb
      by_cases hjz : j=0
      · subst j
        have hpc2 : z.pc=pcAt 113 := by simpa using pc2
        obtain ⟨t,e3,pc3,t8,t13,f3,m3⟩ := insert_advance hk hkp hp (by omega : 0<k) hpc2 z8 z13 z9
        have f03 := f02.sameComp (f3.weaken (by intro q hq; simp [sortClobber] at hq ⊢; tauto))
        have m03 := m02.sameComp (fun a _ => m3 a)
        have hcost : insertTestCost v 1=2 := insertTestCost_lower (by decide)
        have hbound : tc0+c+3+3≤normalInsertCostBound (0+1)-(if skip then 2 else 0) := by
          rw [c24]; cases skip <;> simp [tc0,hcost,normalInsertCostBound]
        have he : normalInsertion v 1=(0,swapColumns v 0) := by rw [normalInsertion,if_pos hs,normalInsertion]
        refine ⟨t,tc0+c+3+3,hbound,e0.thenDo e1 |>.thenDo e2 |>.thenDo e3,?_,?_,?_,f03,m03,?_⟩
        · rwa [he]
        · rwa [he]
        · rwa [he]
        · rw [he]; exact rz.frame m3
      · have jpos : 0<j := by omega
        have jsmall : j<3 := by omega
        have zpc : z.pc=pcAt 105 := by simpa only [if_pos jpos] using pc2
        obtain ⟨t,c',hc',e3,pc3,t8,t13,f3,m3,r3⟩ :=
          ih jpos (by omega : j<k) true (by omega) (by simpa using zpc) z8 z9 z13 zb rz
            (by intro hj3; omega) (insertTestPC_lower jsmall)
        have hbound : tc0+c+3+c'≤normalInsertCostBound (j+1)-(if skip then 2 else 0) := by
          have hc0 : c'≤27*j+3 := by simpa [normalInsertCostBound,show j≠3 by omega] using hc'
          by_cases hj3 : j+1=3
          · have hskip : skip=false := by cases skip <;> simp_all
            rw [normalInsertCostBound,if_pos hj3,hskip]
            simp [tc0,hskip] at *
            omega
          · have hcost : insertTestCost v (j+1)=2 := insertTestCost_lower (by omega)
            rw [normalInsertCostBound,if_neg hj3]
            cases skip <;> simp [tc0,hcost] <;> omega
        have he : normalInsertion v (j+1)=normalInsertion (swapColumns v j) j := by rw [normalInsertion,if_pos hs]
        refine ⟨t,tc0+c+3+c',hbound,e0.thenDo e1 |>.thenDo e2 |>.thenDo e3,?_,?_,?_,f02.sameComp f3,m02.sameComp m3,?_⟩
        · rwa [he]
        · rwa [he]
        · rwa [he]
        · rwa [he]
    · have hpc1 : w.pc=pcAt 113 := by simpa only [if_neg hs] using pc1
      have c4 : c=4 := by simpa only [if_neg hs] using hc
      have rs : RecordMatches w base k v := by simpa only [compareColumns,if_neg hs] using r1
      obtain ⟨t,e2,pc2,t8,t13,f2,m2⟩ := insert_advance hk hkp hp hrk hpc1 w8 w13 w9
      have f02 := f01.sameComp (f2.weaken (by intro q hq; simp [sortClobber] at hq ⊢; tauto))
      have m02 := m01.sameComp (fun a _ => m2 a)
      have hbound : tc0+c+3≤normalInsertCostBound (j+1)-(if skip then 2 else 0) := by
        unfold normalInsertCostBound
        cases skip <;> simp [tc0] <;> split <;> omega
      have he : normalInsertion v (j+1)=(j+1,v) := by rw [normalInsertion,if_neg hs]
      refine ⟨t,tc0+c+3,hbound,e0.thenDo e1 |>.thenDo e2,?_,?_,?_,f02,m02,?_⟩
      · rwa [he]
      · rwa [he]
      · rwa [he]
      · rw [he]; exact rs.frame m2

theorem insert_normal {p k : Nat} (hkp : k≤p) (hp : p≤4) (r : Nat)
    (hr : 0<r) (hrk : r<k)
    {s : State} {v : Columns4} (pc : s.pc=pcAt 95)
    (h8 : s.getReg .x8=workAddr (initBase p k) (40*r))
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k))
    (h13 : s.getReg .x13=BitVec.ofNat 64 r) (hb : s.getReg .x15=initBase p k)
    (rec : RecordMatches s (initBase p k) k v)
    (h20 : r=3 → s.getReg .x20=W64 (norm4 (v 2)))
    (test : insertTestPC v r=pcAt 105) :
    ∃ t, ∃ c : Nat, c≤normalInsertCostBound r ∧ GuardedRuns (initRegions p k) s t c c ∧
      t.pc=(if (normalInsertion v r).1+1<k then pcAt 37 else pcAt 116) ∧
      t.getReg .x8=workAddr (initBase p k) (40*((normalInsertion v r).1+1)) ∧
      t.getReg .x13=BitVec.ofNat 64 ((normalInsertion v r).1+1) ∧
      RFrame s t sortClobber ∧ MFrame s t (initBase p k) (sortWrites k) ∧
      RecordMatches t (initBase p k) k (normalInsertion v r).2 := by
  simpa using insert_normal_aux hkp hp r hr hrk false (by simp) (by simpa using pc) h8 h9 h13 hb rec h20 test

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.normalInsertion_perm
#print axioms HermiteSVP.Rank4Research.insert_normal
