import Submission.Rank4SortControl
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def bubbleFrom (v : Columns4) (j : Nat) : Nat → Columns4
  | 0 => v
  | n+1 => bubbleFrom (compareColumns v j) (j+1) n

def bubblePasses (v : Columns4) (k : Nat) : Nat → Columns4
  | 0 => v
  | n+1 => bubblePasses (bubbleFrom v 0 (k-1)) k n

theorem bubbleFrom_perm {k j n : Nat} (h : j+n<k) (v : Columns4) :
    PermColumns k v (bubbleFrom v j n) := by
  induction n generalizing v j with
  | zero => exact PermColumns.refl k v
  | succ n ih =>
    exact (compare_perm (by omega : j+1<k) v).trans (ih (j:=j+1) (by omega) _)

theorem bubblePasses_perm {k n : Nat} (hk : 0<k) (v : Columns4) :
    PermColumns k v (bubblePasses v k n) := by
  induction n generalizing v with
  | zero => exact PermColumns.refl k v
  | succ n ih =>
    exact (bubbleFrom_perm (k:=k) (j:=0) (n:=k-1) (by omega) v).trans (ih _)

theorem pair_frame_inner {s t : State} (h : RFrame s t pairClobber) : RFrame s t innerClobber :=
  h.weaken (by intro r hr; simp [pairClobber,innerClobber] at hr ⊢; tauto)

-- One complete compare-and-advance iteration followed by the remaining
-- adjacent comparisons. Exact machine path through PC 25 to PC 32.
theorem sort_inner {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (j n : Nat) (hn : 0<n) (count : j+n=k-1)
    {s : State} {v : Columns4} (pc : s.pc=pcAt 25)
    (h8 : s.getReg .x8=workAddr (initBase p k) (40*(j+1)))
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k))
    (rec : RecordMatches s (initBase p k) k v) :
    ∃ t, ∃ c : Nat, c≤28*n ∧ GuardedRuns (initRegions p k) s t c c ∧
      t.pc=pcAt 32 ∧ RFrame s t innerClobber ∧ MFrame s t (initBase p k) (sortWrites k) ∧
      RecordMatches t (initBase p k) k (bubbleFrom v j n) := by
  induction n generalizing j s v with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,c,hc,e,upc,rf,mf,rec'⟩ :=
      sort_pair_compare (by omega : k≤4) (by omega : j+1<k) pc h8 (initial_scratch_safe hk hkp hp) rec
    obtain ⟨w,e',wpc,w8,rf',mem⟩ := sort_pair_next hk hkp hp (by omega : j+1<k) upc
      ((rf .x8 (by decide)).trans h8) ((rf .x9 (by decide)).trans h9)
    have frame := (pair_frame_inner rf).sameComp rf'
    have mframe : MFrame s w (initBase p k) (sortWrites k) := mf.sameComp (fun a _ => mem a)
    have wr := rec'.frame mem
    by_cases hz : n=0
    · subst n
      refine ⟨w,c+2,by omega,e.thenDo e',?_,frame,mframe,wr⟩
      rw [wpc,if_neg (by omega)]
    · obtain ⟨t,c',hc',e'',tpc,rf'',mf'',tr⟩ :=
        ih (j:=j+1) (s:=w) (v:=compareColumns v j) (by omega) (by omega)
          (by rw [wpc,if_pos (by omega)]) w8 ((frame .x9 (by decide)).trans h9) wr
      exact ⟨t,c+2+c',by omega,e.thenDo e' |>.thenDo e'',tpc,frame.sameComp rf'',mframe.sameComp mf'',tr⟩

/-- All sorting passes, stopping at instruction 34. -/
theorem sort_passes {p k : Nat} (hk : 1<k) (hkp : k≤p) (hp : p≤4)
    (n : Nat) (hn : 0<n) (hnk : n≤k-1)
    {s : State} {v : Columns4} (pc : s.pc=pcAt 24)
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k))
    (h13 : s.getReg .x13=BitVec.ofNat 64 n) (hb : s.getReg .x15=initBase p k)
    (rec : RecordMatches s (initBase p k) k v) :
    ∃ t, ∃ c : Nat, c≤n*(3+28*(k-1)) ∧ GuardedRuns (initRegions p k) s t c c ∧
      t.pc=pcAt 34 ∧ RFrame s t sortClobber ∧ MFrame s t (initBase p k) (sortWrites k) ∧
      RecordMatches t (initBase p k) k (bubblePasses v k n) := by
  induction n generalizing s v with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,e0,pc0,u8,f0,m0⟩ := sort_pass_begin (regions:=initRegions p k) pc hb
    obtain ⟨w,c,hc,e1,pc1,f1,m1,r1⟩ :=
      sort_inner (by omega : 0<k) hkp hp 0 (k-1) (by omega) (by omega)
        pc0 u8 ((f0 .x9 (by decide)).trans h9) (rec.frame m0)
    obtain ⟨z,e2,pc2,z13,f2,m2⟩ :=
      sort_pass_end (by omega : 0<n+1) (by omega : n+1≤3) pc1 ((f1 .x13 (by decide)).trans ((f0 .x13 (by decide)).trans h13))
    have f01 : RFrame s w innerClobber := f0.sameComp f1
    have f : RFrame s z sortClobber := (f01.weaken (by
      intro r hr; simp [innerClobber,sortClobber] at hr ⊢; tauto)).sameComp f2
    have mf : MFrame s z (initBase p k) (sortWrites k) :=
      (MFrame.sameComp (fun a _ => m0 a) m1).sameComp (fun a _ => m2 a)
    have recz := r1.frame m2
    by_cases hz : n=0
    · subst n
      refine ⟨z,1+c+2,by simp; omega,e0.thenDo e1 |>.thenDo e2,by simpa using pc2,f,mf,recz⟩
    · obtain ⟨t,c',hc',e3,pc3,f3,m3,r3⟩ :=
        ih (s:=z) (v:=bubbleFrom v 0 (k-1)) (by omega) (by omega)
          (by rw [pc2,if_neg (by omega)]) ((f .x9 (by decide)).trans h9)
          (by simpa using z13) ((f .x15 (by decide)).trans hb) recz
      have bound : 1+c+2+c'≤(n+1)*(3+28*(k-1)) := by
        rw [Nat.add_mul]
        omega
      exact ⟨t,1+c+2+c',bound,e0.thenDo e1 |>.thenDo e2 |>.thenDo e3,pc3,f.sameComp f3,mf.sameComp m3,r3⟩

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.sort_inner
#print axioms HermiteSVP.Rank4Research.sort_passes
