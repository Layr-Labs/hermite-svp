import Submission.Rank4ReductionBasis
import Submission.Rank4ReductionOrder
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

structure ReductionCore (p k : Nat) (hk4 : k≤4) (B0 : Basis k) (s : State) (v : Columns4) : Prop where
  basis : BasisEquivalent B0 (activeBasis hk4 v)
  pad : PaddedColumns k v
  records : RecordMatches s (initBase p k) k v
  r15 : s.getReg .x15=initBase p k
  r9 : s.getReg .x9=workAddr (initBase p k) (40*k)
  r11 : s.getReg .x11=BitVec.ofNat 64 (riscvDimensionOutputBase p k)
  r12 : s.getReg .x12=BitVec.ofNat 64 k
  flag : workWord s (initBase p k) 448=0#64

structure ReductionReady (p k : Nat) (hk4 : k≤4) (B0 : Basis k) (s : State) (v : Columns4) (r : Nat) : Prop
  extends ReductionCore p k hk4 B0 s v where
  pc : s.pc=pcAt 37
  rank_pos : 0<r
  rank_lt : r<k
  r8 : s.getReg .x8=workAddr (initBase p k) (40*r)
  r13 : s.getReg .x13=BitVec.ofNat 64 r
  sorted : SortedColumns k v
  reduced : prefixReduced v r

def exactLast (v : Columns4) : Prop :=
  ∀ a b c : Int, norm4 (v 3)≤norm4 (residual4 (v 3) (v 0) (v 1) (v 2) a b c)

/-- The three mathematically distinct return modes: an immediate unit vector,
    a fully reduced sorted basis, or a weak rank-four basis with its exact
    rank-three Gram cache ready for bounded enumeration. -/
def ReductionTerminal (p k : Nat) (s : State) (v : Columns4) : Prop :=
  (s.pc=pcAt 116 ∧ norm4 (v 0)=1) ∨
  (s.pc=pcAt 116 ∧ SortedColumns k v ∧ prefixReduced v k ∧ (k=4 → exactLast v)) ∨
  (s.pc=pcAt 303 ∧ k=4 ∧ prefixReduced v 3 ∧ exactLast v ∧
    norm4 (v 3)<norm4 (v 2) ∧ 97*norm4 (v 2)≤128*norm4 (v 3) ∧
    PrefixCache3 s (initBase p k) ∧ s.getReg .x8=workAddr (initBase p k) 120 ∧ norm4 (v 0)≠1)

theorem ReductionCore.positive {p k : Nat} {hk4 : k≤4} {B0 : Basis k} {s : State} {v : Columns4}
    (h : ReductionCore p k hk4 B0 s v) (hd : B0.det≠0) : ∀ i<k, 0<norm4 (v i) := by
  apply active_positive hk4
  intro hz
  have he := h.basis.1
  rw [hz,abs_zero,abs_eq_zero] at he
  exact hd he

theorem ReductionCore.frame {p k : Nat} {hk4 : k≤4} {B0 : Basis k} {s t : State} {v : Columns4}
    (h : ReductionCore p k hk4 B0 s v) (f15 : t.getReg .x15=s.getReg .x15)
    (f9 : t.getReg .x9=s.getReg .x9) (f11 : t.getReg .x11=s.getReg .x11)
    (f12 : t.getReg .x12=s.getReg .x12) (fm : ∀ a, t.getMem a=s.getMem a) :
    ReductionCore p k hk4 B0 t v := by
  exact ⟨h.basis,h.pad,h.records.frame fm,f15.trans h.r15,f9.trans h.r9,f11.trans h.r11,
    f12.trans h.r12,(fm _).trans h.flag⟩

theorem cvp_core {p k r : Nat} {hk4 : k≤4} {B0 : Basis k} {s t : State} {v : Columns4}
    (hr : 0<r) (hrk : r<k) (h : ReductionCore p k hk4 B0 s v) (i j l : Int)
    (rec : RecordMatches t (initBase p k) k (setColumn v r (rankResidual v r i j l)))
    (f : RFrame s t visitClobber) (m : MFrame s t (initBase p k) (visitWrites r)) :
    ReductionCore p k hk4 B0 t (setColumn v r (rankResidual v r i j l)) := by
  refine ⟨h.basis.trans (cvp_active hk4 hr hrk v i j l),
    cvp_padded hk4 hr hrk h.pad i j l,rec,(f .x15 (by decide)).trans h.r15,
    (f .x9 (by decide)).trans h.r9,(f .x11 (by decide)).trans h.r11,
    (f .x12 (by decide)).trans h.r12,?_⟩
  have hr3 : r≤3 := by omega
  have eq := m.read_small (off:=448) (by decide) (visitWrites_bound hr hr3)
    (by interval_cases r <;> decide)
  exact eq.trans h.flag

theorem insertion_core {p k r : Nat} {hk4 : k≤4} {B0 : Basis k} {s t : State} {v : Columns4}
    (hrk : r<k) (h : ReductionCore p k hk4 B0 s v)
    (rec : RecordMatches t (initBase p k) k (normalInsertion v r).2)
    (f : RFrame s t sortClobber) (m : MFrame s t (initBase p k) (sortWrites k)) :
    ReductionCore p k hk4 B0 t (normalInsertion v r).2 := by
  have perm := normalInsertion_perm hrk v
  refine ⟨h.basis.trans (perm_active hk4 perm),perm_padded perm h.pad,rec,
    (f .x15 (by decide)).trans h.r15,(f .x9 (by decide)).trans h.r9,(f .x11 (by decide)).trans h.r11,
    (f .x12 (by decide)).trans h.r12,?_⟩
  have eq := m.read (off:=448) (by decide) (fun _ ho => sortWrites_bound hk4 ho)
    (by intro ho; have := List.mem_range.mp ho; omega)
  exact eq.trans h.flag

theorem final_cvp3_min {v : Columns4} {i j l : Int}
    (opt : ∀ a b c : Int, norm4 (rankResidual v 3 i j l)≤norm4 (rankResidual v 3 a b c)) :
    exactLast (setColumn v 3 (rankResidual v 3 i j l)) := by
  unfold exactLast
  simpa only [setColumn,Nat.reduceEqDiff,ite_true,ite_false,rankResidual] using
    residual3_reduced (by simpa only [rankResidual,Nat.reduceEqDiff,ite_false] using opt :
      ∀ a b c : Int, norm4 (residual4 (v 3) (v 0) (v 1) (v 2) i j l)≤
        norm4 (residual4 (v 3) (v 0) (v 1) (v 2) a b c))

theorem final_cvp3_prefix {v : Columns4} {x : Vec4} (red : prefixReduced v 3) :
    prefixReduced (setColumn v 3 x) 4 ∧ prefixReduced (setColumn v 3 x) 3 := by
  simp only [prefixReduced,setColumn,Nat.reduceEqDiff,ite_false,Nat.reduceLeDiff,true_implies] at *
  exact ⟨red,red⟩

theorem final_cvp3_sorted {v : Columns4} {x : Vec4} (h : SortedColumns 4 v)
    (hn : norm4 (v 2)≤norm4 x) : SortedColumns 4 (setColumn v 3 x) := by
  intro j hj
  have hj2 : j≤2 := by omega
  interval_cases j
  · simpa only [setColumn,Nat.reduceEqDiff,ite_false,Nat.reduceAdd] using h 0 (by decide)
  · simpa only [setColumn,Nat.reduceEqDiff,ite_false,Nat.reduceAdd] using h 1 (by decide)
  · simpa only [setColumn,Nat.reduceEqDiff,ite_true,ite_false,Nat.reduceAdd] using hn

theorem PrefixCache3.frame {s t : State} {base : Word} (h : PrefixCache3 s base)
    (m : ∀ a, t.getMem a=s.getMem a) : PrefixCache3 t base := by
  constructor <;> simp only [workVec,workWord,m] <;> first | exact h.a | exact h.c | exact h.b | exact h.g | exact h.f | exact h.h

/-- Cost of a macro visit including all insertion comparisons; terminal
    rank-three tests are charged separately within the same allowance. -/
def macroBudget (r : Nat) : Nat := visitBudget r+normalInsertCostBound r

theorem macroBudget_le {r : Nat} (hr : 0<r) (hr3 : r≤3) :
    macroBudget r ≤ if r=1 then 134 else if r=2 then 347 else 1750 := by
  interval_cases r <;> decide

/-- A full machine iteration either returns to PC37 with a new greedy prefix,
    or reaches final output/enumeration with the required mathematical
    facts. This theorem uses no hypotheses about the unknown execution. -/
theorem reduction_macro {p k : Nat} (hkp : k≤p) (hp : p≤4) {hk4 : k≤4}
    {B0 : Basis k} (hd : B0.det≠0) {s : State} {v : Columns4} {r : Nat}
    (ready : ReductionReady p k hk4 B0 s v r) :
    ∃ t, ∃ steps cycles : Nat, steps≤macroBudget r ∧ cycles≤macroBudget r ∧
      GuardedRuns (initRegions p k) s t steps cycles ∧
      ((∃ v' w q, ReductionStep k v v' w r q ∧
          ReductionCore p k hk4 B0 t w ∧
          (q<k → ReductionReady p k hk4 B0 t w q) ∧
          (q=k → ReductionTerminal p k t w)) ∨
       (∃ w, ReductionCore p k hk4 B0 t w ∧ ReductionTerminal p k t w)) := by
  have hr := ready.rank_pos
  have hrk := ready.rank_lt
  have hk : 0<k := by omega
  have hr3 : r≤3 := by omega
  have safe := initial_scratch_safe hk hkp hp
  let base := initBase p k
  by_cases hu : norm4 (v 0)=1
  · have v0 : workVec s base 0=v 0 := (ready.records 0 hk).1
    have cache : workWord s base 32=W64 (norm4 (workVec s base 0)) := by
      rw [v0]; exact (ready.records 0 hk).2.1
    obtain ⟨t,c,hc,e,pc,_,f,m⟩ := target_dispatch hr hr3 ready.pc ready.r15 ready.r13 safe
      (by rw [v0]; exact (ready.records 0 hk).2.2) cache
    have hpc : t.pc=pcAt 116 := by rw [pc,v0,hu,if_pos rfl]
    have budget : c≤macroBudget r := by interval_cases r <;> simp [macroBudget,visitBudget,normalInsertCostBound] <;> omega
    exact ⟨t,c,c,budget,budget,e,Or.inr ⟨v,ready.toReductionCore.frame (f .x15 (by decide))
      (f .x9 (by decide)) (f .x11 (by decide)) (f .x12 (by decide)) m,Or.inl ⟨hpc,hu⟩⟩⟩
  · obtain ⟨u,steps,cycles,i,j,l,hs,hc,e,pc,rec,opt,cap,gram,f,m⟩ := target_visit hk4 hr hrk ready.pc
      ready.r15 ready.r8 ready.r13 safe ready.records ready.reduced hu ready.flag
    let v' := setColumn v r (rankResidual v r i j l)
    have core : ReductionCore p k hk4 B0 u v' := cvp_core hr hrk ready.toReductionCore i j l rec f m
    have u8 := (f .x8 (by decide)).trans ready.r8
    have u13 := (f .x13 (by decide)).trans ready.r13
    have h20 : r=3 → u.getReg .x20=W64 (norm4 (v' 2)) := by
      intro h3
      have g := (gram h3).2.b
      have h2 := (core.records 2 (by omega)).1
      rw [show workVec u base 80=v' 2 from h2] at g
      exact g
    by_cases hn : insertTestPC v' r=pcAt 105
    · obtain ⟨t,c,cb,ex,pct,t8,t13,ft,mt,rt⟩ := insert_normal hkp hp r hr hrk pc u8 core.r9 u13 core.r15 core.records h20 hn
      let q := (normalInsertion v' r).1+1
      let w := (normalInsertion v' r).2
      have hq : 0<q := by dsimp [q]; omega
      have hqk : q≤k := by have := normalInsertion_pos (v:=v') (r:=r); dsimp [q]; omega
      have he : normalInsertion v' r=(q-1,w) := by simp [q,w]
      have hstep : ReductionStep k v v' w r q := ⟨hk4,hr,hrk,ready.reduced,ready.sorted,
        ready.toReductionCore.positive hd,core.positive hd,⟨i,j,l,rfl,opt,cap⟩,hn,he,hq,hqk,hu⟩
      have ct : ReductionCore p k hk4 B0 t w := insertion_core hrk core rt ft mt
      have b1 : steps+c≤macroBudget r := by unfold macroBudget; omega
      have b2 : cycles+c≤macroBudget r := by unfold macroBudget; omega
      refine ⟨t,steps+c,cycles+c,b1,b2,e.thenDo ex,Or.inl ⟨v',w,q,hstep,ct,?_,?_⟩⟩
      · intro hlt
        exact ⟨ct,by simpa only [q,if_pos hlt] using pct,hq,hlt,t8,t13,hstep.sorted_next,hstep.reduced_next⟩
      · intro heq
        have hpc : t.pc=pcAt 116 := by rw [pct,if_neg (by omega : ¬q<k)]
        have hk3 : k≠4 := by
          intro h4
          have hr3' : r=3 := by
            have := normalInsertion_pos (v:=v') (r:=r)
            change (normalInsertion v' r).1+1=k at heq
            omega
          subst r
          by_cases hlt : norm4 (v' 3)<norm4 (v' 2)
          · have hpos := normalInsertion_pos (v:=swapColumns v' 2) (r:=2)
            have hnorm : normalInsertion v' 3=normalInsertion (swapColumns v' 2) 2 := by rw [normalInsertion,if_pos hlt]
            change (normalInsertion v' 3).1+1=k at heq
            rw [hnorm] at heq
            omega
          · unfold insertTestPC at hn
            rw [if_pos rfl,if_pos (by omega : norm4 (v' 2)≤norm4 (v' 3))] at hn
            contradiction
        exact Or.inr (Or.inl ⟨hpc,hstep.sorted_next,heq ▸ hstep.reduced_next,fun h => False.elim (hk3 h)⟩)
    · have r3 : r=3 := by
        by_contra h3
        apply hn
        simp [insertTestPC,h3]
      subst r
      have k4 : k=4 := by omega
      obtain ⟨t,e2,pct,ft,mt⟩ := insert_test hk4 hr hrk pc u8 u13 safe core.records h20
      have ct := core.frame (ft .x15 (by decide)) (ft .x9 (by decide))
        (ft .x11 (by decide)) (ft .x12 (by decide)) mt
      have c0 := insertTestCost_le v' 3
      have bound1 : steps+insertTestCost v' 3≤macroBudget 3 := by
        unfold macroBudget
        have hcb : normalInsertCostBound 3=94 := by decide
        omega
      have bound2 : cycles+insertTestCost v' 3≤macroBudget 3 := by
        unfold macroBudget
        have hcb : normalInsertCostBound 3=94 := by decide
        omega
      refine ⟨t,steps+insertTestCost v' 3,cycles+insertTestCost v' 3,bound1,bound2,e.thenDo e2,
        Or.inr ⟨v',ct,?_⟩⟩
      have red := final_cvp3_prefix (x:=rankResidual v 3 i j l) ready.reduced
      have last := final_cvp3_min opt
      by_cases hle : norm4 (v' 2)≤norm4 (v' 3)
      · have so := final_cvp3_sorted (v:=v) (x:=rankResidual v 3 i j l)
          (by simpa only [k4] using ready.sorted)
          (by simpa only [v',setColumn,Nat.reduceEqDiff,ite_true,ite_false] using hle)
        refine Or.inr (Or.inl ⟨?_,by simpa only [k4,v'] using so,by simpa only [k4,v'] using red.1,fun _ => last⟩)
        rw [pct,insertTestPC,if_pos rfl,if_pos hle]
      · have hweak : 97*norm4 (v' 2)≤128*norm4 (v' 3) := by
          by_contra h
          apply hn
          rw [insertTestPC,if_pos rfl,if_neg hle,if_neg h]
        exact Or.inr (Or.inr ⟨by rw [pct,insertTestPC,if_pos rfl,if_neg hle,if_pos hweak],k4,
          red.2,last,by omega,hweak,((gram rfl).1).frame mt,(ft .x8 (by decide)).trans u8,
          by simpa only [v',setColumn,Nat.reduceEqDiff,ite_false] using hu⟩)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.reduction_macro
