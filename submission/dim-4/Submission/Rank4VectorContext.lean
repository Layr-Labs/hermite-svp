import Submission.Rank4VectorGeometry
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_add W64_sub W64_mul)
open HermiteSVP.Rank4Local
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- All signed machine Gram values are exact squared lengths / dot products. -/
structure GramMatches (p : ThirdContext) (u v z w : Vec4) : Prop where
  a : p.a.toInt=norm4 u
  c : p.c.toInt=norm4 v
  b : p.b.toInt=norm4 z
  g : p.g.toInt=dot4 u v
  f : p.f.toInt=dot4 u z
  h : p.h.toInt=dot4 v z
  x : p.x.toInt=dot4 u w
  y : p.y.toInt=dot4 v w
  zDot : p.z.toInt=dot4 z w
  n : p.n.toInt=norm4 w

theorem GramMatches.geo {p : ThirdContext} {u v z w : Vec4} (m : GramMatches p u v z w) :
    p.geo=vectorGram u v z w := by
  unfold ThirdContext.geo vectorGram
  rw [m.a,m.c,m.b,m.g,m.f,m.h,m.x,m.y,m.zDot]

theorem GramMatches.cost {p : ThirdContext} {u v z w : Vec4} (m : GramMatches p u v z w) (i j k : Int) :
    p.cost i j k=norm4 (residual4 w u v z i j k) := by
  unfold ThirdContext.cost
  rw [m.a,m.c,m.b,m.g,m.f,m.h,m.x,m.y,m.zDot,m.n]
  symm
  exact residual4_cost w u v z i j k

/-- The numerically demanding CVP3 hypothesis follows from the real
    geometric prefix invariant and input/target squared-length caps. -/
theorem GramMatches.physical {p : ThirdContext} {u v z w : Vec4}
    (m : GramMatches p u v z w) (r : ReducedPrefix3 u v z)
    (cap : norm4 z≤68718428164) (targetCap : norm4 w≤81*68718428164) :
    Cvp3Physical p := by
  have hu := r.sorted12.trans (r.sorted23.trans cap)
  have hv := r.sorted23.trans cap
  have c1 : |dot4 u z|≤68718428164 := by
    have hh := dot4_cap_scaled (M:=68718428164) (k:=1) (by norm_num) (by norm_num) hu (by simpa using cap)
    simpa using hh
  have c2 : |dot4 v z|≤68718428164 := by
    have hh := dot4_cap_scaled (M:=68718428164) (k:=1) (by norm_num) (by norm_num) hv (by simpa using cap)
    simpa using hh
  have dx : |dot4 u w|≤9*68718428164 :=
    dot4_cap_scaled (M:=68718428164) (k:=9) (by norm_num) (by norm_num) hu (by norm_num at targetCap ⊢; exact targetCap)
  have dy : |dot4 v w|≤9*68718428164 :=
    dot4_cap_scaled (M:=68718428164) (k:=9) (by norm_num) (by norm_num) hv (by norm_num at targetCap ⊢; exact targetCap)
  have dz : |dot4 z w|≤9*68718428164 :=
    dot4_cap_scaled (M:=68718428164) (k:=9) (by norm_num) (by norm_num) cap (by norm_num at targetCap ⊢; exact targetCap)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [m.a]; exact r.positive
  · rw [m.a,m.c]; exact r.sorted12
  · rw [m.c,m.b]; exact r.sorted23
  · rw [m.b]; exact cap
  · rw [m.g,m.a]; exact r.gauss
  · rw [m.f]; exact c1
  · rw [m.h]; exact c2
  · rw [m.x]; exact dx
  · rw [m.y]; exact dy
  · rw [m.zDot]; exact dz
  · rw [m.n]; exact norm4_nonneg _
  · rw [m.n]; exact targetCap
  · rw [m.zDot,m.b,m.n]; exact dot4_CS _ _
  · rw [m.b,m.geo]; exact r.covering
  · rw [m.geo,m.n]; exact r.energy

/-- Small squared norm proves every single coordinate is signed-word
    representable, regardless of the intermediate products in its update. -/
theorem norm4_fit {v : Vec4} (h : norm4 v≤81*68718428164) :
    Fits64 v.1 ∧ Fits64 v.2.1 ∧ Fits64 v.2.2.1 ∧ Fits64 v.2.2.2 := by
  obtain ⟨h1,h2,h3,h4⟩ := norm4_component_bounds v
  have coord (x : Int) (hx : x^2≤81*68718428164) : Fits64 x := by
    unfold Fits64
    constructor <;> by_contra hn
    · have hpos := mul_pos (show 0< -x-(2:Int)^63 by omega) (show 0< -x+(2:Int)^63 by omega)
      norm_num at hpos hx
      nlinarith only [hpos,hx]
    · have hpos := mul_nonneg (show 0≤x-(2:Int)^63 by omega) (show 0≤x+(2:Int)^63 by omega)
      norm_num at hpos hx
      nlinarith only [hpos,hx]
  exact ⟨coord _ (h1.trans h),coord _ (h2.trans h),coord _ (h3.trans h),coord _ (h4.trans h)⟩

theorem small_fit {x : Int} (h : |x|≤81*68718428164) : Fits64 x := by
  unfold Fits64
  have := abs_le.mp h
  omega

theorem workVec_shift (s : State) (base : Word) (o : Nat) (ho : o+32<464) :
    workVec s (workAddr base o) 0=workVec s base o := by
  simp only [workVec,workWord,Nat.zero_add,workAddr_shift _ _ _ (by omega : o+0<464),
    workAddr_shift _ _ _ (by omega : o+8<464),
    workAddr_shift _ _ _ (by omega : o+16<464),
    workAddr_shift _ _ _ (by omega : o+24<464),Nat.add_zero]

theorem workNorm_shift (s : State) (base : Word) (o : Nat) (ho : o+32<464) :
    workWord s (workAddr base o) 32=workWord s base (o+32) := by
  unfold workWord
  rw [workAddr_shift _ _ _ ho]

/-- Prefix registers are produced by the dispatch before the CVP3 call.
    The actual signed values, not the mathematical rounding assumptions,
    are the required hypotheses. -/
structure PrefixRegs3 (s : State) (base : Word) : Prop where
  a : s.getReg .x18=W64 (norm4 (workVec s base 0))
  c : s.getReg .x19=W64 (norm4 (workVec s base 40))
  b : s.getReg .x20=W64 (norm4 (workVec s base 80))
  g : s.getReg .x21=W64 (2*dot4 (workVec s base 0) (workVec s base 40))
  f : s.getReg .x22=W64 (2*dot4 (workVec s base 0) (workVec s base 80))
  h : s.getReg .x23=W64 (2*dot4 (workVec s base 40) (workVec s base 80))

theorem doubled_srai {x : Int} (hx : |x|≤68718428164) :
    ((W64 (2*x)).sshiftRight 1).toInt=x := by
  have hh : Fits64 (2*x) := by unfold Fits64; have := abs_le.mp hx; omega
  rw [BitVec.toInt_sshiftRight,toInt_W64 hh,Int.shiftRight_eq_div_pow]
  norm_num

/-- Read the signed Gram context directly from the actual prefix words
    and dot-product implementation. No numerical assumptions on the
    target dot products are left. -/
theorem entry_matches_vectors {s : State} {base : Word} {o : Nat}
    (pr : PrefixRegs3 s base) (rec : TargetOffset o)
    (r : ReducedPrefix3 (workVec s base 0) (workVec s base 40) (workVec s base 80))
    (cap : norm4 (workVec s base 80)≤68718428164)
    (targetCap : norm4 (workVec s base o)≤81*68718428164)
    (normStored : workWord s base (o+32)=W64 (norm4 (workVec s base o))) :
    GramMatches (entryThirdContext s base (workAddr base o))
      (workVec s base 0) (workVec s base 40) (workVec s base 80) (workVec s base o) := by
  let u := workVec s base 0
  let v := workVec s base 40
  let z := workVec s base 80
  let w := workVec s base o
  have hz : norm4 z≤68718428164 := cap
  have hu : norm4 u≤68718428164 := r.sorted12.trans (r.sorted23.trans cap)
  have hv : norm4 v≤68718428164 := r.sorted23.trans cap
  have hdot {l m : Vec4} (hl : norm4 l≤68718428164) (hm : norm4 m≤68718428164) : |dot4 l m|≤68718428164 := by
    simpa using (dot4_cap_scaled (M:=68718428164) (k:=1) (by norm_num) (by norm_num) hl (by simpa using hm))
  have hnorm {x : Vec4} (hx : norm4 x≤81*68718428164) : Fits64 (norm4 x) :=
    small_fit (by rw [abs_of_nonneg (norm4_nonneg _)]; exact hx)
  have ho : o+32<464 := by rcases rec with rfl|rfl <;> decide
  have htar : workVec s (workAddr base o) 0=w := workVec_shift s base o ho
  have htargetDot (l : Vec4) (off : Nat) (he : workVec s base off=l) (hl : norm4 l≤68718428164) :
      (dotWord s base (workAddr base o) off).toInt=dot4 l w := by
    rw [dotWord_ofInt,htar,he]
    apply toInt_W64
    apply small_fit
    have h := dot4_cap_scaled (k:=9) (M:=68718428164) (by norm_num) (by norm_num) hl (by norm_num at targetCap ⊢; exact targetCap)
    change |dot4 l w|≤9*68718428164 at h
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (s.getReg .x18).toInt=norm4 u
    rw [pr.a,toInt_W64 (hnorm (by omega : norm4 u≤81*68718428164))]
  · change (s.getReg .x19).toInt=norm4 v
    rw [pr.c,toInt_W64 (hnorm (by omega : norm4 v≤81*68718428164))]
  · change (s.getReg .x20).toInt=norm4 z
    rw [pr.b,toInt_W64 (hnorm (by omega : norm4 z≤81*68718428164))]
  · change ((s.getReg .x21).sshiftRight 1).toInt=dot4 u v
    rw [pr.g,doubled_srai (hdot hu hv)]
  · change ((s.getReg .x22).sshiftRight 1).toInt=dot4 u z
    rw [pr.f,doubled_srai (hdot hu cap)]
  · change ((s.getReg .x23).sshiftRight 1).toInt=dot4 v z
    rw [pr.h,doubled_srai (hdot hv cap)]
  · exact htargetDot u 0 rfl hu
  · exact htargetDot v 40 rfl hv
  · exact htargetDot z 80 rfl cap
  · change (workWord s (workAddr base o) 32).toInt=norm4 w
    rw [workNorm_shift s base o ho,normStored,toInt_W64 (hnorm targetCap)]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.GramMatches.physical
#print axioms HermiteSVP.Rank4Research.entry_matches_vectors
