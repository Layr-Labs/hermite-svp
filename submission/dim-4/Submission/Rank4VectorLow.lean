import Submission.Rank4VectorCvp3
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3 (W64 Fits64 toInt_W64 W64_add W64_sub W64_mul roundTZ)
open HermiteSVP.Rank4Local
open HermiteSVP.Rank4Cycles (cvpCost)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def residual1 (w u : Vec4) (i : Int) : Vec4 := vadd w (vsmul (-i) u)
def residual2 (w u v : Vec4) (i j : Int) : Vec4 := vadd w (vadd (vsmul (-i) u) (vsmul (-j) v))

theorem residual1_cost (w u : Vec4) (i : Int) :
    norm4 (residual1 w u i)=low1Cost (norm4 w) (norm4 u) (dot4 u w) i := by
  simp only [residual1,vadd,vsmul,norm4,dot4,low1Cost]; ring

theorem residual2_cost (w u v : Vec4) (i j : Int) :
    norm4 (residual2 w u v i j)=cvpCost (norm4 w) (norm4 u) (norm4 v) (dot4 u v) (dot4 u w) (dot4 v w) i j := by
  simp only [residual2,vadd,vsmul,norm4,dot4,cvpCost]; ring

theorem lowDot_int (s : State) (base : Word) (o j : Nat) :
    lowDot s base o j=W64 (dot4 (workVec s base j) (workVec s base o)) := by
  simp only [lowDot,workVec,dot4,← W64_mul,← W64_add,word_as_int]

theorem norm4_small_dot {u v : Vec4} (hu : norm4 u≤68718428164) (hv : norm4 v≤68718428164) :
    |dot4 u v|≤68718428164 := by
  simpa using dot4_cap_scaled (M:=68718428164) (k:=1) (by norm_num) (by norm_num) hu (by simpa using hv)

def EncodedVec (s : State) (base : Word) (o : Nat) (v : Vec4) : Prop :=
  workWord s base o=W64 v.1 ∧ workWord s base (o+8)=W64 v.2.1 ∧
  workWord s base (o+16)=W64 v.2.2.1 ∧ workWord s base (o+24)=W64 v.2.2.2

theorem EncodedVec.exact {s : State} {base : Word} {o : Nat} {v : Vec4}
    (h : EncodedVec s base o v) (cap : norm4 v≤81*68718428164) : workVec s base o=v := by
  obtain ⟨eq0,eq8,eq16,eq24⟩ := h
  obtain ⟨f0,f8,f16,f24⟩ := norm4_fit cap
  unfold workVec
  rw [eq0,eq8,eq16,eq24,toInt_W64 f0,toInt_W64 f8,toInt_W64 f16,toInt_W64 f24]

theorem low1Encoded {s t : State} {base : Word} {i : Int}
    (a0 : workWord t base 40=low1Coord s base 0 (W64 i))
    (a8 : workWord t base 48=low1Coord s base 8 (W64 i))
    (a16 : workWord t base 56=low1Coord s base 16 (W64 i))
    (a24 : workWord t base 64=low1Coord s base 24 (W64 i)) :
    EncodedVec t base 40 (residual1 (workVec s base 40) (workVec s base 0) i) := by
  unfold EncodedVec
  norm_num only [Nat.reduceAdd]
  rw [a0,a8,a16,a24]
  simp only [low1Coord,residual1,vadd,vsmul,workVec,Nat.zero_add,Nat.reduceAdd,← W64_mul,← W64_sub,word_as_int]
  -- Turn each modular expression into the corresponding signed integer.
  constructor
  · rw [← word_as_int (workWord s base 40),← word_as_int (workWord s base 0),W64_mul,W64_sub]; congr 1; simp only [word_as_int]; ring
  constructor
  · rw [← word_as_int (workWord s base 48),← word_as_int (workWord s base 8),W64_mul,W64_sub]; congr 1; simp only [word_as_int]; ring
  constructor
  · rw [← word_as_int (workWord s base 56),← word_as_int (workWord s base 16),W64_mul,W64_sub]; congr 1; simp only [word_as_int]; ring
  · rw [← word_as_int (workWord s base 64),← word_as_int (workWord s base 24),W64_mul,W64_sub]; congr 1; simp only [word_as_int]; ring

theorem low2Encoded {s t : State} {base : Word} {i j : Int}
    (a0 : workWord t base 80=low2Update s base 0 i j)
    (a8 : workWord t base 88=low2Update s base 8 i j)
    (a16 : workWord t base 96=low2Update s base 16 i j)
    (a24 : workWord t base 104=low2Update s base 24 i j) :
    EncodedVec t base 80 (residual2 (workVec s base 80) (workVec s base 0) (workVec s base 40) i j) := by
  unfold EncodedVec
  norm_num only [Nat.reduceAdd]
  rw [a0,a8,a16,a24]
  simp only [low2Update,residual2,vadd,vsmul,workVec,Nat.zero_add,Nat.reduceAdd]
  constructor
  · rw [← word_as_int (workWord s base 80),← word_as_int (workWord s base 0),← word_as_int (workWord s base 40),W64_mul,W64_mul,W64_add,W64_sub]; congr 1; simp only [word_as_int]; ring
  constructor
  · rw [← word_as_int (workWord s base 88),← word_as_int (workWord s base 8),← word_as_int (workWord s base 48),W64_mul,W64_mul,W64_add,W64_sub]; congr 1; simp only [word_as_int]; ring
  constructor
  · rw [← word_as_int (workWord s base 96),← word_as_int (workWord s base 16),← word_as_int (workWord s base 56),W64_mul,W64_mul,W64_add,W64_sub]; congr 1; simp only [word_as_int]; ring
  · rw [← word_as_int (workWord s base 104),← word_as_int (workWord s base 24),← word_as_int (workWord s base 64),W64_mul,W64_mul,W64_add,W64_sub]; congr 1; simp only [word_as_int]; ring

/-- Rank-one machine CVP, including actual signed coordinates and norm
    preservation from the input length cap. -/
theorem cvp1_vectors_correct {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 156) (hb : s.getReg .x15=base) (ht : s.getReg .x8=workAddr base 40)
    (safe : ScratchSafe regions base)
    (pos : 0<norm4 (workVec s base 0))
    (prefixCap : norm4 (workVec s base 0)≤68718428164)
    (targetCap : norm4 (workVec s base 40)≤68718428164)
    (hn : workWord s base 72=W64 (norm4 (workVec s base 40)))
    (hd : s.getReg .x18=W64 (norm4 (workVec s base 0))) :
    ∃ t, ∃ steps cycles : Nat, ∃ i : Int, steps≤54 ∧ cycles≤67 ∧ GuardedRuns regions s t steps cycles ∧
      t.pc=pcAt 95 ∧ workVec t base 0=workVec s base 0 ∧
      workVec t base 40=residual1 (workVec s base 40) (workVec s base 0) i ∧
      (∀ j : Int, norm4 (workVec t base 40)≤norm4 (residual1 (workVec s base 40) (workVec s base 0) j)) ∧
      norm4 (workVec t base 40)≤norm4 (workVec s base 40) ∧
      workWord t base 72=W64 (norm4 (workVec t base 40)) ∧
      RFrame s t [.x1,.x14,.x27,.x28,.x30,.x31] ∧ MFrame s t base [72,40,48,56,64] := by
  let u := workVec s base 0
  let w := workVec s base 40
  let i := roundTZ (dot4 u w) (norm4 u)
  obtain ⟨t,steps,cycles,hs,hc,run,pc,n,opt,a0,a8,a16,a24,f,m⟩ :=
    cvp1_routine_correct hpc hb ht safe hn (lowDot_int s base 40 0) hd pos prefixCap (norm4_small_dot prefixCap targetCap)
  let out := residual1 w u i
  have equ : norm4 out=low1Cost (norm4 w) (norm4 u) (dot4 u w) i := residual1_cost _ _ _
  have bound : norm4 out≤norm4 w := by
    rw [equ]
    have h := opt 0
    change low1Cost (norm4 w) (norm4 u) (dot4 u w) i≤low1Cost (norm4 w) (norm4 u) (dot4 u w) 0 at h
    simpa only [low1Cost,zero_pow (by decide : (2:Nat)≠0),mul_zero,add_zero,sub_zero] using h
  have hcap : norm4 out≤81*68718428164 := bound.trans (targetCap.trans (by norm_num))
  have outEq : workVec t base 40=out := (low1Encoded a0 a8 a16 a24).exact hcap
  refine ⟨t,steps,cycles,i,hs,hc,run,pc,?_,outEq,?_,?_,?_,f,m⟩
  · unfold workVec
    rw [m.read_small (off:=0) (by decide) (by decide) (by decide),
      m.read_small (off:=8) (by decide) (by decide) (by decide),
      m.read_small (off:=16) (by decide) (by decide) (by decide),
      m.read_small (off:=24) (by decide) (by decide) (by decide)]
  · intro j
    rw [outEq,equ,residual1_cost]
    exact opt j
  · rw [outEq]; exact bound
  · rw [outEq,equ]; exact n

/-- Rank-two machine CVP specialized to actual bounded integer vectors. -/
theorem cvp2_vectors_correct {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 203) (hb : s.getReg .x15=base) (ht : s.getReg .x8=workAddr base 80)
    (safe : ScratchSafe regions base)
    (pos : 0<norm4 (workVec s base 0))
    (sorted : norm4 (workVec s base 0)≤norm4 (workVec s base 40))
    (gauss : 2*|dot4 (workVec s base 0) (workVec s base 40)|≤norm4 (workVec s base 0))
    (prefixCap : norm4 (workVec s base 40)≤68718428164)
    (targetCap : norm4 (workVec s base 80)≤68718428164)
    (hn : workWord s base 112=W64 (norm4 (workVec s base 80)))
    (ha : s.getReg .x18=W64 (norm4 (workVec s base 0)))
    (hc : s.getReg .x19=W64 (norm4 (workVec s base 40)))
    (hg : s.getReg .x20=W64 (dot4 (workVec s base 0) (workVec s base 40))) :
    ∃ t, ∃ steps cycles : Nat, ∃ i j : Int, steps≤166 ∧ cycles≤214 ∧ GuardedRuns regions s t steps cycles ∧
      t.pc=pcAt 95 ∧ workVec t base 0=workVec s base 0 ∧ workVec t base 40=workVec s base 40 ∧
      workVec t base 80=residual2 (workVec s base 80) (workVec s base 0) (workVec s base 40) i j ∧
      (∀ k l : Int, norm4 (workVec t base 80)≤norm4 (residual2 (workVec s base 80) (workVec s base 0) (workVec s base 40) k l)) ∧
      norm4 (workVec t base 80)≤norm4 (workVec s base 80) ∧
      workWord t base 112=W64 (norm4 (workVec t base 80)) ∧
      RFrame s t cvp2EntryClobber ∧ MFrame s t base [112,80,88,96,104] := by
  let u := workVec s base 0
  let v := workVec s base 40
  let w := workVec s base 80
  have hu := sorted.trans prefixCap
  have ctx : low2EntryContext s base=low2IntContext (norm4 u) (norm4 v) (dot4 u v) (dot4 u w) (dot4 v w) := by
    unfold low2EntryContext low2IntContext
    rw [ha,hc,hg,lowDot_int,lowDot_int]
  have hx : (dot4 u w)^2≤norm4 u*68718428164 :=
    (dot4_CS u w).trans (mul_le_mul_of_nonneg_left targetCap (norm4_nonneg _))
  have hy : (dot4 v w)^2≤norm4 v*68718428164 :=
    (dot4_CS v w).trans (mul_le_mul_of_nonneg_left targetCap (norm4_nonneg _))
  have hnon (i j : Int) : 0≤cvpCost (norm4 w) (norm4 u) (norm4 v) (dot4 u v) (dot4 u w) (dot4 v w) i j := by
    rw [← residual2_cost]; exact norm4_nonneg _
  obtain ⟨t,steps,cycles,i,j,hs,hcy,run,pc,n,opt,a0,a8,a16,a24,f,m⟩ :=
    cvp2_routine_correct hpc hb ht safe ctx hn pos sorted prefixCap (norm4_nonneg _) targetCap gauss
      (norm4_small_dot hu targetCap) (norm4_small_dot prefixCap targetCap) hx hy hnon
  let out := residual2 w u v i j
  have equ : norm4 out=cvpCost (norm4 w) (norm4 u) (norm4 v) (dot4 u v) (dot4 u w) (dot4 v w) i j := residual2_cost _ _ _ _ _
  have bound : norm4 out≤norm4 w := by rw [equ]; simpa [cvpCost] using opt 0 0
  have hcap : norm4 out≤81*68718428164 := bound.trans (targetCap.trans (by norm_num))
  have outEq : workVec t base 80=out := (low2Encoded a0 a8 a16 a24).exact hcap
  refine ⟨t,steps,cycles,i,j,hs,hcy,run,pc,?_,?_,outEq,?_,?_,?_,f,m⟩
  · unfold workVec
    rw [m.read_small (off:=0) (by decide) (by decide) (by decide),
      m.read_small (off:=8) (by decide) (by decide) (by decide),
      m.read_small (off:=16) (by decide) (by decide) (by decide),
      m.read_small (off:=24) (by decide) (by decide) (by decide)]
  · unfold workVec
    rw [m.read_small (off:=40) (by decide) (by decide) (by decide),
      m.read_small (off:=48) (by decide) (by decide) (by decide),
      m.read_small (off:=56) (by decide) (by decide) (by decide),
      m.read_small (off:=64) (by decide) (by decide) (by decide)]
  · intro k l
    rw [outEq,equ,residual2_cost]
    exact opt k l
  · rw [outEq]; exact bound
  · rw [outEq,equ]; exact n

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp1_vectors_correct
#print axioms HermiteSVP.Rank4Research.cvp2_vectors_correct
