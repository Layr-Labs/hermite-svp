import Submission.Rank4Cvp2Correct
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
open HermiteSVP.Rank4Cycles
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

def low1Cost (n d g i : Int) : Int := n+d*i^2-2*g*i

theorem low1_optimal {n d g : Int} (hd : 0<d) :
    ∀ i : Int, low1Cost n d g (roundTZ g d) ≤ low1Cost n d g i := by
  intro i
  have hr : 2*|g-(0:Int)*0-d*roundTZ g d|≤d := by
    simpa [mul_comm] using (roundTZ_rem_bound (g := g) hd)
  have := cvp2_first_optimal (n := n) (c := 0) (y := 0) (i := i) hd hr
  simpa [cvpCost,low1Cost] using this

theorem low1_physical_bounds {d g : Int} (hd : 0<d) (hdM : d≤68718428164)
    (hg : |g|≤68718428164) : Round64Bounds g d := by
  have := neg_abs_le g
  have := le_abs_self g
  refine ⟨?_,⟨hd,by omega⟩,by omega⟩
  unfold Fits64
  omega

/-- Actual rank-one trace, exact closest-vector squared norm and coordinate
    update; the hypotheses name the Gram entries held by the machine. -/
theorem cvp1_routine_correct {regions : MemoryRegions} {s : State} {base : Word} {n d g : Int}
    (hpc : s.pc = pcAt 156) (hb : s.getReg .x15 = base)
    (ht : s.getReg .x8 = workAddr base 40) (safe : ScratchSafe regions base)
    (hn : workWord s base 72 = W64 n)
    (hg : lowDot s base 40 0 = W64 g) (hd : s.getReg .x18 = W64 d)
    (hdpos : 0<d) (hdM : d≤68718428164) (hgM : |g|≤68718428164) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 54 ∧ cycles ≤ 67 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 95 ∧
      workWord t base 72 = W64 (low1Cost n d g (roundTZ g d)) ∧
      (∀ i : Int, low1Cost n d g (roundTZ g d)≤low1Cost n d g i) ∧
      workWord t base 40 = low1Coord s base 0 (W64 (roundTZ g d)) ∧
      workWord t base 48 = low1Coord s base 8 (W64 (roundTZ g d)) ∧
      workWord t base 56 = low1Coord s base 16 (W64 (roundTZ g d)) ∧
      workWord t base 64 = low1Coord s base 24 (W64 (roundTZ g d)) ∧
      RFrame s t [.x1,.x14,.x27,.x28,.x30,.x31] ∧ MFrame s t base [72,40,48,56,64] := by
  obtain ⟨t,steps,cycles,hs,hc,r,p,n0,a0,a8,a16,a24,f,m⟩ := cvp1_routine hpc hb ht safe hg hd (low1_physical_bounds hdpos hdM hgM)
  refine ⟨t,steps,cycles,hs,hc,r,p,?_,low1_optimal hdpos,a0,a8,a16,a24,f,m⟩
  rw [n0,low1Norm,hn,hg,hd,W64_shift1,W64_mul,W64_sub,W64_mul,W64_sub]
  congr 1
  unfold low1Cost
  ring

def low2Update (s : State) (base : Word) (j : Nat) (i k : Int) : Word :=
  workWord s base (80+j) - (workWord s base j*W64 i+workWord s base (40+j)*W64 k)

/-- Full rank-two routine with integer optimality, not merely a modular trace.
    The input state must have the stated Gram entries and target norm. -/
theorem cvp2_routine_correct {regions : MemoryRegions} {s : State} {base : Word} {n a c g x y : Int}
    (hpc : s.pc = pcAt 203) (hb : s.getReg .x15 = base)
    (ht : s.getReg .x8 = workAddr base 80) (safe : ScratchSafe regions base)
    (hctx : low2EntryContext s base = low2IntContext a c g x y)
    (hn : workWord s base 112 = W64 n)
    (ha : 0<a) (hac : a≤c) (hc : c≤68718428164)
    (hn0 : 0≤n) (hnM : n≤68718428164)
    (hg : 2*|g|≤a) (hx : |x|≤68718428164) (hy : |y|≤68718428164)
    (hxs : x^2≤a*68718428164) (hys : y^2≤c*68718428164)
    (nonneg : ∀ i j : Int, 0≤cvpCost n a c g x y i j) :
    ∃ t, ∃ steps cycles : Nat, ∃ i j : Int,
      steps ≤ 166 ∧ cycles ≤ 214 ∧ GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 95 ∧
      workWord t base 112 = W64 (cvpCost n a c g x y i j) ∧
      (∀ k l : Int, cvpCost n a c g x y i j ≤ cvpCost n a c g x y k l) ∧
      workWord t base 80 = low2Update s base 0 i j ∧
      workWord t base 88 = low2Update s base 8 i j ∧
      workWord t base 96 = low2Update s base 16 i j ∧
      workWord t base 104 = low2Update s base 24 i j ∧
      RFrame s t cvp2EntryClobber ∧ MFrame s t base [112,80,88,96,104] := by
  obtain ⟨bounds,word,fits,cost,opt⟩ :=
    cvp2_winner_correct ha hac hc hn0 hnM hg hx hy hxs hys nonneg
  let mu := (67108864*g).tdiv a
  let q := roundTZ (67108864*y-mu*x) (67108864*c-mu*g)
  let b := int2Three n a c g x y q
  change low2Three (low2IntContext a c g x y) ⟨0#64,0#64,0#64⟩ (low2Start (low2IntContext a c g x y)) = b.word at word
  change Fits64 b.gain at fits
  change b.gain = n-cvpCost n a c g x y b.q1 b.q2 at cost
  change ∀ i j : Int, cvpCost n a c g x y b.q1 b.q2 ≤ cvpCost n a c g x y i j at opt
  have w : low2Winner s base = b.word := by rw [low2Winner,hctx,word]
  obtain ⟨t,steps,cycles,hs,hc',r,p,n0,a0,a8,a16,a24,f,m⟩ :=
    cvp2_routine hpc hb ht safe (by rw [hctx]; exact bounds)
  have hz : (b.word).gain = 0#64 ↔ b.gain = 0 := by
    change W64 b.gain = 0#64 ↔ b.gain=0
    constructor
    · intro h
      have hh := congrArg BitVec.toInt h
      rw [toInt_W64 fits] at hh
      exact hh
    · intro h
      rw [h]; rfl
  by_cases z : b.gain = 0
  · have zword := hz.mpr z
    have cc : cvpCost n a c g x y b.q1 b.q2 = n := by omega
    refine ⟨t,steps,cycles,0,0,hs,hc',r,p,?_,?_,?_,?_,?_,?_,f,m⟩
    · rw [n0,hn,w,zword,BitVec.sub_zero]
      simp [cvpCost]
    · intro k l
      have h := opt k l
      rw [cc] at h
      simpa [cvpCost] using h
    · rw [a0,w,low2Result,if_pos zword]
      simp [low2Update,W64_zero]
    · rw [a8,w,low2Result,if_pos zword]
      simp [low2Update,W64_zero]
    · rw [a16,w,low2Result,if_pos zword]
      simp [low2Update,W64_zero]
    · rw [a24,w,low2Result,if_pos zword]
      simp [low2Update,W64_zero]
  · have zword : b.word.gain ≠ 0#64 := fun h => z (hz.mp h)
    refine ⟨t,steps,cycles,b.q1,b.q2,hs,hc',r,p,?_,opt,?_,?_,?_,?_,f,m⟩
    · rw [n0,hn,w]
      change W64 n-W64 b.gain = _
      rw [W64_sub,cost,show n-(n-cvpCost n a c g x y b.q1 b.q2)=cvpCost n a c g x y b.q1 b.q2 by ring]
    · rw [a0,w,low2Result,if_neg zword]; rfl
    · rw [a8,w,low2Result,if_neg zword]; rfl
    · rw [a16,w,low2Result,if_neg zword]; rfl
    · rw [a24,w,low2Result,if_neg zword]; rfl

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp1_routine_correct
#print axioms HermiteSVP.Rank4Research.cvp2_routine_correct
