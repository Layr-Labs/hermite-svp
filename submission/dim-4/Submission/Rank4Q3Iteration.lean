import Submission.Rank4Q2Loop
import Submission.Rank4SecondCenter
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- The immutable cached Gram entries and target norm for the full CVP3 enumeration. -/
structure ThirdContext where
  a : Word
  c : Word
  b : Word
  g : Word
  f : Word
  h : Word
  x : Word
  y : Word
  z : Word
  n : Word
  d2 : BitVec 128
  deriving DecidableEq

def thirdContext (s : State) (base : Word) : ThirdContext :=
  ⟨workWord s base 160,workWord s base 168,workWord s base 176,workWord s base 184,
    workWord s base 192,workWord s base 200,workWord s base 208,workWord s base 216,
    workWord s base 224,workWord s base 232,workWide s base 240⟩

def ThirdContext.adjX (p : ThirdContext) (i : Word) : Int := p.x.toInt-i.toInt*p.f.toInt

def ThirdContext.adjY (p : ThirdContext) (i : Word) : Int := p.y.toInt-i.toInt*p.h.toInt

def ThirdContext.adjNorm (p : ThirdContext) (i : Word) : Int :=
  p.n.toInt-(2*p.z.toInt-i.toInt*p.b.toInt)*i.toInt

def ThirdContext.num (p : ThirdContext) (i : Word) : Int := p.a.toInt*p.adjY i-p.g.toInt*p.adjX i

def ThirdContext.den (p : ThirdContext) : Int := p.a.toInt*p.c.toInt-p.g.toInt^2

def ThirdContext.leaf (p : ThirdContext) (i : Word) : LeafContext :=
  ⟨p.a,p.c,p.g,W64 (p.adjX i),W64 (p.adjY i),W64 (p.adjNorm i),i⟩

def SecondCenterGood (p : ThirdContext) (i q : Word) : Prop :=
  100*|p.num i-q.toInt*p.den| ≤ 51*p.den

/-- Numeric obligations for one of the three q3 values. The last field
    bounds every leaf of any second-center window allowed by the rounding theorem. -/
structure Q3Bounds (p : ThirdContext) (i : Word) : Prop where
  xFit : Fits64 (p.adjX i)
  yFit : Fits64 (p.adjY i)
  nFit : Fits64 (p.adjNorm i)
  denPos : 0 < p.den
  denFit : p.den < (2^128 : Nat)
  denStored : p.d2 = BitVec.ofInt 128 p.den
  numFit : -(2:Int)^127 ≤ p.num i ∧ p.num i < (2:Int)^127
  ratio : |p.num i| ≤ 8388608*p.den
  leaves : ∀ q : Word, SecondCenterGood p i q →
    LeafBounds (p.leaf i) (q-1#64) ∧
    LeafBounds (p.leaf i) ((q-1#64)+1#64) ∧
    LeafBounds (p.leaf i) ((q-1#64)+2#64)

def q3Writes : List Nat := [320,336,344,352,360,368,376,384,392,400]
def q3Clobber : List Reg := [.x1,.x6,.x14,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x27,.x28,.x29,.x30,.x31]

theorem bestRecord_frame {s t : State} {base : Word} {os : List Nat} (h : MFrame s t base os)
    (hmax : os.all (fun o => decide (o<464)) = true)
    (h376 : 376 ∉ os) (h384 : 384 ∉ os) (h392 : 392 ∉ os) (h400 : 400 ∉ os) :
    bestRecord t base = bestRecord s base := by
  unfold bestRecord
  rw [h.read_small (by decide) hmax h376,h.read_small (by decide) hmax h384,
      h.read_small (by decide) hmax h392,h.read_small (by decide) hmax h400]

theorem q3_frame_context {s t : State} {base : Word} (h : MFrame s t base q3Writes) :
    thirdContext t base = thirdContext s base := by
  unfold thirdContext workWide
  rw [h.read_small (off := 160) (by decide) (by decide) (by decide),
    h.read_small (off := 168) (by decide) (by decide) (by decide),
    h.read_small (off := 176) (by decide) (by decide) (by decide),
    h.read_small (off := 184) (by decide) (by decide) (by decide),
    h.read_small (off := 192) (by decide) (by decide) (by decide),
    h.read_small (off := 200) (by decide) (by decide) (by decide),
    h.read_small (off := 208) (by decide) (by decide) (by decide),
    h.read_small (off := 216) (by decide) (by decide) (by decide),
    h.read_small (off := 224) (by decide) (by decide) (by decide),
    h.read_small (off := 232) (by decide) (by decide) (by decide),
    h.read_small (off := 240) (by decide) (by decide) (by decide),
    h.read_small (off := 248) (by decide) (by decide) (by decide)]

theorem q3_frame_limit {s t : State} {base : Word} (h : MFrame s t base q3Writes) :
    workWord t base 328 = workWord s base 328 := h.read_small (by decide) (by decide) (by decide)

/-- One complete q3 visit: projected second center, its three q2 leaves,
    and exact outer counter/back edge. At most 344 cycles and 309 steps. -/
theorem q3_iteration {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 546) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (bounds : Q3Bounds (thirdContext s base) (workWord s base 320)) :
    ∃ t, ∃ center : Word, ∃ steps cycles : Nat, steps ≤ 309 ∧ cycles ≤ 344 ∧
      GuardedRuns regions s t steps cycles ∧
      t.pc = (if workWord s base 320+1#64 = workWord s base 328 then pcAt 622 else pcAt 546) ∧
      workWord t base 320 = workWord s base 320+1#64 ∧
      SecondCenterGood (thirdContext s base) (workWord s base 320) center ∧
      bestRecord t base = threeBest (bestRecord s base) ((thirdContext s base).leaf (workWord s base 320)) (center-1#64) ∧
      RFrame s t q3Clobber ∧ MFrame s t base q3Writes := by
  obtain ⟨u,s0,c0,hs0,hc0,r0,p0,err,_,mx,my,mn,f0,g0⟩ :=
    cvp3_second_center hpc hb safe bounds.xFit bounds.yFit bounds.denPos bounds.denFit bounds.denStored bounds.numFit bounds.ratio
  let center := u.getReg .x31
  have good : SecondCenterGood (thirdContext s base) (workWord s base 320) center := err
  have bu := (f0 .x15 (by decide)).trans hb
  obtain ⟨v,r1,p1,lo,hi,f1,g1⟩ := q2_window p0 bu safe
  have ctx : leafContext u base = (thirdContext s base).leaf (workWord s base 320) := by
    unfold leafContext ThirdContext.leaf thirdContext
    rw [g0.read_small (off := 160) (by decide) (by decide) (by decide),
      g0.read_small (off := 168) (by decide) (by decide) (by decide),
      g0.read_small (off := 184) (by decide) (by decide) (by decide),
      g0.read_small (off := 320) (by decide) (by decide) (by decide),mx,my,mn]
    rfl
  have ctx' : leafContext v base = leafContext u base := by
    unfold leafContext
    rw [g1.read_small (off := 160) (by decide) (by decide) (by decide),
      g1.read_small (off := 168) (by decide) (by decide) (by decide),
      g1.read_small (off := 184) (by decide) (by decide) (by decide),
      g1.read_small (off := 320) (by decide) (by decide) (by decide),
      g1.read_small (off := 352) (by decide) (by decide) (by decide),
      g1.read_small (off := 360) (by decide) (by decide) (by decide),
      g1.read_small (off := 368) (by decide) (by decide) (by decide)]
  have lim : workWord v base 344 = workWord v base 336+3#64 := by rw [hi,lo]
  have bv := (f1 .x15 (by decide)).trans bu
  have ⟨h0,h1,h2⟩ := bounds.leaves center good
  have b0 : LeafBounds (leafContext v base) (workWord v base 336) := by rw [ctx',ctx,lo]; exact h0
  have b1 : LeafBounds (leafContext v base) (workWord v base 336+1#64) := by rw [ctx',ctx,lo]; exact h1
  have b2 : LeafBounds (leafContext v base) (workWord v base 336+2#64) := by rw [ctx',ctx,lo]; exact h2
  obtain ⟨w,s2,c2,hs2,hc2,r2,p2,_,best,f2,g2⟩ := q2_three p1 bv safe lim b0 b1 b2
  have bw := (f2 .x15 (by decide)).trans bv
  obtain ⟨t,r3,p3,inc,f3,g3⟩ := q3_advance p2 bw safe
  have wi : workWord w base 320 = workWord s base 320 := by
    rw [g2.read_small (off := 320) (by decide) (by decide) (by decide),
        g1.read_small (off := 320) (by decide) (by decide) (by decide),
        g0.read_small (off := 320) (by decide) (by decide) (by decide)]
  have wl : workWord w base 328 = workWord s base 328 := by
    rw [g2.read_small (off := 328) (by decide) (by decide) (by decide),
        g1.read_small (off := 328) (by decide) (by decide) (by decide),
        g0.read_small (off := 328) (by decide) (by decide) (by decide)]
  refine ⟨t,center,s0+4+s2+5,c0+4+c2+5,by omega,by omega,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3,?_,?_,good,?_,?_,?_⟩
  · rwa [wi,wl] at p3
  · rwa [wi] at inc
  · rw [bestRecord_frame g3 (by decide) (by decide) (by decide) (by decide) (by decide),best,
      bestRecord_frame g1 (by decide) (by decide) (by decide) (by decide) (by decide),
      bestRecord_frame g0 (by decide) (by decide) (by decide) (by decide) (by decide),ctx',ctx,lo]
  · exact (f0.comp f1 |>.comp f2 |>.comp f3).weaken (by intro r h; simp [q3Clobber,leafClobber] at h ⊢; tauto)
  · exact (g0.comp g1 |>.comp g2 |>.comp g3).weaken (by intro o h; simp [q3Writes,q2Writes] at h ⊢; tauto)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.q3_iteration
