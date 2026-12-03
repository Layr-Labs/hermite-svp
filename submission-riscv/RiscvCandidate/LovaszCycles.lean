import RiscvCandidate.MainPrimitives

namespace HermiteSVP.RiscvCandidate

def lovaszProductBits (k : Nat) : Nat := 70 * k
def lovaszCompareBits (k : Nat) : Nat := lovaszProductBits k + 8

def lovaszMulBudget (a b : Nat) : Nat :=
  ProgramMul.multiplicationCallBudget (a / 32 + 1) (b / 32 + 1) + 12

def lovaszArithmeticBudget (k : Nat) : Nat :=
  lovaszMulBudget (35 * (k + 1)) (35 * (k - 1)) +
  lovaszMulBudget (35 * k - 1) (35 * k - 1) +
  (MainExecution.addSubCallBudget (lovaszProductBits k) + 4) + 1 +
  lovaszMulBudget (35 * k) (35 * k)

/-- The fused test block: one signed-carry digit pass over both operands. -/
def lovaszCompareBudget (k : Nat) : Nat := 36 + 15 * ((lovaszProductBits k + 1) / 32 + 1)

def outerLovaszBudget (k : Nat) : Nat := 6 + lovaszArithmeticBudget k + lovaszCompareBudget k

theorem lovaszMulBudget_mono {a b a' b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    lovaszMulBudget a b ≤ lovaszMulBudget a' b' := by
  unfold lovaszMulBudget
  have := ProgramMul.multiplicationCallBudget_mono (l := a/32+1) (r := b/32+1) (lmax := a'/32+1) (rmax := b'/32+1)
    (by have := Nat.div_le_div_right (c := 32) ha; omega) (by have := Nat.div_le_div_right (c := 32) hb; omega)
  omega

/-- Width of the pair product `d_(k+1)·d_(k-1)` when the two operand bit sizes sum to at most `2b+1`. -/
def lovaszPairBudget (b : Nat) : Nat :=
  57 + 21 * ((2*b+1)/64+2) + 5 * (((2*b+1)/64+2) * ((2*b+1)/64+2))

theorem lovaszMulBudget_pair {a c b : Nat} (sum : a + c ≤ 2*b+1) :
    lovaszMulBudget a c ≤ lovaszPairBudget b := by
  unfold lovaszMulBudget ProgramMul.multiplicationCallBudget MulWide.mul64Cycles MulWide.mwCycles lovaszPairBudget
  split_ifs with h1 h2 h3
  · have : 2 ≤ (2 * b + 1) / 64 + 2 := by omega
    nlinarith
  · have : 2 ≤ (2 * b + 1) / 64 + 2 := by omega
    nlinarith
  · have : 4 ≤ (2 * b + 1) / 64 + 2 := by omega
    nlinarith
  rcases le_total (MulWide.mul64SlowCycles (a / 32 + 1) (c / 32 + 1) + 2) 80 with hm | hm
  · rw [max_eq_right hm]
    have : 2 ≤ (2 * b + 1) / 64 + 2 := by omega
    nlinarith
  rw [max_eq_left hm]
  unfold MulWide.mul64SlowCycles
  have wl : (a/32+1+1)/2 = a/64+1 := by omega
  have wr : (c/32+1+1)/2 = c/64+1 := by omega
  rw [wl,wr]
  have total : a/64 + c/64 ≤ (2*b+1)/64 := by
    have := Nat.add_div_le_add_div a c 64
    have := Nat.div_le_div_right (c := 64) sum
    omega
  set x := a/64+1
  set y := c/64+1
  set S := (2*b+1)/64+2
  have xy : x + y ≤ S := by omega
  have square : 4 * (x*y) ≤ S*S := by
    have : 4*(x*y) ≤ (x+y)*(x+y) := by nlinarith [sq_nonneg ((x:Int)-y)]
    exact this.trans (Nat.mul_le_mul xy xy)
  nlinarith

/-- The Lovász test of a swapping iteration: the test failed, so `N < d_k² ≤ 2^(2b)`. -/
def lovaszSwapRaw (b : Nat) : Nat :=
  6 + (lovaszPairBudget b + lovaszMulBudget (b-1) (b-1) +
    (MainExecution.addSubCallBudget (2*b) + 4) + 1 + lovaszMulBudget b b) +
  (36 + 15 * ((2*b)/32+1))

def lovaszSwapBudget (k b : Nat) : Nat := min (outerLovaszBudget k) (lovaszSwapRaw b)

theorem lovaszSwapBudget_le (k b : Nat) : lovaszSwapBudget k b ≤ outerLovaszBudget k := min_le_left _ _

end HermiteSVP.RiscvCandidate
