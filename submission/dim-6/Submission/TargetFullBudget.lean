import Submission.TargetBudget

/-! Full cost envelope for the dynamic cutoff64 schedule. The operands in the
LLL phase need at most300 effective digits; initializer linear overhead uses
its full4556-digit allocation. The weighted quadratic/core costs are retained.
The final actual-execution adapter must supply this schedule envelope. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace HermiteSVP.Lll.TargetFullBudget
open LLLBounds TargetBudget

/-- Cost beyond the weighted quadratic multiplication core. -/
def mulExtra (width : Nat) : Nat := 32*width+16
def addExtra (width : Nat) : Nat := 26*width+80
def copyExtra (width : Nat) : Nat := 6*width+6
def floorExtra (width : Nat) : Nat := 35*width+225

/-- Actual callable multiplication cost, with both effective source lengths bounded. -/
theorem multiply_cost (m n width : Nat) (hm : m ≤ width) (hn : n ≤ width) :
    14*m*n+21*m+11*n+16  ≤  14*(m*n)+mulExtra width := by
  simp only [Nat.mul_assoc]
  unfold mulExtra
  omega

theorem add_cost (m n width : Nat) (hm : m ≤ width) (hn : n ≤ width) :
    26*max m n+80  ≤  addExtra width := by
  have hm' : max m n ≤ width := max_le hm hn
  unfold addExtra
  omega

theorem copy_cost (n width : Nat) (hn : n ≤ width) :
    6*n+6  ≤  copyExtra width := by unfold copyExtra;omega

/-- The normalized floor wrapper's whole cost, including every linear term.
`windows` may use a quotient-width bound, independent of physical capacity. -/
theorem floor_cost (n m windows divisor width : Nat)
    (hn : n ≤ width) (hm : m ≤ width) (hd : m ≤ divisor)
    (hw : n-m+1 ≤ windows) :
    19*n+16*m+(n-m+1)*(30*m+87)+225  ≤ 
      divisionCore windows divisor+floorExtra width := by
  have linear : 19*n+16*m ≤ 35*width := by omega
  have core : (n-m+1)*(30*m+87) ≤ windows*(30*divisor+100) :=
    Nat.mul_le_mul hw (by omega)
  unfold divisionCore floorExtra
  omega

/-- Three operand addresses, each at most6 index instructions plus12 address
cycles, one JAL/RET pair, and the floor scratch reload, fit in64 cycles. -/
theorem call_setup_cost : 3*(6+12)+2+1 ≤ 64 := by decide

/-- Every taken size-reduction column updates n basis coordinates, j lower
coefficients, and the current pivot. -/
def updates (n k : Nat) : Nat := ∑ j ∈ Finset.range k, (n+j+1)
def phaseMul (n k : Nat) : Nat := updates n k+4
def phaseAdd (n k : Nat) : Nat := updates n k+4*k+4
def phaseCopy (n k : Nat) : Nat := updates n k+2*k+4*n
def phaseFloor (k : Nat) : Nat := k

theorem updates_mono {n k N K : Nat} (hn : n ≤ N) (hk : k ≤ K) : updates n k ≤ updates N K := by
  unfold updates
  exact (Finset.sum_le_sum (fun j _ => by omega)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (by intros;omega))

theorem updates_bound (n k : Nat) (hn : n ≤ 64) (hk : k ≤ 63) : updates n k ≤ 6048 := by
  have h := updates_mono hn hk
  have evaluated : updates 64 63=6048 := by decide
  omega

theorem phase_counts (n k : Nat) (hn : n ≤ 64) (hk : k ≤ 63) :
    phaseMul n k ≤ 6052 ∧ phaseAdd n k ≤ 6304 ∧ phaseCopy n k ≤ 6430 ∧ phaseFloor k ≤ 63 := by
  have h := updates_bound n k hn hk
  unfold phaseMul phaseAdd phaseCopy phaseFloor
  omega

/-- A swap performs two initial products, then four products per lower tail row. -/
def swapMul (n k : Nat) : Nat := 2+4*(n-k-1)
def swapAdd (n k : Nat) : Nat := 1+2*(n-k-1)
def swapCopy (n k : Nat) : Nat := 6+3*n+3*(k-1)+3*(n-k-1)
def swapFloor (n k : Nat) : Nat := 1+2*(n-k-1)

theorem swap_counts (n k : Nat) (hn : n ≤ 64) (hk : 1 ≤ k) (inside : k < n) :
    swapMul n k ≤ 250 ∧ swapAdd n k ≤ 125 ∧ swapCopy n k ≤ 384 ∧ swapFloor n k ≤ 125 := by
  unfold swapMul swapAdd swapCopy swapFloor
  omega

/-- Linear leaf costs, address setup and call/return, plus a separate measured
static/control envelope. Quadratic multiply and long-division core are separate. -/
def overhead (width mul add copy floor control : Nat) : Nat :=
  mul*mulExtra width+add*addExtra width+copy*copyExtra width+floor*floorExtra width+
    64*(mul+add+copy+floor)+control

theorem overhead_mono (width mul add copy floor control M A C F T : Nat)
    (hm : mul ≤ M) (ha : add ≤ A) (hc : copy ≤ C) (hf : floor ≤ F) (ht : control ≤ T) :
    overhead width mul add copy floor control ≤ overhead width M A C F T := by
  unfold overhead
  have p1 := Nat.mul_le_mul_right (mulExtra width) hm
  have p2 := Nat.mul_le_mul_right (addExtra width) ha
  have p3 := Nat.mul_le_mul_right (copyExtra width) hc
  have p4 := Nat.mul_le_mul_right (floorExtra width) hf
  omega

def phaseOverhead : Nat := overhead 300 6052 6304 6430 63 100000
def swapOverhead : Nat := overhead 300 250 125 384 125 5000

theorem phase_overhead (n k control : Nat) (hn : n ≤ 64) (hk : k ≤ 63) (ht : control ≤ 100000) :
    overhead 300 (phaseMul n k) (phaseAdd n k) (phaseCopy n k) (phaseFloor k) control ≤ phaseOverhead := by
  obtain ⟨hm,ha,hc,hf⟩ := phase_counts n k hn hk
  exact overhead_mono _ _ _ _ _ _ _ _ _ _ _ hm ha hc hf ht

theorem swap_overhead (n k control : Nat) (hn : n ≤ 64) (hk : 1 ≤ k) (inside : k < n)
    (ht : control ≤ 5000) :
    overhead 300 (swapMul n k) (swapAdd n k) (swapCopy n k) (swapFloor n k) control ≤ swapOverhead := by
  obtain ⟨hm,ha,hc,hf⟩ := swap_counts n k hn hk inside
  exact overhead_mono _ _ _ _ _ _ _ _ _ _ _ hm ha hc hf ht

/-- All initializer leaf linear terms fit this common cost. -/
theorem initializer_leaf_extra : mulExtra 4556 ≤ 159685 ∧ addExtra 4556 ≤ 159685 ∧
    copyExtra 4556 ≤ 159685 ∧ floorExtra 4556 ≤ 159685 ∧ 4 ≤ 159685 := by decide

/-- The initializer has973569 actual calls. Its loop/control envelope is10M.
An extra window per floor makes the old sigma quotient-width estimate safe. -/
def initializerOverhead : Nat := 973569*(159685+64)+10000000+41664*(30*141+100)

/-- Entry, clear, constants, transpose, output, and terminal ECALL. -/
def fixedOverhead : Nat := 1000000

/-- Two conservative corrections to the earlier core-only model: multiply the
Lovasz square by the one-digit constant3, and the initializer window correction. -/
def fullBudget (passes swaps : Nat) : Nat := coreBudget passes swaps+
  initializerOverhead+fixedOverhead+(phaseOverhead+14*282)*passes+swapOverhead*swaps

theorem evaluated : phaseOverhead=121466143 ∧ swapOverhead=5484705 ∧
    initializerOverhead=155717079301 ∧
    fullBudget 846781 423359=214923060258453 := by decide

theorem full_budget {n m : Nat} {basis : Hex.Matrix Int n m} {state : NativeState n m}
    {passes swaps k : Nat} (positive : 1 ≤ n) (small : n ≤ 64) (width : m ≤ 64)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k state) :
    fullBudget passes swaps ≤ 214923060258453 := by
  have count := TargetIterationBounds.counts positive small width bounded independent counted
  have core := TargetBudget.core_budget positive small width bounded independent counted
  unfold fullBudget
  rw [evaluated.1,evaluated.2.1,evaluated.2.2.1]
  unfold fixedOverhead
  omega

theorem below_limit : 214923060258453  <  (2:Nat)^48 := by decide

theorem complete_cost {n m : Nat} {basis : Hex.Matrix Int n m} {state : NativeState n m}
    {passes swaps k cycles : Nat} (positive : 1 ≤ n) (small : n ≤ 64) (width : m ≤ 64)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (counted : CountedReachable basis passes swaps k state)
    (schedule : cycles ≤ fullBudget passes swaps) : cycles < (2:Nat)^48 :=
  (schedule.trans (full_budget positive small width bounded independent counted)).trans_lt below_limit

end HermiteSVP.Lll.TargetFullBudget
