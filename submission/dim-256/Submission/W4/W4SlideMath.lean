import Submission.Bkz.BkzW3CoroutineBase
import Submission.W4Math.W4CleanD
import Submission.W4Math.W4Log2DrawMath

/-!
# Wave-4 Slide Reduction & Pigeonhole Escape Pure Mathematics (`Submission/W4/W4SlideMath.lean`)

Pure mathematical engine backing `W4ExecutionSlide.lean` (zero RV64IM execution overhead):
1. **Bitmask & Potential Helpers (`w4QP`, `w4QD`, `maskCard`)**:
   - Exact equivalence `q < w4QP k β ↔ q * β + 1 < k` and `q < w4QD k β ↔ (q + 1) * β + 1 ≤ k`.
   - Exact `maskCard` clearing (`-1`) and setting (`≤ +1`) lemmas powering the strict
     amortized potential `Ψ = 3 * |dirtyP| + |needD| + fuel` (`Ψ' + 1 ≤ Ψ`).
2. **Slide Block Preservation (`W4SlideMathInv`, `w4_slide_step_preserve`)**:
   - Proves EVERY saved cut `c ∈ {q*β + 1 : q < Q_P} ∪ {(q+1)*β : q < Q_D}` satisfies
     `SpanOrDrop99 b0 b1 c` across EVERY call `P_q` and `D_q`!
   - Uses `W3SubRel.prefix_eq_of_cut_eq`, `W3SubRel.suffix_eq_of_cut_eq`, `W3SubRel.target_sod`,
     `primalClean99_of_prefixSpanEq`, `dualClean99_of_prefixSpanEq`, and `w3FrameClean_of_prefixSpanEq_all`
     to prove that after ANY `P_q` or `D_q` call + `SLIDE_AFTER_CALL` dirty-bit update:
     every still-clean Primal block keeps `PrimalClean99` and every still-clean Dual block keeps
     BOTH `DualClean99` AND `W3FrameClean`!
   - When `dirtyP = 0 ∧ needD = 0`, immediately yields `HasW4SlideCleanD bCur β b1`.
3. **Weighted Pigeonhole → `ESC_SCAN` Existence (`w4_escape_exists_rStar`)**:
   - Whenever `5 * ∑ dropP + 7 * ∑ dropD > fuelInit` (fuel exhausted during `SLIDE_AFTER_CALL`),
     pure LLL (`initial_lll_defect_bound`) + weighted Pigeonhole guarantees SOME `r* ∈ [1, k)`
     satisfies the EXACT `ESC_SCAN` integer inequality:
     `L[r*] * k + (escA + escB * r*) * r* * k < L[k] * r* + escT2Log2 * r* * k`.
4. **Escape Prefix Progressive Primal BKZ (`EscToursFromRel`, `escToursFromRel_hermiteShortVector`)**:
   - Uses fixed-reference potential `gTildeRef b r* D_ref r` (`D_ref = gramDet bEsc r*`, immune
     to `D[r*]` strictly decreasing during escape tours!) + `gBar_supersolution` +
     `martingaleWeight_gs_step_le` to prove that progressive Primal BKZ (`T₁` of `β₁`, `T₂` of `β₂`)
     on `[0..r*)` yields `HermiteShortVector gammaNum gammaDen basis (bFinal.row 0)`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.W4.SlideMath

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Bkz HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.Bkz.W3Coroutine
open HermiteSVP.W4.CleanD HermiteSVP.W4.Log2DrawMath

/-! ## Section 1: Block Counts `w4QP`, `w4QD` & Bitmask Cardinality `maskCard` -/

def w4QP (k β : Nat) : Nat := (k - 2) / β + 1
def w4QD (k β : Nat) : Nat := (k - 1) / β

theorem lt_w4QP_iff {k β q : Nat} (hk2 : 2 ≤ k) (hβ : 1 ≤ β) :
    q < w4QP k β ↔ q * β + 1 < k := by
  unfold w4QP
  constructor
  · intro h
    have hq : q ≤ (k - 2) / β := by omega
    have hm : q * β ≤ ((k - 2) / β) * β := Nat.mul_le_mul_right β hq
    have hd : ((k - 2) / β) * β ≤ k - 2 := Nat.div_mul_le_self (k - 2) β
    omega
  · intro h
    have hq : q * β ≤ k - 2 := by omega
    have hd : q ≤ (k - 2) / β := (Nat.le_div_iff_mul_le (by omega)).mpr hq
    omega

theorem lt_w4QD_iff {k β q : Nat} (hk1 : 1 ≤ k) (hβ : 1 ≤ β) :
    q < w4QD k β ↔ (q + 1) * β + 1 ≤ k := by
  unfold w4QD
  constructor
  · intro h
    have hq : q + 1 ≤ (k - 1) / β := by omega
    have hm : (q + 1) * β ≤ ((k - 1) / β) * β := Nat.mul_le_mul_right β hq
    have hd : ((k - 1) / β) * β ≤ k - 1 := Nat.div_mul_le_self (k - 1) β
    omega
  · intro h
    have hq : (q + 1) * β ≤ k - 1 := by omega
    have hd : q + 1 ≤ (k - 1) / β := (Nat.le_div_iff_mul_le (by omega)).mpr hq
    omega

theorem w4QP_le_16 {k β : Nat} (hk : k ≤ 1024) (hβ : 64 ≤ β) : w4QP k β ≤ 16 := by
  unfold w4QP
  have h1 : (k - 2) / β ≤ (k - 2) / 64 := Nat.div_le_div_left hβ (by decide)
  omega

theorem w4QD_le_16 {k β : Nat} (hk : k ≤ 1024) (hβ : 64 ≤ β) : w4QD k β ≤ 16 := by
  unfold w4QD
  have h1 : (k - 1) / β ≤ (k - 1) / 64 := Nat.div_le_div_left hβ (by decide)
  omega

theorem w4QD_le_w4QP {k β : Nat} (hk2 : 2 ≤ k) (hβ : 1 ≤ β) : w4QD k β ≤ w4QP k β := by
  unfold w4QD w4QP
  have h1 : (k - 1) / β ≤ (k - 2) / β + 1 := by
    have : k - 1 ≤ (k - 2) + β := by omega
    have h2 : (k - 1) / β ≤ ((k - 2) + β) / β := Nat.div_le_div_right this
    rw [Nat.add_div_right _ (by omega)] at h2
    exact h2
  exact h1

/-- Number of set bits of `m` strictly below `N`. -/
def maskCard (N m : Nat) : Nat :=
  ((Finset.range N).filter (fun i => m.testBit i)).card

theorem maskCard_le (N m : Nat) : maskCard N m ≤ N := by
  unfold maskCard
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem maskCard_zero (N : Nat) : maskCard N 0 = 0 := by
  simp [maskCard]

theorem maskCard_eq_zero_iff {N m : Nat} (hm : m < 2 ^ N) :
    maskCard N m = 0 ↔ m = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < N
    · unfold maskCard at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
      have hnot := h (Finset.mem_range.mpr hi)
      cases ht : m.testBit i
      · rfl
      · exact False.elim (hnot ht)
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro h; subst h; exact maskCard_zero N

theorem testBit_lt_of_lt_pow {N m q : Nat} (hm : m < 2 ^ N) (ht : m.testBit q = true) : q < N := by
  by_contra hge
  have hfalse : m.testBit q = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [ht] at hfalse; cases hfalse

theorem nat_xor_pow2_lt {N m q : Nat} (hm : m < 2 ^ N) (hq : q < N) :
    m ^^^ (1 <<< q) < 2 ^ N := by
  have h1 : 1 <<< q < 2 ^ N := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) hq
  exact Nat.xor_lt_two_pow hm h1

theorem nat_or_pow2_lt {N m q : Nat} (hm : m < 2 ^ N) (hq : q < N) :
    m ||| (1 <<< q) < 2 ^ N := by
  have h1 : 1 <<< q < 2 ^ N := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) hq
  exact Nat.or_lt_two_pow hm h1

theorem testBit_one_shiftLeft (q i : Nat) :
    (1 <<< q).testBit i = decide (i = q) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : q = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem maskCard_clearBit {N m q : Nat} (hq : q < N) (ht : m.testBit q = true) :
    maskCard N (m ^^^ (1 <<< q)) + 1 = maskCard N m := by
  unfold maskCard
  have hmem : q ∈ (Finset.range N).filter (fun i => m.testBit i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ht⟩
  have hset : (Finset.range N).filter (fun i => (m ^^^ (1 <<< q)).testBit i) =
      ((Finset.range N).filter (fun i => m.testBit i)).erase q := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, Nat.testBit_xor, testBit_one_shiftLeft]
    by_cases hiq : i = q
    · subst hiq; simp [ht]
    · simp [hiq]
  rw [hset, Finset.card_erase_add_one hmem]

theorem maskCard_setBit_le {N m q : Nat} (hq : q < N) :
    maskCard N (m ||| (1 <<< q)) ≤ maskCard N m + 1 := by
  unfold maskCard
  have hset : (Finset.range N).filter (fun i => (m ||| (1 <<< q)).testBit i) =
      insert q ((Finset.range N).filter (fun i => m.testBit i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Nat.testBit_or, testBit_one_shiftLeft]
    by_cases hiq : i = q
    · subst hiq; simp [hq]
    · simp [hiq]
  rw [hset]
  exact Finset.card_insert_le _ _

/-! ## Section 2: `W3FrameClean` Transfer & Slide Block Preservation (`W4SlideMathInv`) -/

/-- Full-interval preservation of `W3FrameClean b 1 a c b1`:
whenever `gramDet` and `PrefixSpanEq` hold at EVERY `r ∈ [a, c]`, the entire `W3FrameClean`
certificate transfers verbatim from `b0` to `b1`! -/
theorem w3FrameClean_of_prefixSpanEq_all {k : Nat} (b0 b1 : Hex.Matrix Int k k)
    (hind0 : b0.independent) (hind1 : b1.independent)
    (a c b1Sz : Nat) (hb1 : 1 ≤ b1Sz) (hac : a + b1Sz < c) (hc : c ≤ k)
    (hfc : W3FrameClean b0 1 a c b1Sz hb1 hc)
    (hpres : ∀ r (hr : r ≤ k), a ≤ r → r ≤ c →
      Hex.GramSchmidt.Int.gramDet b1 r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
      PrefixSpanEq b0 b1 r hr) :
    W3FrameClean b1 1 a c b1Sz hb1 hc := by
  unfold W3FrameClean at hfc ⊢
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hfc ⊢
  rcases hfc with ⟨hdTop, hdMid, hpInt⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (dualClean99_of_prefixSpanEq b0 b1 hind0 hind1 (c - b1Sz) c (by omega) hc hdTop
      (hpres (c - b1Sz) (by omega) (by omega) (by omega)).2
      (hpres c hc (by omega) le_rfl).2
      (hpres c hc (by omega) le_rfl).1
      (hpres (c - 1) (by omega) (by omega) (by omega)).1.le).1
  · intro hc1
    set lo := c - min (2 * b1Sz - 1) (c - a)
    set hiD := c - b1Sz + 1
    exact (dualClean99_of_prefixSpanEq b0 b1 hind0 hind1 lo hiD (by dsimp [lo, hiD]; omega) (by dsimp [hiD]; omega)
      (hdMid hc1)
      (hpres lo (by dsimp [lo]; omega) (by dsimp [lo]; omega) (by dsimp [lo]; omega)).2
      (hpres hiD (by dsimp [hiD]; omega) (by dsimp [hiD]; omega) (by dsimp [hiD]; omega)).2
      (hpres hiD (by dsimp [hiD]; omega) (by dsimp [hiD]; omega) (by dsimp [hiD]; omega)).1
      (hpres (hiD - 1) (by dsimp [hiD]; omega) (by dsimp [hiD]; omega) (by dsimp [hiD]; omega)).1.le).1
  · intro u hu2 hu_lt
    set lo := c - 1 - u
    set hi := c - if u ≤ b1Sz then 1 else b1Sz
    exact (primalClean99_of_prefixSpanEq b0 b1 hind0 hind1 lo hi (by dsimp [lo, hi]; split_ifs <;> omega)
      (by dsimp [hi]; split_ifs <;> omega) (hpInt u hu2 hu_lt)
      (hpres lo (by dsimp [lo]; omega) (by dsimp [lo]; omega) (by dsimp [lo]; omega)).2
      (hpres hi (by dsimp [hi]; split_ifs <;> omega) (by dsimp [hi]; split_ifs <;> omega)
        (by dsimp [hi]; split_ifs <;> omega)).2
      (hpres lo (by dsimp [lo]; omega) (by dsimp [lo]; omega) (by dsimp [lo]; omega)).1
      (hpres (lo + 1) (by dsimp [lo]; omega) (by dsimp [lo]; omega) (by dsimp [lo]; omega)).1.le).1

/-- Pure mathematical invariant of the Wave-4 Slide loop (`SLIDE_DISPATCH`). -/
structure W4SlideMathInv {k : Nat} (β b1 : Nat) (bInit bCur : Hex.Matrix Int k k)
    (dirtyP needD fuel fuelInit : Nat)
    (dropP dropD : Nat → Nat) : Prop where
  hk2 : 2 ≤ k
  hβ2 : 2 ≤ β
  hβ96 : β ≤ 96
  hb1_pos : 1 ≤ b1
  indInit : bInit.independent
  lllInit : Hex.isLLLReduced bInit (99 / 100) (1 / 2)
  indCur : bCur.independent
  lllCur : Hex.isLLLReduced bCur (99 / 100) (1 / 2)
  fullDet : Hex.GramSchmidt.Int.gramDet bCur k le_rfl = Hex.GramSchmidt.Int.gramDet bInit k le_rfl
  dirtyP_lt : dirtyP < 2 ^ w4QP k β
  needD_lt : needD < 2 ^ w4QD k β
  primal_clean : ∀ q, q < w4QP k β → dirtyP.testBit q = false →
    PrimalClean99 bCur (q * β) (min ((q + 1) * β) k)
  dual_clean : ∀ q, q < w4QD k β → needD.testBit q = false →
    DualClean99 bCur (q * β + 1) (min ((q + 1) * β + 1) k) (Nat.min_le_right _ _) ∧
    (q * β + 1 + b1 < min ((q + 1) * β + 1) k →
      W3FrameClean bCur 1 (q * β + 1) (min ((q + 1) * β + 1) k) b1 hb1_pos (Nat.min_le_right _ _))
  dropP_det : ∀ q (hq : q < w4QP k β),
    100 ^ dropP q * Hex.GramSchmidt.Int.gramDet bCur (q * β + 1)
      (by have := (lt_w4QP_iff hk2 (by omega)).mp hq; omega) ≤
      99 ^ dropP q * Hex.GramSchmidt.Int.gramDet bInit (q * β + 1)
        (by have := (lt_w4QP_iff hk2 (by omega)).mp hq; omega)
  dropD_det : ∀ q (hq : q < w4QD k β),
    100 ^ dropD q * Hex.GramSchmidt.Int.gramDet bCur ((q + 1) * β)
      (by have := (lt_w4QD_iff (by omega) (by omega)).mp hq; omega) ≤
      99 ^ dropD q * Hex.GramSchmidt.Int.gramDet bInit ((q + 1) * β)
        (by have := (lt_w4QD_iff (by omega) (by omega)).mp hq; omega)
  fuel_eq : fuel + 5 * (∑ q ∈ Finset.range (w4QP k β), dropP q) +
      7 * (∑ q ∈ Finset.range (w4QD k β), dropD q) = fuelInit

/-- Initial Slide invariant right after `SLIDE_INIT` (`dirtyP = 2^Q_P - 1`, `needD = 2^Q_D - 1`). -/
theorem w4SlideMathInv_init {k β b1 fuelInit : Nat} {bInit : Hex.Matrix Int k k}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ β) (hβ96 : β ≤ 96) (hb1_pos : 1 ≤ b1)
    (hind : bInit.independent) (hlll : Hex.isLLLReduced bInit (99 / 100) (1 / 2)) :
    W4SlideMathInv β b1 bInit bInit (2 ^ w4QP k β - 1) (2 ^ w4QD k β - 1)
      fuelInit fuelInit (fun _ => 0) (fun _ => 0) where
  hk2 := hk2
  hβ2 := hβ2
  hβ96 := hβ96
  hb1_pos := hb1_pos
  indInit := hind
  lllInit := hlll
  indCur := hind
  lllCur := hlll
  fullDet := rfl
  dirtyP_lt := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  needD_lt := Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)
  primal_clean := fun q hq hfalse => by
    have ht : (2 ^ w4QP k β - 1).testBit q = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hq
    rw [ht] at hfalse; cases hfalse
  dual_clean := fun q hq hfalse => by
    have ht : (2 ^ w4QD k β - 1).testBit q = true := by
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hq
    rw [ht] at hfalse; cases hfalse
  dropP_det := fun _ _ => by simp
  dropD_det := fun _ _ => by simp
  fuel_eq := by simp

/-- Convergence of the Slide loop (`dirtyP = 0 ∧ needD = 0`) immediately yields `HasW4SlideCleanD`! -/
theorem w4SlideMathInv_to_hasW4SlideCleanD {k β b1 fuel fuelInit : Nat}
    {bInit bCur : Hex.Matrix Int k k} {dropP dropD : Nat → Nat}
    (inv : W4SlideMathInv β b1 bInit bCur 0 0 fuel fuelInit dropP dropD) :
    HasW4SlideCleanD bCur β b1 where
  hb1_pos := inv.hb1_pos
  hβ_ge := inv.hβ2
  hβ_le := inv.hβ96
  ind := inv.indCur
  lll := inv.lllCur
  primal_blocks := fun q hq =>
    inv.primal_clean q ((lt_w4QP_iff inv.hk2 (by have := inv.hβ2; omega)).mpr hq) (Nat.zero_testBit q)
  dual_blocks := fun q hq =>
    (inv.dual_clean q ((lt_w4QD_iff (by have := inv.hk2; omega) (by have := inv.hβ2; omega)).mpr hq) (Nat.zero_testBit q)).1
  dual_clean := fun q hq hb1 =>
    (inv.dual_clean q ((lt_w4QD_iff (by have := inv.hk2; omega) (by have := inv.hβ2; omega)).mpr hq) (Nat.zero_testBit q)).2 hb1

/-- Every saved Primal cut `j*β+1` and Dual cut `(j+1)*β` satisfies `SpanOrDrop99` across ANY
Primal call `P_q = [q*β, min((q+1)*β, k))`! -/
theorem w4_slide_primal_cuts_sod {k β q : Nat} {och0 och1 lastCh : Bool}
    {b0 b1 : Hex.Matrix Int k k}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ β) (hq : q < w4QP k β)
    (hrel : W3SubRel (q * β) (min ((q + 1) * β) k)
      (by have h1 := (lt_w4QP_iff hk2 (by omega)).mp hq; have h2 : (q + 1) * β = q * β + β := Nat.succ_mul q β; omega)
      (Nat.min_le_right _ _) false false och0 och1 lastCh b0 b1) :
    (∀ j (hj : j < w4QP k β),
      SpanOrDrop99 b0 b1 (j * β + 1) (by have := (lt_w4QP_iff hk2 (by omega)).mp hj; omega)) ∧
    (∀ j (hj : j < w4QD k β),
      SpanOrDrop99 b0 b1 ((j + 1) * β) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hj; omega)) := by
  constructor
  · intro j hj
    by_cases hjeq : j = q
    · subst hjeq
      simpa using hrel.target_sod
    · apply hrel.outside
      rcases Nat.lt_or_gt_of_ne hjeq with hlt | hgt
      · left
        have h1 : (j + 1) * β ≤ q * β := Nat.mul_le_mul_right β hlt
        have h2 : (j + 1) * β = j * β + β := by ring
        omega
      · right
        have h1 : (q + 1) * β ≤ j * β := Nat.mul_le_mul_right β hgt
        omega
  · intro j hj
    apply hrel.outside
    by_cases hlt : j < q
    · left; exact Nat.mul_le_mul_right β hlt
    · right
      have h1 : (q + 1) * β ≤ (j + 1) * β := Nat.mul_le_mul_right β (by omega)
      exact le_trans (Nat.min_le_left _ _) h1

/-- Every saved Primal cut `j*β+1` and Dual cut `(j+1)*β` satisfies `SpanOrDrop99` across ANY
Dual call `D_q = [q*β + 1, (q+1)*β + 1)`! -/
theorem w4_slide_dual_cuts_sod {k β q : Nat} {och0 och1 lastCh : Bool}
    {b0 b1 : Hex.Matrix Int k k}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ β) (hq : q < w4QD k β)
    (hrel : W3SubRel (q * β + 1) ((q + 1) * β + 1)
      (by have h1 : (q + 1) * β = q * β + β := Nat.succ_mul q β; omega)
      ((lt_w4QD_iff (by omega) (by omega)).mp hq) true false och0 och1 lastCh b0 b1) :
    (∀ j (hj : j < w4QP k β),
      SpanOrDrop99 b0 b1 (j * β + 1) (by have := (lt_w4QP_iff hk2 (by omega)).mp hj; omega)) ∧
    (∀ j (hj : j < w4QD k β),
      SpanOrDrop99 b0 b1 ((j + 1) * β) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hj; omega)) := by
  constructor
  · intro j hj
    apply hrel.outside
    by_cases hle : j ≤ q
    · left; have := Nat.mul_le_mul_right β hle; omega
    · right
      have := Nat.mul_le_mul_right β (show q + 1 ≤ j by omega)
      omega
  · intro j hj
    by_cases hjeq : j = q
    · subst hjeq
      have hsub : (j + 1) * β + 1 - 1 = (j + 1) * β := by omega
      have ht := hrel.target_sod
      simp only [↓reduceIte] at ht
      have hgen : ∀ r₁ r₂ (h1 : r₁ ≤ k) (h2 : r₂ ≤ k), r₁ = r₂ →
          SpanOrDrop99 b0 b1 r₁ h1 → SpanOrDrop99 b0 b1 r₂ h2 := by
        intro r₁ r₂ _ _ heq h; subst heq; exact h
      exact hgen _ _ _ _ hsub ht
    · apply hrel.outside
      rcases Nat.lt_or_gt_of_ne hjeq with hlt | hgt
      · left
        have h1 : (j + 1) * β ≤ q * β := Nat.mul_le_mul_right β hlt
        omega
      · right
        have h1 : (q + 2) * β ≤ (j + 1) * β := Nat.mul_le_mul_right β (by omega)
        have h2 : (q + 2) * β = (q + 1) * β + β := by ring
        omega

/-- **Block Preservation Across a Primal Call `P_q`**:
If `j < Q_P` is NOT re-dirtied (meaning: either `j = q` and `c_P(q)` stayed equal, OR `j ≠ q` and
`j` was already clean AND its adjacent boundary cut stayed equal), then `PrimalClean99 b1 (j*β) stop_j` holds!
And if `j < Q_D` is NOT in `needD_mid` (which already marks `q-1` and `q`) AND its facing primal cut
stayed equal, then BOTH `DualClean99` AND `W3FrameClean` survive for `D_j`! -/
theorem w4_slide_preserve_after_primal {k β b1Sz q : Nat} {och0 och1 lastCh : Bool}
    {b0 b1 : Hex.Matrix Int k k}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ β) (hb1 : 1 ≤ b1Sz) (hq : q < w4QP k β)
    (hind0 : b0.independent)
    (hrel : W3SubRel (q * β) (min ((q + 1) * β) k)
      (by have h1 := (lt_w4QP_iff hk2 (by omega)).mp hq; have h2 : (q + 1) * β = q * β + β := Nat.succ_mul q β; omega)
      (Nat.min_le_right _ _) false false och0 och1 lastCh b0 b1) :
    (∀ j (hj : j < w4QP k β),
      (j = q → Hex.GramSchmidt.Int.gramDet b1 (q * β + 1) (by have := (lt_w4QP_iff hk2 (by omega)).mp hq; omega) =
        Hex.GramSchmidt.Int.gramDet b0 (q * β + 1) (by have := (lt_w4QP_iff hk2 (by omega)).mp hq; omega)) →
      (j ≠ q → PrimalClean99 b0 (j * β) (min ((j + 1) * β) k)) →
      (j < q → ∀ (hjd : j < w4QD k β),
        Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * β) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hjd; omega) =
        Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * β) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hjd; omega)) →
      (q < j → ∀ (hjd : j - 1 < w4QD k β),
        Hex.GramSchmidt.Int.gramDet b1 (j * β) (by have := (lt_w4QP_iff hk2 (by omega)).mp hj; omega) =
        Hex.GramSchmidt.Int.gramDet b0 (j * β) (by have := (lt_w4QP_iff hk2 (by omega)).mp hj; omega)) →
      PrimalClean99 b1 (j * β) (min ((j + 1) * β) k)) ∧
    (∀ j (hj : j < w4QD k β),
      j ≠ q → j + 1 ≠ q →
      DualClean99 b0 (j * β + 1) (min ((j + 1) * β + 1) k) (Nat.min_le_right _ _) →
      (j * β + 1 + b1Sz < min ((j + 1) * β + 1) k →
        W3FrameClean b0 1 (j * β + 1) (min ((j + 1) * β + 1) k) b1Sz hb1 (Nat.min_le_right _ _)) →
      (q < j →
        Hex.GramSchmidt.Int.gramDet b1 (j * β + 1) (by have h1 := (lt_w4QD_iff (by omega) (by omega)).mp hj; have h2 : (j + 1) * β = j * β + β := Nat.succ_mul j β; omega) =
        Hex.GramSchmidt.Int.gramDet b0 (j * β + 1) (by have h1 := (lt_w4QD_iff (by omega) (by omega)).mp hj; have h2 : (j + 1) * β = j * β + β := Nat.succ_mul j β; omega)) →
      (j + 1 < q →
        Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * β + 1) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hj; omega) =
        Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * β + 1) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hj; omega)) →
      DualClean99 b1 (j * β + 1) (min ((j + 1) * β + 1) k) (Nat.min_le_right _ _) ∧
      (j * β + 1 + b1Sz < min ((j + 1) * β + 1) k →
        W3FrameClean b1 1 (j * β + 1) (min ((j + 1) * β + 1) k) b1Sz hb1 (Nat.min_le_right _ _))) := by
  have hq_k := (lt_w4QP_iff hk2 (by omega)).mp hq
  constructor
  · intro j hj hEqSelf hCleanNe hEqLeft hEqRight
    by_cases hjeq : j = q
    · subst hjeq
      have hlcF : lastCh = false := by
        cases hlc : lastCh
        · rfl
        · exfalso
          have hdrop := hrel.target_drop_of_lastCh hlc
          simp only [Bool.false_eq_true, ↓reduceIte] at hdrop
          have hpos := gramDet_pos_all b0 hind0 (j * β + 1) (by omega)
          have heq := hEqSelf rfl
          omega
      simpa using hrel.clean_of_not_lastCh hlcF
    · have hcl0 := hCleanNe hjeq
      have hj_k := (lt_w4QP_iff hk2 (by omega)).mp hj
      have hj_add : (j + 1) * β = j * β + β := by ring
      rcases Nat.lt_or_gt_of_ne hjeq with hlt | hgt
      · have hle_base : (j + 1) * β ≤ q * β := Nat.mul_le_mul_right β hlt
        have hjd : j < w4QD k β := (lt_w4QD_iff (by omega) (by omega)).mpr (by omega)
        have hmin_eq : min ((j + 1) * β) k = (j + 1) * β := Nat.min_eq_left (by omega)
        have hcutEq := hEqLeft hlt hjd
        have hpre := hrel.prefix_eq_of_cut_eq ((j + 1) * β) hle_base hcutEq
        rw [hmin_eq] at hcl0 ⊢
        exact (primalClean99_of_prefixSpanEq b0 b1 hind0 hrel.ind (j * β) ((j + 1) * β)
          (by omega) (by omega) hcl0
          (hpre (j * β) (by omega)).2
          (hpre ((j + 1) * β) le_rfl).2
          (hpre (j * β) (by omega)).1
          (hpre (j * β + 1) (by omega)).1.le).1
      · have hge_stop : min ((q + 1) * β) k ≤ j * β :=
          le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_right β hgt)
        have hj1 : 1 ≤ j := by omega
        have hjd : j - 1 < w4QD k β := by
          rw [lt_w4QD_iff (by omega) (by omega), show j - 1 + 1 = j by omega]; omega
        have hcutEq := hEqRight hgt hjd
        have hsuf := hrel.suffix_eq_of_cut_eq (j * β) hge_stop (by omega) hcutEq
        exact (primalClean99_of_prefixSpanEq b0 b1 hind0 hrel.ind (j * β) (min ((j + 1) * β) k)
          (by omega) (Nat.min_le_right _ _) hcl0
          (hsuf (j * β) le_rfl (by omega)).2
          (hsuf (min ((j + 1) * β) k) (by omega) (Nat.min_le_right _ _)).2
          (hsuf (j * β) le_rfl (by omega)).1
          (hsuf (j * β + 1) (by omega) (by omega)).1.le).1
  · intro j hj hne1 hne2 hd0 hfc0 hEqLeft hEqRight
    have hj_k := (lt_w4QD_iff (by omega) (by omega)).mp hj
    have hj_add : (j + 1) * β = j * β + β := by ring
    have hmin_eq : min ((j + 1) * β + 1) k = (j + 1) * β + 1 := Nat.min_eq_left hj_k
    have hpres : ∀ r (hr : r ≤ k), j * β + 1 ≤ r → r ≤ (j + 1) * β + 1 →
        Hex.GramSchmidt.Int.gramDet b1 r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
        PrefixSpanEq b0 b1 r hr := by
      rcases (show q < j ∨ j + 1 < q by omega) with hlt | hgt
      · have hge_stop : min ((q + 1) * β) k ≤ j * β + 1 :=
          le_trans (Nat.min_le_left _ _) (le_trans (Nat.mul_le_mul_right β hlt) (by omega))
        have hsuf := hrel.suffix_eq_of_cut_eq (j * β + 1) hge_stop (by omega) (hEqLeft hlt)
        exact fun r hr hr1 _ => hsuf r hr1 hr
      · have hle_base : (j + 1) * β + 1 ≤ q * β := by
          have h1 : (j + 2) * β ≤ q * β := Nat.mul_le_mul_right β hgt
          have h2 : (j + 2) * β = (j + 1) * β + β := by ring
          omega
        have hpre := hrel.prefix_eq_of_cut_eq ((j + 1) * β + 1) hle_base (hEqRight hgt)
        exact fun r hr _ hr2 => hpre r hr2
    have hpres_min : ∀ r (hr : r ≤ k), j * β + 1 ≤ r → r ≤ min ((j + 1) * β + 1) k →
        Hex.GramSchmidt.Int.gramDet b1 r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
        PrefixSpanEq b0 b1 r hr := fun r hr h1 h2 => hpres r hr h1 (by omega)
    constructor
    · exact (dualClean99_of_prefixSpanEq b0 b1 hind0 hrel.ind (j * β + 1) (min ((j + 1) * β + 1) k)
        (by omega) (Nat.min_le_right _ _) hd0
        (hpres_min (j * β + 1) (by omega) le_rfl (by omega)).2
        (hpres_min (min ((j + 1) * β + 1) k) (Nat.min_le_right _ _) (by omega) le_rfl).2
        (hpres_min (min ((j + 1) * β + 1) k) (Nat.min_le_right _ _) (by omega) le_rfl).1
        (hpres_min (min ((j + 1) * β + 1) k - 1) (by omega) (by omega) (by omega)).1.le).1
    · intro hb1_lt
      exact w3FrameClean_of_prefixSpanEq_all b0 b1 hind0 hrel.ind
        (j * β + 1) (min ((j + 1) * β + 1) k) b1Sz hb1 hb1_lt (Nat.min_le_right _ _)
        (hfc0 hb1_lt) hpres_min

/-- **Block Preservation Across a Dual Call `D_q`**:
Handles ALL 4 Primal cases (`j < q`, `j = q` overlap, `j = q + 1` overlap, `j > q + 1`) AND
ALL 3 Dual cases (`j = q` self, `j < q` left, `j > q` right)! -/
theorem w4_slide_preserve_after_dual {k β b1Sz q : Nat} {och0 och1 lastCh : Bool}
    {b0 b1 : Hex.Matrix Int k k}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ β) (hb1 : 1 ≤ b1Sz) (hq : q < w4QD k β)
    (hind0 : b0.independent)
    (hrel : W3SubRel (q * β + 1) ((q + 1) * β + 1)
      (by have h1 : (q + 1) * β = q * β + β := Nat.succ_mul q β; omega)
      ((lt_w4QD_iff (by omega) (by omega)).mp hq) true false och0 och1 lastCh b0 b1)
    (hfcSelf : lastCh = false → q * β + 1 + b1Sz < (q + 1) * β + 1 →
      W3FrameClean b1 1 (q * β + 1) ((q + 1) * β + 1) b1Sz hb1
        ((lt_w4QD_iff (by omega) (by omega)).mp hq)) :
    (∀ j (hj : j < w4QP k β),
      PrimalClean99 b0 (j * β) (min ((j + 1) * β) k) →
      -- `c_P(j)` unchanged (needed for `j = q` and `j = q + 1`):
      (Hex.GramSchmidt.Int.gramDet b1 (j * β + 1) (by have := (lt_w4QP_iff hk2 (by omega)).mp hj; omega) =
        Hex.GramSchmidt.Int.gramDet b0 (j * β + 1) (by have := (lt_w4QP_iff hk2 (by omega)).mp hj; omega)) →
      -- `c_D(j)` unchanged when `j < Q_D` (needed for `j ≤ q`):
      (∀ (hjd : j < w4QD k β),
        Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * β) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hjd; omega) =
        Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * β) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hjd; omega)) →
      -- `c_D(j-1)` unchanged when `j ≥ 1` (needed for `j ≥ q + 1`):
      (∀ (hj1 : 1 ≤ j) (hjd : j - 1 < w4QD k β),
        Hex.GramSchmidt.Int.gramDet b1 (j * β) (by have := (lt_w4QP_iff hk2 (by omega)).mp hj; omega) =
        Hex.GramSchmidt.Int.gramDet b0 (j * β) (by have := (lt_w4QP_iff hk2 (by omega)).mp hj; omega)) →
      PrimalClean99 b1 (j * β) (min ((j + 1) * β) k)) ∧
    (∀ j (hj : j < w4QD k β),
      (j = q → Hex.GramSchmidt.Int.gramDet b1 ((q + 1) * β) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hq; omega) =
        Hex.GramSchmidt.Int.gramDet b0 ((q + 1) * β) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hq; omega)) →
      (j ≠ q →
        DualClean99 b0 (j * β + 1) (min ((j + 1) * β + 1) k) (Nat.min_le_right _ _) ∧
        (j * β + 1 + b1Sz < min ((j + 1) * β + 1) k →
          W3FrameClean b0 1 (j * β + 1) (min ((j + 1) * β + 1) k) b1Sz hb1 (Nat.min_le_right _ _))) →
      (j < q →
        Hex.GramSchmidt.Int.gramDet b1 ((j + 1) * β + 1) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hj; omega) =
        Hex.GramSchmidt.Int.gramDet b0 ((j + 1) * β + 1) (by have := (lt_w4QD_iff (by omega) (by omega)).mp hj; omega)) →
      (q < j →
        Hex.GramSchmidt.Int.gramDet b1 (j * β + 1) (by have h1 := (lt_w4QD_iff (by omega) (by omega)).mp hj; have h2 : (j + 1) * β = j * β + β := Nat.succ_mul j β; omega) =
        Hex.GramSchmidt.Int.gramDet b0 (j * β + 1) (by have h1 := (lt_w4QD_iff (by omega) (by omega)).mp hj; have h2 : (j + 1) * β = j * β + β := Nat.succ_mul j β; omega)) →
      DualClean99 b1 (j * β + 1) (min ((j + 1) * β + 1) k) (Nat.min_le_right _ _) ∧
      (j * β + 1 + b1Sz < min ((j + 1) * β + 1) k →
        W3FrameClean b1 1 (j * β + 1) (min ((j + 1) * β + 1) k) b1Sz hb1 (Nat.min_le_right _ _))) := by
  have hq_k := (lt_w4QD_iff (by omega) (by omega)).mp hq
  have hq_add : (q + 1) * β = q * β + β := by ring
  constructor
  · intro j hj hcl0 hEqP hEqDj hEqDjPrev
    have hj_k := (lt_w4QP_iff hk2 (by omega)).mp hj
    have hj_add : (j + 1) * β = j * β + β := by ring
    by_cases hjlt : j < q
    · have hle_base : (j + 1) * β ≤ q * β + 1 := le_trans (Nat.mul_le_mul_right β hjlt) (by omega)
      have hjd : j < w4QD k β := (lt_w4QD_iff (by omega) (by omega)).mpr (by omega)
      have hmin_eq : min ((j + 1) * β) k = (j + 1) * β := Nat.min_eq_left (by omega)
      have hpre := hrel.prefix_eq_of_cut_eq ((j + 1) * β) hle_base (hEqDj hjd)
      rw [hmin_eq] at hcl0 ⊢
      exact (primalClean99_of_prefixSpanEq b0 b1 hind0 hrel.ind (j * β) ((j + 1) * β)
        (by omega) (by omega) hcl0
        (hpre (j * β) (by omega)).2 (hpre ((j + 1) * β) le_rfl).2
        (hpre (j * β) (by omega)).1 (hpre (j * β + 1) (by omega)).1.le).1
    · by_cases hjeq : j = q
      · subst hjeq
        have hmin_eq : min ((j + 1) * β) k = (j + 1) * β := Nat.min_eq_left (by omega)
        have hpre := hrel.prefix_eq_of_cut_eq (j * β + 1) le_rfl hEqP
        have hsod_top := (w4_slide_dual_cuts_sod hk2 hβ2 hq hrel).2 j hq
        have hspan_top : PrefixSpanEq b0 b1 ((j + 1) * β) (by omega) := by
          have hpos := gramDet_pos_all b0 hind0 ((j + 1) * β) (by omega)
          have heq := hEqDj hq
          exact (hsod_top.eq_and_span_of_ge (by omega)).2
        rw [hmin_eq] at hcl0 ⊢
        exact (primalClean99_of_prefixSpanEq b0 b1 hind0 hrel.ind (j * β) ((j + 1) * β)
          (by omega) (by omega) hcl0
          (hpre (j * β) (by omega)).2 hspan_top
          (hpre (j * β) (by omega)).1 (hpre (j * β + 1) le_rfl).1.le).1
      · by_cases hjq1 : j = q + 1
        · subst hjq1
          have hsuf := hrel.suffix_eq_of_cut_eq ((q + 1) * β + 1) le_rfl (by omega) hEqP
          have hsod_bot := (w4_slide_dual_cuts_sod hk2 hβ2 hq hrel).2 q hq
          have heq_bot : Hex.GramSchmidt.Int.gramDet b1 ((q + 1) * β) (by omega) =
              Hex.GramSchmidt.Int.gramDet b0 ((q + 1) * β) (by omega) :=
            hEqDjPrev (by omega) (by simpa using hq)
          have hspan_bot : PrefixSpanEq b0 b1 ((q + 1) * β) (by omega) := by
            have hpos := gramDet_pos_all b0 hind0 ((q + 1) * β) (by omega)
            exact (hsod_bot.eq_and_span_of_ge (by omega)).2
          exact (primalClean99_of_prefixSpanEq b0 b1 hind0 hrel.ind ((q + 1) * β) (min ((q + 1 + 1) * β) k)
            (by omega) (Nat.min_le_right _ _) hcl0
            hspan_bot
            (hsuf (min ((q + 1 + 1) * β) k) (by omega) (Nat.min_le_right _ _)).2
            heq_bot
            (hsuf ((q + 1) * β + 1) le_rfl (by omega)).1.le).1
        · have hgt : q + 2 ≤ j := by omega
          have hge_stop : (q + 1) * β + 1 ≤ j * β := by
            have h1 : (q + 2) * β ≤ j * β := Nat.mul_le_mul_right β hgt
            have h2 : (q + 2) * β = (q + 1) * β + β := by ring
            omega
          have hjd : j - 1 < w4QD k β := by
            rw [lt_w4QD_iff (by omega) (by omega), show j - 1 + 1 = j by omega]; omega
          have hsuf := hrel.suffix_eq_of_cut_eq (j * β) hge_stop (by omega) (hEqDjPrev (by omega) hjd)
          exact (primalClean99_of_prefixSpanEq b0 b1 hind0 hrel.ind (j * β) (min ((j + 1) * β) k)
            (by omega) (Nat.min_le_right _ _) hcl0
            (hsuf (j * β) le_rfl (by omega)).2
            (hsuf (min ((j + 1) * β) k) (by omega) (Nat.min_le_right _ _)).2
            (hsuf (j * β) le_rfl (by omega)).1
            (hsuf (j * β + 1) (by omega) (by omega)).1.le).1
  · intro j hj hEqSelf hCleanNe hEqLeft hEqRight
    have hj_k := (lt_w4QD_iff (by omega) (by omega)).mp hj
    have hj_add : (j + 1) * β = j * β + β := by ring
    have hmin_eq : min ((j + 1) * β + 1) k = (j + 1) * β + 1 := Nat.min_eq_left hj_k
    by_cases hjeq : j = q
    · subst hjeq
      have hlcF : lastCh = false := by
        cases hlc : lastCh
        · rfl
        · exfalso
          have hdrop := hrel.target_drop_of_lastCh hlc
          simp only [↓reduceIte] at hdrop
          have hsub : (j + 1) * β + 1 - 1 = (j + 1) * β := by omega
          rw [Hex.GramSchmidt.Int.gramDet_subst_val b1 _ _ _ (by omega : (j + 1) * β ≤ k) hsub,
              Hex.GramSchmidt.Int.gramDet_subst_val b0 _ _ _ (by omega : (j + 1) * β ≤ k) hsub] at hdrop
          have hpos := gramDet_pos_all b0 hind0 ((j + 1) * β) (by omega)
          have heq := hEqSelf rfl
          omega
      have hdc : DualClean99 b1 (j * β + 1) ((j + 1) * β + 1) hq_k := by
        simpa using hrel.clean_of_not_lastCh hlcF
      have hcongrD : ∀ {s1 s2 : Nat} {h1 : s1 ≤ k} {h2 : s2 ≤ k}, s1 = s2 →
          DualClean99 b1 (j * β + 1) s1 h1 → DualClean99 b1 (j * β + 1) s2 h2 := by
        intro s1 s2 _ _ hs h; subst hs; exact h
      have hcongrF : ∀ {s1 s2 : Nat} {h1 : s1 ≤ k} {h2 : s2 ≤ k}, s1 = s2 →
          W3FrameClean b1 1 (j * β + 1) s1 b1Sz hb1 h1 → W3FrameClean b1 1 (j * β + 1) s2 b1Sz hb1 h2 := by
        intro s1 s2 _ _ hs h; subst hs; exact h
      exact ⟨hcongrD hmin_eq.symm hdc, fun hb1_lt =>
        hcongrF hmin_eq.symm (hfcSelf hlcF (by omega))⟩
    · obtain ⟨hd0, hfc0⟩ := hCleanNe hjeq
      have hpres : ∀ r (hr : r ≤ k), j * β + 1 ≤ r → r ≤ (j + 1) * β + 1 →
          Hex.GramSchmidt.Int.gramDet b1 r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
          PrefixSpanEq b0 b1 r hr := by
        rcases Nat.lt_or_gt_of_ne hjeq with hlt | hgt
        · have hle_base : (j + 1) * β + 1 ≤ q * β + 1 := by
            have := Nat.mul_le_mul_right β (show j + 1 ≤ q by omega); omega
          have hpre := hrel.prefix_eq_of_cut_eq ((j + 1) * β + 1) hle_base (hEqLeft hlt)
          exact fun r hr _ hr2 => hpre r hr2
        · have hge_stop : (q + 1) * β + 1 ≤ j * β + 1 := by
            have := Nat.mul_le_mul_right β (show q + 1 ≤ j by omega); omega
          have hsuf := hrel.suffix_eq_of_cut_eq (j * β + 1) hge_stop (by omega) (hEqRight hgt)
          exact fun r hr hr1 _ => hsuf r hr1 hr
      have hpres_min : ∀ r (hr : r ≤ k), j * β + 1 ≤ r → r ≤ min ((j + 1) * β + 1) k →
          Hex.GramSchmidt.Int.gramDet b1 r hr = Hex.GramSchmidt.Int.gramDet b0 r hr ∧
          PrefixSpanEq b0 b1 r hr := fun r hr h1 h2 => hpres r hr h1 (by omega)
      constructor
      · exact (dualClean99_of_prefixSpanEq b0 b1 hind0 hrel.ind (j * β + 1) (min ((j + 1) * β + 1) k)
          (by omega) (Nat.min_le_right _ _) hd0
          (hpres_min (j * β + 1) (by omega) le_rfl (by omega)).2
          (hpres_min (min ((j + 1) * β + 1) k) (Nat.min_le_right _ _) (by omega) le_rfl).2
          (hpres_min (min ((j + 1) * β + 1) k) (Nat.min_le_right _ _) (by omega) le_rfl).1
          (hpres_min (min ((j + 1) * β + 1) k - 1) (by omega) (by omega) (by omega)).1.le).1
      · intro hb1_lt
        exact w3FrameClean_of_prefixSpanEq_all b0 b1 hind0 hrel.ind
          (j * β + 1) (min ((j + 1) * β + 1) k) b1Sz hb1 hb1_lt (Nat.min_le_right _ _)
          (hfc0 hb1_lt) hpres_min

/-! ## Section 3: Weighted Pigeonhole → `ESC_SCAN` Existence -/

/-- Weighted Pigeonhole over two finite index ranges (`Q_P` with weight `5`, `Q_D` with weight `7`):
if `5 * ∑ dropP + 7 * ∑ dropD > fuelInit`, then EITHER some `q < Q_P` has
`dropP q * (5 * Q_P + 7 * Q_D) > fuelInit` OR some `q < Q_D` has
`dropD q * (5 * Q_P + 7 * Q_D) > fuelInit`! -/
theorem weighted_pigeonhole_5_7 {qp qd fuelInit : Nat} (dropP dropD : Nat → Nat)
    (hgt : fuelInit < 5 * (∑ q ∈ Finset.range qp, dropP q) + 7 * (∑ q ∈ Finset.range qd, dropD q)) :
    (∃ q < qp, fuelInit < dropP q * (5 * qp + 7 * qd)) ∨
    (∃ q < qd, fuelInit < dropD q * (5 * qp + 7 * qd)) := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hP, hD⟩
  set W := 5 * qp + 7 * qd
  have hsumP : (∑ q ∈ Finset.range qp, dropP q) * W ≤ qp * fuelInit := by
    rw [Finset.sum_mul]
    calc ∑ q ∈ Finset.range qp, dropP q * W
        ≤ ∑ _q ∈ Finset.range qp, fuelInit :=
          Finset.sum_le_sum fun q hq => hP q (Finset.mem_range.mp hq)
      _ = qp * fuelInit := by simp
  have hsumD : (∑ q ∈ Finset.range qd, dropD q) * W ≤ qd * fuelInit := by
    rw [Finset.sum_mul]
    calc ∑ q ∈ Finset.range qd, dropD q * W
        ≤ ∑ _q ∈ Finset.range qd, fuelInit :=
          Finset.sum_le_sum fun q hq => hD q (Finset.mem_range.mp hq)
      _ = qd * fuelInit := by simp
  have hW_pos : 0 < W := by
    by_contra h0
    have hqp0 : qp = 0 := by omega
    have hqd0 : qd = 0 := by omega
    rw [hqp0, hqd0] at hgt; simp at hgt
  have hcomb : (5 * (∑ q ∈ Finset.range qp, dropP q) + 7 * (∑ q ∈ Finset.range qd, dropD q)) * W ≤
      fuelInit * W := by
    calc (5 * (∑ q ∈ Finset.range qp, dropP q) + 7 * (∑ q ∈ Finset.range qd, dropD q)) * W
        = 5 * ((∑ q ∈ Finset.range qp, dropP q) * W) + 7 * ((∑ q ∈ Finset.range qd, dropD q) * W) := by ring
      _ ≤ 5 * (qp * fuelInit) + 7 * (qd * fuelInit) := by omega
      _ = fuelInit * W := by dsimp [W]; ring
  have hstrict : fuelInit * W <
      (5 * (∑ q ∈ Finset.range qp, dropP q) + 7 * (∑ q ∈ Finset.range qd, dropD q)) * W :=
    Nat.mul_lt_mul_of_pos_right hgt hW_pos
  omega

/-- Pure-LLL + Weighted-Pigeonhole guarantee for `ESC_SCAN`:
if `5 * ∑ dropP + 7 * ∑ dropD > fuelInit` and `fuelInit` satisfies the elementary LLL drop threshold,
then there exists `r* ∈ [1, k)` passing the EXACT `ESC_SCAN` integer inequality! -/
theorem w4_escape_exists_rStar {k β fuelInit escA escB escT2Log2 : Nat}
    {bInit bCur : Hex.Matrix Int k k} {dropP dropD : Nat → Nat}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ β)
    (hindInit : bInit.independent) (hlllInit : Hex.isLLLReduced bInit (99 / 100) (1 / 2))
    (hindCur : bCur.independent)
    (hfull : Hex.GramSchmidt.Int.gramDet bCur k le_rfl = Hex.GramSchmidt.Int.gramDet bInit k le_rfl)
    (hdropP : ∀ q (hq : q < w4QP k β),
      100 ^ dropP q * Hex.GramSchmidt.Int.gramDet bCur (q * β + 1)
        (by have := (lt_w4QP_iff hk2 (by omega)).mp hq; omega) ≤
        99 ^ dropP q * Hex.GramSchmidt.Int.gramDet bInit (q * β + 1)
          (by have := (lt_w4QP_iff hk2 (by omega)).mp hq; omega))
    (hdropD : ∀ q (hq : q < w4QD k β),
      100 ^ dropD q * Hex.GramSchmidt.Int.gramDet bCur ((q + 1) * β)
        (by have := (lt_w4QD_iff (by omega) (by omega)).mp hq; omega) ≤
        99 ^ dropD q * Hex.GramSchmidt.Int.gramDet bInit ((q + 1) * β)
          (by have := (lt_w4QD_iff (by omega) (by omega)).mp hq; omega))
    (hexhaust : fuelInit < 5 * (∑ q ∈ Finset.range (w4QP k β), dropP q) +
        7 * (∑ q ∈ Finset.range (w4QD k β), dropD q))
    (L : Nat → Nat)
    (hL_hi : ∀ r (hr : r ≤ k),
      (L r : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur r hr : ℝ) / Real.log 2))
    (hLk_lo : (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur k le_rfl : ℝ) / Real.log 2) - 2 < (L k : ℝ))
    (hFuel :
      ((k : ℝ) ^ 2 / 4) * lllLogSlope (99 / 100) +
        ((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) * Real.log 2 ≤
      ((fuelInit : ℝ) / ((5 * w4QP k β + 7 * w4QD k β : Nat) : ℝ)) * Real.log ((100 : ℝ) / 99)) :
    ∃ r, 1 ≤ r ∧ r < k ∧
      L r * k + (escA + escB * r) * r * k < L k * r + escT2Log2 * r * k := by
  have hcut : ∃ r, 1 ≤ r ∧ r < k ∧ ∃ c : Nat,
      fuelInit < c * (5 * w4QP k β + 7 * w4QD k β) ∧
      ∀ hr : r ≤ k,
        100 ^ c * Hex.GramSchmidt.Int.gramDet bCur r hr ≤
        99 ^ c * Hex.GramSchmidt.Int.gramDet bInit r hr := by
    rcases weighted_pigeonhole_5_7 dropP dropD hexhaust with ⟨q, hq, hbig⟩ | ⟨q, hq, hbig⟩
    · have hqk := (lt_w4QP_iff hk2 (by omega)).mp hq
      exact ⟨q * β + 1, by omega, hqk, dropP q, hbig, fun _ => hdropP q hq⟩
    · have hqk := (lt_w4QD_iff (by omega) (by omega)).mp hq
      have hpos : 1 ≤ (q + 1) * β := by nlinarith
      exact ⟨(q + 1) * β, hpos, by omega, dropD q, hbig, fun _ => hdropD q hq⟩
  rcases hcut with ⟨r, hr1, hrk, c, hc_big, hdet_drop⟩
  refine ⟨r, hr1, hrk, ?_⟩
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln100 : (0 : ℝ) < Real.log ((100 : ℝ) / 99) := Real.log_pos (by norm_num)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hW_pos : (0 : ℝ) < ((5 * w4QP k β + 7 * w4QD k β : Nat) : ℝ) := by
    have hqp1 : 1 ≤ w4QP k β := Nat.succ_le_succ (Nat.zero_le _)
    exact_mod_cast (show 0 < 5 * w4QP k β + 7 * w4QD k β by omega)
  have hc_real : (fuelInit : ℝ) / ((5 * w4QP k β + 7 * w4QD k β : Nat) : ℝ) < (c : ℝ) := by
    rw [div_lt_iff₀ hW_pos]
    exact_mod_cast hc_big
  -- Step 1: `gTilde bCur r ≤ gTilde bInit r - c * log(100/99)`
  have hDr_cur_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bCur hindCur r (by omega)
  have hDr_init_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bInit r (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bInit hindInit r (by omega)
  have hdrop_r : (100 : ℝ) ^ c * (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) ≤
      (99 : ℝ) ^ c * (Hex.GramSchmidt.Int.gramDet bInit r (by omega) : ℝ) := by
    exact_mod_cast hdet_drop (by omega)
  have hlog_drop : Real.log (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) ≤
      Real.log (Hex.GramSchmidt.Int.gramDet bInit r (by omega) : ℝ) - (c : ℝ) * Real.log ((100 : ℝ) / 99) := by
    have h1 := Real.log_le_log (by positivity) hdrop_r
    rw [Real.log_mul (by positivity) hDr_cur_pos.ne', Real.log_mul (by positivity) hDr_init_pos.ne',
        Real.log_pow, Real.log_pow] at h1
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith
  have hgt_cur : gTilde bCur r (by omega) ≤
      gTilde bInit r (by omega) - (c : ℝ) * Real.log ((100 : ℝ) / 99) := by
    unfold gTilde; rw [hfull]; linarith
  -- Step 2: `gTilde bInit r ≤ lllLogSlope(99/100) * r * (k - r) ≤ (k^2 / 4) * lllLogSlope(99/100)`
  have hlll := initial_lll_defect_bound bInit (by omega) hindInit (by norm_num) (by norm_num) hlllInit r (by omega)
  have hmw_le : martingaleWeight k r ≤ (k : ℝ) ^ 2 / 4 := by
    unfold martingaleWeight
    have hsub : ((k - r : Nat) : ℝ) = (k : ℝ) - (r : ℝ) := by rw [Nat.cast_sub (by omega)]
    rw [hsub]; nlinarith [sq_nonneg ((k : ℝ) - 2 * (r : ℝ))]
  have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
  have hgt_init_le : gTilde bInit r (by omega) ≤ ((k : ℝ) ^ 2 / 4) * lllLogSlope (99 / 100) :=
    hlll.trans (by nlinarith)
  -- Step 3: combine with `hFuel` to get `gTilde bCur r < -(...)`
  have hgt_strict : gTilde bCur r (by omega) <
      -(((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) * Real.log 2) := by
    have hc_mul : ((fuelInit : ℝ) / ((5 * w4QP k β + 7 * w4QD k β : Nat) : ℝ)) * Real.log ((100 : ℝ) / 99) <
        (c : ℝ) * Real.log ((100 : ℝ) / 99) := mul_lt_mul_of_pos_right hc_real hln100
    linarith
  -- Step 4: bound `(escA + escB * r - escT2Log2) * r` by `k * max 0 (escA + escB * k - escT2Log2)`
  have hesc_bound : (r : ℝ) * ((escA + escB * r : ℝ) - (escT2Log2 : ℝ)) ≤
      (k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) := by
    have hrkR : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r ≤ k)
    have hdiff_le : (escA + escB * r : ℝ) - (escT2Log2 : ℝ) ≤
        max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) := by
      have hmono : (escB : ℝ) * (r : ℝ) ≤ (escB : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left hrkR (Nat.cast_nonneg _)
      exact le_trans (by linarith) (le_max_right 0 _)
    exact le_trans (mul_le_mul_of_nonneg_left hdiff_le hr_pos.le)
      (mul_le_mul_of_nonneg_right hrkR (le_max_left 0 _))
  -- Step 5: deduce strict real inequality and cast back to `Nat`
  have hLr := hL_hi r (by omega)
  have hdiff_L : (L r : ℝ) * (k : ℝ) - (L k : ℝ) * (r : ℝ) <
      (65536 : ℝ) * (k : ℝ) * (gTilde bCur r (by omega) / Real.log 2) + 2 * (r : ℝ) := by
    have h1 : (L r : ℝ) * (k : ℝ) ≤
        (65536 : ℝ) * (k : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) / Real.log 2) := by
      have := mul_le_mul_of_nonneg_right hLr hk_pos.le; linarith
    have h2 : (65536 : ℝ) * (r : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur k le_rfl : ℝ) / Real.log 2) -
        2 * (r : ℝ) < (L k : ℝ) * (r : ℝ) := by
      have := mul_lt_mul_of_pos_right hLk_lo hr_pos; linarith
    have hgt_rew : (k : ℝ) * gTilde bCur r (by omega) =
        (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) -
        (r : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bCur k le_rfl : ℝ) := by
      unfold gTilde; field_simp [hk_pos.ne']
    have hdiv_rew : (65536 : ℝ) * (k : ℝ) * (gTilde bCur r (by omega) / Real.log 2) =
        (65536 : ℝ) * (k : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) / Real.log 2) -
        (65536 : ℝ) * (r : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur k le_rfl : ℝ) / Real.log 2) := by
      have : (k : ℝ) * (gTilde bCur r (by omega) / Real.log 2) =
          ((k : ℝ) * gTilde bCur r (by omega)) / Real.log 2 := by ring
      rw [mul_assoc, this, hgt_rew]; ring
    linarith
  have hgt_div : gTilde bCur r (by omega) / Real.log 2 <
      -((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) := by
    rw [div_lt_iff₀ hln2]
    have : -((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) * Real.log 2 =
        -(((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) * Real.log 2) := by ring
    linarith
  have h65536 : (65536 : ℝ) * (k : ℝ) * (gTilde bCur r (by omega) / Real.log 2) <
      -(k : ℝ) * ((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) + 2) := by
    have hmul := mul_lt_mul_of_pos_left hgt_div (show (0 : ℝ) < 65536 * (k : ℝ) by positivity)
    have hrew : (65536 : ℝ) * (k : ℝ) *
        (-((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ)) =
        -(k : ℝ) * ((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ)) + 2) := by ring
    linarith
  have h2rk : 2 * (r : ℝ) ≤ 2 * (k : ℝ) := by
    have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r ≤ k)
    linarith
  have hreal_lt : ((L r * k + (escA + escB * r) * r * k : Nat) : ℝ) <
      ((L k * r + escT2Log2 * r * k : Nat) : ℝ) := by
    push_cast
    have hesc_k : (k : ℝ) * ((r : ℝ) * ((escA + escB * r : ℝ) - (escT2Log2 : ℝ))) ≤
        (k : ℝ) * ((k : ℝ) * max 0 ((escA + escB * k : ℝ) - (escT2Log2 : ℝ))) :=
      mul_le_mul_of_nonneg_left hesc_bound hk_pos.le
    linarith
  exact_mod_cast hreal_lt

/-! ## Section 4: Fixed-Reference Prefix Progressive BKZ (`ESC_DISPATCH`) → `HermiteShortVector` -/

/-- Fixed-reference logarithmic prefix potential on `[0..rStar]`:
immune to `gramDet b rStar` strictly decreasing during escape tours! -/
noncomputable def gTildeRef {k : Nat} (b : Hex.Matrix Int k k) (rStar : Nat) (Dref : ℝ)
    (r : Nat) (hr : r ≤ k) : ℝ :=
  Real.log (Hex.GramSchmidt.Int.gramDet b r hr : ℝ) - ((r : ℝ) / (rStar : ℝ)) * Real.log Dref

/-- Initial LLL defect bound on ANY prefix `[0..rStar]` of an LLL-reduced basis `b`! -/
theorem initial_lll_defect_bound_prefix {k rStar : Nat} (b : Hex.Matrix Int k k)
    (hrStar1 : 1 ≤ rStar) (hrStar_le : rStar ≤ k)
    (hind : b.independent) (hred : Hex.isLLLReduced b (99 / 100) (1 / 2))
    (i : Nat) (hi : i ≤ rStar) :
    gTildeRef b rStar (Hex.GramSchmidt.Int.gramDet b rStar hrStar_le : ℝ) i (hi.trans hrStar_le) ≤
      lllLogSlope (99 / 100) * martingaleWeight rStar i := by
  let f : Fin rStar → ℝ := fun j =>
    Real.log (gsoNormR b j.val)
  have hα_pos : (0 : ℝ) < (50 : ℝ) / 37 := by norm_num
  have hslope_eq : lllLogSlope (99 / 100) = Real.log ((50 : ℝ) / 37) / 2 := by
    unfold lllLogSlope; norm_num
  have hgso_eq : ∀ (u : Nat) (hu : u < rStar),
      gsoNormR b u =
        (Hex.GramSchmidt.Int.gramDet b (u + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet b u (by omega) : ℝ) := by
    intro u hu
    unfold gsoNormR; rw [dite_eq_left (by omega)]
    have hg := Hex.GramSchmidt.Int.basis_normSq b hind u (by omega)
    have hcast := congrArg (fun q : Rat => (q : ℝ)) hg
    simpa using hcast
  have hgso_pos : ∀ (u : Nat) (hu : u < rStar), 0 < gsoNormR b u := by
    intro u hu
    rw [hgso_eq u hu]
    have h1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (u + 1) (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind (u + 1) (by omega)
    have h0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b u (by omega) : ℝ) := by
      exact_mod_cast gramDet_pos_all b hind u (by omega)
    exact div_pos h1 h0
  have hstep_f : ∀ (j : Nat) (hj : j + 1 < rStar),
      f ⟨j, by omega⟩ - f ⟨j + 1, hj⟩ ≤ Real.log ((50 : ℝ) / 37) := by
    intro j hj
    have hstep := gsoNormR_lll_step b hind hred j (by omega)
    have hpos0 := hgso_pos j (by omega)
    have hpos1 := hgso_pos (j + 1) hj
    have hmul : gsoNormR b j ≤ ((50 : ℝ) / 37) * gsoNormR b (j + 1) := by linarith
    have hlog := Real.log_le_log hpos0 hmul
    rw [Real.log_mul hα_pos.ne' hpos1.ne'] at hlog
    dsimp only [f]; linarith
  have hpair : ∀ (a : Fin i) (c : Fin (rStar - i)),
      f ⟨a.val, by omega⟩ - f ⟨i + c.val, by omega⟩ ≤
        (((i + c.val) - a.val : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) := by
    intro a c
    have htele : ∀ (d : Nat) (hd : a.val + d < rStar),
        f ⟨a.val, by omega⟩ - f ⟨a.val + d, hd⟩ ≤ (d : ℝ) * Real.log ((50 : ℝ) / 37) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 := hstep_f (a.val + d) (by omega)
        have heq : (⟨a.val + d + 1, by omega⟩ : Fin rStar) = ⟨a.val + (d + 1), hd⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h2
        push_cast; linarith
    have h := htele ((i + c.val) - a.val) (by omega)
    have heq : (⟨a.val + ((i + c.val) - a.val), by omega⟩ : Fin rStar) = ⟨i + c.val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [heq] at h
  -- Sum of `f` over `Fin r` equals `Real.log (gramDet b r)`
  have hlogDet : ∀ (r : Nat) (hr : r ≤ rStar),
      Real.log (Hex.GramSchmidt.Int.gramDet b r (hr.trans hrStar_le) : ℝ) =
        ∑ j : Fin r, f ⟨j.val, by omega⟩ := by
    intro r
    induction r with
    | zero => intro _; simp [Hex.GramSchmidt.Int.gramDet_zero]
    | succ r ih =>
      intro hr
      have h1 := ih (by omega)
      have hd0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b r (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all b hind r (by omega)
      have hd1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b (r + 1) (by omega) : ℝ) := by
        exact_mod_cast gramDet_pos_all b hind (r + 1) (by omega)
      have hgr := hgso_eq r (by omega)
      have hlog_step : f ⟨r, by omega⟩ =
          Real.log (Hex.GramSchmidt.Int.gramDet b (r + 1) (by omega) : ℝ) -
          Real.log (Hex.GramSchmidt.Int.gramDet b r (by omega) : ℝ) := by
        dsimp only [f]; rw [hgr, Real.log_div hd1.ne' hd0.ne']
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← h1]
      linarith
  have hrStar_pos : (0 : ℝ) < (rStar : ℝ) := by exact_mod_cast hrStar1
  have hsum_split : (∑ j : Fin rStar, f j) =
      (∑ a : Fin i, f ⟨a.val, by omega⟩) + (∑ c : Fin (rStar - i), f ⟨i + c.val, by omega⟩) := by
    have hbij1 : ∑ j ∈ (Finset.univ : Finset (Fin rStar)).filter (fun j => j.val < i), f j =
        ∑ a : Fin i, f ⟨a.val, by omega⟩ := by
      by_cases hi0 : i = 0
      · subst hi0; simp
      · refine Finset.sum_nbij' (fun j => if h : j.val < i then ⟨j.val, h⟩ else ⟨0, by omega⟩)
          (fun a => ⟨a.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩
        · intro j hj
          have hlt : j.val < i := (Finset.mem_filter.mp hj).2
          simp [hlt]
        · intro a _; simp [a.isLt]
        · intro j hj
          have hlt : j.val < i := (Finset.mem_filter.mp hj).2
          simp [hlt]
    have hbij2 : ∑ j ∈ (Finset.univ : Finset (Fin rStar)).filter (fun j => ¬ j.val < i), f j =
        ∑ c : Fin (rStar - i), f ⟨i + c.val, by omega⟩ := by
      by_cases hir : i = rStar
      · subst hir
        have hempty : (Finset.univ : Finset (Fin i)).filter (fun j => ¬ j.val < i) = ∅ := by
          ext j; simp [j.isLt]
        rw [hempty, Finset.sum_empty]
        simp
      · refine Finset.sum_nbij' (fun j => if h : ¬ j.val < i then ⟨j.val - i, by have := j.isLt; omega⟩ else ⟨0, by omega⟩)
          (fun c => ⟨i + c.val, by have := c.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro c _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
        · intro j hj
          have hge : ¬ j.val < i := (Finset.mem_filter.mp hj).2
          have hlt := j.isLt
          simp only [hge, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · intro c _
          have hlt := c.isLt
          have hge : ¬ (⟨i + c.val, by omega⟩ : Fin rStar).val < i := by dsimp; omega
          simp only [hge, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · intro j hj
          have hge : ¬ j.val < i := (Finset.mem_filter.mp hj).2
          have hlt := j.isLt
          simp only [hge, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin rStar => j.val < i) f, hbij1, hbij2]
  have hdouble : (rStar : ℝ) * gTildeRef b rStar (Hex.GramSchmidt.Int.gramDet b rStar hrStar_le : ℝ) i (hi.trans hrStar_le) =
      ∑ a : Fin i, ∑ c : Fin (rStar - i), (f ⟨a.val, by omega⟩ - f ⟨i + c.val, by omega⟩) := by
    unfold gTildeRef
    rw [hlogDet i hi, hlogDet rStar le_rfl]
    have hmul_eq : (rStar : ℝ) * ((∑ a : Fin i, f ⟨a.val, by omega⟩) -
        ((i : ℝ) / (rStar : ℝ)) * (∑ j : Fin rStar, f j)) =
        ((rStar - i : Nat) : ℝ) * (∑ a : Fin i, f ⟨a.val, by omega⟩) -
        (i : ℝ) * (∑ c : Fin (rStar - i), f ⟨i + c.val, by omega⟩) := by
      have hsub : ((rStar - i : Nat) : ℝ) = (rStar : ℝ) - (i : ℝ) := by rw [Nat.cast_sub hi]
      rw [hsum_split, hsub]; field_simp [hrStar_pos.ne']; ring
    rw [hmul_eq]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hsum_idx : (∑ a : Fin i, ∑ c : Fin (rStar - i), (((i + c.val) - a.val : Nat) : ℝ)) =
      (rStar : ℝ) * martingaleWeight rStar i / 2 := by
    have htri_gen : ∀ n : Nat, 2 * (∑ x : Fin n, (x.val : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) := by
      intro n
      have hnat : 2 * (∑ x : Fin n, x.val) = n * (n - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun x => x) n]
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, mul_add, ihm]
          cases m with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel]; ring
      cases n with
      | zero => simp
      | succ m =>
        have hcast : (2 : ℝ) * (∑ x : Fin (m + 1), (x.val : ℝ)) = ((m + 1 : Nat) : ℝ) * (m : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast ⊢; linarith
    have hinner : ∀ a : Fin i,
        2 * (∑ c : Fin (rStar - i), (((i + c.val) - a.val : Nat) : ℝ)) =
          ((rStar - i : Nat) : ℝ) * (2 * ((i : ℝ) - (a.val : ℝ)) + ((rStar - i : Nat) : ℝ) - 1) := by
      intro a
      have hrew : ∀ c : Fin (rStar - i),
          (((i + c.val) - a.val : Nat) : ℝ) = ((i : ℝ) - (a.val : ℝ)) + (c.val : ℝ) := by
        intro c
        have ha : a.val ≤ i := le_of_lt a.isLt
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have htri := htri_gen (rStar - i)
      linarith
    have houter : 2 * (∑ a : Fin i, ∑ c : Fin (rStar - i), (((i + c.val) - a.val : Nat) : ℝ)) =
        (rStar : ℝ) * martingaleWeight rStar i := by
      rw [Finset.mul_sum]
      simp_rw [hinner]
      rw [← Finset.mul_sum]
      have htriA := htri_gen i
      have hsum_a : ∑ a : Fin i, (2 * ((i : ℝ) - (a.val : ℝ)) + ((rStar - i : Nat) : ℝ) - 1) =
          (i : ℝ) * (rStar : ℝ) := by
        have hrew : ∀ a : Fin i,
            2 * ((i : ℝ) - (a.val : ℝ)) + ((rStar - i : Nat) : ℝ) - 1 =
              (2 * (i : ℝ) + ((rStar - i : Nat) : ℝ) - 1) - 2 * (a.val : ℝ) := by
          intro a; ring
        simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hsub : ((rStar - i : Nat) : ℝ) = (rStar : ℝ) - (i : ℝ) := by rw [Nat.cast_sub hi]
        rw [htriA, hsub]; ring
      rw [hsum_a]; unfold martingaleWeight; ring
    linarith
  have hle_double : (rStar : ℝ) * gTildeRef b rStar (Hex.GramSchmidt.Int.gramDet b rStar hrStar_le : ℝ) i (hi.trans hrStar_le) ≤
      (rStar : ℝ) * (lllLogSlope (99 / 100) * martingaleWeight rStar i) := by
    rw [hdouble]
    calc ∑ a : Fin i, ∑ c : Fin (rStar - i), (f ⟨a.val, by omega⟩ - f ⟨i + c.val, by omega⟩)
        ≤ ∑ a : Fin i, ∑ c : Fin (rStar - i), (((i + c.val) - a.val : Nat) : ℝ) * Real.log ((50 : ℝ) / 37) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => hpair a c
      _ = (∑ a : Fin i, ∑ c : Fin (rStar - i), (((i + c.val) - a.val : Nat) : ℝ)) * Real.log ((50 : ℝ) / 37) := by
          simp_rw [← Finset.sum_mul]
      _ = ((rStar : ℝ) * martingaleWeight rStar i / 2) * Real.log ((50 : ℝ) / 37) := by rw [hsum_idx]
      _ = (rStar : ℝ) * (lllLogSlope (99 / 100) * martingaleWeight rStar i) := by rw [hslope_eq]; ring
  exact le_of_mul_le_mul_left hle_double hrStar_pos

/-- Single Primal BKZ step inside escape prefix `[0..rStar)` (`stop = min (pos + β) rStar`). -/
structure EscStepRel {k : Nat} (rStar β pos : Nat) (hpos : pos + 1 < rStar) (hrStar : rStar ≤ k)
    (b0 b1 : Hex.Matrix Int k k) : Prop where
  ind : b1.independent
  lattice : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice b1 v ↔ Hex.Matrix.memLattice b0 v
  fullDet : Hex.GramSchmidt.Int.gramDet b1 k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl
  det_outside_le : ∀ r (hr : r ≤ k), (r ≤ pos ∨ min (pos + β) rStar ≤ r) →
    Hex.GramSchmidt.Int.gramDet b1 r hr ≤ Hex.GramSchmidt.Int.gramDet b0 r hr
  det_pos1_pow_le :
    (Hex.GramSchmidt.Int.gramDet b1 (pos + 1) (by omega) : ℝ) ^ (min (pos + β) rStar - pos) ≤
      (gammaBarRatCE96_99 (min (pos + β) rStar - pos) : ℝ) ^ (min (pos + β) rStar - pos) *
        (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) ^ (min (pos + β) rStar - pos - 1) *
        (Hex.GramSchmidt.Int.gramDet b0 (min (pos + β) rStar) (by omega) : ℝ)

theorem escStepRel_of_w3SubRel {k rStar β pos : Nat} {hpos : pos + 1 < rStar} {hrStar : rStar ≤ k}
    {hβ : 2 ≤ β} {och0 och1 lastCh : Bool} {b0 b1 : Hex.Matrix Int k k}
    (hrel : W3SubRel pos (min (pos + β) rStar) (by omega) (by omega) false false och0 och1 lastCh b0 b1)
    (hlat : ∀ v, Hex.Matrix.memLattice b1 v ↔ Hex.Matrix.memLattice b0 v)
    (hfull : Hex.GramSchmidt.Int.gramDet b1 k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl) :
    EscStepRel rStar β pos hpos hrStar b0 b1 where
  ind := hrel.ind
  lattice := hlat
  fullDet := hfull
  det_outside_le := fun r hr hout => (hrel.outside r hr hout).le
  det_pos1_pow_le := hrel.primal_svp rfl

inductive EscTourPrefixRel {k : Nat} (rStar β : Nat) (hrStar : rStar ≤ k) :
    (m : Nat) → m ≤ rStar - 1 → Hex.Matrix Int k k → Hex.Matrix Int k k → Prop
  | zero (b : Hex.Matrix Int k k) : EscTourPrefixRel rStar β hrStar 0 (Nat.zero_le _) b b
  | step {m : Nat} {hm : m + 1 ≤ rStar - 1} {b0 bm bnext : Hex.Matrix Int k k} :
      EscTourPrefixRel rStar β hrStar m (by omega) b0 bm →
      EscStepRel rStar β m (by omega) hrStar bm bnext →
      EscTourPrefixRel rStar β hrStar (m + 1) hm b0 bnext

def EscTourRel {k : Nat} (rStar β : Nat) (hrStar : rStar ≤ k) (b0 b1 : Hex.Matrix Int k k) : Prop :=
  EscTourPrefixRel rStar β hrStar (rStar - 1) le_rfl b0 b1

inductive EscToursFromRel {k : Nat} (rStar β : Nat) (hrStar : rStar ≤ k) :
    Hex.Matrix Int k k → Hex.Matrix Int k k → Nat → Prop
  | zero (b : Hex.Matrix Int k k) : EscToursFromRel rStar β hrStar b b 0
  | step {T : Nat} {b0 bprev bnext : Hex.Matrix Int k k} :
      EscToursFromRel rStar β hrStar b0 bprev T →
      EscTourRel rStar β hrStar bprev bnext →
      EscToursFromRel rStar β hrStar b0 bnext (T + 1)

theorem escTourPrefixRel_ind {k rStar β m : Nat} {hrStar : rStar ≤ k} {hm : m ≤ rStar - 1}
    {b0 b1 : Hex.Matrix Int k k} (h : EscTourPrefixRel rStar β hrStar m hm b0 b1)
    (hind : b0.independent) : b1.independent := by
  induction h with
  | zero _ => exact hind
  | step _ hs _ => exact hs.ind

theorem escTourPrefixRel_memLattice {k rStar β m : Nat} {hrStar : rStar ≤ k} {hm : m ≤ rStar - 1}
    {b0 b1 : Hex.Matrix Int k k} (h : EscTourPrefixRel rStar β hrStar m hm b0 b1) :
    ∀ v, Hex.Matrix.memLattice b1 v ↔ Hex.Matrix.memLattice b0 v := by
  induction h with
  | zero _ => intro _; exact Iff.rfl
  | step _ hs ih => intro v; exact (hs.lattice v).trans (ih v)

theorem escTourPrefixRel_fullDet {k rStar β m : Nat} {hrStar : rStar ≤ k} {hm : m ≤ rStar - 1}
    {b0 b1 : Hex.Matrix Int k k} (h : EscTourPrefixRel rStar β hrStar m hm b0 b1) :
    Hex.GramSchmidt.Int.gramDet b1 k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl := by
  induction h with
  | zero _ => rfl
  | step _ hs ih => exact hs.fullDet.trans ih

theorem escTourPrefixRel_det_rStar_le {k rStar β m : Nat} {hrStar : rStar ≤ k} {hm : m ≤ rStar - 1}
    {b0 b1 : Hex.Matrix Int k k} (h : EscTourPrefixRel rStar β hrStar m hm b0 b1) :
    Hex.GramSchmidt.Int.gramDet b1 rStar hrStar ≤ Hex.GramSchmidt.Int.gramDet b0 rStar hrStar := by
  induction h with
  | zero _ => exact le_rfl
  | step _ hs ih => exact (hs.det_outside_le rStar hrStar (Or.inr (Nat.min_le_right _ _))).trans ih

theorem escToursFromRel_ind {k rStar β T : Nat} {hrStar : rStar ≤ k}
    {b0 b1 : Hex.Matrix Int k k} (h : EscToursFromRel rStar β hrStar b0 b1 T)
    (hind : b0.independent) : b1.independent := by
  induction h with
  | zero _ => exact hind
  | step _ ht ih => exact escTourPrefixRel_ind ht (ih hind)

theorem escToursFromRel_memLattice {k rStar β T : Nat} {hrStar : rStar ≤ k}
    {b0 b1 : Hex.Matrix Int k k} (h : EscToursFromRel rStar β hrStar b0 b1 T) :
    ∀ v, Hex.Matrix.memLattice b1 v ↔ Hex.Matrix.memLattice b0 v := by
  induction h with
  | zero _ => intro _; exact Iff.rfl
  | step _ ht ih => intro v; exact (escTourPrefixRel_memLattice ht v).trans (ih v)

theorem escToursFromRel_fullDet {k rStar β T : Nat} {hrStar : rStar ≤ k}
    {b0 b1 : Hex.Matrix Int k k} (h : EscToursFromRel rStar β hrStar b0 b1 T) :
    Hex.GramSchmidt.Int.gramDet b1 k le_rfl = Hex.GramSchmidt.Int.gramDet b0 k le_rfl := by
  induction h with
  | zero _ => rfl
  | step _ ht ih => exact (escTourPrefixRel_fullDet ht).trans ih

theorem escToursFromRel_det_rStar_le {k rStar β T : Nat} {hrStar : rStar ≤ k}
    {b0 b1 : Hex.Matrix Int k k} (h : EscToursFromRel rStar β hrStar b0 b1 T) :
    Hex.GramSchmidt.Int.gramDet b1 rStar hrStar ≤ Hex.GramSchmidt.Int.gramDet b0 rStar hrStar := by
  induction h with
  | zero _ => exact le_rfl
  | step _ ht ih => exact (escTourPrefixRel_det_rStar_le ht).trans ih

private theorem escStepRel_gTildeRef_le {k rStar β pos : Nat} {hpos : pos + 1 < rStar}
    {hrStar : rStar ≤ k} {hβ : 2 ≤ β} (hβ96 : β ≤ 96) {Dref : ℝ}
    {b0 b1 : Hex.Matrix Int k k} (hstep : EscStepRel rStar β pos hpos hrStar b0 b1)
    (hind0 : b0.independent) :
    let stop := min (pos + β) rStar
    gTildeRef b1 rStar Dref (pos + 1) (by omega) ≤
      Real.log (gammaBarRatCE96_99 (stop - pos) : ℝ) +
        (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) * gTildeRef b0 rStar Dref pos (by omega) +
        (1 / ((stop - pos : Nat) : ℝ)) * gTildeRef b0 rStar Dref stop (by omega) := by
  intro stop
  have hs_ge2 : 2 ≤ stop - pos := by dsimp [stop]; omega
  have hs_le96 : stop - pos ≤ 96 := by dsimp [stop]; omega
  have hs_pos : (0 : ℝ) < ((stop - pos : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < stop - pos)
  have hr_pos : (0 : ℝ) < (rStar : ℝ) := by exact_mod_cast (by omega : 0 < rStar)
  have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b1 (pos + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b1 hstep.ind (pos + 1) (by omega)
  have hdp_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b0 hind0 pos (by omega)
  have hds_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b0 stop (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all b0 hind0 stop (by omega)
  have hgb_pos : (0 : ℝ) < (gammaBarRatCE96_99 (stop - pos) : ℝ) :=
    gammaBarRatCE96_99_pos_real (by omega) hs_le96
  have hlog := Real.log_le_log (pow_pos hd1_pos _) hstep.det_pos1_pow_le
  rw [Real.log_pow, Real.log_mul (mul_ne_zero (pow_ne_zero _ hgb_pos.ne') (pow_ne_zero _ hdp_pos.ne')) hds_pos.ne',
      Real.log_mul (pow_ne_zero _ hgb_pos.ne') (pow_ne_zero _ hdp_pos.ne'),
      Real.log_pow, Real.log_pow] at hlog
  have hdiv : Real.log (Hex.GramSchmidt.Int.gramDet b1 (pos + 1) (by omega) : ℝ) ≤
      Real.log (gammaBarRatCE96_99 (stop - pos) : ℝ) +
        (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) *
          Real.log (Hex.GramSchmidt.Int.gramDet b0 pos (by omega) : ℝ) +
        (1 / ((stop - pos : Nat) : ℝ)) *
          Real.log (Hex.GramSchmidt.Int.gramDet b0 stop (by omega) : ℝ) := by
    have := (le_div_iff₀' hs_pos).mpr hlog
    rw [add_div, add_div, mul_div_cancel_left₀ _ hs_pos.ne'] at this
    calc Real.log (Hex.GramSchmidt.Int.gramDet b1 (pos + 1) (by omega) : ℝ)
        ≤ _ := this
      _ = _ := by ring
  unfold gTildeRef
  have hcoeff : ((pos + 1 : Nat) : ℝ) / (rStar : ℝ) =
      (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) * ((pos : ℝ) / (rStar : ℝ)) +
      (1 / ((stop - pos : Nat) : ℝ)) * ((stop : ℝ) / (rStar : ℝ)) := by
    have h1 : ((stop - pos - 1 : Nat) : ℝ) = ((stop - pos : Nat) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((stop - pos : Nat) : ℝ) = (stop : ℝ) - (pos : ℝ) := by
      rw [Nat.cast_sub (by dsimp [stop]; omega)]
    rw [h1]
    field_simp [hs_pos.ne', hr_pos.ne']
    rw [h2]; push_cast; ring
  have hlin : -(((pos + 1 : Nat) : ℝ) / (rStar : ℝ)) * Real.log Dref =
      (((stop - pos - 1 : Nat) : ℝ) / ((stop - pos : Nat) : ℝ)) * (-((pos : ℝ) / (rStar : ℝ)) * Real.log Dref) +
      (1 / ((stop - pos : Nat) : ℝ)) * (-((stop : ℝ) / (rStar : ℝ)) * Real.log Dref) := by
    rw [hcoeff]; ring
  linarith

private theorem escTourRel_gs_step {k rStar β : Nat} {hrStar2 : 2 ≤ rStar} {hrStar : rStar ≤ k}
    {hβ : 2 ≤ β} (hβ96 : β ≤ 96) {Dref : ℝ}
    {b b' : Hex.Matrix Int k k}
    (htour : EscTourRel rStar β hrStar b b')
    (hind : b.independent)
    (hDref_ge : (Hex.GramSchmidt.Int.gramDet b rStar hrStar : ℝ) ≤ Dref)
    (c : ℝ) (hc : 0 ≤ c)
    (hinit : ∀ r (hr : r ≤ rStar),
      gTildeRef b rStar Dref r (hr.trans hrStar) ≤
        gBar gammaBarRatCE96_99 rStar β r + c * martingaleWeight rStar r) :
    ∀ r (hr : r ≤ rStar),
      gTildeRef b' rStar Dref r (hr.trans hrStar) ≤
        gBar gammaBarRatCE96_99 rStar β r +
          ((1 - 1 / (bkzNGS rStar β : ℝ)) * c) * martingaleWeight rStar r := by
  let c' : ℝ := (1 - 1 / (bkzNGS rStar β : ℝ)) * c
  have hgt_mono : ∀ {M₁ M₂ : Hex.Matrix Int k k}, M₂.independent →
      ∀ r (hr : r ≤ rStar),
      Hex.GramSchmidt.Int.gramDet M₂ r (hr.trans hrStar) ≤
        Hex.GramSchmidt.Int.gramDet M₁ r (hr.trans hrStar) →
      gTildeRef M₂ rStar Dref r (hr.trans hrStar) ≤
        gTildeRef M₁ rStar Dref r (hr.trans hrStar) := by
    intro M₁ M₂ hM₂ r hr hle
    unfold gTildeRef
    have hpos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet M₂ r (hr.trans hrStar) : ℝ) := by
      exact_mod_cast gramDet_pos_all M₂ hM₂ r (hr.trans hrStar)
    have hleR : (Hex.GramSchmidt.Int.gramDet M₂ r (hr.trans hrStar) : ℝ) ≤
        (Hex.GramSchmidt.Int.gramDet M₁ r (hr.trans hrStar) : ℝ) := by exact_mod_cast hle
    linarith [Real.log_le_log hpos hleR]
  have hpref : ∀ (m : Nat) (hm : m ≤ rStar - 1) (b0 bm : Hex.Matrix Int k k),
      EscTourPrefixRel rStar β hrStar m hm b0 bm → b0.independent →
      (∀ r (hr : r ≤ rStar), gTildeRef b0 rStar Dref r (hr.trans hrStar) ≤
        gBar gammaBarRatCE96_99 rStar β r + c * martingaleWeight rStar r) →
      (∀ r (hr : r ≤ rStar), r ≤ m →
        gTildeRef bm rStar Dref r (hr.trans hrStar) ≤
          gBar gammaBarRatCE96_99 rStar β r + c' * martingaleWeight rStar r) ∧
      (∀ r (hr : r ≤ rStar), min (m + β) rStar ≤ r →
        Hex.GramSchmidt.Int.gramDet bm r (hr.trans hrStar) ≤
          Hex.GramSchmidt.Int.gramDet b0 r (hr.trans hrStar)) := by
    intro m hm b0 bm hp
    induction hp with
    | zero b0 =>
      intro _ _
      refine ⟨fun r hr hr0 => ?_, fun _ _ _ => le_rfl⟩
      have h0 : r = 0 := by omega
      subst h0
      simp [gTildeRef, Hex.GramSchmidt.Int.gramDet_zero, gBar, martingaleWeight]
    | @step m' hm' b0 bm' bnext hprev hstep ih =>
      intro hind0 hinit0
      have ⟨ih_lo, ih_hi⟩ := ih hind0 hinit0
      have hind_m' := escTourPrefixRel_ind hprev hind0
      refine ⟨fun r hr hrm => ?_, fun r hr hmin => ?_⟩
      · by_cases hlt : r ≤ m'
        · exact (hgt_mono hstep.ind r hr (hstep.det_outside_le r (hr.trans hrStar) (Or.inl hlt))).trans (ih_lo r hr hlt)
        · have hr_eq : r = m' + 1 := by omega
          subst hr_eq
          let stop := min (m' + β) rStar
          let s : Nat := blockLen rStar β (m' + 1)
          have hstop_eq' : m' + blockLen rStar β (m' + 1) = stop := by dsimp [stop, blockLen]; omega
          have hs_eq : stop - m' = s := by dsimp [stop, s, blockLen]
          have hs_pos : 0 < s := by dsimp [s, blockLen]; omega
          have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
          have hw1_nn : (0 : ℝ) ≤ 1 - 1 / (s : ℝ) := by
            have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
            have : 1 / (s : ℝ) ≤ 1 := (div_le_one hs_posR).mpr h1
            linarith
          have hw2_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
          have hleft := ih_lo m' (by omega) le_rfl
          have hright : gTildeRef bm' rStar Dref stop (by dsimp [stop]; omega) ≤
              gBar gammaBarRatCE96_99 rStar β stop + c * martingaleWeight rStar stop :=
            (hgt_mono hind_m' stop (Nat.min_le_right _ _)
              (ih_hi stop (Nat.min_le_right _ _) le_rfl)).trans (hinit0 stop (Nat.min_le_right _ _))
          have hstep_gt := escStepRel_gTildeRef_le (hβ := hβ) hβ96 (Dref := Dref) hstep hind_m'
          have hfrac_eq : (((stop - m' - 1 : Nat) : ℝ) / ((stop - m' : Nat) : ℝ)) = 1 - 1 / (s : ℝ) := by
            rw [hs_eq]
            have hsub : ((s - 1 : Nat) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs_pos]; simp
            rw [hsub]; field_simp [hs_posR.ne']
          have hstep_gt' : gTildeRef bnext rStar Dref (m' + 1) (hr.trans hrStar) ≤
              Real.log (gammaBarRatCE96_99 s : ℝ) +
                (1 - 1 / (s : ℝ)) * gTildeRef bm' rStar Dref m' (by omega) +
                (1 / (s : ℝ)) * gTildeRef bm' rStar Dref stop (by dsimp [stop]; omega) := by
            dsimp only at hstep_gt
            rw [hfrac_eq, hs_eq] at hstep_gt
            exact hstep_gt
          have hsup' : Real.log (gammaBarRatCE96_99 s : ℝ) +
              (1 - 1 / (s : ℝ)) * gBar gammaBarRatCE96_99 rStar β m' +
              (1 / (s : ℝ)) * gBar gammaBarRatCE96_99 rStar β stop ≤
              gBar gammaBarRatCE96_99 rStar β (m' + 1) := by
            have h := gBar_supersolution gammaBarRatCE96_99 (k := rStar) (β := β) (i := m' + 1) hβ (Nat.succ_pos m') (by omega)
            simp only [Nat.add_sub_cancel, hstop_eq'] at h
            exact h
          have hmart' : (1 - 1 / (s : ℝ)) * (1 - 1 / (bkzNGS rStar β : ℝ)) * martingaleWeight rStar m' +
              (1 / (s : ℝ)) * martingaleWeight rStar stop ≤
              (1 - 1 / (bkzNGS rStar β : ℝ)) * martingaleWeight rStar (m' + 1) := by
            have h := martingaleWeight_gs_step_le (k := rStar) (β := β) (i := m' + 1) hβ (Nat.succ_pos m') (by omega)
            simp only [Nat.add_sub_cancel, hstop_eq'] at h
            exact h
          have h1 := mul_le_mul_of_nonneg_left hleft hw1_nn
          have h2 := mul_le_mul_of_nonneg_left hright hw2_nn
          have hcm := mul_le_mul_of_nonneg_left hmart' hc
          dsimp only [c'] at h1 ⊢
          nlinarith
      · have hmin_prev : min (m' + β) rStar ≤ r := le_trans (by omega) hmin
        exact (hstep.det_outside_le r (hr.trans hrStar) (Or.inr hmin_prev)).trans (ih_hi r hr hmin_prev)
  have ⟨hlo, _⟩ := hpref (rStar - 1) le_rfl b b' htour hind hinit
  intro r hr
  by_cases hlt : r ≤ rStar - 1
  · exact hlo r hr hlt
  · have hr_eq : r = rStar := by omega
    subst hr_eq
    have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hD_le : (Hex.GramSchmidt.Int.gramDet b' r hrStar : ℝ) ≤ Dref :=
      le_trans (by exact_mod_cast escTourPrefixRel_det_rStar_le htour) hDref_ge
    have hD'_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet b' r hrStar : ℝ) := by
      exact_mod_cast gramDet_pos_all b' (escTourPrefixRel_ind htour hind) r hrStar
    have hlog_le : Real.log (Hex.GramSchmidt.Int.gramDet b' r hrStar : ℝ) ≤ Real.log Dref :=
      Real.log_le_log hD'_pos hD_le
    simp only [gTildeRef, gBar, martingaleWeight, div_self hrne, one_mul, lt_self_iff_false, ↓reduceIte,
      Nat.sub_self, Nat.cast_zero, mul_zero]
    linarith

private theorem escToursFromRel_inv_gs {k rStar β T : Nat} {hrStar2 : 2 ≤ rStar} {hrStar : rStar ≤ k}
    {hβ : 2 ≤ β} (hβ96 : β ≤ 96) {Dref : ℝ}
    {b0 bT : Hex.Matrix Int k k}
    (hrun : EscToursFromRel rStar β hrStar b0 bT T)
    (hind : b0.independent)
    (hDref_ge : (Hex.GramSchmidt.Int.gramDet b0 rStar hrStar : ℝ) ≤ Dref)
    (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hinit : ∀ r (hr : r ≤ rStar),
      gTildeRef b0 rStar Dref r (hr.trans hrStar) ≤
        gBar gammaBarRatCE96_99 rStar β r + c0 * martingaleWeight rStar r) :
    ∀ r (hr : r ≤ rStar),
      gTildeRef bT rStar Dref r (hr.trans hrStar) ≤
        gBar gammaBarRatCE96_99 rStar β r +
          ((1 - 1 / (bkzNGS rStar β : ℝ)) ^ T * c0) * martingaleWeight rStar r := by
  induction hrun with
  | zero _ => simpa using hinit
  | @step T b0 bPrev bNext hprev htour ih =>
    have hindT := escToursFromRel_ind hprev hind
    have hDprev : (Hex.GramSchmidt.Int.gramDet bPrev rStar hrStar : ℝ) ≤ Dref :=
      le_trans (by exact_mod_cast escToursFromRel_det_rStar_le hprev) hDref_ge
    have hcf_nn : 0 ≤ 1 - 1 / (bkzNGS rStar β : ℝ) := gsContractionFactor_nonneg rStar β
    have hcT_nn : 0 ≤ (1 - 1 / (bkzNGS rStar β : ℝ)) ^ T * c0 := mul_nonneg (pow_nonneg hcf_nn T) hc0
    have hstep := escTourRel_gs_step (hrStar2 := hrStar2) (hβ := hβ) hβ96 htour hindT hDprev _ hcT_nn (ih hind hDref_ge hinit)
    intro r hr
    have h1 := hstep r hr
    rw [pow_succ']
    linarith

private theorem escTourRel_small {k rStar β : Nat} {hrStar2 : 2 ≤ rStar} {hrStar : rStar ≤ k}
    {_hβ : 2 ≤ β} (_hβ96 : β ≤ 96) (hrβ : rStar ≤ β)
    {b0 b1 : Hex.Matrix Int k k}
    (htour : EscTourRel rStar β hrStar b0 b1) :
    (Hex.GramSchmidt.Int.gramDet b1 1 (by omega) : ℝ) ^ rStar ≤
      (gammaBarRatCE96_99 rStar : ℝ) ^ rStar * (Hex.GramSchmidt.Int.gramDet b0 rStar hrStar : ℝ) := by
  have haux : ∀ (m : Nat) (hm : m ≤ rStar - 1) (hm1 : 1 ≤ m) (b0 bm : Hex.Matrix Int k k),
      EscTourPrefixRel rStar β hrStar m hm b0 bm →
      (Hex.GramSchmidt.Int.gramDet bm 1 (by omega) : ℝ) ^ rStar ≤
        (gammaBarRatCE96_99 rStar : ℝ) ^ rStar * (Hex.GramSchmidt.Int.gramDet b0 rStar hrStar : ℝ) := by
    intro m hm hm1 b0 bm hp
    induction hp with
    | zero _ => omega
    | @step m' hm' b0 bm' bnext hprev hstep ih =>
      by_cases hm0 : m' = 0
      · subst hm0
        cases hprev
        have hmin : min (0 + β) rStar = rStar := Nat.min_eq_right (by omega)
        have h0 := hstep.det_pos1_pow_le
        simp only [hmin, Nat.sub_zero, Hex.GramSchmidt.Int.gramDet_zero, Nat.cast_one, one_pow, mul_one] at h0
        exact h0
      · have hih := ih (by omega)
        have hle := hstep.det_outside_le 1 (by omega) (Or.inl (by omega))
        have hleR : (Hex.GramSchmidt.Int.gramDet bnext 1 (by omega) : ℝ) ≤
            (Hex.GramSchmidt.Int.gramDet bm' 1 (by omega) : ℝ) := by exact_mod_cast hle
        exact le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hleR rStar) hih
  exact haux (rStar - 1) le_rfl (by omega) b0 b1 htour

/-- **Bridge from `ESC_SCAN` Integer Inequality to `D_esc[r*]^{1/r*}` vs `D_esc[k]^{1/k}`**:
handles BOTH `r* = 1` (immediate exit!) and `2 ≤ r* < k` (after `EscToursFromRel`)! -/
theorem esc_scan_to_hermiteShortVector {k rStar β₁ β₂ T₁ T₂ escA escB escT2Log2 gammaNum gammaDen : Nat}
    (hk1 : 1 ≤ k) (hr1 : 1 ≤ rStar) (hrk : rStar < k)
    (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂) (hβ12 : β₁ ≤ β₂) (hβ96 : β₂ ≤ 96)
    (hmu_anti : muBeta gammaBarRatCE96_99 β₂ ≤ muBeta gammaBarRatCE96_99 β₁)
    (hT₂ : 1 ≤ T₂) (hgammaDen : 0 < gammaDen) (hgammaNum : 0 < gammaNum)
    (basis : Basis k) (hdet : basis.det ≠ 0)
    (bEsc bFinal : Hex.Matrix Int k k)
    (hindEsc : bEsc.independent) (hlllEsc : Hex.isLLLReduced bEsc (99 / 100) (1 / 2))
    (hlatEsc : ∀ v, Hex.Matrix.memLattice bEsc v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hfullEsc : Hex.GramSchmidt.Int.gramDet bEsc k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    -- `ESC_SCAN` integer check passed at `rStar`:
    (Lr Lk : Nat)
    (hLr_lo : (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) / Real.log 2) - 2 < (Lr : ℝ))
    (hLk_hi : (Lk : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc k le_rfl : ℝ) / Real.log 2))
    (hScan : Lr * k + (escA + escB * rStar) * rStar * k < Lk * rStar + escT2Log2 * rStar * k)
    -- Certified numeric bounds on `escA, escB, escT2Log2`:
    (hEscLin : 2 * Real.log (progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) rStar β₁ T₁ β₂ T₂) ≤
      (((escA + escB * rStar : Nat) : ℝ) - 2) / (65536 : ℝ) * Real.log 2)
    (hEscT : ((escT2Log2 : ℝ) / (65536 : ℝ)) * Real.log 2 ≤ 2 * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ)))
    -- Either `r* = 1 ∧ bFinal = bEsc`, OR `2 ≤ r*` and progressive escape tours ran on `[0..r*)`:
    (hFinal : (rStar = 1 ∧ bFinal = bEsc) ∨
      (2 ≤ rStar ∧ ∃ bMid,
        EscToursFromRel rStar β₁ (by omega) bEsc bMid T₁ ∧
        EscToursFromRel rStar β₂ (by omega) bMid bFinal T₂)) :
    HermiteShortVector gammaNum gammaDen basis (fun i => (bFinal.row ⟨0, hk1⟩)[i]) := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hr_pos : (0 : ℝ) < (rStar : ℝ) := by exact_mod_cast hr1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hDr_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bEsc hindEsc rStar (by omega)
  have hDk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bEsc k le_rfl : ℝ) := by
    exact_mod_cast gramDet_pos_all bEsc hindEsc k le_rfl
  have hT_pos : (0 : ℝ) < (gammaNum : ℝ) / (gammaDen : ℝ) := by positivity
  -- Step 1: Extract real log inequality from `hScan`:
  -- `2 * log(progBkzHermiteBound rStar) + (1/r*) * log(D_esc[r*]) ≤ (1/k) * log(D_esc[k]) + 2 * log(gammaNum/gammaDen)`
  have hScanR : (Lr : ℝ) * (k : ℝ) + ((escA + escB * rStar : Nat) : ℝ) * (rStar : ℝ) * (k : ℝ) <
      (Lk : ℝ) * (rStar : ℝ) + (escT2Log2 : ℝ) * (rStar : ℝ) * (k : ℝ) := by
    exact_mod_cast hScan
  have hL_real : ((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) / Real.log 2) - 2) * (k : ℝ) +
      ((escA + escB * rStar : Nat) : ℝ) * (rStar : ℝ) * (k : ℝ) <
      (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc k le_rfl : ℝ) / Real.log 2) * (rStar : ℝ) +
      (escT2Log2 : ℝ) * (rStar : ℝ) * (k : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hLr_lo hk_pos
    have h2 := mul_le_mul_of_nonneg_right hLk_hi hr_pos.le
    linarith
  have h2_div : (2 : ℝ) / (rStar : ℝ) ≤ 2 := by
    have : (1 : ℝ) ≤ (rStar : ℝ) := by exact_mod_cast hr1
    rw [div_le_iff₀ hr_pos]; linarith
  have hlog_master :
      2 * Real.log (progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) rStar β₁ T₁ β₂ T₂) +
        (1 / (rStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) ≤
      (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bEsc k le_rfl : ℝ) +
        2 * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ)) := by
    have hrk_pos : (0 : ℝ) < (65536 : ℝ) * (rStar : ℝ) * (k : ℝ) := by positivity
    have hdiv := div_lt_div_of_pos_right hL_real hrk_pos
    have hmul := mul_lt_mul_of_pos_right hdiv hln2
    have hlhs : (((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) / Real.log 2) - 2) * (k : ℝ) +
        ((escA + escB * rStar : Nat) : ℝ) * (rStar : ℝ) * (k : ℝ)) / ((65536 : ℝ) * (rStar : ℝ) * (k : ℝ)) * Real.log 2 =
        (1 / (rStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) +
        ((((escA + escB * rStar : Nat) : ℝ) - 2 / (rStar : ℝ)) / (65536 : ℝ)) * Real.log 2 := by
      field_simp [hln2.ne', hr_pos.ne', hk_pos.ne']; ring
    have hrhs : ((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bEsc k le_rfl : ℝ) / Real.log 2) * (rStar : ℝ) +
        (escT2Log2 : ℝ) * (rStar : ℝ) * (k : ℝ)) / ((65536 : ℝ) * (rStar : ℝ) * (k : ℝ)) * Real.log 2 =
        (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bEsc k le_rfl : ℝ) +
        ((escT2Log2 : ℝ) / (65536 : ℝ)) * Real.log 2 := by
      field_simp [hln2.ne', hr_pos.ne', hk_pos.ne']
    rw [hlhs, hrhs] at hmul
    have hsub_le : ((((escA + escB * rStar : Nat) : ℝ) - 2) / (65536 : ℝ)) * Real.log 2 ≤
        ((((escA + escB * rStar : Nat) : ℝ) - 2 / (rStar : ℝ)) / (65536 : ℝ)) * Real.log 2 := by
      have : ((escA + escB * rStar : Nat) : ℝ) - 2 ≤ ((escA + escB * rStar : Nat) : ℝ) - 2 / (rStar : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right this (by norm_num)) hln2.le
    linarith
  -- Helper to conclude `HermiteShortVector` from `log(D_final[1]) ≤ 2*log(progBkz) + (1/r*)*log(D_esc[r*])`
  have hconclude : ∀ (hindF : bFinal.independent)
      (hlatF : ∀ v, Hex.Matrix.memLattice bFinal v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
      (hfullF : Hex.GramSchmidt.Int.gramDet bFinal k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl),
      Real.log (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ) ≤
        2 * Real.log (progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) rStar β₁ T₁ β₂ T₂) +
          (1 / (rStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bFinal.row ⟨0, hk1⟩)[i]) := by
    intro hindF hlatF hfullF hlog_d1
    have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ) := by
      exact_mod_cast gramDet_pos_all bFinal hindF 1 hk1
    have hDkF_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bFinal k le_rfl : ℝ) := by
      exact_mod_cast gramDet_pos_all bFinal hindF k le_rfl
    have hDk_eq : Hex.GramSchmidt.Int.gramDet bFinal k le_rfl = Hex.GramSchmidt.Int.gramDet bEsc k le_rfl :=
      hfullF.trans hfullEsc.symm
    have hlog_le : Real.log (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ) ≤
        2 * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ)) +
        (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bFinal k le_rfl : ℝ) := by
      rw [hDk_eq]; linarith
    have hd1_le : (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 *
          (Hex.GramSchmidt.Int.gramDet bFinal k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      calc (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ)
          = Real.exp (Real.log (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ)) := (Real.exp_log hd1_pos).symm
        _ ≤ Real.exp (2 * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ)) +
              (1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bFinal k le_rfl : ℝ)) :=
            Real.exp_le_exp.mpr hlog_le
        _ = Real.exp (2 * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ))) *
              Real.exp ((1 / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bFinal k le_rfl : ℝ)) :=
            Real.exp_add _ _
        _ = ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 *
              (Hex.GramSchmidt.Int.gramDet bFinal k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
            rw [Real.rpow_def_of_pos hDkF_pos, mul_comm (Real.log _),
                show (2 : ℝ) * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ)) =
                  ((2 : Nat) : ℝ) * Real.log ((gammaNum : ℝ) / (gammaDen : ℝ)) by norm_num,
                Real.exp_nat_mul, Real.exp_log hT_pos]
    refine ⟨bkzFirst_nonzero bFinal hk1 hindF, ?_, ?_⟩
    · apply bkzMemLattice_to_input basis
      rw [← hlatF]
      exact Hex.Matrix.row_memLattice bFinal ⟨0, hk1⟩
    · exact hermiteLengthBound_of_gramDet_one_le hk1 basis bFinal hindF hfullF hT_pos.le hd1_le le_rfl
  -- Step 2: Case split `r* = 1` vs `2 ≤ r*`
  rcases hFinal with ⟨hr_eq, rfl⟩ | ⟨hr2, bMid, hrun1, hrun2⟩
  · subst hr_eq
    apply hconclude hindEsc hlatEsc hfullEsc
    simp [progBkzHermiteBound]
  · have hindMid := escToursFromRel_ind hrun1 hindEsc
    have hindF := escToursFromRel_ind hrun2 hindMid
    have hlatF : ∀ v, Hex.Matrix.memLattice bFinal v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v :=
      fun v => (escToursFromRel_memLattice hrun2 v).trans ((escToursFromRel_memLattice hrun1 v).trans (hlatEsc v))
    have hfullF : Hex.GramSchmidt.Int.gramDet bFinal k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl :=
      (escToursFromRel_fullDet hrun2).trans ((escToursFromRel_fullDet hrun1).trans hfullEsc)
    apply hconclude hindF hlatF hfullF
    have hd1_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ) := by
      exact_mod_cast gramDet_pos_all bFinal hindF 1 hk1
    have hr1_ne : rStar ≠ 1 := by omega
    by_cases hrβ : rStar ≤ β₂
    · have hpow_out :
          (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ) ^ rStar ≤
            (gammaBarRatCE96_99 rStar : ℝ) ^ rStar * (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) := by
        cases hrun2 with
        | zero _ => omega
        | @step T2' _ bPrev _ hprev2 htour2 =>
          have h1 := escTourRel_small (hrStar2 := hr2) (_hβ := hβ₂) hβ96 hrβ htour2
          have hDprev_le : (Hex.GramSchmidt.Int.gramDet bPrev rStar (by omega) : ℝ) ≤
              (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ) := by
            exact_mod_cast (escToursFromRel_det_rStar_le hprev2).trans (escToursFromRel_det_rStar_le hrun1)
          have hgb_nn : (0 : ℝ) ≤ (gammaBarRatCE96_99 rStar : ℝ) :=
            (gammaBarRatCE96_99_pos_real (by omega) (hrβ.trans hβ96)).le
          exact h1.trans (mul_le_mul_of_nonneg_left hDprev_le (pow_nonneg hgb_nn rStar))
      have hgb_pos : (0 : ℝ) < (gammaBarRatCE96_99 rStar : ℝ) :=
        gammaBarRatCE96_99_pos_real (by omega) (hrβ.trans hβ96)
      have hlog := Real.log_le_log (pow_pos hd1_pos rStar) hpow_out
      rw [Real.log_pow, Real.log_mul (pow_ne_zero rStar hgb_pos.ne') hDr_pos.ne', Real.log_pow] at hlog
      have hdiv := (le_div_iff₀' hr_pos).mpr hlog
      rw [add_div, mul_div_cancel_left₀ _ hr_pos.ne'] at hdiv
      have hpb : progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) rStar β₁ T₁ β₂ T₂ =
          Real.sqrt (gammaBarRatCE96_99 rStar : ℝ) := by
        simp [progBkzHermiteBound, hr1_ne, hrβ]
      rw [hpb, Real.log_sqrt hgb_pos.le, one_div_mul_eq_div]
      linarith
    · set Dref : ℝ := (Hex.GramSchmidt.Int.gramDet bEsc rStar (by omega) : ℝ)
      have hgb_beta1 : (1 : ℝ) ≤ (gammaBarRatCE96_99 β₁ : ℝ) := by
        exact_mod_cast gammaBarRatCE96_99_ge_one (by omega) (hβ12.trans hβ96)
      have hgb_beta2 : (1 : ℝ) ≤ (gammaBarRatCE96_99 β₂ : ℝ) := by
        exact_mod_cast gammaBarRatCE96_99_ge_one (by omega) hβ96
      have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
      have hgBar1 : gBar gammaBarRatCE96_99 rStar β₂ 1 =
          ((rStar : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ + dBeta gammaBarRatCE96_99 β₂ / (rStar : ℝ) := by
        unfold gBar martingaleWeight
        rw [ite_eq_left (by omega : 1 < rStar), Nat.cast_sub hr1]; push_cast; ring
      have hw1 : martingaleWeight rStar 1 = (rStar : ℝ) - 1 := by
        unfold martingaleWeight; rw [Nat.cast_sub hr1]; push_cast; ring
      have hgt1_eq : gTildeRef bFinal rStar Dref 1 hk1 =
          Real.log (Hex.GramSchmidt.Int.gramDet bFinal 1 hk1 : ℝ) - (1 / (rStar : ℝ)) * Real.log Dref := by
        unfold gTildeRef; simp
      by_cases hT1_0 : T₁ = 0
      · subst hT1_0
        cases hrun1
        have hinit2 : ∀ r (hr : r ≤ rStar),
            gTildeRef bEsc rStar Dref r (hr.trans (by omega)) ≤
              gBar gammaBarRatCE96_99 rStar β₂ r + lllLogSlope (99 / 100) * martingaleWeight rStar r := by
          intro r hr
          have hlll := initial_lll_defect_bound_prefix bEsc hr1 (by omega) hindEsc hlllEsc r hr
          have hgb_nn := gBar_nonneg (gammaBarRat := gammaBarRatCE96_99) (k := rStar) hβ₂ hgb_beta2 r
          linarith
        have hinv2 := escToursFromRel_inv_gs (hrStar2 := hr2) (hβ := hβ₂) hβ96 hrun2 hindEsc le_rfl _ hslope_nn hinit2 1 hr1
        rw [hgBar1, hw1] at hinv2
        have hpb : progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) rStar β₁ 0 β₂ T₂ =
            Real.exp ((((rStar : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ +
              dBeta gammaBarRatCE96_99 β₂ / (rStar : ℝ) +
              ((rStar : ℝ) - 1) * (1 - 1 / (bkzNGS rStar β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)) / 2) := by
          simp [progBkzHermiteBound, hr1_ne, hrβ]
        rw [hpb, Real.log_exp]
        linarith
      · have hinit1 : ∀ r (hr : r ≤ rStar),
            gTildeRef bEsc rStar Dref r (hr.trans (by omega)) ≤
              gBar gammaBarRatCE96_99 rStar β₁ r + lllLogSlope (99 / 100) * martingaleWeight rStar r := by
          intro r hr
          have hlll := initial_lll_defect_bound_prefix bEsc hr1 (by omega) hindEsc hlllEsc r hr
          have hgb_nn := gBar_nonneg (gammaBarRat := gammaBarRatCE96_99) (k := rStar) hβ₁ hgb_beta1 r
          linarith
        have hinv1 := escToursFromRel_inv_gs (hrStar2 := hr2) (hβ := hβ₁) (hβ12.trans hβ96) hrun1 hindEsc le_rfl _ hslope_nn hinit1
        have hd_mono := dBeta_mono_of_mu_anti gammaBarRatCE96_99 hβ12 hmu_anti
        let c2_init : ℝ := (1 - 1 / (bkzNGS rStar β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
          (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂)
        have hc2_nn : 0 ≤ c2_init := by
          dsimp only [c2_init]
          have h1 : 0 ≤ (1 - 1 / (bkzNGS rStar β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) :=
            mul_nonneg (pow_nonneg (gsContractionFactor_nonneg rStar β₁) T₁) hslope_nn
          linarith
        have hinit2 : ∀ r (hr : r ≤ rStar),
            gTildeRef bMid rStar Dref r (hr.trans (by omega)) ≤
              gBar gammaBarRatCE96_99 rStar β₂ r + c2_init * martingaleWeight rStar r := by
          intro r hr
          have h1 := hinv1 r hr
          have hg_diff : gBar gammaBarRatCE96_99 rStar β₁ r ≤ gBar gammaBarRatCE96_99 rStar β₂ r +
              (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂) * martingaleWeight rStar r := by
            unfold gBar
            split_ifs
            · have hfrac : (0 : ℝ) ≤ (r : ℝ) / (rStar : ℝ) := by positivity
              nlinarith
            · rw [show r = rStar by omega, martingaleWeight_full]; linarith
          dsimp only [c2_init]; linarith
        have hDmid : (Hex.GramSchmidt.Int.gramDet bMid rStar (by omega) : ℝ) ≤ Dref := by
          dsimp only [Dref]; exact_mod_cast escToursFromRel_det_rStar_le hrun1
        have hinv2 := escToursFromRel_inv_gs (hrStar2 := hr2) (hβ := hβ₂) hβ96 hrun2 hindMid hDmid c2_init hc2_nn hinit2 1 hr1
        rw [hgBar1, hw1] at hinv2
        have hpb : progBkzHermiteBound gammaBarRatCE96_99 (99 / 100) rStar β₁ T₁ β₂ T₂ =
            Real.exp ((((rStar : ℝ) - 1) * muBeta gammaBarRatCE96_99 β₂ +
              dBeta gammaBarRatCE96_99 β₂ / (rStar : ℝ) +
              ((rStar : ℝ) - 1) * (1 - 1 / (bkzNGS rStar β₂ : ℝ)) ^ T₂ * c2_init) / 2) := by
          simp [progBkzHermiteBound, hr1_ne, hrβ, hT1_0, c2_init]
        rw [hpb, Real.log_exp]
        linarith

/-! ## Section 5: Tight Preconditioner-Aware Weighted Pigeonhole (`w4_escape_exists_rStar_tight`) -/

/-- Decay coefficient after two-stage progressive BKZ (`T₁` of `β₁`, `T₂` of `β₂`) from LLL. -/
noncomputable def progBkzInitDecay (k β₁ T₁ β₂ T₂ : Nat) : ℝ :=
  if T₁ = 0 then
    (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ * lllLogSlope (99 / 100)
  else
    (1 - 1 / (bkzNGS k β₂ : ℝ)) ^ T₂ *
      ((1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
        (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂))

/-- Full `gTilde` upper bound at cut `r ∈ [0, k]` after two-stage progressive BKZ (`T₁` of `β₁`, `T₂` of `β₂`). -/
noncomputable def progBkzGBarBound (k β₁ T₁ β₂ T₂ r : Nat) : ℝ :=
  gBar gammaBarRatCE96_99 k β₂ r + progBkzInitDecay k β₁ T₁ β₂ T₂ * martingaleWeight k r

/-- Per-cut real drop capacity at cut `r ∈ [1, k)` under parabolic cancellation (`mu(β_pre) = escB`). -/
noncomputable def w4EscCutCap (k β₁ T₁ β₂ T₂ escA escB escT2Log2 r : Nat) : ℝ :=
  progBkzGBarBound k β₁ T₁ β₂ T₂ r +
    ((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) * Real.log 2

private theorem escStepRel_of_genBkzStepRelW3 {k β pos : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hpos : pos + 1 < k} {b0 b1 : Hex.Matrix Int k k}
    (h : GenBkzStepRelW3 hk hβ pos hpos b0 b1) :
    EscStepRel k β pos hpos le_rfl b0 b1 where
  ind := h.ind
  lattice := h.lattice
  fullDet := h.fullDet
  det_outside_le := h.det_outside_le
  det_pos1_pow_le := h.det_pos1_pow_le

private theorem escTourPrefixRel_of_genBkzTourPrefixRelW3 {k β m : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {hm : m ≤ k - 1} {b0 b1 : Hex.Matrix Int k k}
    (h : GenBkzTourPrefixRelW3 hk hβ m hm b0 b1) :
    EscTourPrefixRel k β le_rfl m hm b0 b1 := by
  induction h with
  | zero b => exact EscTourPrefixRel.zero b
  | succ _ _ hs ih => exact EscTourPrefixRel.step ih (escStepRel_of_genBkzStepRelW3 hs)

private theorem escToursFromRel_of_genBkzToursFromRelW3 {k β T : Nat} {hk : 1 ≤ k} {hβ : 2 ≤ β}
    {b0 b1 : Hex.Matrix Int k k}
    (h : GenBkzToursFromRelW3 hk hβ b0 b1 T) :
    EscToursFromRel k β le_rfl b0 b1 T := by
  induction h with
  | zero b => exact EscToursFromRel.zero b
  | step _ ht ih => exact EscToursFromRel.step ih (escTourPrefixRel_of_genBkzTourPrefixRelW3 ht)

/-- Bounds `gTilde bOut r` at EVERY cut `r ∈ [0, k]` directly from `ProgGenBkzRunRelW3`! -/
theorem progGenBkzRunRelW3_gTilde_le {k β₁ β₂ T₁ T₂ : Nat}
    (hk2 : 2 ≤ k) (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂) (hβ12 : β₁ ≤ β₂) (hβ96 : β₂ ≤ 96)
    (hmu_anti : muBeta gammaBarRatCE96_99 β₂ ≤ muBeta gammaBarRatCE96_99 β₁)
    {bSrc bOut : Hex.Matrix Int k k} (hindSrc : bSrc.independent)
    (hprog : ProgGenBkzRunRelW3 (by omega) hβ₁ hβ₂ bSrc bOut T₁ T₂) :
    ∀ r (hr : r ≤ k), gTilde bOut r hr ≤ progBkzGBarBound k β₁ T₁ β₂ T₂ r := by
  obtain ⟨bInit, bMid, hbInit_eq, hrun1, hrun2⟩ := hprog
  have hindInit : bInit.independent := by
    rw [hbInit_eq]; exact Hex.lllNative_independent _ (99 / 100) (by norm_num) (by norm_num) (by omega) hindSrc
  have hredInit : Hex.isLLLReduced bInit (99 / 100) (1 / 2) := by
    rw [hbInit_eq]; exact Hex.lllNative_isLLLReduced _ (99 / 100) (by norm_num) (by norm_num) (by omega) hindSrc
  have he1 := escToursFromRel_of_genBkzToursFromRelW3 hrun1
  have he2 := escToursFromRel_of_genBkzToursFromRelW3 hrun2
  have hindMid : bMid.independent := escToursFromRel_ind he1 hindInit
  have hfullMid : Hex.GramSchmidt.Int.gramDet bMid k le_rfl = Hex.GramSchmidt.Int.gramDet bInit k le_rfl :=
    escToursFromRel_fullDet he1
  have hfullOut : Hex.GramSchmidt.Int.gramDet bOut k le_rfl = Hex.GramSchmidt.Int.gramDet bInit k le_rfl :=
    (escToursFromRel_fullDet he2).trans hfullMid
  set Dref : ℝ := (Hex.GramSchmidt.Int.gramDet bInit k le_rfl : ℝ)
  have hgb_beta1 : (1 : ℝ) ≤ (gammaBarRatCE96_99 β₁ : ℝ) := by
    exact_mod_cast gammaBarRatCE96_99_ge_one (by omega) (hβ12.trans hβ96)
  have hgb_beta2 : (1 : ℝ) ≤ (gammaBarRatCE96_99 β₂ : ℝ) := by
    exact_mod_cast gammaBarRatCE96_99_ge_one (by omega) hβ96
  have hslope_nn : (0 : ℝ) ≤ lllLogSlope (99 / 100) := lllLogSlope_nonneg (by norm_num) (by norm_num)
  have hgt_eq : ∀ r (hr : r ≤ k), gTilde bOut r hr = gTildeRef bOut k Dref r hr := by
    intro r hr; unfold gTilde gTildeRef; rw [hfullOut]
  intro r hr
  rw [hgt_eq r hr]
  unfold progBkzGBarBound progBkzInitDecay
  by_cases hT1_0 : T₁ = 0
  · subst hT1_0
    cases he1
    have hinit2 : ∀ j (hj : j ≤ k),
        gTildeRef bInit k Dref j hj ≤
          gBar gammaBarRatCE96_99 k β₂ j + lllLogSlope (99 / 100) * martingaleWeight k j := by
      intro j hj
      have hlll := initial_lll_defect_bound_prefix bInit (by omega) le_rfl hindInit hredInit j hj
      have hgb_nn := gBar_nonneg (gammaBarRat := gammaBarRatCE96_99) (k := k) hβ₂ hgb_beta2 j
      linarith
    have hinv2 := escToursFromRel_inv_gs (hrStar2 := hk2) (hβ := hβ₂) hβ96 he2 hindInit le_rfl _ hslope_nn hinit2 r hr
    simpa only [↓reduceIte] using hinv2
  · have hinit1 : ∀ j (hj : j ≤ k),
        gTildeRef bInit k Dref j hj ≤
          gBar gammaBarRatCE96_99 k β₁ j + lllLogSlope (99 / 100) * martingaleWeight k j := by
      intro j hj
      have hlll := initial_lll_defect_bound_prefix bInit (by omega) le_rfl hindInit hredInit j hj
      have hgb_nn := gBar_nonneg (gammaBarRat := gammaBarRatCE96_99) (k := k) hβ₁ hgb_beta1 j
      linarith
    have hinv1 := escToursFromRel_inv_gs (hrStar2 := hk2) (hβ := hβ₁) (hβ12.trans hβ96) he1 hindInit le_rfl _ hslope_nn hinit1
    have hd_mono := dBeta_mono_of_mu_anti gammaBarRatCE96_99 hβ12 hmu_anti
    let c2_init : ℝ := (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) +
      (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂)
    have hc2_nn : 0 ≤ c2_init := by
      dsimp only [c2_init]
      have h1 : 0 ≤ (1 - 1 / (bkzNGS k β₁ : ℝ)) ^ T₁ * lllLogSlope (99 / 100) :=
        mul_nonneg (pow_nonneg (gsContractionFactor_nonneg k β₁) T₁) hslope_nn
      linarith
    have hinit2 : ∀ j (hj : j ≤ k),
        gTildeRef bMid k Dref j hj ≤
          gBar gammaBarRatCE96_99 k β₂ j + c2_init * martingaleWeight k j := by
      intro j hj
      have h1 := hinv1 j hj
      have hg_diff : gBar gammaBarRatCE96_99 k β₁ j ≤ gBar gammaBarRatCE96_99 k β₂ j +
          (muBeta gammaBarRatCE96_99 β₁ - muBeta gammaBarRatCE96_99 β₂) * martingaleWeight k j := by
        unfold gBar
        split_ifs
        · have hfrac : (0 : ℝ) ≤ (j : ℝ) / (k : ℝ) := by positivity
          nlinarith
        · rw [show j = k by omega, martingaleWeight_full]; linarith
      dsimp only [c2_init]; linarith
    have hDmid : (Hex.GramSchmidt.Int.gramDet bMid k le_rfl : ℝ) ≤ Dref := by
      dsimp only [Dref]; rw [hfullMid]
    have hinv2 := escToursFromRel_inv_gs (hrStar2 := hk2) (hβ := hβ₂) hβ96 he2 hindMid hDmid c2_init hc2_nn hinit2 r hr
    simpa only [hT1_0, ↓reduceIte, c2_init] using hinv2

/-- Non-uniform real weighted pigeonhole over primal (`weight 5`) and dual (`weight 7`) cuts! -/
theorem weighted_pigeonhole_real {qp qd : Nat} (dropP dropD : Nat → Nat)
    (capP capD : Nat → ℝ) {fuelInit : Nat} {scale : ℝ} (hscale : 0 < scale)
    (hgt : fuelInit < 5 * (∑ q ∈ Finset.range qp, dropP q) + 7 * (∑ q ∈ Finset.range qd, dropD q))
    (hsum : 5 * (∑ q ∈ Finset.range qp, capP q) + 7 * (∑ q ∈ Finset.range qd, capD q) ≤
      (fuelInit : ℝ) * scale) :
    (∃ q < qp, capP q < (dropP q : ℝ) * scale) ∨
    (∃ q < qd, capD q < (dropD q : ℝ) * scale) := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hP, hD⟩
  have hsumP : (∑ q ∈ Finset.range qp, (dropP q : ℝ)) * scale ≤ ∑ q ∈ Finset.range qp, capP q := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun q hq => hP q (Finset.mem_range.mp hq)
  have hsumD : (∑ q ∈ Finset.range qd, (dropD q : ℝ)) * scale ≤ ∑ q ∈ Finset.range qd, capD q := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun q hq => hD q (Finset.mem_range.mp hq)
  have hgtR : (fuelInit : ℝ) <
      5 * (∑ q ∈ Finset.range qp, (dropP q : ℝ)) + 7 * (∑ q ∈ Finset.range qd, (dropD q : ℝ)) := by
    exact_mod_cast hgt
  have hmul := mul_lt_mul_of_pos_right hgtR hscale
  linarith

/-- **Parabolic-Cancellation Preconditioner-Aware Weighted Pigeonhole → `ESC_SCAN` Existence**:
uses the EXACT progressive BKZ preconditioner bound `progBkzGBarBound` at every cut `r`,
cancelling the `r^2` parabola completely and cutting `w4SlideFuel` by 50×–1000×! -/
theorem w4_escape_exists_rStar_tight {k β β₁ β₂ T₁ T₂ fuelInit escA escB escT2Log2 : Nat}
    {bSrc bInit bCur : Hex.Matrix Int k k} {dropP dropD : Nat → Nat}
    (hk2 : 2 ≤ k) (hβ2 : 2 ≤ β)
    (hβ₁ : 2 ≤ β₁) (hβ₂ : 2 ≤ β₂) (hβ12 : β₁ ≤ β₂) (hβ96 : β₂ ≤ 96)
    (hmu_anti : muBeta gammaBarRatCE96_99 β₂ ≤ muBeta gammaBarRatCE96_99 β₁)
    (hindSrc : bSrc.independent)
    (hprogInit : ProgGenBkzRunRelW3 (by omega) hβ₁ hβ₂ bSrc bInit T₁ T₂)
    (hindInit : bInit.independent)
    (hindCur : bCur.independent)
    (hfull : Hex.GramSchmidt.Int.gramDet bCur k le_rfl = Hex.GramSchmidt.Int.gramDet bInit k le_rfl)
    (hdropP : ∀ q (hq : q < w4QP k β),
      100 ^ dropP q * Hex.GramSchmidt.Int.gramDet bCur (q * β + 1)
        (by have := (lt_w4QP_iff hk2 (by omega)).mp hq; omega) ≤
        99 ^ dropP q * Hex.GramSchmidt.Int.gramDet bInit (q * β + 1)
          (by have := (lt_w4QP_iff hk2 (by omega)).mp hq; omega))
    (hdropD : ∀ q (hq : q < w4QD k β),
      100 ^ dropD q * Hex.GramSchmidt.Int.gramDet bCur ((q + 1) * β)
        (by have := (lt_w4QD_iff (by omega) (by omega)).mp hq; omega) ≤
        99 ^ dropD q * Hex.GramSchmidt.Int.gramDet bInit ((q + 1) * β)
          (by have := (lt_w4QD_iff (by omega) (by omega)).mp hq; omega))
    (hexhaust : fuelInit < 5 * (∑ q ∈ Finset.range (w4QP k β), dropP q) +
        7 * (∑ q ∈ Finset.range (w4QD k β), dropD q))
    (L : Nat → Nat)
    (hL_hi : ∀ r (hr : r ≤ k),
      (L r : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur r hr : ℝ) / Real.log 2))
    (hLk_lo : (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur k le_rfl : ℝ) / Real.log 2) - 2 < (L k : ℝ))
    (hFuel :
      5 * (∑ q ∈ Finset.range (w4QP k β), w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 (q * β + 1)) +
      7 * (∑ q ∈ Finset.range (w4QD k β), w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 ((q + 1) * β)) ≤
      (fuelInit : ℝ) * Real.log ((100 : ℝ) / 99)) :
    ∃ r, 1 ≤ r ∧ r < k ∧
      L r * k + (escA + escB * r) * r * k < L k * r + escT2Log2 * r * k := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln100 : (0 : ℝ) < Real.log ((100 : ℝ) / 99) := Real.log_pos (by norm_num)
  have hcut : ∃ r, 1 ≤ r ∧ r < k ∧ ∃ c : Nat,
      w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 r < (c : ℝ) * Real.log ((100 : ℝ) / 99) ∧
      ∀ hr : r ≤ k,
        100 ^ c * Hex.GramSchmidt.Int.gramDet bCur r hr ≤
        99 ^ c * Hex.GramSchmidt.Int.gramDet bInit r hr := by
    rcases weighted_pigeonhole_real dropP dropD
        (fun q => w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 (q * β + 1))
        (fun q => w4EscCutCap k β₁ T₁ β₂ T₂ escA escB escT2Log2 ((q + 1) * β))
        hln100 hexhaust hFuel with ⟨q, hq, hbig⟩ | ⟨q, hq, hbig⟩
    · have hqk := (lt_w4QP_iff hk2 (by omega)).mp hq
      exact ⟨q * β + 1, by omega, hqk, dropP q, hbig, fun _ => hdropP q hq⟩
    · have hqk := (lt_w4QD_iff (by omega) (by omega)).mp hq
      have hpos : 1 ≤ (q + 1) * β := by nlinarith
      exact ⟨(q + 1) * β, hpos, by omega, dropD q, hbig, fun _ => hdropD q hq⟩
  rcases hcut with ⟨r, hr1, hrk, c, hc_big, hdet_drop⟩
  refine ⟨r, hr1, hrk, ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hDr_cur_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bCur hindCur r (by omega)
  have hDr_init_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bInit r (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bInit hindInit r (by omega)
  have hdrop_r : (100 : ℝ) ^ c * (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) ≤
      (99 : ℝ) ^ c * (Hex.GramSchmidt.Int.gramDet bInit r (by omega) : ℝ) := by
    exact_mod_cast hdet_drop (by omega)
  have hlog_drop : Real.log (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) ≤
      Real.log (Hex.GramSchmidt.Int.gramDet bInit r (by omega) : ℝ) - (c : ℝ) * Real.log ((100 : ℝ) / 99) := by
    have h1 := Real.log_le_log (by positivity) hdrop_r
    rw [Real.log_mul (by positivity) hDr_cur_pos.ne', Real.log_mul (by positivity) hDr_init_pos.ne',
        Real.log_pow, Real.log_pow] at h1
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith
  have hgt_cur : gTilde bCur r (by omega) ≤
      gTilde bInit r (by omega) - (c : ℝ) * Real.log ((100 : ℝ) / 99) := by
    unfold gTilde; rw [hfull]; linarith
  have hgt_init_le := progGenBkzRunRelW3_gTilde_le hk2 hβ₁ hβ₂ hβ12 hβ96 hmu_anti hindSrc hprogInit r (by omega)
  have hgt_strict : gTilde bCur r (by omega) <
      -(((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) * Real.log 2) := by
    unfold w4EscCutCap at hc_big
    linarith
  have hLr := hL_hi r (by omega)
  have hdiff_L : (L r : ℝ) * (k : ℝ) - (L k : ℝ) * (r : ℝ) <
      (65536 : ℝ) * (k : ℝ) * (gTilde bCur r (by omega) / Real.log 2) + 2 * (r : ℝ) := by
    have h1 : (L r : ℝ) * (k : ℝ) ≤
        (65536 : ℝ) * (k : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) / Real.log 2) := by
      have := mul_le_mul_of_nonneg_right hLr hk_pos.le; linarith
    have h2 : (65536 : ℝ) * (r : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur k le_rfl : ℝ) / Real.log 2) -
        2 * (r : ℝ) < (L k : ℝ) * (r : ℝ) := by
      have := mul_lt_mul_of_pos_right hLk_lo hr_pos; linarith
    have hgt_rew : (k : ℝ) * gTilde bCur r (by omega) =
        (k : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) -
        (r : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bCur k le_rfl : ℝ) := by
      unfold gTilde; field_simp [hk_pos.ne']
    have hdiv_rew : (65536 : ℝ) * (k : ℝ) * (gTilde bCur r (by omega) / Real.log 2) =
        (65536 : ℝ) * (k : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur r (by omega) : ℝ) / Real.log 2) -
        (65536 : ℝ) * (r : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bCur k le_rfl : ℝ) / Real.log 2) := by
      have : (k : ℝ) * (gTilde bCur r (by omega) / Real.log 2) =
          ((k : ℝ) * gTilde bCur r (by omega)) / Real.log 2 := by ring
      rw [mul_assoc, this, hgt_rew]; ring
    linarith
  have hgt_div : gTilde bCur r (by omega) / Real.log 2 <
      -((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) := by
    rw [div_lt_iff₀ hln2]
    have : -((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) * Real.log 2 =
        -(((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ) * Real.log 2) := by ring
    linarith
  have h65536 : (65536 : ℝ) * (k : ℝ) * (gTilde bCur r (by omega) / Real.log 2) <
      -(k : ℝ) * ((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) := by
    have hmul := mul_lt_mul_of_pos_left hgt_div (show (0 : ℝ) < 65536 * (k : ℝ) by positivity)
    have hrew : (65536 : ℝ) * (k : ℝ) *
        (-((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) / (65536 : ℝ)) =
        -(k : ℝ) * ((r : ℝ) * (((escA + escB * r : Nat) : ℝ) - (escT2Log2 : ℝ)) + 2) := by ring
    linarith
  have h2rk : 2 * (r : ℝ) ≤ 2 * (k : ℝ) := by
    have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r ≤ k)
    linarith
  have hreal_lt : ((L r * k + (escA + escB * r) * r * k : Nat) : ℝ) <
      ((L k * r + escT2Log2 * r * k : Nat) : ℝ) := by
    push_cast at h65536 ⊢
    linarith
  exact_mod_cast hreal_lt

end HermiteSVP.W4.SlideMath

#print axioms HermiteSVP.W4.SlideMath.w4SlideMathInv_to_hasW4SlideCleanD
#print axioms HermiteSVP.W4.SlideMath.w4_slide_preserve_after_primal
#print axioms HermiteSVP.W4.SlideMath.w4_slide_preserve_after_dual
#print axioms HermiteSVP.W4.SlideMath.w4_escape_exists_rStar
#print axioms HermiteSVP.W4.SlideMath.w4_escape_exists_rStar_tight
#print axioms HermiteSVP.W4.SlideMath.esc_scan_to_hermiteShortVector
