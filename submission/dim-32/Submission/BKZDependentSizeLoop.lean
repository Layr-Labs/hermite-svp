import Submission.BKZDependentRank

namespace HermiteSVP.FP
open HermiteSVP.Gen
open scoped BigOperators Classical
set_option maxHeartbeats 0

/-- The Gram-Schmidt vectors before a changed row depend only on
the unchanged prefix. -/
theorem dep_prefix_bStar_congr {k : Nat} {B C : Fin k → Fin k → Int}
    {i : Nat} (hi : i ≤ k)
    (h : ∀ t (ht : t < i), B ⟨t,by omega⟩ = C ⟨t,by omega⟩)
    (j : Nat) (hj : j < i) : bStar B j (by omega) = bStar C j (by omega) := by
  induction j using Nat.strong_induction_on with
  | ind t iht =>
    funext r
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    rw [congrFun (h t hj) r]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu := iht u.val u.isLt (by omega)
    have hru : (fun c => (B ⟨t, by omega⟩ c : ℚ)) = fun c => (C ⟨t, by omega⟩ c : ℚ) := by
      funext c; rw [congrFun (h t hj) c]
    simp only [hu, hru]

/-- The full backward size-reduction loop, with exact preservation of
the dependent-potential and current GSO square. This uses the same
integer recurrence as the original fixed-point program. -/
theorem dep_size_reduce_loop {k : Nat} {B0 : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {i P : Nat} {alpha S1 : ℚ}
    (inv : DepCholeskyInv B0 MU D i P alpha) (hi : i < k) (hP1 : 1 ≤ P)
    (hS1 : 1 ≤ S1) (hP_unred : 7000 * (10 : ℚ)^k*S1 ≤ (2 : ℚ)^P)
    (hrows : ∀ a (ha : a < i), rowSqQ B0 a (by omega) ≤ S1^2) :
    ∀ rem (B : Fin k → Fin k → Int) (M : Nat → Int),
    FPSizeRedInv B0 B MU M i rem P hi S1 →
    let res := fpSizeReduceLoop MU i P hi rem (B,M)
    FPSizeRedInv B0 res.1 MU res.2 i 0 P hi S1 ∧
    depPhi res.1 = depPhi B ∧ gsSqQ res.1 i hi = gsSqQ B i hi := by
  intro rem
  induction rem with
  | zero =>
    intro B M hb
    exact ⟨hb,rfl,rfl⟩
  | succ j ih =>
    intro B M hb
    have hj : j < i := by have := hb.hrem; omega
    let q : Int := (M j + (2 : Int)^(P-1)) / ((2 : Int)^P)
    let B' := rowUpdate B ⟨i,hi⟩ ⟨j,by omega⟩ q
    let M' := fun l => if l < j then M l-q*MU j l else M l
    have hs := dep_size_reduce_step inv hi hP1 hS1 hP_unred hrows hb
    have hb' : FPSizeRedInv B0 B' MU M' i j P hi S1 := hs.2.2.2
    have hp : ∀ l (hl : l < i), 0 < gsSqQ B l (by omega) := by
      intro l hl
      unfold gsSqQ
      rw [dep_prefix_bStar_congr (by omega) hb.hpref l hl]
      exact inv.hpos l hl
    have hphi : depPhi B' = depPhi B := depPhi_rowUpdate B hj hi q
    have hgs : gsSqQ B' i hi = gsSqQ B i hi :=
      dep_gsSqQ_rowUpdate_current B hi hj q hp
    have hres := ih B' M' hb'
    change let res := fpSizeReduceLoop MU i P hi (j+1) (B,M); _
    rw [fpSizeReduceLoop, dif_pos hj]
    change let res := fpSizeReduceLoop MU i P hi j (B',M'); _
    exact ⟨hres.1,hres.2.1.trans hphi,hres.2.2.trans hgs⟩

/-- Starting with the Cholesky approximation to an unreduced row gives
the invariant required by the complete size-reduction recurrence. -/
theorem dep_size_reduce_init {k : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {i P : Nat} {alpha S1 : ℚ}
    (inv : DepCholeskyInv B MU D i P alpha) (hi : i < k)
    (hS1 : 1 ≤ S1) (hrow : rowSqQ B i hi ≤ S1^2)
    (M : Nat → Int)
    (hM : ∀ l (hl : l < i), |(M l : ℚ)/(2 : ℚ)^P-gsMuQ B i l hi (by omega)| ≤
      4*((10 : ℚ)^l*S1/(2 : ℚ)^P)) :
    FPSizeRedInv B B MU M i i P hi S1 := by
  refine ⟨le_rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a => ⟨fun j => if j = a then 1 else 0, fun r => by simp⟩,
      fun a => ⟨fun j => if j = a then 1 else 0, fun r => by simp⟩⟩
  · intro a ha; rfl
  · intro t h1 h2; omega
  · intro l hl
    have hm := (dep_gsR_abs_le inv hi hS1 hrow hl).2
    have h65 : (6/5 : ℚ)^l ≤ (6/5 : ℚ)^i := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul := mul_le_mul_of_nonneg_left h65 (show 0 ≤ S1 by linarith)
    simp only [Nat.sub_self,pow_zero,one_mul]
    linarith
  · intro l hl
    simpa using hM l hl
  · intro c
    simpa using entry_abs_le_of_rowSqQ B hi (show 0 ≤ S1 by linarith) hrow c

/-- Complete functional reduction with the original fixed-point rounding.
The resulting row is size reduced, and both its GSO square and the new
positive potential are preserved. -/
theorem dep_size_reduce_complete {k : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {i P : Nat} {alpha S1 : ℚ}
    (inv : DepCholeskyInv B MU D i P alpha) (hi : i < k) (hP1 : 1 ≤ P) (hS1 : 1 ≤ S1)
    (hP_unred : 7000 * (10 : ℚ)^k*S1 ≤ (2 : ℚ)^P)
    (hrows : ∀ a (ha : a ≤ i), rowSqQ B a (by omega) ≤ S1^2)
    (M : Nat → Int)
    (hM : ∀ l (hl : l < i), |(M l : ℚ)/(2 : ℚ)^P-gsMuQ B i l hi (by omega)| ≤
      4*((10 : ℚ)^l*S1/(2 : ℚ)^P)) :
    let res := fpSizeReduceLoop MU i P hi i (B,M)
    SameRowLat res.1 B ∧
    (∀ a (ha : a < i), res.1 ⟨a,by omega⟩ = B ⟨a,by omega⟩) ∧
    (∀ l (hl : l < i), |gsMuQ res.1 i l hi (by omega)| ≤ 501/1000) ∧
    depPhi res.1 = depPhi B ∧ gsSqQ res.1 i hi = gsSqQ B i hi := by
  have h := dep_size_reduce_loop inv hi hP1 hS1 hP_unred
    (fun a ha => hrows a (by omega)) i B M (dep_size_reduce_init inv hi hS1 (hrows i le_rfl) M hM)
  exact ⟨h.1.hlat,h.1.hpref,fun l hl => h.1.hred l (Nat.zero_le _) hl,h.2⟩

#print axioms dep_prefix_bStar_congr
#print axioms dep_size_reduce_loop
#print axioms dep_size_reduce_init
#print axioms dep_size_reduce_complete

end HermiteSVP.FP
