import TuringCandidate.SlicerProg3

/-!
# The slicer program: prologue, cost bound, and the specification `SlicerSpec`
-/

namespace HermiteSVP.Candidate

open Stmt Matrix

variable {n : ℕ}

private theorem VecAt.frame {s s' : LState} {r : ℕ} {v : Vec n} {rs : List ℕ} (h : VecAt s r v)
    (hfr : Frame rs s s') (hr : r ∉ rs) : VecAt s' r v :=
  fun i => (hfr.mem_eq hr _).trans (h i)

private theorem Consts.frame {s s' : LState} {rs : List ℕ} (h : Consts s n) (hfr : Frame rs s s')
    (h0 : R.zero ∉ rs := by decide) (h1 : R.one ∉ rs := by decide)
    (h2 : R.two ∉ rs := by decide) (hn : R.n ∉ rs := by decide) : Consts s' n := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨by rw [hfr.get_eq h0, a], by rw [hfr.get_eq h1, b], by rw [hfr.get_eq h2, c],
    by rw [hfr.get_eq hn, d]⟩

private theorem TableState.frame {s s' : LState} {rs : List ℕ} {V : List (Vec n)} (h : TableState s V)
    (hfr : Frame rs s s') (hpar : R.par ∉ rs := by decide) (hcount : R.count ∉ rs := by decide)
    (htab : R.tab ∉ rs := by decide) : TableState s' V := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨by rw [hfr.get_eq hpar]; exact a, by rw [hfr.get_eq hcount, b], ?_⟩
  intro e he i
  rw [hfr.mem_eq htab, hfr.get_eq hpar]
  exact c e he i


set_option linter.unusedSimpArgs false

/-! ## The prologue: copy `r` to `t`, sum the absolute values, find the starting scale -/

/-- Body of the copy loop. -/
def copyBody : Stmt :=
  .get R.u R.r R.i ;; .put R.t R.i R.u ;;
  .ite (.neg R.u) (.sub R.ss R.ss R.u) (.add R.ss R.ss R.u)

abbrev copyRegs : List ℕ := [R.idx, R.i, R.x, R.u, R.ss, R.t]

theorem copyLoop_spec (s : LState) (hc : Consts s n) (u : Vec n) (hu : VecAt s R.r u)
    (hss : s.get R.ss = 0) :
    Run (forN copyBody) s (fun s' c =>
      VecAt s' R.t u ∧ s'.get R.ss = ((∑ i, (u i).natAbs : ℕ) : ℤ) ∧ Frame copyRegs s s' ∧
      c ≤ n * 22 + 7) := by
  obtain ⟨hz, h1, h2, hn⟩ := hc
  refine (forN_rule_uniform _ n (fun k s₁ =>
      (∀ j : ℕ, j < k → s₁.mem R.t j = s.mem R.r j) ∧
      s₁.get R.ss = ∑ i ∈ Finset.range k, |s.mem R.r i| ∧
      Frame copyRegs s s₁) 13 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨ht₁, hss₁, hfr₁⟩ hi hx ho
    have hr : ∀ q, s₁.mem R.r q = s.mem R.r q := fun q => hfr₁.mem_eq (by decide) q
    have hcopy : ∀ j < k + 1,
        (if (j : ℤ) = k then s.mem R.r k else s₁.mem R.t j) = s.mem R.r j := by
      intro j hj
      split_ifs with h
      · rw [h]
      · exact ht₁ j (by omega)
    unfold copyBody
    simp only [hoare, hi, hr]
    refine Run.ite_cases (fun hneg => ?_) (fun hneg => ?_)
    · simp only [hoare] at hneg
      simp only [hoare, hi, hx, ho, hss₁]
      exact ⟨hcopy, by rw [Finset.sum_range_succ, abs_of_neg hneg]; ring, hfr₁⟩
    · simp only [hoare] at hneg
      simp only [hoare, hi, hx, ho, hss₁]
      exact ⟨hcopy, by rw [Finset.sum_range_succ, abs_of_nonneg (not_lt.mp hneg)], hfr₁⟩
  · simp [hss]
  · rintro s' c ⟨⟨ht', hss', hfr⟩, -, -, -, hc⟩
    refine ⟨fun i => by rw [ht' i i.2, hu i], ?_, hfr, hc⟩
    rw [hss', Finset.sum_range]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => by rw [hu i])

/-- The doubling loop. -/
def dblLoop : Stmt := .while (.neg R.d) (.add R.sc R.sc R.sc ;; .sub R.d R.sc R.ss)

theorem toNat_two_pow (j : ℕ) : ((2 : ℤ) ^ j).toNat = 2 ^ j := by
  rw [show ((2 : ℤ) ^ j) = ((2 ^ j : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]

theorem dblLoop_spec (S : ℕ) (s : LState) (hss : s.get R.ss = S) (hsc : s.get R.sc = 1)
    (hd : s.get R.d = 1 - S) :
    Run dblLoop s (fun s' c => s'.get R.sc = 2 ^ Nat.clog 2 S ∧ Frame [R.sc, R.d] s s' ∧
      c ≤ Nat.clog 2 S * 9 + 4) := by
  unfold dblLoop
  refine (while_measure (.neg R.d) _ (fun s₁ => ∃ j : ℕ, j ≤ Nat.clog 2 S ∧
      s₁.get R.sc = 2 ^ j ∧ s₁.get R.d = 2 ^ j - S ∧ Frame [R.sc, R.d] s s₁)
    (fun s₁ => Nat.clog 2 S - Nat.log 2 (s₁.get R.sc).toNat) 6 ?_ s
    ⟨0, Nat.zero_le _, by simpa using hsc, by simpa using hd, Frame.refl _ _⟩).mono ?_
  · rintro s₁ ⟨j, hj, hsc₁, hd₁, hfr₁⟩ hneg
    simp only [hoare, hd₁] at hneg
    have hlt : 2 ^ j < S := by
      have : ((2 ^ j : ℕ) : ℤ) < S := by push_cast; omega
      exact_mod_cast this
    have hj' : j < Nat.clog 2 S := by
      by_contra h
      have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mp (not_lt.mp h)
      omega
    have hss₁ : s₁.get R.ss = S := by rw [hfr₁.get_eq (by decide), hss]
    simp only [hoare, hsc₁, hss₁]
    refine ⟨⟨j + 1, hj', by rw [pow_succ]; ring, by rw [pow_succ]; ring, hfr₁⟩, ?_⟩
    rw [← two_mul, ← pow_succ', toNat_two_pow, toNat_two_pow, Nat.log_pow (by norm_num),
      Nat.log_pow (by norm_num)]
    omega
  · rintro s' c ⟨⟨j, hj, hsc', hd', hfr'⟩, hneg, hc⟩
    simp only [hoare, hd'] at hneg hc
    have hle : S ≤ 2 ^ j := by
      have : (S : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    have hj' : Nat.clog 2 S ≤ j := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
    obtain rfl : j = Nat.clog 2 S := le_antisymm hj hj'
    refine ⟨hsc', hfr', ?_⟩
    rw [hsc] at hc
    simpa using hc

/-! ## The whole slicer -/

theorem slicerS_eq :
    slicerS = (clear R.ss ;; forN copyBody ;; .const1 R.sc ;; .sub R.d R.sc R.ss ;; dblLoop ;;
      .sub R.d R.sc R.one ;; scaleLoop) := rfl

/-- The slicer program computes `slicer V k u`; the cost is stated through the cost of one
scale, with `B` any bound on the binary length of the starting scale. -/
theorem slicerS_run {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (hV : IsTable (lat G k) V)
    (u : Vec n) (X B : ℕ) (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X) (hB : startScale u + 1 ≤ B)
    (s : LState) (hc : Consts s n) (hT : TableState s V) (hr : VecAt s R.r u) :
    Run slicerS s (fun s' c => VecAt s' R.t (slicer V k u) ∧ Frame slicerRegs s s' ∧
      c ≤ 22 * n + 24 + startScale u * (stageCost n V.length k X B + 20)) := by
  obtain ⟨hz, h1, h2, hn⟩ := id hc
  have hEq : Nat.clog 2 (∑ i, (u i).natAbs) = startScale u := rfl
  rw [slicerS_eq]
  simp only [hoare, hz]
  have f₀ : Frame [R.ss] s (s.set R.ss 0 0) := by simp only [hoare]
  refine (copyLoop_spec _ (hc.frame f₀) u (hr.frame f₀ (by decide))
    (by simp only [hoare])).mono ?_
  rintro s₁ c₁ ⟨ht₁, hss₁, hfr₁, hc₁⟩
  have f₁ : Frame slicerRegs s s₁ := f₀.trans' hfr₁
  have hone₁ : s₁.get R.one = 1 := (hc.frame f₁).2.1
  simp only [hoare, hss₁]
  refine (dblLoop_spec (∑ i, (u i).natAbs) _ (by simp only [hoare, hss₁])
    (by simp only [hoare]) (by simp only [hoare])).mono ?_
  rintro s₂ c₂ ⟨hsc₂, hfr₂, hc₂⟩
  rw [hEq] at hsc₂ hc₂
  have f₂ : Frame [R.sc, R.d] s₁ s₂ := by simpa only [hoare] using hfr₂
  have hone₂ : s₂.get R.one = 1 := by rw [f₂.get_eq (by decide), hone₁]
  simp only [hoare, hsc₂, hone₂]
  have f₃ : Frame [R.d] s₂ (s₂.set R.d 0 (2 ^ startScale u - 1)) := by simp only [hoare]
  refine (scaleLoop_spec hV X B hX (startScale u) u _ (((hc.frame f₁).frame f₂).frame f₃)
    (((hT.frame f₁).frame f₂).frame f₃) ((ht₁.frame f₂ (by decide)).frame f₃ (by decide))
    (by simp only [hoare, hsc₂]) (by simp only [hoare]) hB
    (cell_of_sum_abs _ u _ (sum_abs_le_startScale u))).mono ?_
  rintro s₃ c₃ ⟨ht₃, hfr₃, hc₃⟩
  refine ⟨ht₃, f₁.trans (Frame.trans' (rs := slicerRegs) f₂
    (Frame.trans' (rs := slicerRegs) f₃ hfr₃)), ?_⟩
  generalize stageCost n V.length k X B = T at *
  generalize startScale u = E at *
  have : E * (T + 20) = E * (T + 11) + E * 9 := by ring
  omega

/-! ## The cost bound -/

theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem cost_arith (n len K σ a c E : ℕ) (ha : a ≤ σ) (hc : c ≤ 2 * σ) (hE : E ≤ σ) :
    22 * n + 24 + E * ((K + 1) * (len * (n * (80 * a + 144) + 80 * c + 171 + 3) + 9 +
      n * (40 * (σ + 1) + 85) + 40 * c + 91 + 3) + 3 + 20) ≤
    4000 * (n + 1) * (len + 1) * (K + 1) * (σ + 2) ^ 2 := by
  have hW : 2 * (n + 1) ≤ (n + 1) * (σ + 2) := by nlinarith
  have hA : n * (80 * a + 144) + 80 * c + 171 + 3 ≤ 160 * ((n + 1) * (σ + 2)) := by
    have := Nat.mul_le_mul_left n (show 80 * a + 144 ≤ 80 * (σ + 2) by omega)
    nlinarith
  have hB : n * (40 * (σ + 1) + 85) + 40 * c + 103 ≤ 160 * ((n + 1) * (σ + 2)) := by
    nlinarith
  rw [show 4000 * (n + 1) * (len + 1) * (K + 1) * (σ + 2) ^ 2 =
    4000 * ((n + 1) * (σ + 2) * (len + 1) * (K + 1)) * (σ + 2) by ring]
  generalize n * (80 * a + 144) + 80 * c + 171 + 3 = A at hA ⊢
  have hT : len * A + 9 + n * (40 * (σ + 1) + 85) + 40 * c + 91 + 3 ≤
      160 * ((n + 1) * (σ + 2) * (len + 1)) := by
    have := Nat.mul_le_mul_left len hA
    nlinarith
  generalize len * A + 9 + n * (40 * (σ + 1) + 85) + 40 * c + 91 + 3 = T at hT ⊢
  generalize (n + 1) * (σ + 2) = W at *
  have hP : W ≤ W * (len + 1) := Nat.le_mul_of_pos_right W (by omega)
  generalize W * (len + 1) = P at *
  have hKT : (K + 1) * T ≤ 160 * (P * (K + 1)) :=
    le_trans (Nat.mul_le_mul_left (K + 1) hT) (le_of_eq (by ring))
  have hQ : P ≤ P * (K + 1) := Nat.le_mul_of_pos_right P (by omega)
  generalize P * (K + 1) = Q at *
  have h1 : E * ((K + 1) * T + 3 + 20) ≤ σ * (183 * Q) := Nat.mul_le_mul hE (by omega)
  have h2 : σ * (183 * Q) + 12 * Q ≤ 4000 * Q * (σ + 2) := by nlinarith [Nat.zero_le (σ * Q)]
  omega

theorem slicer_cost_le (n len k X E : ℕ) (hn : 0 < n) (hE : E ≤ Nat.size (n * X)) :
    22 * n + 24 + E * (stageCost n len k X (Nat.size (n * X) + 1) + 20) ≤
      slicerCost n len k X := by
  have ha : Nat.size X ≤ Nat.size (n * X) := Nat.size_le_size (Nat.le_mul_of_pos_left X hn)
  have hc : Nat.size (n * X * X) ≤ 2 * Nat.size (n * X) := by
    have := size_mul_le (n * X) X
    omega
  unfold slicerCost stageCost tryCost findCost entryCost
  exact cost_arith n len (2 ^ k) _ _ _ E ha hc hE

theorem startScale_le_size (u : Vec n) (X : ℕ) (hu : ∀ i, (u i).natAbs ≤ X) :
    startScale u ≤ Nat.size (n * X) := by
  unfold startScale
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  have h1 : ∑ i, (u i).natAbs ≤ n * X := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) (fun i => (u i).natAbs) X
      (fun i _ => hu i)
    simpa using this
  exact h1.trans (Nat.lt_size_self _).le

/-- **The slicer program meets its specification.** -/
theorem slicerSpec : SlicerSpec := by
  intro n hn G k V hV u X hXV hXu s hc hT hr
  change Run _ _ _
  have hE := startScale_le_size u X hXu
  refine (slicerS_run hV u X (Nat.size (n * X) + 1) hXV (by omega) s hc hT hr).mono ?_
  rintro s' c ⟨ht, hfr, hc'⟩
  exact ⟨ht, hfr, hc'.trans (slicer_cost_le n V.length k X _ hn hE)⟩

-- #print axioms slicerSpec
-- 'HermiteSVP.Candidate.slicerSpec' depends on axioms: [propext, Classical.choice, Quot.sound]

end HermiteSVP.Candidate
