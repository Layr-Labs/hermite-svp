import TuringCandidate.ProgSpec
import TuringCandidate.VoronoiSlicer

/-!
# The slicer program, part 1: one table entry of `findBest`

Transport lemmas for the representation predicates, the coordinate loop computing the two dot
products of one table entry, and the comparison/update that follows it.
-/

namespace HermiteSVP.Candidate

open Stmt Matrix

variable {n : ℕ}

set_option linter.unusedSimpArgs false

/-! ## Transport along frames -/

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

/-- Coordinate `i` of entry `e`, addressed the way the program walks the table. -/
theorem TableAt.cell {s : LState} {par : ℤ} {V : List (Vec n)} (h : TableAt s par V)
    (e : ℕ) (he : e < V.length) (i : Fin n) :
    s.mem R.tab (par + 2 * e * n + 2 * (i : ℤ)) = V[e] i := by
  rw [← h e he i]
  congr 1
  ring

/-! ## The coordinate loop of `findBest` -/

/-- Body of the coordinate loop: accumulate `⟨t,v⟩` in `a` and `⟨v,v⟩` in `dd`. -/
def dotBody : Stmt :=
  .get R.u R.t R.i ;; .get R.v R.tab R.pp ;;
  mulS R.w R.u R.v ;; .add R.a R.a R.w ;;
  mulS R.w R.v R.v ;; .add R.dd R.dd R.w ;;
  .add R.pp R.pp R.two

abbrev dotRegs : List ℕ :=
  [R.i, R.x, R.u, R.v, R.w, R.a, R.dd, R.pp, R.ma, R.mb, R.mh, R.md, R.mp]

theorem dotLoop_spec (s : LState) (hc : Consts s n) (t v : Vec n) (X : ℕ)
    (ht : VecAt s R.t t) (hv : ∀ i : Fin n, s.mem R.tab (s.get R.pp + 2 * (i : ℤ)) = v i)
    (hX : ∀ i, (v i).natAbs ≤ X) (ha : s.get R.a = 0) (hdd : s.get R.dd = 0) :
    Run (forN dotBody) s (fun s' c =>
      s'.get R.a = t ⬝ᵥ v ∧ s'.get R.dd = v ⬝ᵥ v ∧ s'.get R.pp = s.get R.pp + 2 * n ∧
      Frame dotRegs s s' ∧ c ≤ n * (80 * Nat.size X + 144) + 7) := by
  obtain ⟨hz, h1, h2, hn⟩ := hc
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, s.get R.pp = p₀ := ⟨_, rfl⟩
  rw [hp₀] at hv ⊢
  refine (forN_rule_uniform _ n (fun k s₁ =>
      s₁.get R.pp = p₀ + 2 * k ∧
      s₁.get R.a = ∑ i ∈ Finset.range k, s.mem R.t i * s.mem R.tab (p₀ + 2 * i) ∧
      s₁.get R.dd = ∑ i ∈ Finset.range k, s.mem R.tab (p₀ + 2 * i) * s.mem R.tab (p₀ + 2 * i) ∧
      Frame dotRegs s s₁) (80 * Nat.size X + 135) ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hpp₁, ha₁, hdd₁, hfr₁⟩ hi hx ho
    have hz₁ : s₁.get R.zero = 0 := by rw [hfr₁.get_eq (by decide), hz]
    have h2₁ : s₁.get R.two = 2 := by rw [hfr₁.get_eq (by decide), h2]
    have htab : s₁.mem R.tab (p₀ + 2 * k) = v ⟨k, hk⟩ := by
      rw [hfr₁.mem_eq (by decide)]; exact hv ⟨k, hk⟩
    have hXk := hX ⟨k, hk⟩
    unfold dotBody
    simp only [hoare, hi, hpp₁]
    refine Run.mono (mulS_spec R.w R.u R.v _ (by simpa only [hoare] using hz₁) (by decide)) ?_
    rintro s₂ c₂ ⟨hw₂, hfr₂, hc₂⟩
    simp only [hoare, htab] at hw₂ hc₂
    simp (disch := decide) only [hoare, hfr₂.get_eq, hfr₂.mem_eq, hw₂]
    refine Run.mono (mulS_spec R.w R.v R.v _
      (by simp (disch := decide) only [hoare, hfr₂.get_eq, hz₁]) (by decide)) ?_
    rintro s₃ c₃ ⟨hw₃, hfr₃, hc₃⟩
    simp (disch := decide) only [hoare, hfr₂.get_eq, htab] at hw₃ hc₃
    simp (disch := decide) only [hoare, hfr₃.get_eq, hfr₃.mem_eq, hw₃, hfr₂.get_eq,
      hfr₂.mem_eq, hw₂, hi, hx, ho, hpp₁, ha₁, hdd₁, h2₁, htab]
    have htk : s₁.mem R.t k = s.mem R.t k := hfr₁.mem_eq (by decide) _
    have hvk : s.mem R.tab (p₀ + 2 * k) = v ⟨k, hk⟩ := hv ⟨k, hk⟩
    have hsz : Nat.size (v ⟨k, hk⟩).natAbs ≤ Nat.size X := Nat.size_le_size hXk
    have f₂ : Frame dotRegs s₁ s₂ := by
      simpa only [hoare] using hfr₂.mono (rs := dotRegs) (by decide)
    have f₃ : Frame dotRegs s₂ s₃ := by
      simpa only [hoare] using hfr₃.mono (rs := dotRegs) (by decide)
    refine ⟨⟨by push_cast; ring, ?_, ?_, hfr₁.trans (f₂.trans f₃)⟩, by omega⟩
    · rw [Finset.sum_range_succ, htk, hvk]
    · rw [Finset.sum_range_succ, hvk]
  · simp [hp₀, ha, hdd]
  · rintro s' c ⟨⟨hpp, ha', hdd', hfr⟩, -, -, -, hc⟩
    refine ⟨?_, ?_, by rw [hpp], hfr, le_trans hc (le_of_eq (by ring))⟩
    · rw [ha', Finset.sum_range]
      exact Finset.sum_congr rfl (fun i _ => by rw [ht i, hv i])
    · rw [hdd', Finset.sum_range]
      exact Finset.sum_congr rfl (fun i _ => by rw [hv i])

/-! ## Comparison with the current best entry -/

theorem dot_self_natAbs_le (v : Vec n) (X : ℕ) (hX : ∀ i, (v i).natAbs ≤ X) :
    (v ⬝ᵥ v).natAbs ≤ n * X * X := by
  have h : v ⬝ᵥ v ≤ ((n * X * X : ℕ) : ℤ) := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), v i * v i ≤ ((X * X : ℕ) : ℤ) := by
      intro i _
      have := hX i
      have h2 : |v i| ≤ (X : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast this
      rw [← abs_mul_abs_self (v i)]
      push_cast
      exact mul_le_mul h2 h2 (abs_nonneg _) (by positivity)
    have := Finset.sum_le_card_nsmul _ _ _ h1
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine le_trans this (le_of_eq ?_)
    push_cast; ring
  have h0 := dot_self_nonneg v
  omega

/-- `aa := |a|`, `sg := ±1`. -/
def absS : Stmt :=
  .ite (.neg R.a) (.sub R.aa R.zero R.a ;; .sub R.sg R.zero R.one)
    (.assign R.aa R.a ;; .assign R.sg R.one)

theorem absS_spec (s : LState) (hz : s.get R.zero = 0) (h1 : s.get R.one = 1) :
    Run absS s (fun s' c =>
      s' = (s.set R.aa 0 |s.get R.a|).set R.sg 0 (if s.get R.a < 0 then -1 else 1) ∧ c ≤ 9) := by
  unfold absS
  refine Run.ite_cases (fun hc => ?_) (fun hc => ?_)
  · simp only [hoare] at hc
    simp only [hoare, hz, h1, abs_of_neg hc, if_pos hc]
  · simp only [hoare] at hc
    simp only [hoare, hz, h1, abs_of_nonneg (not_lt.mp hc), if_neg hc]

/-- Decide whether the entry just measured replaces the current best one. -/
def takeS : Stmt :=
  .ite (.nz R.first) (.const1 R.take)
    (mulS R.w R.bn R.dd ;; mulS R.u R.aa R.bd ;; .sub R.w R.w R.u ;;
     .ite (.neg R.w) (.const1 R.take) (clear R.take))

abbrev takeRegs : List ℕ := [R.take, R.w, R.u, R.ma, R.mb, R.mh, R.md, R.mp]

theorem takeS_spec (s : LState) (hz : s.get R.zero = 0) (D : ℕ)
    (hdd : (s.get R.dd).natAbs ≤ D) (hbd : s.get R.first = 0 → (s.get R.bd).natAbs ≤ D) :
    Run takeS s (fun s' c =>
      s'.get R.take =
        (if s.get R.first ≠ 0 ∨ s.get R.bn * s.get R.dd < s.get R.aa * s.get R.bd then 1 else 0) ∧
      Frame takeRegs s s' ∧ c ≤ 80 * Nat.size D + 131) := by
  unfold takeS
  refine Run.ite_cases (fun hc => ?_) (fun hc => ?_)
  · simp only [hoare] at hc
    simp only [hoare, if_pos (Or.inl hc)]
  · simp only [hoare] at hc
    have hbd' := hbd hc
    have s1 := Nat.size_le_size hdd
    have s2 := Nat.size_le_size hbd'
    rw [Run.seq_iff]
    refine Run.mono (mulS_spec R.w R.bn R.dd _ hz (by decide)) ?_
    rintro s₂ c₂ ⟨hw₂, hfr₂, hc₂⟩
    simp (disch := decide) only [hoare, hfr₂.get_eq, hw₂]
    refine Run.mono (mulS_spec R.u R.aa R.bd _ (by rw [hfr₂.get_eq (by decide), hz])
      (by decide)) ?_
    rintro s₃ c₃ ⟨hu₃, hfr₃, hc₃⟩
    simp (disch := decide) only [hfr₂.get_eq] at hu₃ hc₃
    have hw₃ : s₃.get R.w = s.get R.bn * s.get R.dd := by rw [hfr₃.get_eq (by decide), hw₂]
    have hz₃ : s₃.get R.zero = 0 := by
      rw [hfr₃.get_eq (by decide), hfr₂.get_eq (by decide), hz]
    simp only [hoare, hw₃, hu₃]
    refine Run.ite_cases (fun hc' => ?_) (fun hc' => ?_)
    · simp only [hoare, hw₃, hu₃] at hc'
      simp only [hoare, hw₃, hu₃]
      exact ⟨by rw [if_pos (Or.inr (sub_neg.mp hc'))], hfr₂.trans' hfr₃, by omega⟩
    · simp only [hoare, hw₃, hu₃] at hc'
      simp only [hoare, hw₃, hu₃, hz₃]
      refine ⟨?_, hfr₂.trans' hfr₃, by omega⟩
      rw [if_neg]
      rintro (h | h)
      · exact h hc
      · exact hc' (sub_neg.mpr h)

/-- Replace the current best entry when `take` is set. -/
def updS : Stmt :=
  .ite (.nz R.take)
    (.assign R.bn R.aa ;; .assign R.bd R.dd ;; .assign R.bq R.p ;; .assign R.bs R.sg) .skip

/-- The body of the loop of `findBest`: measure one entry and compare. -/
def entryBody : Stmt :=
  clear R.a ;; clear R.dd ;; .assign R.pp R.p ;; forN dotBody ;; absS ;; takeS ;; updS ;;
  clear R.first ;; .assign R.p R.pp ;; dec R.e

theorem findBest_eq :
    findBest = (.assign R.e R.count ;; .assign R.p R.par ;; .const1 R.first ;;
      .while (.nz R.e) entryBody) := rfl

/-- Regions written by `findBest`. -/
abbrev findRegs : List ℕ :=
  [R.ma, R.mb, R.mh, R.md, R.mp, R.i, R.x, R.u, R.v, R.e, R.p, R.pp, R.first, R.a, R.dd, R.aa,
   R.sg, R.bn, R.bd, R.bq, R.bs, R.w, R.take]

/-- Cost of one iteration of the loop of `findBest`. -/
def entryCost (n X : ℕ) : ℕ := n * (80 * Nat.size X + 144) + 80 * Nat.size (n * X * X) + 171

theorem entry_spec (s : LState) (hc : Consts s n) (t v : Vec n) (X : ℕ)
    (ht : VecAt s R.t t) (hv : ∀ i : Fin n, s.mem R.tab (s.get R.p + 2 * (i : ℤ)) = v i)
    (hX : ∀ i, (v i).natAbs ≤ X)
    (hbd : s.get R.first = 0 → (s.get R.bd).natAbs ≤ n * X * X) :
    Run entryBody s (fun s' c =>
      s'.get R.p = s.get R.p + 2 * n ∧ s'.get R.first = 0 ∧ s'.get R.e = s.get R.e - 1 ∧
      (((s.get R.first ≠ 0 ∨ s.get R.bn * (v ⬝ᵥ v) < |t ⬝ᵥ v| * s.get R.bd) ∧
          s'.get R.bn = |t ⬝ᵥ v| ∧ s'.get R.bd = v ⬝ᵥ v ∧ s'.get R.bq = s.get R.p ∧
          s'.get R.bs = (if t ⬝ᵥ v < 0 then -1 else 1)) ∨
        (¬ (s.get R.first ≠ 0 ∨ s.get R.bn * (v ⬝ᵥ v) < |t ⬝ᵥ v| * s.get R.bd) ∧
          s'.get R.bn = s.get R.bn ∧ s'.get R.bd = s.get R.bd ∧ s'.get R.bq = s.get R.bq ∧
          s'.get R.bs = s.get R.bs)) ∧
      Frame findRegs s s' ∧ c ≤ entryCost n X) := by
  obtain ⟨hz, h1, h2, hn⟩ := id hc
  have hD := dot_self_natAbs_le v X hX
  unfold entryBody
  simp only [hoare, hz]
  refine Run.mono (dotLoop_spec _ (hc.frame (rs := dotRegs) (by simp only [hoare])) t v X
    (ht.frame (rs := dotRegs) (by simp only [hoare]) (by decide)) ?_ hX
    (by simp only [hoare]) (by simp only [hoare])) ?_
  · intro i; simp only [hoare]; exact hv i
  rintro s₂ c₂ ⟨ha₂, hdd₂, hpp₂, hfr₂, hc₂⟩
  simp only [hoare] at hpp₂
  have f₂ : Frame findRegs s s₂ := by
    simpa only [hoare] using hfr₂.mono (rs := findRegs) (by decide)
  have hz₂ : s₂.get R.zero = 0 := by rw [f₂.get_eq (by decide), hz]
  have h1₂ : s₂.get R.one = 1 := by rw [f₂.get_eq (by decide), h1]
  refine Run.mono (absS_spec s₂ hz₂ h1₂) ?_
  rintro s₃ c₃ ⟨rfl, hc₃⟩
  refine Run.mono (takeS_spec _ (by simpa only [hoare] using hz₂) (n * X * X)
    (by simp only [hoare, hdd₂]; exact hD)
    (by simp (disch := decide) only [hoare, hfr₂.get_eq]; exact hbd)) ?_
  rintro s₄ c₄ ⟨htk₄, hfr₄, hc₄⟩
  simp (disch := decide) only [hoare, hfr₂.get_eq, ha₂, hdd₂] at htk₄
  have f₄ : Frame findRegs s₂ s₄ := by
    simpa only [hoare] using hfr₄.mono (rs := findRegs) (by decide)
  unfold updS
  refine Run.ite_cases (fun hc' => ?_) (fun hc' => ?_)
  · simp only [hoare] at hc'
    simp (disch := decide) only [hoare, hfr₄.get_eq, hfr₂.get_eq, ha₂, hdd₂, hpp₂, hz, h1]
    refine ⟨Or.inl ?_, f₂.trans f₄, by unfold entryCost; omega⟩
    by_contra h
    rw [if_neg h] at htk₄
    exact hc' htk₄
  · simp only [hoare] at hc'
    simp (disch := decide) only [hoare, hfr₄.get_eq, hfr₂.get_eq, ha₂, hdd₂, hpp₂, hz, h1]
    refine ⟨Or.inr ?_, f₂.trans f₄, by unfold entryCost; omega⟩
    intro h
    rw [if_pos h, hc'] at htk₄
    exact absurd htk₄ (by decide)

end HermiteSVP.Candidate
