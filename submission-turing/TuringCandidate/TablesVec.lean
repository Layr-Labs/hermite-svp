import TuringCandidate.ProgSpec
import TuringCandidate.TablesMath

/-!
# The vector loops of the table-building code

Each `forN` loop of `makeRep`, `makeEntry`, `makeTable`, `makeRank` is specified here in terms
of raw memory cells, with its frame and its exact instruction budget.
-/

namespace HermiteSVP.Candidate

open Stmt

/-! ## Transporting the representation predicates along a frame -/

theorem Consts.frame {s s' : LState} {n : ℕ} {rs : List ℕ} (h : Consts s n)
    (hfr : FrameMem rs s s')
    (hrs : R.zero ∉ rs ∧ R.one ∉ rs ∧ R.two ∉ rs ∧ R.n ∉ rs := by decide) : Consts s' n :=
  ⟨(hfr.get_eq hrs.1).trans h.1, (hfr.get_eq hrs.2.1).trans h.2.1,
    (hfr.get_eq hrs.2.2.1).trans h.2.2.1, (hfr.get_eq hrs.2.2.2).trans h.2.2.2⟩

theorem VecAt.frame {s s' : LState} {n : ℕ} {r : ℕ} {v : Vec n} {rs : List ℕ} (h : VecAt s r v)
    (hfr : FrameMem rs s s') (hr : r ∉ rs := by decide) : VecAt s' r v :=
  fun i => (hfr.mem_eq hr _).trans (h i)

theorem ColsAt.frame {s s' : LState} {n : ℕ} {cols : ℕ → Vec n} {rs : List ℕ} (h : ColsAt s cols)
    (hfr : FrameMem rs s s') (hr : R.cols ∉ rs := by decide) : ColsAt s' cols :=
  fun j i hj => (hfr.mem_eq hr _).trans (h j i hj)

theorem TableState.frame {s s' : LState} {n : ℕ} {V : List (Vec n)} {rs : List ℕ}
    (h : TableState s V) (hfr : FrameMem rs s s')
    (hrs : R.tab ∉ rs ∧ R.par ∉ rs ∧ R.count ∉ rs := by decide) : TableState s' V := by
  obtain ⟨hp, hc, ht⟩ := h
  have e : s'.get R.par = s.get R.par := hfr.get_eq hrs.2.1
  refine ⟨by rw [e]; exact hp, (hfr.get_eq hrs.2.2).trans hc, ?_⟩
  intro e' he i
  rw [e, hfr.mem_eq hrs.1]
  exact ht e' he i

theorem Frame.get_of {rs : List ℕ} {s s' : LState} (h : Frame rs s s') {r : ℕ} (hr : r ∉ rs)
    {v : ℤ} (hv : s.get r = v) : s'.get r = v := (h.get_eq hr).trans hv

theorem FrameMem.get_of {rs : List ℕ} {s s' : LState} (h : FrameMem rs s s') {r : ℕ}
    (hr : r ∉ rs) {v : ℤ} (hv : s.get r = v) : s'.get r = v := (h.get_eq hr).trans hv

/-- Give a name to the current state of a `Run` goal. -/
theorem Run.name {S : Stmt} {s : LState} {Q : LState → ℕ → Prop}
    (h : ∀ s₀, s₀ = s → Run S s₀ Q) : Run S s Q := h s rfl

theorem VecAt.nat {s : LState} {n : ℕ} {r : ℕ} {v : Vec n} (h : VecAt s r v) (j : ℕ)
    (hj : j < n) : s.mem r j = v ⟨j, hj⟩ := h ⟨j, hj⟩

theorem vecAt_of_nat {s : LState} {n : ℕ} {r : ℕ} {v : Vec n}
    (h : ∀ (j : ℕ) (hj : j < n), s.mem r j = v ⟨j, hj⟩) : VecAt s r v :=
  fun i => h i i.2

/-! ## The loops -/

/-- `r := 0`. -/
theorem zeroR_spec (n : ℕ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1) :
    Run (forN (.put R.r R.i R.zero)) s (fun s' t =>
      (∀ j : ℕ, j < n → s'.mem R.r j = 0) ∧ Frame [R.i, R.x, R.idx, R.r] s s' ∧
      t ≤ n * 13 + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ => (∀ j : ℕ, j < k → s₁.mem R.r j = 0) ∧
      Frame [R.i, R.x, R.idx, R.r] s s₁) 4 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hr₁, hfr₁⟩ hi hx ho
    have hz₁ : s₁.get R.zero = 0 := (hfr₁.get_eq (by decide)).trans hz
    simp only [hoare, hi, hx, ho, hz₁]
    refine ⟨fun j hj => ?_, hfr₁⟩
    split_ifs with hjk
    · rfl
    · exact hr₁ j (by omega)
  · simp only [hoare]
    exact fun j hj => absurd hj (Nat.not_lt_zero j)
  · rintro s' t ⟨⟨hr', hfr'⟩, -, -, -, ht⟩
    exact ⟨hr', hfr', ht⟩

/-- `r := r + cols[pp ..]`. -/
theorem addCol_spec (n : ℕ) (p₀ : ℤ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1) (hp : s.get R.pp = p₀) :
    Run (forN (.get R.u R.r R.i ;; .get R.v R.cols R.pp ;; .add R.u R.u R.v ;;
        .put R.r R.i R.u ;; inc R.pp)) s (fun s' t =>
      (∀ j : ℕ, j < n → s'.mem R.r j = s.mem R.r j + s.mem R.cols (p₀ + j)) ∧
      Frame [R.i, R.x, R.u, R.v, R.idx, R.r, R.pp] s s' ∧ t ≤ n * 25 + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ => s₁.get R.pp = p₀ + k ∧
      (∀ j : ℕ, j < k → s₁.mem R.r j = s.mem R.r j + s.mem R.cols (p₀ + j)) ∧
      (∀ j : ℕ, k ≤ j → s₁.mem R.r j = s.mem R.r j) ∧
      Frame [R.i, R.x, R.u, R.v, R.idx, R.r, R.pp] s s₁) 16 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hp₁, hr₁, hr₂, hfr₁⟩ hi hx ho
    have hcols : ∀ q, s₁.mem R.cols q = s.mem R.cols q := fun q => hfr₁.mem_eq (by decide) q
    simp only [hoare, hi, hx, ho, hp₁, hcols]
    refine ⟨by push_cast; ring, fun j hj => ?_, fun j hj => ?_, hfr₁⟩
    · split_ifs with hjk
      · rw [hr₂ k le_rfl, hjk]
      · exact hr₁ j (by omega)
    · rw [if_neg (by omega)]
      exact hr₂ j (by omega)
  · simp only [hoare, hp]
    exact ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => trivial⟩
  · rintro s' t ⟨⟨-, hr', -, hfr'⟩, -, -, -, ht⟩
    exact ⟨hr', hfr', ht⟩

/-- `r := r + g`. -/
theorem addG_spec (n : ℕ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1) :
    Run (forN (.get R.u R.r R.i ;; .get R.v R.g R.i ;; .add R.u R.u R.v ;;
        .put R.r R.i R.u)) s (fun s' t =>
      (∀ j : ℕ, j < n → s'.mem R.r j = s.mem R.r j + s.mem R.g j) ∧
      Frame [R.i, R.x, R.u, R.v, R.idx, R.r] s s' ∧ t ≤ n * 22 + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ =>
      (∀ j : ℕ, j < k → s₁.mem R.r j = s.mem R.r j + s.mem R.g j) ∧
      (∀ j : ℕ, k ≤ j → s₁.mem R.r j = s.mem R.r j) ∧
      Frame [R.i, R.x, R.u, R.v, R.idx, R.r] s s₁) 13 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hr₁, hr₂, hfr₁⟩ hi hx ho
    have hg : ∀ q, s₁.mem R.g q = s.mem R.g q := fun q => hfr₁.mem_eq (by decide) q
    simp only [hoare, hi, hx, ho, hg]
    refine ⟨fun j hj => ?_, fun j hj => ?_, hfr₁⟩
    · split_ifs with hjk
      · rw [hr₂ k le_rfl, hjk]
      · exact hr₁ j (by omega)
    · rw [if_neg (by omega)]
      exact hr₂ j (by omega)
  · simp only [hoare]
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => trivial⟩
  · rintro s' t ⟨⟨hr', -, hfr'⟩, -, -, -, ht⟩
    exact ⟨hr', hfr', ht⟩

/-- `ca := t; r := r - 2 g`. -/
theorem saveSub_spec (n : ℕ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1) :
    Run (forN (.get R.u R.t R.i ;; .put R.ca R.i R.u ;;
        .get R.u R.r R.i ;; .get R.v R.g R.i ;; .sub R.u R.u R.v ;; .sub R.u R.u R.v ;;
        .put R.r R.i R.u)) s (fun s' t =>
      (∀ j : ℕ, j < n → s'.mem R.ca j = s.mem R.t j) ∧
      (∀ j : ℕ, j < n → s'.mem R.r j = s.mem R.r j - s.mem R.g j - s.mem R.g j) ∧
      Frame [R.i, R.x, R.u, R.v, R.idx, R.ca, R.r] s s' ∧ t ≤ n * 32 + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ =>
      (∀ j : ℕ, j < k → s₁.mem R.ca j = s.mem R.t j) ∧
      (∀ j : ℕ, j < k → s₁.mem R.r j = s.mem R.r j - s.mem R.g j - s.mem R.g j) ∧
      (∀ j : ℕ, k ≤ j → s₁.mem R.r j = s.mem R.r j) ∧
      Frame [R.i, R.x, R.u, R.v, R.idx, R.ca, R.r] s s₁) 23 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hc₁, hr₁, hr₂, hfr₁⟩ hi hx ho
    have hg : ∀ q, s₁.mem R.g q = s.mem R.g q := fun q => hfr₁.mem_eq (by decide) q
    have ht : ∀ q, s₁.mem R.t q = s.mem R.t q := fun q => hfr₁.mem_eq (by decide) q
    simp only [hoare, hi, hx, ho, hg, ht]
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, hfr₁⟩
    · split_ifs with hjk
      · rw [hjk]
      · exact hc₁ j (by omega)
    · split_ifs with hjk
      · rw [hr₂ k le_rfl, hjk]
      · exact hr₁ j (by omega)
    · rw [if_neg (by omega)]
      exact hr₂ j (by omega)
  · simp only [hoare]
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => absurd hj (Nat.not_lt_zero j),
      fun _ _ => trivial⟩
  · rintro s' t ⟨⟨hc', hr', -, hfr'⟩, -, -, -, ht⟩
    exact ⟨hc', hr', hfr', ht⟩

/-- `g := cols[p ..]`. -/
theorem copyCol_spec (n : ℕ) (p₀ : ℤ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1) (hp : s.get R.p = p₀) :
    Run (forN (.get R.u R.cols R.p ;; .put R.g R.i R.u ;; inc R.p)) s (fun s' t =>
      (∀ j : ℕ, j < n → s'.mem R.g j = s.mem R.cols (p₀ + j)) ∧
      Frame [R.i, R.x, R.u, R.idx, R.g, R.p] s s' ∧ t ≤ n * 19 + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ => s₁.get R.p = p₀ + k ∧
      (∀ j : ℕ, j < k → s₁.mem R.g j = s.mem R.cols (p₀ + j)) ∧
      Frame [R.i, R.x, R.u, R.idx, R.g, R.p] s s₁) 10 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hp₁, hg₁, hfr₁⟩ hi hx ho
    have hcols : ∀ q, s₁.mem R.cols q = s.mem R.cols q := fun q => hfr₁.mem_eq (by decide) q
    simp only [hoare, hi, hx, ho, hp₁, hcols]
    refine ⟨by push_cast; ring, fun j hj => ?_, hfr₁⟩
    split_ifs with hjk
    · rw [hjk]
    · exact hg₁ j (by omega)
  · simp only [hoare, hp]
    exact ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  · rintro s' t ⟨⟨-, hg', hfr'⟩, -, -, -, ht⟩
    exact ⟨hg', hfr', ht⟩

/-- `g := 2 g`. -/
theorem doubleG_spec (n : ℕ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1) :
    Run (forN (.get R.u R.g R.i ;; .add R.u R.u R.u ;; .put R.g R.i R.u)) s (fun s' t =>
      (∀ j : ℕ, j < n → s'.mem R.g j = s.mem R.g j + s.mem R.g j) ∧
      Frame [R.i, R.x, R.u, R.idx, R.g] s s' ∧ t ≤ n * 19 + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ =>
      (∀ j : ℕ, j < k → s₁.mem R.g j = s.mem R.g j + s.mem R.g j) ∧
      (∀ j : ℕ, k ≤ j → s₁.mem R.g j = s.mem R.g j) ∧
      Frame [R.i, R.x, R.u, R.idx, R.g] s s₁) 10 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hr₁, hr₂, hfr₁⟩ hi hx ho
    simp only [hoare, hi, hx, ho]
    refine ⟨fun j hj => ?_, fun j hj => ?_, hfr₁⟩
    · split_ifs with hjk
      · rw [hr₂ k le_rfl, hjk]
      · exact hr₁ j (by omega)
    · rw [if_neg (by omega)]
      exact hr₂ j (by omega)
  · simp only [hoare]
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => trivial⟩
  · rintro s' t ⟨⟨hr', -, hfr'⟩, -, -, -, ht⟩
    exact ⟨hr', hfr', ht⟩

/-- `g := g / 2`. -/
theorem halveG_spec (n : ℕ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1) :
    Run (forN (.get R.u R.g R.i ;; .half R.u R.u ;; .put R.g R.i R.u)) s (fun s' t =>
      (∀ j : ℕ, j < n → s'.mem R.g j = s.mem R.g j / 2) ∧
      Frame [R.i, R.x, R.u, R.idx, R.g] s s' ∧ t ≤ n * 19 + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ =>
      (∀ j : ℕ, j < k → s₁.mem R.g j = s.mem R.g j / 2) ∧
      (∀ j : ℕ, k ≤ j → s₁.mem R.g j = s.mem R.g j) ∧
      Frame [R.i, R.x, R.u, R.idx, R.g] s s₁) 10 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hr₁, hr₂, hfr₁⟩ hi hx ho
    simp only [hoare, hi, hx, ho]
    refine ⟨fun j hj => ?_, fun j hj => ?_, hfr₁⟩
    · split_ifs with hjk
      · rw [hr₂ k le_rfl, hjk]
      · exact hr₁ j (by omega)
    · rw [if_neg (by omega)]
      exact hr₂ j (by omega)
  · simp only [hoare]
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => trivial⟩
  · rintro s' t ⟨⟨hr', -, hfr'⟩, -, -, -, ht⟩
    exact ⟨hr', hfr', ht⟩

/-- The table entry: `tab[q + 2 j] := (d < 0 ? t : ca)[j]`. -/
theorem writeEntry_spec (n : ℕ) (q₀ : ℤ) (s : LState) (hn : s.get R.n = n)
    (hz : s.get R.zero = 0) (h1 : s.get R.one = 1) (h2 : s.get R.two = 2)
    (hq : s.get R.q = q₀) :
    Run (forN (.ite (.neg R.d) (.get R.u R.t R.i) (.get R.u R.ca R.i) ;;
        .put R.tab R.q R.u ;; .add R.q R.q R.two)) s (fun s' t =>
      (∀ j : ℕ, j < n → s'.mem R.tab (q₀ + 2 * j) =
        if s.get R.d < 0 then s.mem R.t j else s.mem R.ca j) ∧
      (∀ z : ℤ, (∀ j : ℕ, j < n → z ≠ q₀ + 2 * j) → s'.mem R.tab z = s.mem R.tab z) ∧
      s'.get R.q = q₀ + 2 * n ∧
      Frame [R.i, R.x, R.u, R.idx, R.tab, R.q] s s' ∧ t ≤ n * 22 + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ => s₁.get R.q = q₀ + 2 * k ∧
      (∀ j : ℕ, j < k → s₁.mem R.tab (q₀ + 2 * j) =
        if s.get R.d < 0 then s.mem R.t j else s.mem R.ca j) ∧
      (∀ z : ℤ, (∀ j : ℕ, j < k → z ≠ q₀ + 2 * j) → s₁.mem R.tab z = s.mem R.tab z) ∧
      Frame [R.i, R.x, R.u, R.idx, R.tab, R.q] s s₁) 13 ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hq₁, ht₁, ht₂, hfr₁⟩ hi hx ho
    have htt : ∀ q, s₁.mem R.t q = s.mem R.t q := fun q => hfr₁.mem_eq (by decide) q
    have hca : ∀ q, s₁.mem R.ca q = s.mem R.ca q := fun q => hfr₁.mem_eq (by decide) q
    have hd : s₁.get R.d = s.get R.d := hfr₁.get_eq (by decide)
    have h2₁ : s₁.get R.two = 2 := (hfr₁.get_eq (by decide)).trans h2
    rw [Run.seq_iff]
    refine Run.ite_cases (fun hc => ?_) (fun hc => ?_)
    · simp only [hoare, hd] at hc
      simp only [hoare, hi, hx, ho, hq₁, htt, h2₁, if_pos hc]
      simp only [if_pos hc] at ht₁
      refine ⟨by push_cast; ring, fun j hj => ?_, fun z hz' => ?_, hfr₁⟩
      · split_ifs with hjk
        · have : j = k := by omega
          rw [this]
        · exact ht₁ j (by omega)
      · rw [if_neg (hz' k (by omega))]
        exact ht₂ z (fun j hj => hz' j (by omega))
    · simp only [hoare, hd] at hc
      simp only [hoare, hi, hx, ho, hq₁, hca, h2₁, if_neg hc]
      simp only [if_neg hc] at ht₁
      refine ⟨by push_cast; ring, fun j hj => ?_, fun z hz' => ?_, hfr₁⟩
      · split_ifs with hjk
        · have : j = k := by omega
          rw [this]
        · exact ht₁ j (by omega)
      · rw [if_neg (hz' k (by omega))]
        exact ht₂ z (fun j hj => hz' j (by omega))
  · simp only [hoare, hq]
    exact ⟨by simp, fun j hj => absurd hj (Nat.not_lt_zero j), fun z _ => trivial⟩
  · rintro s' t ⟨⟨hq', ht', ht'', hfr'⟩, -, -, -, ht⟩
    exact ⟨ht', ht'', hq', hfr', ht⟩

/-- Regions written by the norm loop. -/
abbrev normRegs_tb : List ℕ := [R.i, R.x, R.u, R.v, R.na, R.nb, R.ma, R.mb, R.mh, R.md, R.mp]

/-- `na += ⟨ca, ca⟩; nb += ⟨t, t⟩`. -/
theorem norms_spec (n X : ℕ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1)
    (hca : ∀ j : ℕ, j < n → (s.mem R.ca j).natAbs ≤ X)
    (ht : ∀ j : ℕ, j < n → (s.mem R.t j).natAbs ≤ X) :
    Run (forN (.get R.u R.ca R.i ;; mulS R.v R.u R.u ;; .add R.na R.na R.v ;;
        .get R.u R.t R.i ;; mulS R.v R.u R.u ;; .add R.nb R.nb R.v)) s (fun s' t =>
      s'.get R.na = s.get R.na + ∑ j ∈ Finset.range n, s.mem R.ca j * s.mem R.ca j ∧
      s'.get R.nb = s.get R.nb + ∑ j ∈ Finset.range n, s.mem R.t j * s.mem R.t j ∧
      Frame normRegs_tb s s' ∧ t ≤ n * (80 * Nat.size X + 141) + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ =>
      s₁.get R.na = s.get R.na + ∑ j ∈ Finset.range k, s.mem R.ca j * s.mem R.ca j ∧
      s₁.get R.nb = s.get R.nb + ∑ j ∈ Finset.range k, s.mem R.t j * s.mem R.t j ∧
      Frame normRegs_tb s s₁) (80 * Nat.size X + 132) ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hna, hnb, hfr₁⟩ hi hx ho
    have hz₁ : s₁.get R.zero = 0 := (hfr₁.get_eq (by decide)).trans hz
    have hcam : ∀ q, s₁.mem R.ca q = s.mem R.ca q := fun q => hfr₁.mem_eq (by decide) q
    have htm : ∀ q, s₁.mem R.t q = s.mem R.t q := fun q => hfr₁.mem_eq (by decide) q
    simp only [hoare, hi, hcam]
    refine Run.mono (mulS_spec R.v R.u R.u _ (by simpa only [hoare] using hz₁) (by decide)) ?_
    rintro s₂ t₂ ⟨hv₂, hfr₂, ht₂⟩
    simp only [hoare] at hv₂ ht₂
    have hi₂ : s₂.get R.i = k := hfr₂.get_of (by decide) (by simpa only [hoare] using hi)
    have hx₂ : s₂.get R.x = (n : ℤ) - k := hfr₂.get_of (by decide) (by simpa only [hoare] using hx)
    have ho₂ : s₂.get R.one = 1 := hfr₂.get_of (by decide) (by simpa only [hoare] using ho)
    have hz₂ : s₂.get R.zero = 0 := hfr₂.get_of (by decide) (by simpa only [hoare] using hz₁)
    have hna₂ := hfr₂.get_of (r := R.na) (by decide) (by simpa only [hoare] using hna)
    have hnb₂ := hfr₂.get_of (r := R.nb) (by decide) (by simpa only [hoare] using hnb)
    have htm₂ : ∀ q, s₂.mem R.t q = s.mem R.t q := fun q =>
      (hfr₂.mem_eq (by decide) q).trans (by simpa only [hoare] using htm q)
    have hfr₂' : Frame normRegs_tb s₁ s₂ := Frame.trans' (rs₁ := normRegs_tb) (by simp only [hoare]) hfr₂
    simp only [hoare, hi₂, htm₂]
    refine Run.mono (mulS_spec R.v R.u R.u _ (by simpa only [hoare] using hz₂) (by decide)) ?_
    rintro s₃ t₃ ⟨hv₃, hfr₃, ht₃⟩
    simp only [hoare] at hv₃ ht₃
    have hi₃ : s₃.get R.i = k := hfr₃.get_of (by decide) (by simpa only [hoare] using hi₂)
    have hx₃ : s₃.get R.x = (n : ℤ) - k := hfr₃.get_of (by decide) (by simpa only [hoare] using hx₂)
    have ho₃ : s₃.get R.one = 1 := hfr₃.get_of (by decide) (by simpa only [hoare] using ho₂)
    have hna₃ : s₃.get R.na = s₂.get R.na + s₂.get R.v :=
      hfr₃.get_of (by decide) (by simp only [hoare])
    have hnb₃ := hfr₃.get_of (r := R.nb) (by decide) (by simpa only [hoare] using hnb₂)
    have hfr₃' : Frame normRegs_tb s₁ s₃ :=
      hfr₂'.trans (Frame.trans' (rs₁ := normRegs_tb) (by simp only [hoare]) hfr₃)
    have hs₂ := Nat.size_le_size (hca k hk)
    have hs₃ := Nat.size_le_size (ht k hk)
    refine ⟨⟨?_, ?_, hfr₁.trans hfr₃'⟩, hi₃, hx₃, ho₃, by omega⟩
    · rw [hna₃, hna₂, hv₂, Finset.sum_range_succ]; ring
    · rw [hnb₃, hv₃, Finset.sum_range_succ]; ring
  · simp only [hoare]
    simp
  · rintro s' t ⟨⟨hna', hnb', hfr'⟩, -, -, -, ht⟩
    exact ⟨hna', hnb', hfr', by omega⟩

end HermiteSVP.Candidate
