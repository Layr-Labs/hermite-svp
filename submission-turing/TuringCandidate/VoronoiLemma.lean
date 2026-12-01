import TuringCandidate.Defs

/-!
# The Voronoi lemma, the reduction step and one stage of the slicer

Everything is over `ℤ`.
-/

namespace HermiteSVP.Candidate

open Matrix

variable {n : ℕ}

/-! ## Elementary facts -/

theorem dot_self_nonneg (v : Vec n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem dot_self_pos {v : Vec n} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dot_self_nonneg v) fun h => hv (dotProduct_self_eq_zero.1 h.symm)

theorem mem_lat {G : ℕ → Vec n} {k : ℕ} {v : Vec n} :
    v ∈ lat G k ↔ ∃ z : ℕ → ℤ, v = comb G k z := Iff.rfl

theorem inTwo_iff {L : AddSubgroup (Vec n)} {y : Vec n} :
    InTwo L y ↔ ∃ x ∈ L, y = x + x := by
  simp only [InTwo, two_nsmul]

theorem dot_add_self (a b : Vec n) :
    (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
  simp only [add_dotProduct, dotProduct_add, dotProduct_comm b a]; ring

/-! ## The Voronoi lemma -/

theorem voronoi_aux {L : AddSubgroup (Vec n)} {V : List (Vec n)} (hV : IsTable L V)
    (t : Vec n) (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ v ∈ V, 2 * q * |t ⬝ᵥ v| ≤ p * (v ⬝ᵥ v)) :
    ∀ N : ℕ, ∀ y ∈ L, y ⬝ᵥ y < N → 2 * q * (t ⬝ᵥ y) ≤ p * (y ⬝ᵥ y) := by
  intro N
  induction N with
  | zero =>
    intro y _ hy
    exact absurd hy (not_lt.2 (by simpa using dot_self_nonneg y))
  | succ N ih =>
    intro y hyL hyN
    have hyN' : y ⬝ᵥ y ≤ N := by push_cast at hyN; omega
    by_cases h2 : InTwo L y
    · obtain ⟨x, hxL, rfl⟩ := inTwo_iff.1 h2
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hxpos := dot_self_pos hx0
        have hyy : (x + x) ⬝ᵥ (x + x) = 4 * (x ⬝ᵥ x) := by
          rw [dot_add_self]; ring
        have hty : t ⬝ᵥ (x + x) = 2 * (t ⬝ᵥ x) := by
          rw [dotProduct_add]; ring
        have hx := ih x hxL (by rw [hyy] at hyN'; linarith)
        rw [hyy, hty]
        nlinarith [mul_nonneg hp hxpos.le]
    · obtain ⟨v, hvV, hin, hle⟩ := hV.cover y hyL h2
      obtain ⟨x, hxL, hx⟩ := inTwo_iff.1 hin
      obtain rfl : y = x + x + v := eq_add_of_sub_eq hx
      have hvL := hV.mem v hvV
      have hv0 := hV.ne_zero v hvV
      have hv := h v hvV
      have h2q : 0 ≤ 2 * q := by linarith
      by_cases hx0 : x = 0
      · subst hx0
        rw [zero_add, zero_add]
        exact le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) h2q) hv
      · by_cases ha0 : x + v = 0
        · obtain rfl : x = -v := eq_neg_of_add_eq_zero_left ha0
          have e : -v + -v + v = -v := by abel
          rw [e, dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg]
          exact le_trans (mul_le_mul_of_nonneg_left (neg_le_abs _) h2q) hv
        · have hxpos := dot_self_pos hx0
          have hapos := dot_self_pos ha0
          have haL : x + v ∈ L := L.add_mem hxL hvL
          have hvpos := dot_self_pos hv0
          have hyy : (x + x + v) ⬝ᵥ (x + x + v) =
              4 * (x ⬝ᵥ x) + 4 * (x ⬝ᵥ v) + v ⬝ᵥ v := by
            rw [dot_add_self, dot_add_self, add_dotProduct]; ring
          have haa : (x + v) ⬝ᵥ (x + v) = x ⬝ᵥ x + 2 * (x ⬝ᵥ v) + v ⬝ᵥ v :=
            dot_add_self x v
          have hty : t ⬝ᵥ (x + x + v) = t ⬝ᵥ (x + v) + t ⬝ᵥ x := by
            simp only [dotProduct_add]; ring
          rw [hyy] at hle hyN'
          have hxv : 0 ≤ x ⬝ᵥ x + x ⬝ᵥ v := by linarith
          have h1 := ih (x + v) haL (by rw [haa]; linarith)
          have h3 := ih x hxL (by linarith)
          rw [hyy, hty]
          rw [haa] at h1
          nlinarith [mul_nonneg hp hxv]

theorem voronoi_lemma {L : AddSubgroup (Vec n)} {V : List (Vec n)} (hV : IsTable L V)
    (t : Vec n) (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ v ∈ V, 2 * q * |t ⬝ᵥ v| ≤ p * (v ⬝ᵥ v)) :
    ∀ y ∈ L, 2 * q * (t ⬝ᵥ y) ≤ p * (y ⬝ᵥ y) := by
  intro y hy
  have h0 := dot_self_nonneg y
  refine voronoi_aux hV t p q hp hq h ((y ⬝ᵥ y).toNat + 1) y hy ?_
  push_cast
  rw [Int.toNat_of_nonneg h0]
  linarith

/-! ## The best entry -/

theorem ratio_trans {a b c α β γ : ℤ} (hβ : 0 < β) (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (h1 : a * β ≤ b * α) (h2 : b * γ ≤ c * β) : a * γ ≤ c * α := by
  have h3 := mul_le_mul_of_nonneg_right h1 hγ
  have h4 := mul_le_mul_of_nonneg_right h2 hα
  have h5 : β * (a * γ) ≤ β * (c * α) := by linarith
  exact le_of_mul_le_mul_left h5 hβ

theorem better_spec (t b v : Vec n) :
    (better t b v = b ∨ better t b v = v) ∧
    |t ⬝ᵥ b| * (better t b v ⬝ᵥ better t b v) ≤ |t ⬝ᵥ better t b v| * (b ⬝ᵥ b) ∧
    |t ⬝ᵥ v| * (better t b v ⬝ᵥ better t b v) ≤ |t ⬝ᵥ better t b v| * (v ⬝ᵥ v) := by
  unfold better
  split_ifs with h
  · exact ⟨Or.inr rfl, h.le, le_rfl⟩
  · exact ⟨Or.inl rfl, le_rfl, not_lt.1 h⟩

theorem foldl_better_spec (t : Vec n) : ∀ (V : List (Vec n)) (b : Vec n), 0 < b ⬝ᵥ b →
    (∀ v ∈ V, 0 < v ⬝ᵥ v) →
    (V.foldl (better t) b = b ∨ V.foldl (better t) b ∈ V) ∧
    0 < V.foldl (better t) b ⬝ᵥ V.foldl (better t) b ∧
    ∀ v ∈ b :: V, |t ⬝ᵥ v| * (V.foldl (better t) b ⬝ᵥ V.foldl (better t) b)
        ≤ |t ⬝ᵥ V.foldl (better t) b| * (v ⬝ᵥ v) := by
  intro V
  induction V with
  | nil =>
    intro b hb _
    refine ⟨Or.inl rfl, hb, ?_⟩
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact le_rfl
  | cons v V ih =>
    intro b hb hV
    have hv : 0 < v ⬝ᵥ v := hV v (List.mem_cons_self ..)
    obtain ⟨hb', h1, h2⟩ := better_spec t b v
    have hb'pos : 0 < better t b v ⬝ᵥ better t b v := by
      rcases hb' with e | e <;> rw [e] <;> assumption
    obtain ⟨hr, hrpos, hall⟩ := ih (better t b v) hb'pos
      (fun w hw => hV w (List.mem_cons_of_mem _ hw))
    rw [List.foldl_cons]
    have hmid := hall _ (List.mem_cons_self ..)
    refine ⟨?_, hrpos, ?_⟩
    · rcases hr with e | e
      · rcases hb' with e' | e'
        · exact Or.inl (e.trans e')
        · exact Or.inr (by rw [e, e']; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ e)
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ratio_trans hb'pos hb.le hrpos.le h1 hmid
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact ratio_trans hb'pos hv.le hrpos.le h2 hmid
        · exact hall w (List.mem_cons_of_mem _ hw)

theorem best_spec (t : Vec n) (V : List (Vec n)) (hpos : ∀ v ∈ V, 0 < v ⬝ᵥ v) :
    (V = [] ∧ best t V = none) ∨
    ∃ b ∈ V, best t V = some b ∧ ∀ v ∈ V, |t ⬝ᵥ v| * (b ⬝ᵥ b) ≤ |t ⬝ᵥ b| * (v ⬝ᵥ v) := by
  cases V with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons v V =>
    right
    obtain ⟨hr, _, hall⟩ := foldl_better_spec t V v (hpos v (List.mem_cons_self ..))
      (fun w hw => hpos w (List.mem_cons_of_mem _ hw))
    refine ⟨V.foldl (better t) v, ?_, rfl, hall⟩
    rcases hr with e | e
    · rw [e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ e

/-! ## One reduction step -/

theorem sign_facts {a : ℤ} (ha : a ≠ 0) :
    Int.sign a * Int.sign a = 1 ∧ Int.sign a * a = |a| := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h]; constructor <;> ring
  · rw [Int.sign_eq_one_of_pos h, abs_of_pos h]; constructor <;> ring

theorem step_norm {s : ℤ} (hs : 0 < s) (t v : Vec n)
    (hlt : s * (v ⬝ᵥ v) < 2 * |t ⬝ᵥ v|) :
    (t - (s * Int.sign (t ⬝ᵥ v)) • v) ⬝ᵥ (t - (s * Int.sign (t ⬝ᵥ v)) • v) =
      t ⬝ᵥ t - s * (2 * |t ⬝ᵥ v| - s * (v ⬝ᵥ v)) := by
  have hvv := dot_self_nonneg v
  have htv : t ⬝ᵥ v ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlt
    nlinarith [mul_nonneg hs.le hvv]
  obtain ⟨h1, h2⟩ := sign_facts htv
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v t]
  rw [← h2]
  generalize Int.sign (t ⬝ᵥ v) = σ at h1 ⊢
  linear_combination (s * s * (v ⬝ᵥ v)) * h1

theorem step_core {L : AddSubgroup (Vec n)} {V : List (Vec n)} (hV : IsTable L V)
    {s : ℤ} (hs : 0 < s) {t : Vec n} (ht : Cell L (2 * s) t) {v : Vec n} (hvV : v ∈ V)
    (hmax : ∀ w ∈ V, |t ⬝ᵥ w| * (v ⬝ᵥ v) ≤ |t ⬝ᵥ v| * (w ⬝ᵥ w))
    (hlt : s * (v ⬝ᵥ v) < 2 * |t ⬝ᵥ v|) :
    Cell L (2 * s) (t - (s * Int.sign (t ⬝ᵥ v)) • v) ∧
    (t - (s * Int.sign (t ⬝ᵥ v)) • v) ⬝ᵥ (t - (s * Int.sign (t ⬝ᵥ v)) • v) < t ⬝ᵥ t ∧
    ∃ x ∈ L, (t - (s * Int.sign (t ⬝ᵥ v)) • v) - t = s • x := by
  have hvL := hV.mem v hvV
  have hq : 0 < v ⬝ᵥ v := dot_self_pos (hV.ne_zero v hvV)
  have htv : t ⬝ᵥ v ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlt
    nlinarith [mul_pos hs hq]
  obtain ⟨hσσ, hσt⟩ := sign_facts htv
  have hP : 0 < |t ⬝ᵥ v| := abs_pos.2 htv
  refine ⟨?_, ?_, ?_⟩
  · -- the new vector stays in the doubled cell
    have star := voronoi_lemma hV t (2 * |t ⬝ᵥ v|) (v ⬝ᵥ v) (by linarith) hq.le
      (fun w hw => by nlinarith [hmax w hw])
    generalize Int.sign (t ⬝ᵥ v) = σ at hσσ hσt ⊢
    have huL : σ • v ∈ L := L.zsmul_mem hvL σ
    have htu : t ⬝ᵥ (σ • v) = |t ⬝ᵥ v| := by
      rw [dotProduct_smul, smul_eq_mul, hσt]
    have huu : (σ • v) ⬝ᵥ (σ • v) = v ⬝ᵥ v := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hσσ, one_mul]
    have hPs : |t ⬝ᵥ v| ≤ s * (v ⬝ᵥ v) := by
      have := ht (σ • v) huL
      rw [htu, huu] at this
      linarith
    intro y hy
    have hD := dot_self_nonneg y
    have hA := star y hy
    have hB := star (y + σ • v) (L.add_mem hy huL)
    rw [dotProduct_add, htu, dot_add_self, huu] at hB
    have hyu : y ⬝ᵥ (σ • v) = σ * (v ⬝ᵥ y) := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [hyu] at hB
    have hgoal : (t - (s * σ) • v) ⬝ᵥ y = t ⬝ᵥ y - s * (σ * (v ⬝ᵥ y)) := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_assoc]
    rw [hgoal]
    generalize t ⬝ᵥ y = T at *
    generalize y ⬝ᵥ y = D at *
    generalize σ * (v ⬝ᵥ y) = E at *
    generalize |t ⬝ᵥ v| = P at *
    generalize v ⬝ᵥ v = q at *
    have h1 : P * (q * T) ≤ P * (P * D + s * q * E) := by
      have e1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 2 * P - s * q by linarith)
      have e2 := mul_le_mul_of_nonneg_left hB (show 0 ≤ s * q by nlinarith)
      nlinarith
    have h2 : q * T ≤ P * D + s * q * E := le_of_mul_le_mul_left h1 hP
    have h3 : q * T ≤ q * (s * D + s * E) := by
      have := mul_le_mul_of_nonneg_right hPs hD
      nlinarith
    have h4 := le_of_mul_le_mul_left h3 hq
    linarith
  · rw [step_norm hs t v hlt]
    nlinarith [mul_pos hs (show 0 < 2 * |t ⬝ᵥ v| - s * (v ⬝ᵥ v) by linarith)]
  · refine ⟨-(Int.sign (t ⬝ᵥ v) • v), L.neg_mem (L.zsmul_mem hvL _), ?_⟩
    rw [smul_neg, smul_smul]
    abel

theorem stepAt_norm_le (V : List (Vec n)) {s : ℤ} (hs : 0 < s) (t : Vec n) :
    (stepAt V s t) ⬝ᵥ (stepAt V s t) ≤ t ⬝ᵥ t := by
  unfold stepAt
  cases best t V with
  | none => exact le_rfl
  | some v =>
    simp only
    split_ifs with hlt
    · rw [step_norm hs t v hlt]
      nlinarith [mul_pos hs (show 0 < 2 * |t ⬝ᵥ v| - s * (v ⬝ᵥ v) by linarith)]
    · exact le_rfl

theorem step_spec {L : AddSubgroup (Vec n)} {V : List (Vec n)} (hV : IsTable L V)
    {s : ℤ} (hs : 0 < s) {t : Vec n} (ht : Cell L (2 * s) t) :
    (stepAt V s t = t ∧ Cell L s t) ∨
    (Cell L (2 * s) (stepAt V s t) ∧ (stepAt V s t) ⬝ᵥ (stepAt V s t) < t ⬝ᵥ t ∧
      ∃ x ∈ L, stepAt V s t - t = s • x) := by
  have hpos : ∀ v ∈ V, 0 < v ⬝ᵥ v := fun v hv => dot_self_pos (hV.ne_zero v hv)
  have hcell : (∀ w ∈ V, 2 * |t ⬝ᵥ w| ≤ s * (w ⬝ᵥ w)) → Cell L s t := by
    intro hw y hy
    have := voronoi_lemma hV t s 1 hs.le zero_le_one (fun w hw' => by simpa using hw w hw') y hy
    simpa using this
  rcases best_spec t V hpos with ⟨hnil, hbest⟩ | ⟨b, hbV, hbest, hmax⟩
  · left
    refine ⟨by simp [stepAt, hbest], hcell ?_⟩
    subst hnil
    intro w hw
    simp at hw
  · unfold stepAt
    rw [hbest]
    simp only
    split_ifs with hlt
    · right
      exact step_core hV hs ht hbV hmax hlt
    · left
      refine ⟨rfl, hcell ?_⟩
      intro w hw
      have hb := hpos b hbV
      have h1 := hmax w hw
      have h2 := not_lt.1 hlt
      have hww := dot_self_nonneg w
      have h3 : (b ⬝ᵥ b) * (2 * |t ⬝ᵥ w|) ≤ (b ⬝ᵥ b) * (s * (w ⬝ᵥ w)) := by
        have := mul_le_mul_of_nonneg_right h2 hww
        nlinarith
      exact le_of_mul_le_mul_left h3 hb

/-! ## Iterating the step: one stage -/

theorem iter_spec {L : AddSubgroup (Vec n)} {V : List (Vec n)} (hV : IsTable L V)
    {s : ℤ} (hs : 0 < s) {t : Vec n} (ht : Cell L (2 * s) t) :
    ∀ i, Cell L (2 * s) ((stepAt V s)^[i] t) ∧ ∃ x ∈ L, (stepAt V s)^[i] t - t = s • x := by
  intro i
  induction i with
  | zero => exact ⟨ht, 0, L.zero_mem, by simp⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hc, x, hx, hxe⟩ := ih
    rcases step_spec hV hs hc with ⟨hfix, _⟩ | ⟨hc', _, x', hx', hxe'⟩
    · rw [hfix]; exact ⟨hc, x, hx, hxe⟩
    · refine ⟨hc', x' + x, L.add_mem hx' hx, ?_⟩
      rw [smul_add, ← hxe', ← hxe]
      abel

theorem iter_norm_antitone (V : List (Vec n)) {s : ℤ} (hs : 0 < s) (t : Vec n) :
    Antitone fun i => ((stepAt V s)^[i] t) ⬝ᵥ ((stepAt V s)^[i] t) := by
  apply antitone_nat_of_succ_le
  intro i
  simp only [Function.iterate_succ_apply']
  exact stepAt_norm_le V hs _

theorem comb_congr {G : ℕ → Vec n} {k : ℕ} {z z' : ℕ → ℤ} (h : ∀ i < k, z i = z' i) :
    comb G k z = comb G k z' :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem comb_add (G : ℕ → Vec n) (k : ℕ) (a b : ℕ → ℤ) :
    comb G k (fun i => a i + b i) = comb G k a + comb G k b := by
  simp [comb, add_smul, Finset.sum_add_distrib]

theorem comb_sub (G : ℕ → Vec n) (k : ℕ) (a b : ℕ → ℤ) :
    comb G k (fun i => a i - b i) = comb G k a - comb G k b := by
  simp [comb, sub_smul, Finset.sum_sub_distrib]

/-- Pigeonhole: within `2^k` steps a fixed point is reached. -/
theorem exists_fixed {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (hV : IsTable (lat G k) V)
    {s : ℤ} (hs : 0 < s) {t : Vec n} (ht : Cell (lat G k) (2 * s) t) :
    ∃ i < 2 ^ k, stepAt V s ((stepAt V s)^[i] t) = (stepAt V s)^[i] t := by
  by_contra hne
  push Not at hne
  have hI := iter_spec hV hs ht
  choose x hxL hx using fun i => (hI i).2
  choose z hz using fun i => mem_lat.1 (hxL i)
  let f : Fin (2 ^ k + 1) → (Fin k → ZMod 2) := fun i c => ((z i c : ℤ) : ZMod 2)
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hf.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hdvd : ∀ c < k, (2 : ℤ) ∣ z j c - z i c := fun c hc => by
    have := congrFun hf ⟨c, hc⟩
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 this
  have hXL : comb G k (fun c => (z j c - z i c) / 2) ∈ lat G k := ⟨_, rfl⟩
  have hX : x j - x i = comb G k (fun c => (z j c - z i c) / 2) +
      comb G k (fun c => (z j c - z i c) / 2) := by
    rw [hz j, hz i, ← comb_sub, ← comb_add]
    apply comb_congr
    intro c hc
    have := Int.ediv_mul_cancel (hdvd c hc)
    linarith
  generalize comb G k (fun c => (z j c - z i c) / 2) = X at hXL hX
  have hji : (stepAt V s)^[(j : ℕ)] t = (stepAt V s)^[(i : ℕ)] t + s • (X + X) := by
    rw [← hX, smul_sub, ← hx, ← hx]
    abel
  have hcell := (hI i).1 (-X) ((lat G k).neg_mem hXL)
  rw [dotProduct_neg, neg_dotProduct, dotProduct_neg, neg_neg] at hcell
  have hge : ((stepAt V s)^[(i : ℕ)] t) ⬝ᵥ ((stepAt V s)^[(i : ℕ)] t) ≤
      ((stepAt V s)^[(j : ℕ)] t) ⬝ᵥ ((stepAt V s)^[(j : ℕ)] t) := by
    rw [hji, dot_add_self]
    simp only [dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul]
    nlinarith [mul_nonneg hs.le (show 0 ≤ 2 * s * (X ⬝ᵥ X) +
      2 * (((stepAt V s)^[(i : ℕ)] t) ⬝ᵥ X) by linarith)]
  have hi : (i : ℕ) < 2 ^ k := by
    have h1 : (i : ℕ) < (j : ℕ) := hlt
    have h2 := j.isLt
    omega
  have hanti := iter_norm_antitone V hs t (show (i : ℕ) + 1 ≤ (j : ℕ) from hlt)
  simp only [Function.iterate_succ_apply'] at hanti
  rcases step_spec hV hs (hI i).1 with ⟨hfix, _⟩ | ⟨_, hstrict, _⟩
  · exact hne i hi hfix
  · linarith

/-- Number of proper steps in one stage is at most 2^k, and all intermediate facts. -/
theorem stage_spec {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (hV : IsTable (lat G k) V)
    {s : ℤ} (hs : 0 < s) {t : Vec n} (ht : Cell (lat G k) (2 * s) t) :
    ∃ m ≤ 2 ^ k,
      (stepAt V s)^[m] t = stage V k s t ∧
      stepAt V s (stage V k s t) = stage V k s t ∧
      (∀ i < m, (stepAt V s)^[i + 1] t ≠ (stepAt V s)^[i] t) ∧
      Cell (lat G k) s (stage V k s t) ∧
      (∃ x ∈ lat G k, stage V k s t - t = s • x) ∧
      (stage V k s t) ⬝ᵥ (stage V k s t) ≤ t ⬝ᵥ t := by
  classical
  have hex : ∃ i, stepAt V s ((stepAt V s)^[i] t) = (stepAt V s)^[i] t := by
    obtain ⟨i, _, hfix⟩ := exists_fixed hV hs ht
    exact ⟨i, hfix⟩
  obtain ⟨i, hi, hfix⟩ := exists_fixed hV hs ht
  have hm := Nat.find_spec hex
  have hmle : Nat.find hex ≤ i := Nat.find_min' hex hfix
  have hmin : ∀ l < Nat.find hex,
      ¬ stepAt V s ((stepAt V s)^[l] t) = (stepAt V s)^[l] t := fun l hl => Nat.find_min hex hl
  generalize Nat.find hex = m at hm hmle hmin
  have hI := iter_spec hV hs ht
  have hstage : stage V k s t = (stepAt V s)^[m] t := by
    unfold stage
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m ≤ 2 ^ k by omega)
    rw [hd, add_comm, Function.iterate_add_apply, Function.iterate_fixed hm]
  rw [hstage]
  refine ⟨m, by omega, rfl, hm, ?_, ?_, (hI m).2, ?_⟩
  · intro l hl
    rw [Function.iterate_succ_apply']
    exact hmin l hl
  · rcases step_spec hV hs (hI m).1 with ⟨_, hc⟩ | ⟨_, hlt, _⟩
    · exact hc
    · rw [hm] at hlt
      exact absurd hlt (lt_irrefl _)
  · exact iter_norm_antitone V hs t (Nat.zero_le m)

end HermiteSVP.Candidate
