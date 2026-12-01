import TuringCandidate.SlicerProg2

/-!
# The slicer program, part 3: the loops over one scale and over all scales, and the prologue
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

/-! ## One scale: repeat `tryStep` until nothing changes -/

/-- The inner loop of `slicerS`. -/
def stageLoop : Stmt := .while (.nz R.go) tryStep

theorem stageLoop_step {s : LState} {Q : LState → ℕ → Prop} (h : s.get R.go ≠ 0) :
    Run stageLoop s Q ↔
      Run tryStep s (fun s₁ t₁ => Run stageLoop s₁ (fun s₂ t₂ => Q s₂ (t₁ + t₂ + 3))) :=
  Run.while_step (by simpa using h)

theorem stageLoop_done {s : LState} {Q : LState → ℕ → Prop} (h : s.get R.go = 0) :
    Run stageLoop s Q ↔ Q s 3 :=
  Run.while_done (by simpa using h)

theorem stageLoop_iter (V : List (Vec n)) (hV0 : ∀ v ∈ V, v ≠ 0) (X B : ℕ)
    (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X) (sc : ℤ) (hsc : 0 < sc)
    (hB : Nat.size sc.natAbs ≤ B) (t₀ : Vec n) (m : ℕ)
    (hchg : ∀ i < m, (stepAt V sc)^[i + 1] t₀ ≠ (stepAt V sc)^[i] t₀)
    (hfix : stepAt V sc ((stepAt V sc)^[m] t₀) = (stepAt V sc)^[m] t₀) :
    ∀ (d j : ℕ) (s : LState), j + d = m → Consts s n → TableState s V →
      VecAt s R.t ((stepAt V sc)^[j] t₀) → s.get R.sc = sc → s.get R.go ≠ 0 →
      Run stageLoop s (fun s' c => VecAt s' R.t ((stepAt V sc)^[m] t₀) ∧ Frame tryRegs s s' ∧
        c ≤ (d + 1) * (tryCost n V.length X B + 3) + 3) := by
  intro d
  induction d with
  | zero =>
    intro j s hj hc hT ht hs hgo
    obtain rfl : j = m := by omega
    rw [stageLoop_step hgo]
    refine (tryStep_spec V hV0 _ X B hX s hc hT ht (by rw [hs]; exact hsc)
      (by rw [hs]; exact hB)).mono ?_
    rintro s₁ c₁ ⟨ht₁, hgo₁, hfr₁, hc₁⟩
    rw [hs] at ht₁ hgo₁
    rw [hfix] at ht₁
    rcases hgo₁ with ⟨hg, -⟩ | ⟨-, hne⟩
    · rw [stageLoop_done hg]
      exact ⟨ht₁, hfr₁, by omega⟩
    · exact absurd hfix hne
  | succ d ih =>
    intro j s hj hc hT ht hs hgo
    rw [stageLoop_step hgo]
    refine (tryStep_spec V hV0 _ X B hX s hc hT ht (by rw [hs]; exact hsc)
      (by rw [hs]; exact hB)).mono ?_
    rintro s₁ c₁ ⟨ht₁, hgo₁, hfr₁, hc₁⟩
    rw [hs] at ht₁ hgo₁
    rw [← Function.iterate_succ_apply' (stepAt V sc) j t₀] at ht₁ hgo₁
    rcases hgo₁ with ⟨-, heq⟩ | ⟨hg, -⟩
    · exact absurd heq (hchg j (by omega))
    · refine (ih (j + 1) s₁ (by omega) (hc.frame hfr₁) (hT.frame hfr₁) ht₁
        (by rw [hfr₁.get_eq (by decide), hs]) (by rw [hg]; decide)).mono ?_
      rintro s₂ c₂ ⟨ht₂, hfr₂, hc₂⟩
      refine ⟨ht₂, hfr₁.trans hfr₂, ?_⟩
      generalize tryCost n V.length X B = T at *
      have : (d + 1 + 1) * (T + 3) = (d + 1) * (T + 3) + (T + 3) := by ring
      omega

/-- Cost of the inner loop at one scale. -/
def stageCost (n len k X B : ℕ) : ℕ := (2 ^ k + 1) * (tryCost n len X B + 3) + 3

/-- The inner loop computes `stage V k sc`. -/
theorem stageLoop_spec {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (hV : IsTable (lat G k) V)
    (X B : ℕ) (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X) (t : Vec n) (sc : ℤ) (hsc : 0 < sc)
    (hB : Nat.size sc.natAbs ≤ B) (hcell : Cell (lat G k) (2 * sc) t)
    (s : LState) (hc : Consts s n) (hT : TableState s V) (ht : VecAt s R.t t)
    (hs : s.get R.sc = sc) (hgo : s.get R.go ≠ 0) :
    Run stageLoop s (fun s' c => VecAt s' R.t (stage V k sc t) ∧ Frame tryRegs s s' ∧
      c ≤ stageCost n V.length k X B) := by
  obtain ⟨m, hm, hiter, hfix, hchg, -⟩ := stage_spec hV hsc hcell
  refine (stageLoop_iter V hV.ne_zero X B hX sc hsc hB t m hchg (by rw [hiter]; exact hfix)
    m 0 s (by omega) hc hT ht hs hgo).mono ?_
  rintro s' c ⟨ht', hfr', hc'⟩
  rw [hiter] at ht'
  refine ⟨ht', hfr', le_trans hc' ?_⟩
  unfold stageCost
  have := Nat.mul_le_mul_right (tryCost n V.length X B + 3) (Nat.add_le_add_right hm 1)
  omega

/-! ## All scales -/

/-- Body of the outer loop of `slicerS`. -/
def scaleBody : Stmt := .const1 R.go ;; stageLoop ;; .half R.sc R.sc ;; .sub R.d R.sc R.one

/-- The outer loop of `slicerS`. -/
def scaleLoop : Stmt := .while (.nz R.d) scaleBody

theorem scaleLoop_step {s : LState} {Q : LState → ℕ → Prop} (h : s.get R.d ≠ 0) :
    Run scaleLoop s Q ↔
      Run scaleBody s (fun s₁ t₁ => Run scaleLoop s₁ (fun s₂ t₂ => Q s₂ (t₁ + t₂ + 3))) :=
  Run.while_step (by simpa using h)

theorem scaleLoop_done {s : LState} {Q : LState → ℕ → Prop} (h : s.get R.d = 0) :
    Run scaleLoop s Q ↔ Q s 3 :=
  Run.while_done (by simpa using h)

theorem natAbs_two_pow (e : ℕ) : ((2 : ℤ) ^ e).natAbs = 2 ^ e := by
  simp [Int.natAbs_pow]

theorem scaleLoop_spec {G : ℕ → Vec n} {k : ℕ} {V : List (Vec n)} (hV : IsTable (lat G k) V)
    (X B : ℕ) (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X) :
    ∀ (e : ℕ) (t : Vec n) (s : LState), Consts s n → TableState s V → VecAt s R.t t →
      s.get R.sc = 2 ^ e → s.get R.d = 2 ^ e - 1 → e + 1 ≤ B → Cell (lat G k) (2 * 2 ^ e) t →
      Run scaleLoop s (fun s' c => VecAt s' R.t (slice V k e t) ∧ Frame slicerRegs s s' ∧
        c ≤ e * (stageCost n V.length k X B + 11) + 3) := by
  intro e
  induction e with
  | zero =>
    intro t s hc hT ht hs hd hB hcell
    rw [scaleLoop_done (by rw [hd]; norm_num)]
    exact ⟨ht, Frame.refl _ _, by omega⟩
  | succ e ih =>
    intro t s hc hT ht hs hd hB hcell
    have hpos : (0 : ℤ) < 2 ^ (e + 1) := by positivity
    have hge : (2 : ℤ) ≤ 2 ^ (e + 1) := by
      have : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
      rw [pow_succ]; omega
    obtain ⟨-, -, -, -, -, hcell', -, -⟩ := stage_spec hV hpos hcell
    rw [scaleLoop_step (by rw [hd]; omega)]
    unfold scaleBody
    simp only [hoare]
    have f₁ : Frame [R.go] s (s.set R.go 0 1) := by simp only [hoare]
    refine (stageLoop_spec hV X B hX t (2 ^ (e + 1)) hpos
      (by rw [natAbs_two_pow, Nat.size_pow]; exact hB) hcell _ (hc.frame f₁) (hT.frame f₁)
      (ht.frame f₁ (by decide)) (by simp only [hoare, hs]) (by simp only [hoare])).mono ?_
    rintro s₂ c₂ ⟨ht₂, hfr₂, hc₂⟩
    have f₂ : Frame slicerRegs s s₂ := f₁.trans' hfr₂
    have hsc₂ : s₂.get R.sc = 2 ^ (e + 1) := by
      rw [hfr₂.get_eq (by decide)]; simp only [hoare, hs]
    have h1₂ : s₂.get R.one = 1 := (hc.frame f₂).2.1
    have hhalf : (2 : ℤ) ^ (e + 1) / 2 = 2 ^ e := by
      rw [pow_succ]; exact Int.mul_ediv_cancel _ (by norm_num)
    simp only [hoare, hsc₂, h1₂, hhalf]
    have f₃ : Frame [R.sc, R.d] s₂ ((s₂.set R.sc 0 (2 ^ e)).set R.d 0 (2 ^ e - 1)) := by
      simp only [hoare]
    refine (ih (stage V k (2 ^ (e + 1)) t) _ ((hc.frame f₂).frame f₃)
      ((hT.frame f₂).frame f₃) (ht₂.frame f₃ (by decide)) (by simp only [hoare])
      (by simp only [hoare]) (by omega)
      (by rw [show (2 : ℤ) * 2 ^ e = 2 ^ (e + 1) by rw [pow_succ, mul_comm]]; exact hcell')).mono ?_
    rintro s₃ c₃ ⟨ht₃, hfr₃, hc₃⟩
    refine ⟨ht₃, f₂.trans (Frame.trans' (rs := slicerRegs) f₃ hfr₃), ?_⟩
    generalize stageCost n V.length k X B = T at *
    have : (e + 1) * (T + 11) = e * (T + 11) + (T + 11) := by ring
    omega

end HermiteSVP.Candidate
