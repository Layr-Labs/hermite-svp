import TuringCandidate.SlicerProg1

/-!
# The slicer program, part 2: `findBest` and `tryStep`

`findBest` computes the fold `best t V`; `tryStep` performs `stepAt V sc` on the vector in
region `t` and reports in `go` whether the vector changed.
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

/-! ## `findBest` -/

theorem best_snoc (t : Vec n) (W : List (Vec n)) (v : Vec n) :
    best t (W ++ [v]) = some (match best t W with | none => v | some b => better t b v) := by
  cases W with
  | nil => rfl
  | cons w W => simp [best, List.foldl_append]

/-- The registers `bn`, `bd`, `bq`, `bs` describe the table entry `b`. -/
def BestAt (s : LState) (V : List (Vec n)) (t b : Vec n) : Prop :=
  s.get R.bn = |t ⬝ᵥ b| ∧ s.get R.bd = b ⬝ᵥ b ∧ s.get R.bs = (if t ⬝ᵥ b < 0 then -1 else 1) ∧
  ∃ (e : ℕ) (h : e < V.length), V[e] = b ∧ s.get R.bq = s.get R.par + 2 * e * n

theorem BestAt.frame {s s' : LState} {V : List (Vec n)} {t b : Vec n} {rs : List ℕ}
    (h : BestAt s V t b) (hfr : Frame rs s s') (h1 : R.bn ∉ rs := by decide)
    (h2 : R.bd ∉ rs := by decide) (h3 : R.bs ∉ rs := by decide) (h4 : R.bq ∉ rs := by decide)
    (h5 : R.par ∉ rs := by decide) : BestAt s' V t b := by
  obtain ⟨a, b', c, e, he, hb, d⟩ := h
  exact ⟨by rw [hfr.get_eq h1, a], by rw [hfr.get_eq h2, b'], by rw [hfr.get_eq h3, c], e, he, hb,
    by rw [hfr.get_eq h4, hfr.get_eq h5, d]⟩

/-- Cost of `findBest` on a table with `len` entries bounded by `X`. -/
def findCost (n len X : ℕ) : ℕ := len * (entryCost n X + 3) + 9

theorem findBest_spec (V : List (Vec n)) (t : Vec n) (X : ℕ)
    (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X) (s : LState) (hc : Consts s n) (hT : TableState s V)
    (ht : VecAt s R.t t) (hne : V ≠ []) :
    Run findBest s (fun s' c => (∃ b, best t V = some b ∧ BestAt s' V t b) ∧
      Frame findRegs s s' ∧ c ≤ findCost n V.length X) := by
  obtain ⟨hpar, hcount, htab⟩ := id hT
  rw [findBest_eq]
  simp only [hoare, hcount]
  refine (while_count R.e entryBody V.length (fun k s₁ =>
    s₁.get R.p = s.get R.par + 2 * k * n ∧ Frame findRegs s s₁ ∧
    ((k = 0 ∧ s₁.get R.first = 1) ∨
     (s₁.get R.first = 0 ∧ ∃ b, best t (V.take k) = some b ∧ BestAt s₁ V t b)))
    (fun _ => entryCost n X) ?_ _ ?_ (by simp only [hoare])).mono ?_
  · rintro k s₁ hk ⟨hp₁, hfr₁, hbest₁⟩ he₁
    have hc₁ := hc.frame hfr₁
    have hT₁ := hT.frame hfr₁
    have ht₁ := ht.frame hfr₁ (by decide)
    have hpar₁ : s₁.get R.par = s.get R.par := hfr₁.get_eq (by decide)
    refine (entry_spec s₁ hc₁ t V[k] X ht₁ ?_ (hX _ (List.getElem_mem hk)) ?_).mono ?_
    · intro i
      rw [hp₁, ← hpar₁]; exact hT₁.2.2.cell k hk i
    · intro hf
      rcases hbest₁ with ⟨-, h⟩ | ⟨-, b, -, hb⟩
      · rw [hf] at h; exact absurd h (by decide)
      · obtain ⟨-, hbd, -, e, he, rfl, -⟩ := hb
        rw [hbd]; exact dot_self_natAbs_le _ X (hX _ (List.getElem_mem he))
    · rintro s₂ c₂ ⟨hp₂, hf₂, he₂, hsel, hfr₂, hc₂⟩
      have hpar₂ : s₂.get R.par = s₁.get R.par := hfr₂.get_eq (by decide)
      refine ⟨⟨by rw [hp₂, hp₁]; push_cast; ring, hfr₁.trans hfr₂, Or.inr ⟨hf₂, ?_⟩⟩,
        by rw [he₂, he₁]; ring, hc₂⟩
      rw [List.take_succ_eq_append_getElem hk, best_snoc]
      refine ⟨_, rfl, ?_⟩
      rcases hsel with ⟨hcond, hbn, hbd, hbq, hbs⟩ | ⟨hcond, hbn, hbd, hbq, hbs⟩
      · -- the new entry is taken
        have hsel : (match best t (V.take k) with
            | none => V[k] | some b => better t b V[k]) = V[k] := by
          rcases hbest₁ with ⟨rfl, -⟩ | ⟨hf₁, b, hb, hB⟩
          · simp [best]
          · rw [hb]
            rcases hcond with h | h
            · exact absurd hf₁ h
            · rw [hB.1, hB.2.1] at h
              simp only [better]; rw [if_pos h]
        rw [hsel]
        exact ⟨hbn, hbd, hbs, k, hk, rfl, by rw [hbq, hp₁, hpar₂, hpar₁]⟩
      · -- the current best entry is kept
        rcases hbest₁ with ⟨rfl, hf₁⟩ | ⟨hf₁, b, hb, hB⟩
        · exact absurd (Or.inl (by rw [hf₁]; decide)) hcond
        · rw [hb]
          have hsel : better t b V[k] = b := by
            simp only [better]; rw [if_neg]
            intro h; apply hcond; right; rw [hB.1, hB.2.1]; exact h
          simp only [hsel]
          obtain ⟨h1, h2, h3, e, he, h4, h5⟩ := hB
          exact ⟨by rw [hbn, h1], by rw [hbd, h2], by rw [hbs, h3], e, he, h4,
            by rw [hbq, h5, hpar₂]⟩
  · -- initially
    simp only [hoare]
    simp
  · rintro s' c ⟨⟨-, hfr, hbest⟩, -, hc'⟩
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hc'
    refine ⟨?_, hfr, by unfold findCost; omega⟩
    rcases hbest with ⟨h0, -⟩ | ⟨-, b, hb, hB⟩
    · exact absurd (List.length_eq_zero_iff.mp h0) hne
    · rw [List.take_length] at hb; exact ⟨b, hb, hB⟩

/-! ## The update `t := t - cf • b` -/

/-- Body of the update loop. -/
def subBody : Stmt :=
  .get R.v R.tab R.pp ;; mulS R.w R.v R.cf ;;
  .get R.u R.t R.i ;; .sub R.u R.u R.w ;; .put R.t R.i R.u ;;
  .add R.pp R.pp R.two

abbrev subRegs : List ℕ :=
  [R.idx, R.i, R.x, R.u, R.v, R.w, R.pp, R.t, R.ma, R.mb, R.mh, R.md, R.mp]

theorem subLoop_spec (s : LState) (hc : Consts s n) (t b : Vec n) (B : ℕ)
    (ht : VecAt s R.t t) (hb : ∀ i : Fin n, s.mem R.tab (s.get R.pp + 2 * (i : ℤ)) = b i)
    (hB : Nat.size (s.get R.cf).natAbs ≤ B) :
    Run (forN subBody) s (fun s' c =>
      VecAt s' R.t (t - s.get R.cf • b) ∧ Frame subRegs s s' ∧ c ≤ n * (40 * B + 85) + 7) := by
  obtain ⟨hz, h1, h2, hn⟩ := hc
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, s.get R.pp = p₀ := ⟨_, rfl⟩
  obtain ⟨cf, hcf⟩ : ∃ cf, s.get R.cf = cf := ⟨_, rfl⟩
  rw [hp₀] at hb
  rw [hcf] at hB ⊢
  refine (forN_rule_uniform _ n (fun k s₁ =>
      s₁.get R.pp = p₀ + 2 * k ∧
      (∀ q : ℤ, s₁.mem R.t q =
        if 0 ≤ q ∧ q < k then s.mem R.t q - s.mem R.tab (p₀ + 2 * q) * cf else s.mem R.t q) ∧
      Frame subRegs s s₁) (40 * B + 76) ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hpp₁, ht₁, hfr₁⟩ hi hx ho
    have hz₁ : s₁.get R.zero = 0 := by rw [hfr₁.get_eq (by decide), hz]
    have h2₁ : s₁.get R.two = 2 := by rw [hfr₁.get_eq (by decide), h2]
    have hcf₁ : s₁.get R.cf = cf := by rw [hfr₁.get_eq (by decide), hcf]
    have htab : ∀ q, s₁.mem R.tab q = s.mem R.tab q := fun q => hfr₁.mem_eq (by decide) q
    unfold subBody
    simp only [hoare, hpp₁]
    refine Run.mono (mulS_spec R.w R.v R.cf _ (by simpa only [hoare] using hz₁) (by decide)) ?_
    rintro s₂ c₂ ⟨hw₂, hfr₂, hc₂⟩
    simp only [hoare, hcf₁, htab] at hw₂ hc₂
    have f₂ : Frame subRegs s₁ s₂ := by
      simpa only [hoare] using hfr₂.mono (rs := subRegs) (by decide)
    simp (disch := decide) only [hoare, hfr₂.get_eq, hfr₂.mem_eq, hw₂, hi, hx, ho, hpp₁, h2₁,
      ht₁]
    refine ⟨⟨by push_cast; ring, fun q => ?_, hfr₁.trans f₂⟩, by omega⟩
    by_cases hq : q = k
    · subst hq
      rw [if_pos rfl, if_neg (by omega), if_pos (by push_cast; omega)]
    · rw [if_neg hq]
      by_cases hq' : 0 ≤ q ∧ q < k
      · rw [if_pos hq', if_pos (by push_cast; omega)]
      · rw [if_neg hq', if_neg (by push_cast; omega)]
  · simp [hp₀]
  · rintro s' c ⟨⟨hpp, ht', hfr⟩, -, -, -, hc⟩
    refine ⟨?_, hfr, le_trans hc (le_of_eq (by ring))⟩
    intro i
    rw [ht' i, if_pos ⟨by positivity, by exact_mod_cast i.2⟩, ht i, hb i]
    simp [mul_comm]

/-! ## `tryStep` -/

/-- `cf := ± sc`, with the sign of `⟨t,b⟩`. -/
def cfS : Stmt := .ite (.neg R.bs) (.sub R.cf R.zero R.sc) (.assign R.cf R.sc)

theorem cfS_spec (s : LState) (hz : s.get R.zero = 0) :
    Run cfS s (fun s' c =>
      s' = s.set R.cf 0 (if s.get R.bs < 0 then -s.get R.sc else s.get R.sc) ∧ c ≤ 6) := by
  unfold cfS
  refine Run.ite_cases (fun hc => ?_) (fun hc => ?_)
  · simp only [hoare] at hc
    simp only [hoare, hz, if_pos hc]
  · simp only [hoare] at hc
    simp only [hoare, hz, if_neg hc]

/-- The reduction itself: `t := t - (± sc) • b`, `go := 1`. -/
def applyS : Stmt :=
  cfS ;; .assign R.pp R.bq ;; forN subBody ;; .const1 R.go

theorem tryStep_eq :
    tryStep = (clear R.go ;;
      .ite (.nz R.count)
        (findBest ;; mulS R.w R.sc R.bd ;; .sub R.w R.w R.bn ;; .sub R.w R.w R.bn ;;
         .ite (.neg R.w) applyS .skip) .skip) := rfl

/-- Regions written by `tryStep`. -/
abbrev tryRegs : List ℕ :=
  [R.idx, R.ma, R.mb, R.mh, R.md, R.mp, R.i, R.x, R.u, R.v, R.go, R.e, R.p, R.pp, R.first, R.a,
   R.dd, R.aa, R.sg, R.bn, R.bd, R.bq, R.bs, R.w, R.take, R.cf, R.t]

theorem applyS_spec (V : List (Vec n)) (t b : Vec n) (B : ℕ) (s : LState) (hc : Consts s n)
    (hT : TableState s V) (ht : VecAt s R.t t) (hb : BestAt s V t b)
    (hB : Nat.size (s.get R.sc).natAbs ≤ B) :
    Run applyS s (fun s' c =>
      VecAt s' R.t (t - (s.get R.sc * (if t ⬝ᵥ b < 0 then -1 else 1)) • b) ∧ s'.get R.go = 1 ∧
      Frame tryRegs s s' ∧ c ≤ n * (40 * B + 85) + 17) := by
  obtain ⟨hz, h1, h2, hn⟩ := id hc
  obtain ⟨hbn, hbd, hbs, e, he, rfl, hbq⟩ := hb
  have hcf : (if s.get R.bs < 0 then -s.get R.sc else s.get R.sc) =
      s.get R.sc * (if t ⬝ᵥ V[e] < 0 then -1 else 1) := by
    rw [hbs]; by_cases h : t ⬝ᵥ V[e] < 0 <;> simp [h]
  unfold applyS
  rw [Run.seq_iff]
  refine Run.mono (cfS_spec s hz) ?_
  rintro s₁ c₁ ⟨rfl, hc₁⟩
  rw [hcf]
  simp only [hoare]
  refine Run.mono (subLoop_spec _ (hc.frame (rs := tryRegs) (by simp only [hoare])) t V[e] B
    (ht.frame (rs := [R.cf, R.pp]) (by simp only [hoare]) (by decide)) ?_ ?_) ?_
  · intro i; simp only [hoare, hbq]; exact hT.2.2.cell e he i
  · simp only [hoare]
    by_cases h : t ⬝ᵥ V[e] < 0 <;> simpa [h] using hB
  rintro s₂ c₂ ⟨ht₂, hfr₂, hc₂⟩
  simp only [hoare] at ht₂
  exact ⟨ht₂.frame (rs := [R.go]) (by simp only [hoare]) (by decide),
    by simpa only [hoare] using hfr₂.mono (rs := tryRegs) (by decide), by omega⟩

theorem stepAt_of_best {V : List (Vec n)} {t b : Vec n} (hb : best t V = some b) (s : ℤ) :
    stepAt V s t =
      if s * (b ⬝ᵥ b) < 2 * |t ⬝ᵥ b| then t - (s * Int.sign (t ⬝ᵥ b)) • b else t := by
  simp only [stepAt, hb]

/-- Cost of `tryStep`; `B` bounds the binary length of the scale. -/
def tryCost (n len X B : ℕ) : ℕ :=
  findCost n len X + n * (40 * B + 85) + 40 * Nat.size (n * X * X) + 91

/-- `tryStep` performs `stepAt V sc` on the vector in region `t`, and `go` reports whether the
vector changed. -/
theorem tryStep_spec (V : List (Vec n)) (hV0 : ∀ v ∈ V, v ≠ 0) (t : Vec n) (X B : ℕ)
    (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X) (s : LState) (hc : Consts s n) (hT : TableState s V)
    (ht : VecAt s R.t t) (hsc : 0 < s.get R.sc) (hB : Nat.size (s.get R.sc).natAbs ≤ B) :
    Run tryStep s (fun s' c =>
      VecAt s' R.t (stepAt V (s.get R.sc) t) ∧
      ((s'.get R.go = 0 ∧ stepAt V (s.get R.sc) t = t) ∨
        (s'.get R.go = 1 ∧ stepAt V (s.get R.sc) t ≠ t)) ∧
      Frame tryRegs s s' ∧ c ≤ tryCost n V.length X B) := by
  obtain ⟨hz, h1, h2, hn⟩ := id hc
  obtain ⟨hpar, hcount, htab⟩ := id hT
  rw [tryStep_eq]
  simp only [hoare, hz]
  refine Run.ite_cases (fun hcnt => ?_) (fun hcnt => ?_)
  · simp only [hoare, hcount] at hcnt
    have hne : V ≠ [] := by rintro rfl; simp at hcnt
    have f₁ : Frame [R.go] s (s.set R.go 0 0) := by simp only [hoare]
    rw [Run.seq_iff]
    refine Run.mono (findBest_spec V t X hX _ (hc.frame f₁) (hT.frame f₁)
      (ht.frame f₁ (by decide)) hne) ?_
    rintro s₂ c₂ ⟨⟨b, hbest, hB₂⟩, hfr₂, hc₂⟩
    have f₂ : Frame tryRegs s s₂ := f₁.trans' hfr₂
    have hc₂' := hc.frame f₂
    have hT₂ := hT.frame f₂
    have ht₂ : VecAt s₂ R.t t := (ht.frame f₁ (by decide)).frame hfr₂ (by decide)
    have hsc₂ : s₂.get R.sc = s.get R.sc := f₂.get_eq (by decide)
    have hgo₂ : s₂.get R.go = 0 := by rw [hfr₂.get_eq (by decide)]; simp only [hoare]
    obtain ⟨eb, heb, hbV⟩ : ∃ (e : ℕ) (h : e < V.length), V[e] = b := by
      obtain ⟨-, -, -, e, he, h, -⟩ := hB₂
      exact ⟨e, he, h⟩
    have hbmem : b ∈ V := hbV ▸ List.getElem_mem heb
    have hbb : (s₂.get R.bd).natAbs ≤ n * X * X := by
      rw [hB₂.2.1]; exact dot_self_natAbs_le b X (hX b hbmem)
    have hszb := Nat.size_le_size hbb
    rw [Run.seq_iff]
    refine Run.mono (mulS_spec R.w R.sc R.bd s₂ hc₂'.1 (by decide)) ?_
    rintro s₃ c₃ ⟨hw₃, hfr₃, hc₃⟩
    rw [hsc₂, hB₂.2.1] at hw₃
    have f₃ : Frame [R.w, R.ma, R.mb, R.mh, R.md, R.mp] s₂ (s₃.set R.w 0
        (s.get R.sc * (b ⬝ᵥ b) - |t ⬝ᵥ b| - |t ⬝ᵥ b|)) := by
      simpa only [hoare] using hfr₃
    simp (disch := decide) only [hoare, hfr₃.get_eq, hw₃, hB₂.1]
    rw [stepAt_of_best hbest]
    refine Run.ite_cases (fun hw => ?_) (fun hw => ?_)
    · simp only [hoare] at hw
      have hcond : s.get R.sc * (b ⬝ᵥ b) < 2 * |t ⬝ᵥ b| := by linarith
      have hne0 : t ⬝ᵥ b ≠ 0 := by
        intro h0
        rw [h0, abs_zero, mul_zero] at hcond
        exact absurd hcond (not_lt.mpr (mul_nonneg hsc.le (dot_self_nonneg b)))
      have hsign : (if t ⬝ᵥ b < 0 then (-1 : ℤ) else 1) = Int.sign (t ⬝ᵥ b) := by
        rcases lt_or_gt_of_ne hne0 with h | h
        · rw [if_pos h, Int.sign_eq_neg_one_of_neg h]
        · rw [if_neg (not_lt.mpr h.le), Int.sign_eq_one_of_pos h]
      rw [if_pos hcond]
      refine Run.mono (applyS_spec V t b B _ (hc₂'.frame f₃) (hT₂.frame f₃)
        (ht₂.frame f₃ (by decide)) (hB₂.frame f₃)
        (by rw [f₃.get_eq (by decide), hsc₂]; exact hB)) ?_
      rintro s₄ c₄ ⟨ht₄, hgo₄, hfr₄, hc₄⟩
      rw [f₃.get_eq (by decide), hsc₂, hsign] at ht₄
      refine ⟨ht₄, Or.inr ⟨hgo₄, ?_⟩, f₂.trans (Frame.trans' (rs := tryRegs) f₃ hfr₄),
        by unfold tryCost; omega⟩
      intro heq
      have h0 : (s.get R.sc * Int.sign (t ⬝ᵥ b)) • b = 0 := by
        have := congrArg (fun x => t - x) heq
        simpa using this
      rcases smul_eq_zero.mp h0 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact hsc.ne' h
        · exact hne0 (Int.sign_eq_zero_iff_zero.mp h)
      · exact hV0 b hbmem h
    · simp only [hoare] at hw
      have hcond : ¬ s.get R.sc * (b ⬝ᵥ b) < 2 * |t ⬝ᵥ b| := by intro h; apply hw; linarith
      rw [if_neg hcond]
      simp only [hoare]
      exact ⟨ht₂.frame f₃ (by decide), by rw [hfr₃.get_eq (by decide), hgo₂], f₂.trans' hfr₃,
        by unfold tryCost; omega⟩
  · simp only [hoare, hcount] at hcnt
    have hnil : V = [] := List.length_eq_zero_iff.mp (by exact_mod_cast hcnt)
    subst hnil
    simp only [hoare]
    have hst : stepAt ([] : List (Vec n)) (s.get R.sc) t = t := by simp [stepAt, best]
    rw [hst]
    exact ⟨ht.frame (rs := [R.go]) (by simp only [hoare]) (by decide), rfl,
      by unfold tryCost; omega⟩

end HermiteSVP.Candidate
