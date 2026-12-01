import TuringCandidate.TablesRep

/-!
# `makeEntry`: one entry of the new table
-/

namespace HermiteSVP.Candidate

open Stmt Matrix

variable {n : ℕ}

/-- Regions written by `makeEntry`: those of the slicer and of `makeRep`, the two candidate
vectors, the norms, and the write pointer with the table itself. -/
abbrev entryRegs : List ℕ :=
  [R.idx, R.ma, R.mb, R.mh, R.md, R.mp, R.i, R.x, R.u, R.v, R.ss, R.sc, R.d, R.go, R.e, R.p,
   R.pp, R.first, R.a, R.dd, R.aa, R.sg, R.bn, R.bd, R.bq, R.bs, R.w, R.take, R.cf, R.t,
   R.r, R.ca, R.cc, R.y, R.h, R.cand, R.na, R.nb, R.q, R.tab]

/-- Instruction budget of `makeEntry`. -/
def entryCost_tb (n len kV k X : ℕ) : ℕ :=
  repCost n k + 2 * slicerCost n len kV X + n * (80 * Nat.size X + 141) + n * 54 + 60

theorem sub_two_nsmul_apply (r g : Vec n) (i : Fin n) : (r - 2 • g) i = r i - g i - g i := by
  simp only [Pi.sub_apply, two_nsmul, Pi.add_apply]; ring

theorem dot_self_eq_sum_range {s : LState} {r : ℕ} {v : Vec n} (h : VecAt s r v) :
    v ⬝ᵥ v = ∑ j ∈ Finset.range n, s.mem r j * s.mem r j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => s.mem r j * s.mem r j) n]
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem makeEntry_spec (hsl : SlicerSpec) (hn0 : 0 < n) (cols : ℕ → Vec n) (gv : Vec n)
    (k c : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) (hc : c < 2 ^ k)
    {G' : ℕ → Vec n} {kV : ℕ} {V : List (Vec n)} (hV : IsTable (lat G' kV) V) (X : ℕ)
    (hVX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X)
    (hu1 : ∀ i, (rep (Function.update cols (k - 1) gv) k c i).natAbs ≤ X)
    (hu2 : ∀ i, ((rep (Function.update cols (k - 1) gv) k c - 2 • gv) i).natAbs ≤ X)
    (hs1 : ∀ i, (slicer V kV (rep (Function.update cols (k - 1) gv) k c) i).natAbs ≤ X)
    (hs2 : ∀ i, (slicer V kV (rep (Function.update cols (k - 1) gv) k c - 2 • gv) i).natAbs ≤ X)
    (q₀ : ℤ) (s : LState) (hcn : Consts s n) (hcols : ColsAt s cols) (hg : VecAt s R.g gv)
    (hk : s.get R.k = k) (hcc : s.get R.c = c) (hT : TableState s V) (hq : s.get R.q = q₀) :
    Run makeEntry s (fun s' t =>
      (∀ (j : ℕ) (hj : j < n), s'.mem R.tab (q₀ + 2 * j) =
        shorter (slicer V kV (rep (Function.update cols (k - 1) gv) k c))
          (slicer V kV (rep (Function.update cols (k - 1) gv) k c - 2 • gv)) ⟨j, hj⟩) ∧
      (∀ z : ℤ, (∀ j : ℕ, j < n → z ≠ q₀ + 2 * j) → s'.mem R.tab z = s.mem R.tab z) ∧
      s'.get R.q = q₀ + 2 * n ∧ Frame entryRegs s s' ∧
      t ≤ entryCost_tb n V.length kV k X) := by
  obtain ⟨u, hu⟩ : ∃ u, u = rep (Function.update cols (k - 1) gv) k c := ⟨_, rfl⟩
  rw [← hu] at hu1 hu2 hs1 hs2 ⊢
  unfold makeEntry
  rw [Run.seq_iff]
  refine Run.mono (makeRep_spec cols gv k c hk0 hkn hc s hcn hcols hg hk hcc) ?_
  rintro s₁ t₁ ⟨hr₁, hfr₁, ht₁⟩
  rw [← hu] at hr₁
  have hcn₁ : Consts s₁ n := hcn.frame hfr₁.frameMem
  obtain ⟨hz₁, ho₁, h2₁, hn₁⟩ := id hcn₁
  simp only [hoare, h2₁]
  refine Run.name fun s₂ hs₂ => ?_
  have hfr₂ : Frame [R.cand] s₁ s₂ := by rw [hs₂]; simp only [hoare]
  have hcand₂ : s₂.get R.cand = 2 := by rw [hs₂]; simp only [hoare]
  clear hs₂
  have hfr₂' : Frame entryRegs s s₂ := hfr₁.trans' hfr₂
  have hcn₂ : Consts s₂ n := hcn.frame hfr₂'.frameMem
  have hT₂ : TableState s₂ V := (hT.frame hfr₁.frameMem).frame hfr₂.frameMem
  have hr₂ : VecAt s₂ R.r u := hr₁.frame hfr₂.frameMem
  have hg₂ : VecAt s₂ R.g gv := (hg.frame hfr₁.frameMem).frame hfr₂.frameMem
  have hq₂ : s₂.get R.q = q₀ := hfr₂.get_of (by decide) (hfr₁.get_of (by decide) hq)
  -- first pass of the slicer
  rw [Run.while_step (by simp [hcand₂]), Run.seq_iff]
  refine Run.mono (hsl hn0 hV u X hVX hu1 s₂ hcn₂ hT₂ hr₂) ?_
  rintro s₃ t₃ ⟨htv₃, hfr₃, ht₃⟩
  obtain ⟨hz₃, ho₃, h2₃, hn₃⟩ := hcn₂.frame hfr₃.frameMem
  have hcand₃ : s₃.get R.cand = 2 := hfr₃.get_of (by decide) hcand₂
  simp only [hoare, hcand₃, ho₃]
  refine Run.name fun s₄ hs₄ => ?_
  have hfr₄ : Frame [R.cand] s₃ s₄ := by rw [hs₄]; simp only [hoare]
  have hcand₄ : s₄.get R.cand = 1 := by rw [hs₄]; simp only [hoare]
  clear hs₄
  rw [Run.ite_iff, if_pos (by simp [hcand₄])]
  refine Run.mono (saveSub_spec n s₄ (hfr₄.get_of (by decide) hn₃) (hfr₄.get_of (by decide) hz₃)
    (hfr₄.get_of (by decide) ho₃)) ?_
  rintro s₅ t₅ ⟨hca₅, hr₅, hfr₅, ht₅⟩
  have hfr₅' : Frame entryRegs s₂ s₅ := (hfr₃.trans' (rs := entryRegs) hfr₄).trans' hfr₅
  have hcn₅ : Consts s₅ n := hcn₂.frame hfr₅'.frameMem
  have hT₅ : TableState s₅ V :=
    ((hT₂.frame hfr₃.frameMem).frame hfr₄.frameMem).frame hfr₅.frameMem
  have hg₅ : VecAt s₅ R.g gv :=
    ((hg₂.frame hfr₃.frameMem).frame hfr₄.frameMem).frame hfr₅.frameMem
  have hcand₅ : s₅.get R.cand = 1 := hfr₅.get_of (by decide) hcand₄
  have hq₅ : s₅.get R.q = q₀ :=
    hfr₅.get_of (by decide) (hfr₄.get_of (by decide) (hfr₃.get_of (by decide) hq₂))
  have hca₅' : VecAt s₅ R.ca (slicer V kV u) := fun i => by
    rw [hca₅ i i.2, hfr₄.mem_eq (by decide), htv₃ i]
  have hr₅' : VecAt s₅ R.r (u - 2 • gv) := fun i => by
    rw [hr₅ i i.2, hfr₄.mem_eq (by decide), hfr₄.mem_eq (by decide),
      hfr₃.mem_eq (by decide), hfr₃.mem_eq (by decide), hr₂ i, hg₂ i, sub_two_nsmul_apply]
  -- second pass of the slicer
  rw [Run.while_step (by simp [hcand₅]), Run.seq_iff]
  refine Run.mono (hsl hn0 hV (u - 2 • gv) X hVX hu2 s₅ hcn₅ hT₅ hr₅') ?_
  rintro s₆ t₆ ⟨htv₆, hfr₆, ht₆⟩
  obtain ⟨hz₆, ho₆, h2₆, hn₆⟩ := hcn₅.frame hfr₆.frameMem
  have hcand₆ : s₆.get R.cand = 1 := hfr₆.get_of (by decide) hcand₅
  simp only [hoare, hcand₆, ho₆]
  refine Run.name fun s₇ hs₇ => ?_
  have hfr₇ : Frame [R.cand] s₆ s₇ := by rw [hs₇]; simp only [hoare]
  have hcand₇ : s₇.get R.cand = 0 := by rw [hs₇]; simp only [hoare]
  clear hs₇
  rw [Run.ite_iff, if_neg (by simp [hcand₇]), Run.skip_iff, Run.while_done (by simp [hcand₇])]
  have hz₇ : s₇.get R.zero = 0 := hfr₇.get_of (by decide) hz₆
  simp only [hz₇]
  refine Run.name fun s₈ hs₈ => ?_
  have hfr₈ : Frame [R.cand, R.na, R.nb] s₆ s₈ := by
    rw [hs₈]; simp only [hoare]; exact hfr₇.mono (by decide)
  have hna₈ : s₈.get R.na = 0 := by rw [hs₈]; simp only [hoare]
  have hnb₈ : s₈.get R.nb = 0 := by rw [hs₈]; simp only [hoare]
  clear hs₈
  have hfr₈' : Frame entryRegs s₅ s₈ := hfr₆.trans' hfr₈
  obtain ⟨hz₈, ho₈, h2₈, hn₈⟩ := hcn₅.frame hfr₈'.frameMem
  have hca₈ : VecAt s₈ R.ca (slicer V kV u) :=
    (hca₅'.frame hfr₆.frameMem).frame hfr₈.frameMem
  have htv₈ : VecAt s₈ R.t (slicer V kV (u - 2 • gv)) := htv₆.frame hfr₈.frameMem
  have hq₈ : s₈.get R.q = q₀ := hfr₈.get_of (by decide) (hfr₆.get_of (by decide) hq₅)
  refine Run.mono (norms_spec n X s₈ hn₈ hz₈ ho₈
    (fun j hj => by rw [hca₈.nat j hj]; exact hs1 _)
    (fun j hj => by rw [htv₈.nat j hj]; exact hs2 _)) ?_
  rintro s₉ t₉ ⟨hna₉, hnb₉, hfr₉, ht₉⟩
  rw [hna₈, zero_add, ← dot_self_eq_sum_range hca₈] at hna₉
  rw [hnb₈, zero_add, ← dot_self_eq_sum_range htv₈] at hnb₉
  refine Run.name fun s₁₀ hs₁₀ => ?_
  have hfr₁₀ : Frame [R.d] s₉ s₁₀ := by rw [hs₁₀]; simp only [hoare]
  have hd₁₀ : s₁₀.get R.d = (slicer V kV (u - 2 • gv)) ⬝ᵥ (slicer V kV (u - 2 • gv)) -
      (slicer V kV u) ⬝ᵥ (slicer V kV u) := by
    rw [hs₁₀]; simp only [hoare, hna₉, hnb₉]
  clear hs₁₀
  have hfr₁₀' : Frame entryRegs s₈ s₁₀ := hfr₉.trans' hfr₁₀
  obtain ⟨hz₁₀, ho₁₀, h2₁₀, hn₁₀⟩ :=
    (hcn₅.frame hfr₈'.frameMem).frame hfr₁₀'.frameMem
  have hca₁₀ : VecAt s₁₀ R.ca (slicer V kV u) :=
    (hca₈.frame hfr₉.frameMem).frame hfr₁₀.frameMem
  have htv₁₀ : VecAt s₁₀ R.t (slicer V kV (u - 2 • gv)) :=
    (htv₈.frame hfr₉.frameMem).frame hfr₁₀.frameMem
  have hq₁₀ : s₁₀.get R.q = q₀ := hfr₁₀.get_of (by decide) (hfr₉.get_of (by decide) hq₈)
  refine Run.mono (writeEntry_spec n q₀ s₁₀ hn₁₀ hz₁₀ ho₁₀ h2₁₀ hq₁₀) ?_
  rintro s₁₁ t₁₁ ⟨hw₁, hw₂, hq₁₁, hfr₁₁, ht₁₁⟩
  have hfrA : Frame entryRegs s s₅ := hfr₂'.trans hfr₅'
  have hfrB : Frame entryRegs s₅ s₁₀ := hfr₈'.trans hfr₁₀'
  have hfrC : Frame entryRegs s s₁₁ := (hfrA.trans hfrB).trans' hfr₁₁
  have htab₁₀ : ∀ z, s₁₀.mem R.tab z = s.mem R.tab z := fun z => by
    rw [hfr₁₀.mem_eq (by decide), hfr₉.mem_eq (by decide), hfr₈.mem_eq (by decide),
      hfr₆.mem_eq (by decide), hfr₅.mem_eq (by decide), hfr₄.mem_eq (by decide),
      hfr₃.mem_eq (by decide), hfr₂.mem_eq (by decide), hfr₁.mem_eq (by decide)]
  refine ⟨fun j hj => ?_, fun z hz' => (hw₂ z hz').trans (htab₁₀ z), hq₁₁, hfrC, ?_⟩
  · rw [hw₁ j hj, hd₁₀, htv₁₀.nat j hj, hca₁₀.nat j hj]
    unfold shorter
    by_cases hle : (slicer V kV u) ⬝ᵥ (slicer V kV u) ≤
        (slicer V kV (u - 2 • gv)) ⬝ᵥ (slicer V kV (u - 2 • gv))
    · rw [if_pos hle, if_neg (by omega)]
    · rw [if_neg hle, if_pos (by omega)]
  · unfold entryCost_tb
    simp only [Cond.exitCost_nz]
    omega

end HermiteSVP.Candidate
