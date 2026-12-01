import TuringCandidate.TablesEntry

/-!
# `makeTable`: one tower level
-/

namespace HermiteSVP.Candidate

open Stmt Matrix

variable {n : ℕ}

/-- Regions written by the entry loop of `makeTable`. -/
abbrev tableLoopRegs : List ℕ :=
  [R.idx, R.ma, R.mb, R.mh, R.md, R.mp, R.i, R.x, R.u, R.v, R.ss, R.sc, R.d, R.go, R.e, R.p,
   R.pp, R.first, R.a, R.dd, R.aa, R.sg, R.bn, R.bd, R.bq, R.bs, R.w, R.take, R.cf, R.t,
   R.r, R.ca, R.cc, R.y, R.h, R.cand, R.na, R.nb, R.q, R.tab, R.c]

/-- Regions written by `makeTable`. -/
abbrev tableRegs : List ℕ :=
  [R.idx, R.ma, R.mb, R.mh, R.md, R.mp, R.i, R.x, R.u, R.v, R.ss, R.sc, R.d, R.go, R.e, R.p,
   R.pp, R.first, R.a, R.dd, R.aa, R.sg, R.bn, R.bd, R.bq, R.bs, R.w, R.take, R.cf, R.t,
   R.r, R.ca, R.cc, R.y, R.h, R.cand, R.na, R.nb, R.q, R.tab, R.c, R.count, R.par]

/-- Instruction budget of `makeTable`. -/
def tableCost (n len kV k X : ℕ) : ℕ :=
  (2 ^ k - 1) * (entryCost_tb n len kV k X + 9) + 20

theorem makeTable_spec (hsl : SlicerSpec) (hn0 : 0 < n) (cols : ℕ → Vec n) (gv : Vec n)
    (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n)
    {G' : ℕ → Vec n} {kV : ℕ} {V : List (Vec n)} (hV : IsTable (lat G' kV) V) (X : ℕ)
    (hVX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X)
    (hu1 : ∀ c i, (rep (Function.update cols (k - 1) gv) k c i).natAbs ≤ X)
    (hu2 : ∀ c i, ((rep (Function.update cols (k - 1) gv) k c - 2 • gv) i).natAbs ≤ X)
    (hs1 : ∀ c i, (slicer V kV (rep (Function.update cols (k - 1) gv) k c) i).natAbs ≤ X)
    (hs2 : ∀ c i,
      (slicer V kV (rep (Function.update cols (k - 1) gv) k c - 2 • gv) i).natAbs ≤ X)
    (s : LState) (hcn : Consts s n) (hcols : ColsAt s cols) (hg : VecAt s R.g gv)
    (hk : s.get R.k = k) (htwok : s.get R.twok = ((2 ^ k : ℕ) : ℤ)) (hT : TableState s V) :
    Run makeTable s (fun s' t =>
      TableState s' (newTable V kV (Function.update cols (k - 1) gv) k) ∧
      Frame tableRegs s s' ∧ t ≤ tableCost n V.length kV k X) := by
  obtain ⟨hz, ho, h2, hn⟩ := id hcn
  obtain ⟨hpar, hcount, htab⟩ := id hT
  obtain ⟨p, hp⟩ : ∃ p, s.get R.par = p := ⟨_, rfl⟩
  rw [hp] at hpar htab
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ k := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  rw [← hN] at htwok
  -- the entries of the new table
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Vec n, ∀ c, E c =
      shorter (slicer V kV (rep (Function.update cols (k - 1) gv) k c))
        (slicer V kV (rep (Function.update cols (k - 1) gv) k c - 2 • gv)) :=
    ⟨fun c => _, fun _ => rfl⟩
  unfold makeTable
  simp only [hoare, ho, hp, htwok]
  refine Run.name fun s₁ hs₁ => ?_
  have hfr₁ : Frame tableLoopRegs s s₁ := by rw [hs₁]; simp only [hoare]
  have hc₁ : s₁.get R.c = 1 := by rw [hs₁]; simp only [hoare]
  have hd₁ : s₁.get R.d = 1 - N := by rw [hs₁]; simp only [hoare]
  have hq₁ : s₁.get R.q = 1 - p := by rw [hs₁]; simp only [hoare]
  have htab₁ : ∀ z, s₁.mem R.tab z = s.mem R.tab z := by
    intro z; rw [hs₁]; simp only [hoare]
  clear hs₁
  refine Run.mono (while_measure (.nz R.d) _
    (fun s₂ => ∃ c : ℕ, 1 ≤ c ∧ c ≤ N ∧ s₂.get R.c = c ∧ s₂.get R.d = (c : ℤ) - N ∧
      s₂.get R.q = 1 - p + 2 * (((c : ℤ) - 1) * n) ∧
      (∀ (e j : ℕ) (hj : j < n), e + 1 < c →
        s₂.mem R.tab (2 * ((e : ℤ) * n + j) + (1 - p)) = E (e + 1) ⟨j, hj⟩) ∧
      (∀ z : ℤ, z % 2 = p → s₂.mem R.tab z = s.mem R.tab z) ∧
      Frame tableLoopRegs s s₂)
    (fun s₂ => ((N : ℤ) - s₂.get R.c).toNat) (entryCost_tb n V.length kV k X + 6) ?_ s₁
    ⟨1, le_rfl, hN1, hc₁, by rw [hd₁]; simp, by rw [hq₁]; simp,
      fun e j hj he => absurd he (by omega), fun z _ => htab₁ z, hfr₁⟩) ?_
  · -- one entry
    rintro s₂ ⟨c, hc1, hcN, hc₂, hd₂, hq₂, hnew₂, hold₂, hfr₂⟩ hnz
    simp only [hoare, hd₂] at hnz
    have hcN' : c < N := by omega
    have hcn₂ : Consts s₂ n := hcn.frame hfr₂.frameMem
    have hT₂ : TableState s₂ V := by
      refine ⟨by rw [hfr₂.get_eq (by decide), hp]; exact hpar,
        (hfr₂.get_eq (by decide)).trans hcount, ?_⟩
      intro e he i
      rw [hfr₂.get_eq (by decide), hp, hold₂ _ (by omega)]
      exact htab e he i
    rw [Run.seq_iff]
    refine Run.mono (makeEntry_spec hsl hn0 cols gv k c hk0 hkn (by rw [← hN]; exact hcN') hV X
      hVX (hu1 c) (hu2 c) (hs1 c) (hs2 c) _ s₂ hcn₂ (hcols.frame hfr₂.frameMem)
      (hg.frame hfr₂.frameMem) (hfr₂.get_of (by decide) hk) hc₂ hT₂ hq₂) ?_
    rintro s₃ t₃ ⟨hw₃, hkeep₃, hq₃, hfr₃, ht₃⟩
    have ho₃ : s₃.get R.one = 1 := hfr₃.get_of (by decide) hcn₂.2.1
    have hc₃ : s₃.get R.c = c := hfr₃.get_of (by decide) hc₂
    have htwok₃ : s₃.get R.twok = N :=
      hfr₃.get_of (by decide) (hfr₂.get_of (by decide) htwok)
    simp only [hoare, ho₃, hc₃, htwok₃, hq₃]
    refine ⟨⟨c + 1, by omega, by omega, by push_cast; ring, by push_cast; ring,
      by push_cast; ring, ?_, ?_, hfr₂.trans' hfr₃⟩, by rw [hc₂]; omega, ht₃⟩
    · intro e j hj he
      by_cases hec : e + 1 = c
      · subst hec
        rw [hE, ← hw₃ j hj]
        congr 1
        push_cast; ring
      · rw [hkeep₃ _ ?_]
        · exact hnew₂ e j hj (by omega)
        · intro j' hj' heq
          have h1 : ((e : ℤ) + 2) * n ≤ (c : ℤ) * n := by
            have : e + 2 ≤ c := by omega
            exact_mod_cast Nat.mul_le_mul_right n this
          have h2 : ((e : ℤ) + 2) * n = e * n + 2 * n := by ring
          have h3 : ((c : ℤ) - 1) * n = c * n - n := by ring
          rw [h3] at heq
          rw [h2] at h1
          omega
    · intro z hz'
      rw [hkeep₃ z ?_]
      · exact hold₂ z hz'
      · intro j' hj' heq
        omega
  · rintro s₂ t₂ ⟨⟨c, hc1, hcN, hc₂, hd₂, hq₂, hnew₂, hold₂, hfr₂⟩, hnz, ht₂⟩
    simp only [hoare, hd₂] at hnz
    have hcN' : c = N := by omega
    have ho₂ : s₂.get R.one = 1 := hfr₂.get_of (by decide) ho
    have hp₂ : s₂.get R.par = p := hfr₂.get_of (by decide) hp
    have htwok₂ : s₂.get R.twok = N := hfr₂.get_of (by decide) htwok
    simp only [hoare, ho₂, hp₂, htwok₂]
    refine ⟨⟨by simp only [hoare]; omega, ?_, ?_⟩, hfr₂.mono (by decide), ?_⟩
    · simp only [hoare, newTable_length]
      rw [← hN]; push_cast [hN1]; ring
    · intro e he i
      rw [newTable_length, ← hN] at he
      simp only [hoare]
      rw [newTable_getElem, Function.update_self, ← hE]
      exact hnew₂ e i i.2 (by omega)
    · unfold tableCost
      simp only [hoare, hc₁] at ht₂
      rw [← hN]
      have e1 : ((N : ℤ) - 1).toNat = N - 1 := by omega
      rw [e1] at ht₂
      rw [show entryCost_tb n V.length kV k X + 6 + 3 = entryCost_tb n V.length kV k X + 9 from rfl]
        at ht₂
      omega

end HermiteSVP.Candidate
