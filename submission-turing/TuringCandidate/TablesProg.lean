import TuringCandidate.TablesCost

/-!
# The table-building program computes `tableUpTo`

`tablesS_spec`: started with the basis in the column array and an empty table, the rank loop
ends with the table of the whole lattice in the table region, within `tablesCost n J β`
instructions. The slicer's specification `SlicerSpec` is a hypothesis.
-/

namespace HermiteSVP.Candidate

open Stmt Matrix

variable {n : ℕ}

/-- Regions written by `tablesS`. -/
abbrev tablesRegs : List ℕ :=
  [R.idx, R.ma, R.mb, R.mh, R.md, R.mp, R.i, R.x, R.u, R.v, R.ss, R.sc, R.d, R.go, R.e, R.p,
   R.pp, R.first, R.a, R.dd, R.aa, R.sg, R.bn, R.bd, R.bq, R.bs, R.w, R.take, R.cf, R.t,
   R.r, R.ca, R.cc, R.y, R.h, R.cand, R.na, R.nb, R.q, R.tab, R.c, R.count, R.par, R.g, R.m,
   R.k, R.kb, R.twok, R.rk]

theorem tablesS_spec_raw (hsl : SlicerSpec) (hn : 0 < n) (cols : ℕ → Vec n) (hI : Indep cols n)
    (J : ℕ) (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    (β : ℕ) (hβ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β)
    (s : LState) (hc : Consts s n) (hcols : ColsAt s cols) (hJ : s.get R.j = J)
    (hcount : s.get R.count = 0) (hpar : s.get R.par = 0) :
    Run tablesS s (fun s' t =>
      TableState s' (tableUpTo cols J n) ∧ Frame tablesRegs s s' ∧
      t ≤ tablesCostRaw n J (entryBound n J β)) := by
  obtain ⟨hz, ho, h2, hnn⟩ := id hc
  unfold tablesS
  simp only [hoare, hz, h2, hnn]
  refine Run.name fun s₁ hs₁ => ?_
  have hfr₁ : Frame tablesRegs s s₁ := by rw [hs₁]; simp only [hoare]
  have hk₁ : s₁.get R.k = ((0 + 1 : ℕ) : ℤ) := by rw [hs₁]; simp only [hoare]; simp
  have hkb₁ : s₁.get R.kb = ((0 : ℕ) : ℤ) * n := by rw [hs₁]; simp only [hoare]; simp
  have htwok₁ : s₁.get R.twok = ((2 ^ (0 + 1) : ℕ) : ℤ) := by rw [hs₁]; simp only [hoare]; simp
  have hrk₁ : s₁.get R.rk = n := by rw [hs₁]; simp only [hoare]
  have hT₁ : TableState s₁ (tableUpTo cols J 0) := by
    rw [hs₁]
    refine TableState.frame (s := s) (rs := [R.k, R.kb, R.twok, R.rk])
      ⟨Or.inl hpar, by simpa [tableUpTo] using hcount, ?_⟩ (by simp only [hoare])
    intro e he
    simp [tableUpTo] at he
  clear hs₁
  refine Run.mono (while_count R.rk _ n
    (fun j s₂ => s₂.get R.k = ((j + 1 : ℕ) : ℤ) ∧ s₂.get R.kb = (j : ℤ) * n ∧
      s₂.get R.twok = ((2 ^ (j + 1) : ℕ) : ℤ) ∧ TableState s₂ (tableUpTo cols J j) ∧
      Frame tablesRegs s s₂)
    (fun j => rankCost n J (j + 1) (entryBound n J β) + 12) ?_ s₁
    ⟨hk₁, hkb₁, htwok₁, hT₁, hfr₁⟩ hrk₁) ?_
  · rintro j s₂ hj ⟨hk₂, hkb₂, htwok₂, hT₂, hfr₂⟩ hrk₂
    have hcn₂ : Consts s₂ n := hc.frame hfr₂.frameMem
    rw [Run.seq_iff]
    refine Run.mono (makeRank_spec hsl hn cols hI J hfar β hβ (j + 1) (Nat.succ_pos j) (by omega)
      s₂ hcn₂ (hcols.frame hfr₂.frameMem) (hfr₂.get_of (by decide) hJ) hk₂
      (by simpa using hkb₂) htwok₂ (by simpa using hT₂)) ?_
    rintro s₃ t₃ ⟨hT₃, hfr₃, ht₃⟩
    obtain ⟨-, ho₃, -, hn₃⟩ := hcn₂.frame hfr₃.frameMem
    have hk₃ := hfr₃.get_of (r := R.k) (by decide) hk₂
    have hkb₃ := hfr₃.get_of (r := R.kb) (by decide) hkb₂
    have htwok₃ := hfr₃.get_of (r := R.twok) (by decide) htwok₂
    have hrk₃ := hfr₃.get_of (r := R.rk) (by decide) hrk₂
    simp only [hoare, ho₃, hn₃, hk₃, hkb₃, htwok₃, hrk₃]
    refine ⟨⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, ?_, ?_⟩, by ring, ht₃⟩
    · exact hT₃.frame (rs := [R.k, R.kb, R.twok, R.rk]) (by simp only [hoare])
    · exact hfr₂.trans' hfr₃
  · rintro s₂ t₂ ⟨⟨-, -, -, hT₂, hfr₂⟩, -, ht₂⟩
    refine ⟨hT₂, hfr₂, ?_⟩
    unfold tablesCostRaw
    omega

/-- **The table construction.** From the basis in the column array and an empty table, the
rank loop builds the table of the whole lattice, within `tablesCost n J β` instructions. -/
theorem tablesS_spec (hsl : SlicerSpec) {n : ℕ} (hn : 0 < n) (cols : ℕ → Vec n)
    (hI : Indep cols n) (J : ℕ) (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    (β : ℕ) (hβ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β)
    (s : LState) (hc : Consts s n) (hcols : ColsAt s cols) (hJ : s.get R.j = J)
    (hcount : s.get R.count = 0) (hpar : s.get R.par = 0) :
    ∃ s' t, Exec procedures tablesS s s' t ∧
      Consts s' n ∧ TableState s' (tableUpTo cols J n) ∧ s'.out = s.out ∧
      t ≤ tablesCost n J β := by
  obtain ⟨s', t, hex, hT, hfr, ht⟩ :=
    tablesS_spec_raw hsl hn cols hI J hfar β hβ s hc hcols hJ hcount hpar
  exact ⟨s', t, hex, hc.frame hfr.frameMem, hT, hfr.out_eq, ht.trans (tablesCostRaw_le hn J β)⟩

-- #print axioms tablesS_spec
-- #print axioms tableUpTo_entry_bound
-- both: [propext, Classical.choice, Quot.sound]

end HermiteSVP.Candidate
