import TuringCandidate.TablesLevel

/-!
# `makeRank`: all tower levels of one rank
-/

namespace HermiteSVP.Candidate

open Stmt Matrix

variable {n : ℕ}

/-- Regions written by `makeRank`. -/
abbrev rankRegs : List ℕ :=
  [R.idx, R.ma, R.mb, R.mh, R.md, R.mp, R.i, R.x, R.u, R.v, R.ss, R.sc, R.d, R.go, R.e, R.p,
   R.pp, R.first, R.a, R.dd, R.aa, R.sg, R.bn, R.bd, R.bq, R.bs, R.w, R.take, R.cf, R.t,
   R.r, R.ca, R.cc, R.y, R.h, R.cand, R.na, R.nb, R.q, R.tab, R.c, R.count, R.par, R.g, R.m]

/-- Regions written before the level loop of `makeRank`. -/
abbrev rankPreRegs : List ℕ := [R.i, R.x, R.u, R.idx, R.g, R.p, R.y]

theorem slicerCost_mono {n len len' kV kV' X : ℕ} (h1 : len ≤ len') (h2 : kV ≤ kV') :
    slicerCost n len kV X ≤ slicerCost n len' kV' X := by
  unfold slicerCost
  have h3 : 2 ^ kV ≤ 2 ^ kV' := Nat.pow_le_pow_right (by norm_num) h2
  gcongr

theorem tableCost_mono {n len len' kV kV' k X : ℕ} (h1 : len ≤ len') (h2 : kV ≤ kV') :
    tableCost n len kV k X ≤ tableCost n len' kV' k X := by
  unfold tableCost entryCost_tb
  have := slicerCost_mono (n := n) (X := X) h1 h2
  gcongr

/-- Instruction budget of `makeRank`. -/
def rankCost (n J k X : ℕ) : ℕ :=
  (J + 1) * (tableCost n (2 ^ k - 1) k k X + n * 38 + 26) + n * 19 + 20

theorem tableUpTo_pos (cols : ℕ → Vec n) (J : ℕ) {k : ℕ} (hk0 : 0 < k) :
    tableUpTo cols J k = rankTables cols J k (tableUpTo cols J (k - 1)) (J + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rfl

theorem makeRank_spec (hsl : SlicerSpec) (hn0 : 0 < n) (cols : ℕ → Vec n) (hI : Indep cols n)
    (J : ℕ) (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    (β : ℕ) (hβ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β)
    (k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n)
    (s : LState) (hcn : Consts s n) (hcols : ColsAt s cols) (hJ : s.get R.j = J)
    (hk : s.get R.k = k) (hkb : s.get R.kb = ((k - 1 : ℕ) : ℤ) * n)
    (htwok : s.get R.twok = ((2 ^ k : ℕ) : ℤ))
    (hT : TableState s (tableUpTo cols J (k - 1))) :
    Run makeRank s (fun s' t =>
      TableState s' (tableUpTo cols J k) ∧ Frame rankRegs s s' ∧
      t ≤ rankCost n J k (entryBound n J β)) := by
  obtain ⟨hz, ho, h2, hn⟩ := id hcn
  rw [tableUpTo_pos cols J hk0]
  unfold makeRank
  simp only [hoare, hkb]
  refine Run.mono (copyCol_spec n (((k - 1 : ℕ) : ℤ) * n) _ (by simpa only [hoare] using hn)
    (by simpa only [hoare] using hz) (by simpa only [hoare] using ho) (by simp only [hoare])) ?_
  rintro s₁ t₁ ⟨hg₁, hfr₁, ht₁⟩
  simp only [hoare] at hg₁ hfr₁
  have hJ₁ : s₁.get R.j = J := hfr₁.get_of (by decide) hJ
  simp only [hoare, hJ₁]
  refine Run.name fun s₂ hs₂ => ?_
  have hfr₂ : Frame rankPreRegs s s₂ := by
    rw [hs₂]; simp only [hoare]; exact hfr₁.mono (by decide)
  have hy₂ : s₂.get R.y = J := by rw [hs₂]; simp only [hoare]
  have hg₂ : VecAt s₂ R.g ((2 : ℤ) ^ 0 • cols (k - 1)) := by
    rw [hs₂]
    refine VecAt.frame (s := s₁) (rs := [R.y]) ?_ (by simp only [hoare])
    intro i
    rw [hg₁ i i.2, hcols (k - 1) i (by omega)]
    simp
  clear hs₂
  have ho₂ : s₂.get R.one = 1 := hfr₂.get_of (by decide) ho
  refine Run.mono (countdown_rule R.y _ J
    (fun j s₃ => VecAt s₃ R.g ((2 : ℤ) ^ j • cols (k - 1)) ∧ Frame rankPreRegs s s₃)
    (fun _ => n * 19 + 7) (by decide) ?_ s₂ ⟨hg₂, hfr₂⟩ hy₂ ho₂) ?_
  · -- one doubling
    rintro j s₃ hj ⟨hg₃, hfr₃⟩ hy₃ ho₃
    obtain ⟨hz₃, -, -, hn₃⟩ := hcn.frame hfr₃.frameMem
    refine Run.mono (doubleG_spec n s₃ hn₃ hz₃ ho₃) ?_
    rintro s₄ t₄ ⟨hg₄, hfr₄, ht₄⟩
    refine ⟨⟨?_, ?_⟩, hfr₄.get_of (by decide) hy₃, hfr₄.get_of (by decide) ho₃, ht₄⟩
    · refine VecAt.frame (s := s₄) (rs := [R.y]) ?_ (by simp only [hoare])
      intro i
      rw [hg₄ i i.2, hg₃ i]
      simp only [Pi.smul_apply, smul_eq_mul, pow_succ]
      ring
    · simp only [hoare]
      exact hfr₃.trans' hfr₄
  · rintro s₃ t₃ ⟨⟨hg₃, hfr₃⟩, hy₃, ho₃, ht₃⟩
    have hJ₃ : s₃.get R.j = J := hfr₃.get_of (by decide) hJ
    simp only [hoare, hJ₃, ho₃]
    refine Run.name fun s₄ hs₄ => ?_
    have hfr₄ : Frame rankRegs s s₄ := by
      rw [hs₄]; simp only [hoare]; exact hfr₃.mono (by decide)
    have hm₄ : s₄.get R.m = ((J + 1 : ℕ) : ℤ) := by
      rw [hs₄]; simp only [hoare]; push_cast; ring
    have hg₄ : VecAt s₄ R.g ((2 : ℤ) ^ J • cols (k - 1)) := by
      rw [hs₄]; exact hg₃.frame (rs := [R.m]) (by simp only [hoare])
    have hT₄ : TableState s₄ (rankTables cols J k (tableUpTo cols J (k - 1)) 0) := by
      rw [hs₄]
      exact (hT.frame hfr₃.frameMem).frame (rs := [R.m]) (by simp only [hoare])
    clear hs₄
    refine Run.mono (while_count R.m _ (J + 1)
      (fun l s₅ => (l ≤ J → VecAt s₅ R.g ((2 : ℤ) ^ (J - l) • cols (k - 1))) ∧
        TableState s₅ (rankTables cols J k (tableUpTo cols J (k - 1)) l) ∧
        Frame rankRegs s s₅)
      (fun _ => tableCost n (2 ^ k - 1) k k (entryBound n J β) + n * 19 + 10) ?_ s₄
      ⟨fun _ => hg₄, hT₄, hfr₄⟩ hm₄) ?_
    · -- one level
      rintro l s₅ hl ⟨hg₅, hT₅, hfr₅⟩ hm₅
      have hlJ : l ≤ J := by omega
      obtain ⟨⟨G', hG'⟩, hVX, hu1, hu2, hs1, hs2⟩ := level_facts hI hfar hβ hk0 hkn hlJ
      have hgk : gens cols k (J - l) (k - 1) = (2 : ℤ) ^ (J - l) • cols (k - 1) := by
        unfold gens; rw [Function.update_self]
      rw [hgk] at hu2 hs2
      have hcn₅ : Consts s₅ n := hcn.frame hfr₅.frameMem
      rw [Run.seq_iff]
      refine Run.mono (makeTable_spec hsl hn0 cols ((2 : ℤ) ^ (J - l) • cols (k - 1)) k hk0 hkn
        hG' (entryBound n J β) hVX hu1 hu2 hs1 hs2 s₅ hcn₅ (hcols.frame hfr₅.frameMem)
        (hg₅ hlJ) (hfr₅.get_of (by decide) hk) (hfr₅.get_of (by decide) htwok) hT₅) ?_
      rintro s₆ t₆ ⟨hT₆, hfr₆, ht₆⟩
      have hT₆' : TableState s₆ (rankTables cols J k (tableUpTo cols J (k - 1)) (l + 1)) := hT₆
      obtain ⟨hz₆, ho₆, -, hn₆⟩ := hcn₅.frame hfr₆.frameMem
      have hm₆ : s₆.get R.m = ((J + 1 : ℕ) : ℤ) - l := hfr₆.get_of (by decide) hm₅
      rw [Run.seq_iff]
      refine Run.mono (halveG_spec n s₆ hn₆ hz₆ ho₆) ?_
      rintro s₇ t₇ ⟨hg₇, hfr₇, ht₇⟩
      have ho₇ : s₇.get R.one = 1 := hfr₇.get_of (by decide) ho₆
      have hm₇ : s₇.get R.m = ((J + 1 : ℕ) : ℤ) - l := hfr₇.get_of (by decide) hm₆
      simp only [hoare, hm₇, ho₇]
      refine ⟨⟨fun hl' => ?_, ?_, ?_⟩, by ring, ?_⟩
      · refine VecAt.frame (s := s₇) (rs := [R.m]) ?_ (by simp only [hoare])
        intro i
        rw [hg₇ i i.2, hfr₆.mem_eq (by decide), hg₅ hlJ i]
        have e : J - l = (J - (l + 1)) + 1 := by omega
        rw [e]
        simp only [Pi.smul_apply, smul_eq_mul, pow_succ]
        rw [show (2 : ℤ) ^ (J - (l + 1)) * 2 * cols (k - 1) i =
          2 * (2 ^ (J - (l + 1)) * cols (k - 1) i) by ring]
        exact Int.mul_ediv_cancel_left _ (by norm_num)
      · exact (hT₆'.frame hfr₇.frameMem).frame (rs := [R.m]) (by simp only [hoare])
      · exact (hfr₅.trans' (rs := rankRegs) hfr₆).trans' hfr₇
      · have hlen := old_length_lt (cols := cols) (J := J) hk0 l
        have hkV : (if l = 0 then k - 1 else k) ≤ k := by split_ifs <;> omega
        have := tableCost_mono (n := n) (k := k) (X := entryBound n J β)
          (show (rankTables cols J k (tableUpTo cols J (k - 1)) l).length ≤ 2 ^ k - 1 by omega) hkV
        omega
    · rintro s₅ t₅ ⟨⟨-, hT₅, hfr₅⟩, -, ht₅⟩
      refine ⟨hT₅, hfr₅, ?_⟩
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at ht₃ ht₅
      unfold rankCost
      generalize tableCost n (2 ^ k - 1) k k (entryBound n J β) = TC at *
      have e : (J + 1) * (TC + n * 38 + 26) =
          (J + 1) * (TC + n * 19 + 10 + 3) + J * (n * 19 + 7 + 6) + (n * 19 + 13) := by ring
      omega

end HermiteSVP.Candidate
