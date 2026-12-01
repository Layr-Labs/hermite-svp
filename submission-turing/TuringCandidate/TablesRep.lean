import TuringCandidate.TablesVec

/-!
# `makeRep`: the coset representative
-/

namespace HermiteSVP.Candidate

open Stmt

variable {n : ℕ}

/-- Regions written by `makeRep`. -/
abbrev repRegs : List ℕ :=
  [R.i, R.x, R.idx, R.r, R.cc, R.p, R.y, R.h, R.d, R.pp, R.u, R.v]

/-- Instruction budget of `makeRep`. -/
def repCost (n k : ℕ) : ℕ := k * (n * 25 + 32) + n * 35 + 27

theorem comb_update_last (cols : ℕ → Vec n) (k : ℕ) (gv : Vec n) (z : ℕ → ℤ) :
    comb (Function.update cols k gv) (k + 1) z = comb cols k z + z k • gv := by
  rw [comb_succ, Function.update_self]
  congr 1
  unfold comb
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.1 hi))]

theorem makeRep_spec (cols : ℕ → Vec n) (gv : Vec n) (k c : ℕ) (hk0 : 0 < k) (hkn : k ≤ n)
    (hc : c < 2 ^ k) (s : LState) (hcn : Consts s n) (hcols : ColsAt s cols)
    (hg : VecAt s R.g gv) (hk : s.get R.k = k) (hcc : s.get R.c = c) :
    Run makeRep s (fun s' t =>
      VecAt s' R.r (rep (Function.update cols (k - 1) gv) k c) ∧ Frame repRegs s s' ∧
      t ≤ repCost n k) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hz, ho, h2, hn⟩ := id hcn
  unfold makeRep
  rw [Run.seq_iff]
  refine Run.mono (zeroR_spec n s hn hz ho) ?_
  rintro s₁ t₁ ⟨hr₁, hfr₁, ht₁⟩
  have hz₁ : s₁.get R.zero = 0 := hfr₁.get_of (by decide) hz
  have ho₁ : s₁.get R.one = 1 := hfr₁.get_of (by decide) ho
  have hk₁ : s₁.get R.k = (k + 1 : ℕ) := hfr₁.get_of (by decide) hk
  have hc₁ : s₁.get R.c = c := hfr₁.get_of (by decide) hcc
  simp only [hoare, hz₁, ho₁, hk₁, hc₁]
  refine Run.name fun s₂ hs₂ => ?_
  have hfr₂ : Frame repRegs s s₂ := by
    rw [hs₂]; simp only [hoare]; exact hfr₁.mono (by decide)
  have hy₂ : s₂.get R.y = k := by rw [hs₂]; simp only [hoare]; push_cast; ring
  have hcc₂ : s₂.get R.cc = ((c / 2 ^ 0 : ℕ) : ℤ) := by rw [hs₂]; simp only [hoare]; simp
  have hp₂ : s₂.get R.p = ((0 : ℕ) : ℤ) * n := by rw [hs₂]; simp only [hoare]; simp
  have hr₂ : VecAt s₂ R.r (comb cols 0 (bit c)) := by
    rw [hs₂]
    refine VecAt.frame (rs := [R.cc, R.p, R.y]) (s := s₁) ?_ (by simp only [hoare])
    intro i
    rw [hr₁ i i.2]
    simp [comb]
  clear hs₂
  refine Run.mono (while_count R.y _ k
    (fun j s₃ => s₃.get R.cc = ((c / 2 ^ j : ℕ) : ℤ) ∧ s₃.get R.p = (j : ℤ) * n ∧
      VecAt s₃ R.r (comb cols j (bit c)) ∧ Frame repRegs s s₃)
    (fun _ => n * 25 + 29) ?_ s₂ ⟨hcc₂, hp₂, hr₂, hfr₂⟩ hy₂) ?_
  · -- one bit
    rintro j s₃ hj ⟨hcc₃, hp₃, hr₃, hfr₃⟩ hy₃
    obtain ⟨hz₃, ho₃, -, hn₃⟩ := hcn.frame hfr₃.frameMem
    have hcols₃ : ColsAt s₃ cols := hcols.frame hfr₃.frameMem
    simp only [hoare, hcc₃]
    refine Run.name fun s₄ hs₄ => ?_
    have hfr₄ : Frame [R.h, R.d] s₃ s₄ := by rw [hs₄]; simp only [hoare]
    have hd₄ : s₄.get R.d = bit c j := by
      rw [hs₄]; simp only [hoare]; unfold bit
      generalize c / 2 ^ j = a
      omega
    have hh₄ : s₄.get R.h = ((c / 2 ^ (j + 1) : ℕ) : ℤ) := by
      rw [hs₄]; simp only [hoare]
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      push_cast; rfl
    clear hs₄
    have hz₄ : s₄.get R.zero = 0 := hfr₄.get_of (by decide) hz₃
    have ho₄ : s₄.get R.one = 1 := hfr₄.get_of (by decide) ho₃
    have hn₄ : s₄.get R.n = n := hfr₄.get_of (by decide) hn₃
    have hp₄ : s₄.get R.p = (j : ℤ) * n := hfr₄.get_of (by decide) hp₃
    have hy₄ : s₄.get R.y = (k : ℤ) - j := hfr₄.get_of (by decide) hy₃
    have hr₄ : VecAt s₄ R.r (comb cols j (bit c)) := hr₃.frame hfr₄.frameMem
    have hcols₄ : ColsAt s₄ cols := hcols₃.frame hfr₄.frameMem
    refine Run.mono (P := fun s₅ t₅ => VecAt s₅ R.r (comb cols (j + 1) (bit c)) ∧
      Frame [R.i, R.x, R.u, R.v, R.idx, R.r, R.pp] s₄ s₅ ∧ t₅ ≤ n * 25 + 12) ?_ ?_
    · refine Run.ite_cases (fun hd => ?_) (fun hd => ?_)
      · simp only [hoare, hd₄] at hd
        have hb : bit c j = 1 := (bit_cases c j).resolve_left hd
        simp only [hoare]
        refine Run.mono (addCol_spec n ((j : ℤ) * n) _ (by simpa only [hoare] using hn₄)
          (by simpa only [hoare] using hz₄) (by simpa only [hoare] using ho₄)
          (by simpa only [hoare] using hp₄)) ?_
        rintro s₅ t₅ ⟨hr₅, hfr₅, ht₅⟩
        simp only [hoare] at hr₅ hfr₅
        refine ⟨fun i => ?_, hfr₅, by omega⟩
        rw [hr₅ i i.2, hr₄ i, hcols₄ j i (by omega), comb_succ, hb]
        simp
      · simp only [hoare, hd₄] at hd
        simp only [hoare]
        intro i
        rw [hr₄ i, comb_succ, hd]
        simp
    · rintro s₅ t₅ ⟨hr₅, hfr₅, ht₅⟩
      have ho₅ : s₅.get R.one = 1 := hfr₅.get_of (by decide) ho₄
      have hn₅ : s₅.get R.n = n := hfr₅.get_of (by decide) hn₄
      have hp₅ : s₅.get R.p = (j : ℤ) * n := hfr₅.get_of (by decide) hp₄
      have hy₅ : s₅.get R.y = (k : ℤ) - j := hfr₅.get_of (by decide) hy₄
      have hh₅ : s₅.get R.h = ((c / 2 ^ (j + 1) : ℕ) : ℤ) := hfr₅.get_of (by decide) hh₄
      simp only [hoare, ho₅, hn₅, hp₅, hy₅, hh₅]
      refine ⟨⟨by push_cast; ring, ?_, ?_⟩, by ring, by omega⟩
      · exact hr₅.frame (rs := [R.p, R.cc, R.y]) (by simp only [hoare])
      · have h1 : Frame repRegs s₃ s₅ := hfr₄.trans' hfr₅
        exact hfr₃.trans h1
  · -- the top bit
    rintro s₃ t₃ ⟨⟨hcc₃, hp₃, hr₃, hfr₃⟩, hy₃, ht₃⟩
    obtain ⟨hz₃, ho₃, -, hn₃⟩ := hcn.frame hfr₃.frameMem
    have hg₃ : VecAt s₃ R.g gv := hg.frame hfr₃.frameMem
    have hlt : c / 2 ^ k < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hc
    have hbit : bit c k = ((c / 2 ^ k : ℕ) : ℤ) := by
      unfold bit; rw [Nat.mod_eq_of_lt hlt]
    have ht₃' : t₃ ≤ k * (n * 25 + 32) + 3 := by simpa using ht₃
    have e : repCost n (k + 1) = k * (n * 25 + 32) + (n * 25 + 32) + n * 35 + 27 := by
      unfold repCost; ring
    rw [e]
    simp only [Nat.add_sub_cancel]
    unfold rep
    rw [comb_update_last]
    refine Run.ite_cases (fun hd => ?_) (fun hd => ?_)
    · simp only [hoare, hcc₃] at hd
      have hb : bit c k = 1 := by
        rw [hbit]; have : c / 2 ^ k ≠ 0 := by exact_mod_cast hd
        have : c / 2 ^ k = 1 :=
          Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.one_le_iff_ne_zero.mpr this)
        rw [this]; rfl
      refine Run.mono (addG_spec n s₃ hn₃ hz₃ ho₃) ?_
      rintro s₄ t₄ ⟨hr₄, hfr₄, ht₄⟩
      refine ⟨fun i => ?_, hfr₃.trans' hfr₄, by omega⟩
      rw [hr₄ i i.2, hr₃ i, hg₃ i, hb]
      simp
    · simp only [hoare, hcc₃] at hd
      have hb : bit c k = 0 := by rw [hbit, hd]
      simp only [hoare]
      refine ⟨fun i => ?_, hfr₃, by omega⟩
      rw [hr₃ i, hb]
      simp

end HermiteSVP.Candidate
