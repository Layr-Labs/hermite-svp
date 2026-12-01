import TuringCandidate.ReadInput
import TuringCandidate.OutputProg
import TuringCandidate.Correct
import TuringCandidate.Final

/-!
# The whole program

`algorithm_run` strings the component specifications together: start-up,
input reading, the tower height, the table loop and the output stage. The
table loop is taken as a hypothesis (`TablesSpecWith`), so this file does not
depend on how it is proved.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- The table loop builds the table of the whole lattice within `TC n J β` instructions. -/
def TablesSpecWith (TC : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {n : ℕ} (_ : 0 < n) (cols : ℕ → Vec n) (_ : Indep cols n) (J : ℕ)
    (_ : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    (β : ℕ) (_ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β)
    (s : LState) (_ : Consts s n) (_ : ColsAt s cols) (_ : s.get R.j = J)
    (_ : s.get R.count = 0) (_ : s.get R.par = 0),
    ∃ s' t, Exec procedures tablesS s s' t ∧
      Consts s' n ∧ TableState s' (tableUpTo cols J n) ∧ s'.out = s.out ∧ t ≤ TC n J β

/-- Coordinates of the final table are at most `n² β`. -/
def EntryBound : Prop :=
  ∀ {n : ℕ} (_ : 0 < n) (cols : ℕ → Vec n) (_ : Indep cols n) (J : ℕ)
    (_ : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    (β : ℕ) (_ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β),
    ∀ v ∈ tableUpTo cols J n, ∀ i, (v i).natAbs ≤ n * n * β

theorem algorithm_eq : algorithm =
    (.const1 R.one ;; .add R.two R.one R.one ;; readInput ;; computeJ ;;
      .const1 R.k ;; clear R.kb ;; .assign R.twok R.two ;; .assign R.rk R.n ;;
      .while (.nz R.rk)
        (makeRank ;; inc R.k ;; .add R.kb R.kb R.n ;; .add R.twok R.twok R.twok ;; dec R.rk) ;;
      findShortest ;; writeOutput) := rfl

/-- Regroup the tail of the program as `tablesS ;; outputS`. -/
theorem run_tail_iff {s : LState} {Q : LState → ℕ → Prop} :
    Run (.const1 R.k ;; clear R.kb ;; .assign R.twok R.two ;; .assign R.rk R.n ;;
      .while (.nz R.rk)
        (makeRank ;; inc R.k ;; .add R.kb R.kb R.n ;; .add R.twok R.twok R.twok ;; dec R.rk) ;;
      findShortest ;; writeOutput) s Q ↔ Run (tablesS ;; outputS) s Q := by
  unfold tablesS outputS
  simp only [Run.seq_iff, Nat.add_assoc]

/-- `j := 8 * ell²`. -/
theorem computeJ_spec (s : LState) (hz : s.get R.zero = 0) (L : ℕ) (hL : s.get R.ell = L) :
    Run computeJ s (fun s' t => s'.get R.j = ((8 * L ^ 2 : ℕ) : ℤ) ∧
      Frame (R.j :: mulTemps) s s' ∧ t ≤ 40 * Nat.size L + 69) := by
  unfold computeJ
  rw [Run.seq_iff]
  refine Run.mono (mulS_spec R.j R.ell R.ell s hz (by decide)) ?_
  rintro s₁ t₁ ⟨hj, hfr, ht⟩
  rw [hL] at hj ht
  simp only [Int.natAbs_natCast] at ht
  simp only [hoare]
  refine ⟨?_, ?_, ?_⟩
  · rw [hj]; push_cast; ring
  · exact hfr
  · omega

/-- Instruction budget of the whole program, for input length `L` and dimension `n`. -/
def algoCost (TC : ℕ → ℕ → ℕ → ℕ) (n L : ℕ) : ℕ :=
  100 * L + 40 * Nat.size L + TC n (8 * L ^ 2) (2 ^ L) +
    2000 * (n + 1) * 2 ^ n * (Nat.size (n * n * 2 ^ L) + 2) + 200

theorem algorithm_run (TC : ℕ → ℕ → ℕ → ℕ) (htab : TablesSpecWith TC) (heb : EntryBound)
    {n : ℕ} (hn : 0 < n) (B : Basis n) (hdet : B.det ≠ 0) :
    ∃ s' t, Exec procedures algorithm (linit ((encodeInput B).map symBool)) s' t ∧
      s'.out = (encodeOutput (answer B)).map symBool ∧
      t ≤ algoCost TC n (encodeInput B).length := by
  set L := (encodeInput B).length with hL
  change Run algorithm _ _
  rw [algorithm_eq, Run.seq_iff, Run.const1_iff, Run.seq_iff, Run.add_iff, Run.seq_iff]
  set s₂ : LState := ((linit ((encodeInput B).map symBool)).set R.one 0 1).set R.two 0
    (((linit ((encodeInput B).map symBool)).set R.one 0 1).get R.one +
      ((linit ((encodeInput B).map symBool)).set R.one 0 1).get R.one) with hs₂
  have h2z : ∀ r, r ≠ R.one → r ≠ R.two → ∀ i, s₂.mem r i = 0 := by
    intro r h1 h2 i
    simp [hs₂, LState.set, linit, h1, h2]
  have h2one : s₂.get R.one = 1 := by simp [hs₂, LState.get, LState.set, linit]
  have h2two : s₂.get R.two = 2 := by simp [hs₂, LState.get, LState.set, linit]
  have h2inp : s₂.inp = (encodeInput B).map symBool := by simp [hs₂, LState.set, linit]
  have h2out : s₂.out = [] := by simp [hs₂, LState.set, linit]
  refine Run.mono (readInput_spec hn B s₂ h2inp (h2z _ (by decide) (by decide) 0) h2one
    (h2z _ (by decide) (by decide) 0)) ?_
  rintro s₃ t₃ ⟨-, hn3, hell3, hcols3, hfr3, hout3, ht3⟩
  have hfr3' : FrameMem _ s₂ s₃ := hfr3
  have h3z : s₃.get R.zero = 0 := (hfr3'.get_eq (by decide)).trans (h2z _ (by decide) (by decide) 0)
  rw [Run.seq_iff]
  refine Run.mono (computeJ_spec s₃ h3z L hell3) ?_
  rintro s₄ t₄ ⟨hj4, hfr4, ht4⟩
  have hc4 : Consts s₄ n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfr4.get_eq (by decide)]; exact h3z
    · rw [hfr4.get_eq (by decide), hfr3'.get_eq (by decide)]; exact h2one
    · rw [hfr4.get_eq (by decide), hfr3'.get_eq (by decide)]; exact h2two
    · rw [hfr4.get_eq (by decide)]; exact hn3
  have hcols4 : ColsAt s₄ (colsOf B) := by
    intro j i hj
    rw [hfr4.mem_eq (by decide)]
    have := hcols3 i ⟨j, hj⟩
    simp only [colsOf, hj, dif_pos]
    exact this
  have hcount4 : s₄.get R.count = 0 := by
    rw [hfr4.get_eq (by decide), hfr3'.get_eq (by decide)]
    exact h2z _ (by decide) (by decide) 0
  have hpar4 : s₄.get R.par = 0 := by
    rw [hfr4.get_eq (by decide), hfr3'.get_eq (by decide)]
    exact h2z _ (by decide) (by decide) 0
  have hβ : ∀ j < n, ∀ i, (colsOf B j i).natAbs ≤ 2 ^ L := by
    intro j hj i
    simp only [colsOf, hj, dif_pos]
    exact (entries_lt_two_pow_length B i ⟨j, hj⟩).le
  have hI := indep_colsOf B hdet
  have hfar := far_colsOf B hdet (8 * L ^ 2) le_rfl
  rw [run_tail_iff, Run.seq_iff]
  refine Run.mono (htab hn (colsOf B) hI (8 * L ^ 2) hfar (2 ^ L) hβ s₄ hc4 hcols4 hj4
    hcount4 hpar4) ?_
  rintro s₅ t₅ ⟨hc5, hts5, hout5, ht5⟩
  have hlen : (tableUpTo (colsOf B) (8 * L ^ 2) n).length = 2 ^ n - 1 := tableUpTo_length _ _ _
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hne : tableUpTo (colsOf B) (8 * L ^ 2) n ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  refine Run.mono (outputS_spec hn _ hne (n * n * 2 ^ L)
    (heb hn (colsOf B) hI (8 * L ^ 2) hfar (2 ^ L) hβ) s₅ hc5 hts5) ?_
  rintro s₆ t₆ ⟨hout6, ht6⟩
  refine ⟨?_, ?_⟩
  · rw [hout6, hout5, hfr4.out_eq, hout3, h2out]
    rfl
  · rw [hlen] at ht6
    have e : 2 ^ n - 1 + 1 = 2 ^ n := by omega
    rw [e] at ht6
    unfold algoCost
    omega

end HermiteSVP.Candidate
