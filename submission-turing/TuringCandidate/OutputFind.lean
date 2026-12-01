import TuringCandidate.ProgSpec

/-!
# Selecting the shortest table entry: `findShortest`

`findShortest` walks the table, computes the squared norm of every entry and keeps the position
of the first shortest one. The norm loop and the body of the entry loop are named and
specified separately.
-/

namespace HermiteSVP.Candidate

open Stmt

variable {n : ℕ}

/-! ## `shortest` on prefixes -/

theorem shortest_take_one (V : List (Vec n)) (h : 0 < V.length) : shortest (V.take 1) = V[0] := by
  cases V with
  | nil => simp at h
  | cons a l => rfl

theorem shortest_take_succ (V : List (Vec n)) (k : ℕ) (hk : 0 < k) (hkL : k < V.length) :
    shortest (V.take (k + 1)) = shorter (shortest (V.take k)) V[k] := by
  rw [List.take_succ_eq_append_getElem hkL]
  cases hV : V.take k with
  | nil =>
    exfalso
    have := congrArg List.length hV
    rw [List.length_take, List.length_nil] at this
    omega
  | cons a l => simp [shortest, List.foldl_append]

/-! ## The norm loop -/

/-- Body of the norm loop: `dd += tab[pp]²`, `pp += 2`. -/
def normBody : Stmt :=
  .get R.v R.tab R.pp ;; mulS R.u R.v R.v ;; .add R.dd R.dd R.u ;; .add R.pp R.pp R.two

/-- Regions the norm loop may modify. -/
abbrev normRegs : List ℕ :=
  [R.i, R.x, R.v, R.u, R.ma, R.mb, R.mh, R.md, R.mp, R.dd, R.pp]

/-- The norm loop adds to `dd` the sum of the squares of `tab[pp], tab[pp + 2], …`. -/
theorem normLoop_spec (n X : ℕ) (s : LState) (hn : s.get R.n = n) (hz : s.get R.zero = 0)
    (h1 : s.get R.one = 1) (h2 : s.get R.two = 2)
    (hX : ∀ j : ℕ, j < n → (s.mem R.tab (s.get R.pp + 2 * j)).natAbs ≤ X) :
    Run (forN normBody) s (fun s' t =>
      s'.get R.dd = s.get R.dd + ∑ j ∈ Finset.range n,
        s.mem R.tab (s.get R.pp + 2 * j) * s.mem R.tab (s.get R.pp + 2 * j) ∧
      s'.get R.pp = s.get R.pp + 2 * n ∧ Frame normRegs s s' ∧
      t ≤ n * (40 * Nat.size X + 78) + 7) := by
  refine (forN_rule_uniform _ n
    (fun k s₁ => s₁.get R.dd = s.get R.dd + ∑ j ∈ Finset.range k,
        s.mem R.tab (s.get R.pp + 2 * j) * s.mem R.tab (s.get R.pp + 2 * j) ∧
      s₁.get R.pp = s.get R.pp + 2 * k ∧ Frame normRegs s s₁)
    (40 * Nat.size X + 69) ?_ s hn hz h1 ?_).mono ?_
  · rintro k s₁ hk ⟨hdd, hpp, hfr⟩ hi hx hone
    have hz₁ : s₁.get R.zero = 0 := (hfr.get_eq (by decide)).trans hz
    have h2₁ : s₁.get R.two = 2 := (hfr.get_eq (by decide)).trans h2
    have htab : ∀ q, s₁.mem R.tab q = s.mem R.tab q := fun q => hfr.mem_eq (by decide) q
    unfold normBody
    simp only [hoare, hpp, htab]
    refine Run.mono (mulS_spec R.u R.v R.v _ (by simpa only [hoare] using hz₁) (by decide)) ?_
    rintro s₂ t₂ ⟨hu, hfr₂, ht₂⟩
    simp only [hoare] at hu ht₂
    have hfr₂' : Frame normRegs s₁ s₂ := by
      have := hfr₂.mono (rs := normRegs) (by decide)
      simpa only [hoare] using this
    have hdd₂ : s₂.get R.dd = s₁.get R.dd := hfr₂.get_eq (by decide)
    have hpp₂ : s₂.get R.pp = s₁.get R.pp := hfr₂.get_eq (by decide)
    have h2₂ : s₂.get R.two = 2 := (hfr₂'.get_eq (by decide)).trans h2₁
    have hi₂ : s₂.get R.i = s₁.get R.i := hfr₂.get_eq (by decide)
    have hx₂ : s₂.get R.x = s₁.get R.x := hfr₂.get_eq (by decide)
    have h1₂ : s₂.get R.one = s₁.get R.one := hfr₂'.get_eq (by decide)
    have hsz := Nat.size_le_size (hX k hk)
    simp only [hoare, hu, hdd₂, hpp₂, h2₂, hi₂, hx₂, h1₂, hi, hx, hone, hpp, hdd]
    refine ⟨⟨?_, ?_, hfr.trans hfr₂'⟩, ?_⟩
    · rw [Finset.sum_range_succ]; ring
    · push_cast; ring
    · have := Nat.mul_le_mul_left 40 hsz
      omega
  · simp only [hoare]
    simp
  · rintro s' t ⟨⟨hdd, hpp, hfr⟩, -, -, -, ht⟩
    rw [show 40 * Nat.size X + 69 + 9 = 40 * Nat.size X + 78 by ring] at ht
    exact ⟨hdd, hpp, hfr, ht⟩

/-! ## The entry loop -/

/-- Body of the entry loop of `findShortest`. -/
def findBody : Stmt :=
  clear R.dd ;; .assign R.pp R.p ;;
  forN normBody ;;
  .ite (.nz R.first) (.const1 R.take)
    (.sub R.w R.dd R.bn ;; .ite (.neg R.w) (.const1 R.take) (clear R.take)) ;;
  .ite (.nz R.take) (.assign R.bn R.dd ;; .assign R.bp R.p) .skip ;;
  clear R.first ;; .assign R.p R.pp ;; dec R.e

theorem findShortest_eq :
    findShortest = (.assign R.p R.par ;; .assign R.bp R.par ;; .assign R.e R.count ;;
      .const1 R.first ;; .while (.nz R.e) findBody) := rfl

/-- Regions `findShortest` may modify. -/
abbrev findRegs_out : List ℕ :=
  [R.p, R.bp, R.e, R.first, R.dd, R.pp, R.i, R.x, R.v, R.u, R.ma, R.mb, R.mh, R.md, R.mp,
   R.w, R.take, R.bn]

/-- Invariant of the entry loop after `k` entries. -/
def FindInv (V : List (Vec n)) (s : LState) (k : ℕ) (s₁ : LState) : Prop :=
  Frame findRegs_out s s₁ ∧ s₁.get R.p = 2 * ((k : ℤ) * n) + s.get R.par ∧
  (k = 0 → s₁.get R.first = 1) ∧
  (0 < k → s₁.get R.first = 0 ∧ ∃ e, ∃ h : e < V.length, V[e] = shortest (V.take k) ∧
    s₁.get R.bp = 2 * ((e : ℤ) * n) + s.get R.par ∧ s₁.get R.bn = V[e] ⬝ᵥ V[e])

theorem findBody_spec (V : List (Vec n)) (X : ℕ) (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X)
    (s : LState) (hc : Consts s n) (htab : TableAt s (s.get R.par) V)
    (k : ℕ) (hk : k < V.length) (s₁ : LState) (hI : FindInv V s k s₁) :
    Run findBody s₁ (fun s₂ t =>
      FindInv V s (k + 1) s₂ ∧ s₂.get R.e = s₁.get R.e - 1 ∧
      t ≤ n * (40 * Nat.size X + 78) + 36) := by
  obtain ⟨hz, h1, h2, hn⟩ := hc
  obtain ⟨hfr, hp, hfirst0, hpos⟩ := hI
  have hz₁ : s₁.get R.zero = 0 := (hfr.get_eq (by decide)).trans hz
  have h1₁ : s₁.get R.one = 1 := (hfr.get_eq (by decide)).trans h1
  have h2₁ : s₁.get R.two = 2 := (hfr.get_eq (by decide)).trans h2
  have hn₁ : s₁.get R.n = n := (hfr.get_eq (by decide)).trans hn
  have hrow : ∀ (j : ℕ) (hj : j < n), s₁.mem R.tab (s₁.get R.p + 2 * j) = V[k] ⟨j, hj⟩ := by
    intro j hj
    rw [hfr.mem_eq (by decide), hp, ← htab k hk ⟨j, hj⟩]
    congr 1
    ring
  have hsum : ∑ j ∈ Finset.range n,
      s₁.mem R.tab (s₁.get R.p + 2 * j) * s₁.mem R.tab (s₁.get R.p + 2 * j) = V[k] ⬝ᵥ V[k] := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => s₁.mem R.tab (s₁.get R.p + 2 * j) * s₁.mem R.tab (s₁.get R.p + 2 * j)) n]
    exact Finset.sum_congr rfl fun i _ => by rw [hrow i i.2]
  unfold findBody
  simp only [hoare, hz₁]
  refine Run.mono (normLoop_spec n X _ (by simp only [hoare]; exact hn₁)
    (by simp only [hoare]; exact hz₁) (by simp only [hoare]; exact h1₁)
    (by simp only [hoare]; exact h2₁) ?_) ?_
  · intro j hj
    simp only [hoare]
    rw [hrow j hj]
    exact hX _ (List.getElem_mem hk) _
  rintro s₂ t₂ ⟨hdd₂, hpp₂, hfr₂, ht₂⟩
  simp only [hoare, hsum] at hdd₂ hpp₂
  have hfr₂' : Frame normRegs s₁ s₂ := by simpa only [hoare] using hfr₂
  have hz₂ : s₂.get R.zero = 0 := (hfr₂'.get_eq (by decide)).trans hz₁
  have h1₂ : s₂.get R.one = 1 := (hfr₂'.get_eq (by decide)).trans h1₁
  have hfirst₂ : s₂.get R.first = s₁.get R.first := hfr₂'.get_eq (by decide)
  have hbn₂ : s₂.get R.bn = s₁.get R.bn := hfr₂'.get_eq (by decide)
  have hbp₂ : s₂.get R.bp = s₁.get R.bp := hfr₂'.get_eq (by decide)
  have hp₂ : s₂.get R.p = s₁.get R.p := hfr₂'.get_eq (by decide)
  have he₂ : s₂.get R.e = s₁.get R.e := hfr₂'.get_eq (by decide)
  have hfr₀₂ : Frame findRegs_out s s₂ := hfr.trans' hfr₂'
  have hpnext : s₁.get R.p + 2 * (n : ℤ) = 2 * (((k + 1 : ℕ) : ℤ) * n) + s.get R.par := by
    rw [hp]; push_cast; ring
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- the first entry is always taken
    have hf := hfirst0 rfl
    simp only [hoare, Run.ite_iff, hfirst₂, hf, hz₂, h1₂, hdd₂, hpp₂, hp₂, he₂]
    refine ⟨⟨by simp only [hoare]; exact hfr₀₂, by simp only [hoare]; exact hpnext,
      fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨by simp only [hoare], 0, hk,
        (shortest_take_one V hk).symm, ?_, by simp only [hoare]⟩⟩, by omega⟩
    simp only [hoare]
    exact hp
  · obtain ⟨hf, e, he, hVe, hbp, hbn⟩ := hpos hk0
    have hstep := shortest_take_succ V k hk0 hk
    rw [← hVe] at hstep
    simp only [hoare, Run.ite_iff, hfirst₂, hf, hz₂, h1₂, hdd₂, hpp₂, hp₂, he₂, hbn₂, hbn]
    split_ifs with hlt
    · -- strictly shorter: replace
      have hsh : shorter V[e] V[k] = V[k] := by
        unfold shorter; rw [if_neg (by omega)]
      rw [hsh] at hstep
      refine ⟨⟨by simp only [hoare]; exact hfr₀₂, by simp only [hoare]; exact hpnext,
        fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨by simp only [hoare], k, hk,
          hstep.symm, by simp only [hoare]; exact hp, by simp only [hoare]⟩⟩, by omega⟩
    · -- keep the current best
      have hsh : shorter V[e] V[k] = V[e] := by
        unfold shorter; rw [if_pos (by omega)]
      rw [hsh] at hstep
      refine ⟨⟨by simp only [hoare]; exact hfr₀₂, by simp only [hoare]; exact hpnext,
        fun h => absurd h (Nat.succ_ne_zero _), fun _ => ⟨by simp only [hoare], e, he,
          hstep.symm, by simp only [hoare]; rw [hbp₂]; exact hbp,
          by simp only [hoare]; rw [hbn₂]; exact hbn⟩⟩, by omega⟩

/-- `findShortest` leaves in `bp` the table position of an entry equal to `shortest V`. -/
theorem findShortest_spec (V : List (Vec n)) (hV : V ≠ []) (X : ℕ)
    (hX : ∀ v ∈ V, ∀ i, (v i).natAbs ≤ X) (s : LState) (hc : Consts s n)
    (ht : TableState s V) :
    Run findShortest s (fun s' t =>
      Frame findRegs_out s s' ∧
      (∃ e, ∃ h : e < V.length, V[e] = shortest V ∧
        s'.get R.bp = 2 * ((e : ℤ) * n) + s.get R.par) ∧
      t ≤ V.length * (n * (40 * Nat.size X + 78) + 39) + 11) := by
  obtain ⟨-, hcount, htab⟩ := ht
  rw [findShortest_eq]
  simp only [hoare, hcount]
  refine (while_count R.e findBody V.length (FindInv V s)
    (fun _ => n * (40 * Nat.size X + 78) + 36) ?_ _ ?_ (by simp only [hoare])).mono ?_
  · intro k s₁ hk hI he
    refine (findBody_spec V X hX s hc htab k hk s₁ hI).mono ?_
    rintro s₂ t ⟨hI₂, he₂, ht⟩
    exact ⟨hI₂, by rw [he₂, he]; ring, ht⟩
  · refine ⟨by simp only [hoare], ?_, fun _ => by simp only [hoare],
      fun h => absurd h (lt_irrefl _)⟩
    simp only [hoare]
    simp
  · rintro s' t ⟨⟨hfr, -, -, hpos⟩, -, ht⟩
    have hL : 0 < V.length := List.length_pos_iff.mpr hV
    obtain ⟨-, e, he, hVe, hbp, -⟩ := hpos hL
    rw [List.take_length] at hVe
    refine ⟨hfr, ⟨e, he, hVe, hbp⟩, ?_⟩
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
      show n * (40 * Nat.size X + 78) + 36 + 3 = n * (40 * Nat.size X + 78) + 39 by ring] at ht
    omega

end HermiteSVP.Candidate
