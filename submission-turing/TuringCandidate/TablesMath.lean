import TuringCandidate.Tables

/-!
# Magnitude bounds for the tables built by the algorithm

Pure mathematics used by the verification of the table-building code: every entry of every
intermediate table, and every vector handed to the slicer, has coordinates bounded by
`entryBound n J β`; the final table has coordinates bounded by `n * n * β`.
-/

namespace HermiteSVP.Candidate

open Matrix

variable {n : ℕ}

/-! ## Coordinates and norms -/

theorem coord_sq_le_dot (v : Vec n) (i : Fin n) : v i * v i ≤ v ⬝ᵥ v :=
  Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

theorem dot_self_le_of_coord {u : Vec n} {M : ℕ} (hu : ∀ i, (u i).natAbs ≤ M) :
    u ⬝ᵥ u ≤ (n : ℤ) * ((M : ℤ) * M) := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)), u i * u i ≤ (M : ℤ) * M := by
    intro i _
    have h1 : |u i| ≤ M := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hu i
    rw [← abs_mul_abs_self (u i)]
    exact mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
  have := Finset.sum_le_sum h
  simpa [dotProduct] using this

/-- A vector no longer than `u` has coordinates at most `n` times the coordinate bound of `u`. -/
theorem coord_le_of_dot_le {u v : Vec n} {M : ℕ} (huv : v ⬝ᵥ v ≤ u ⬝ᵥ u)
    (hu : ∀ i, (u i).natAbs ≤ M) (i : Fin n) : (v i).natAbs ≤ n * M := by
  have h1 := coord_sq_le_dot v i
  have h2 := dot_self_le_of_coord hu
  have hn : 1 ≤ n := i.pos
  have h3 : (v i).natAbs * (v i).natAbs ≤ n * (M * M) := by
    zify
    rw [abs_mul_abs_self]
    linarith
  have h4 : n * (M * M) ≤ (n * M) * (n * M) := by
    calc n * (M * M) = 1 * (n * (M * M)) := (Nat.one_mul _).symm
      _ ≤ n * (n * (M * M)) := Nat.mul_le_mul_right _ hn
      _ = (n * M) * (n * M) := by ring
  exact Nat.mul_self_le_mul_self_iff.1 (h3.trans h4)

theorem comb_coord_le (G : ℕ → Vec n) (z : ℕ → ℤ) (M : ℕ) (j : Fin n) :
    ∀ k, (∀ i < k, (G i j).natAbs ≤ M) → (∀ i < k, (z i).natAbs ≤ 1) →
      (comb G k z j).natAbs ≤ k * M := by
  intro k
  induction k with
  | zero => intro _ _; simp [comb]
  | succ k ih =>
    intro hG hz
    have h1 := ih (fun i hi => hG i (by omega)) (fun i hi => hz i (by omega))
    rw [comb_succ]
    have e : (comb G k z + z k • G k) j = comb G k z j + z k * G k j := by
      simp [Pi.add_apply]
    rw [e]
    have h2 : (z k * G k j).natAbs ≤ M := by
      rw [Int.natAbs_mul]
      calc (z k).natAbs * (G k j).natAbs ≤ 1 * M :=
            Nat.mul_le_mul (hz k (by omega)) (hG k (by omega))
        _ = M := Nat.one_mul _
    have h3 := Int.natAbs_add_le (comb G k z j) (z k * G k j)
    have e2 : (k + 1) * M = k * M + M := by ring
    omega

theorem bit_natAbs_le (c i : ℕ) : (bit c i).natAbs ≤ 1 := by
  rcases bit_cases c i with h | h <;> simp [h]

theorem rep_coord_le {G : ℕ → Vec n} {k : ℕ} {M : ℕ} (hG : ∀ i < k, ∀ j, (G i j).natAbs ≤ M)
    (c : ℕ) (j : Fin n) : (rep G k c j).natAbs ≤ k * M :=
  comb_coord_le G (bit c) M j k (fun i hi => hG i hi j) (fun i _ => bit_natAbs_le c i)

theorem gens_coord_le {cols : ℕ → Vec n} {β : ℕ} (hβ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β)
    {k : ℕ} (hk : k ≤ n) (e : ℕ) :
    ∀ i < k, ∀ j, (gens cols k e i j).natAbs ≤ 2 ^ e * β := by
  intro i hi j
  have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  unfold gens
  by_cases h : i = k - 1
  · rw [h, Function.update_self]
    have e1 : ((2 : ℤ) ^ e • cols (k - 1)) j = 2 ^ e * cols (k - 1) j := by
      simp [Pi.smul_apply]
    rw [e1, Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul_left _ (hβ (k - 1) (by omega) j)
  · rw [Function.update_of_ne h]
    calc (cols i j).natAbs ≤ β := hβ i (by omega) j
      _ = 1 * β := (Nat.one_mul _).symm
      _ ≤ 2 ^ e * β := Nat.mul_le_mul_right _ hpos

/-! ## Entries of a new table -/

theorem newTable_mem {V : List (Vec n)} {kV : ℕ} {G : ℕ → Vec n} {k : ℕ} {v : Vec n}
    (hv : v ∈ newTable V kV G k) :
    ∃ c, 0 < c ∧ c < 2 ^ k ∧
      v = shorter (slicer V kV (rep G k c)) (slicer V kV (rep G k c - 2 • G (k - 1))) := by
  simp only [newTable, List.mem_map, List.mem_range] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  exact ⟨i + 1, by omega, by omega, rfl⟩

theorem newTable_length (V : List (Vec n)) (kV : ℕ) (G : ℕ → Vec n) (k : ℕ) :
    (newTable V kV G k).length = 2 ^ k - 1 := by
  simp [newTable]

theorem newTable_getElem (V : List (Vec n)) (kV : ℕ) (G : ℕ → Vec n) (k : ℕ) (e : ℕ)
    (h : e < (newTable V kV G k).length) :
    (newTable V kV G k)[e] =
      shorter (slicer V kV (rep G k (e + 1))) (slicer V kV (rep G k (e + 1) - 2 • G (k - 1))) := by
  simp [newTable]

theorem slicer_coord_le {G' : ℕ → Vec n} {kV : ℕ} {V : List (Vec n)}
    (hV : IsTable (lat G' kV) V) {u : Vec n} {M : ℕ} (hu : ∀ i, (u i).natAbs ≤ M) (i : Fin n) :
    (slicer V kV u i).natAbs ≤ n * M :=
  coord_le_of_dot_le (slicer_spec hV u).2.2 hu i

theorem newTable_coord_le {G' G : ℕ → Vec n} {kV k : ℕ} {V : List (Vec n)}
    (hV : IsTable (lat G' kV) V) {M : ℕ} (hG : ∀ i < k, ∀ j, (G i j).natAbs ≤ M) :
    ∀ v ∈ newTable V kV G k, ∀ j, (v j).natAbs ≤ n * (k * M) := by
  intro v hv j
  obtain ⟨c, -, -, rfl⟩ := newTable_mem hv
  exact coord_le_of_dot_le ((shorter_le_left _ _).trans (slicer_spec hV _).2.2)
    (rep_coord_le hG c) j

/-! ## The tables of one rank -/

section Rank

variable {cols : ℕ → Vec n} {J : ℕ}

/-- The table read at level `l` of rank `k` is a table of some lattice with the number of
generators the slicer is told about. -/
theorem old_isTable (hI : Indep cols n)
    (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k)) {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    {l : ℕ} (hl : l ≤ J) :
    ∃ G' : ℕ → Vec n, IsTable (lat G' (if l = 0 then k - 1 else k))
      (rankTables cols J k (tableUpTo cols J (k - 1)) l) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h0 : IsTable (lat cols k) (tableUpTo cols J k) :=
    tableUpTo_isTable n hI hfar k (by omega)
  cases l with
  | zero => exact ⟨cols, by simpa [rankTables] using h0⟩
  | succ m =>
    refine ⟨gens cols (k + 1) (J - m), ?_⟩
    rw [if_neg (Nat.succ_ne_zero m)]
    exact rankTables_isTable (indep_mono hkn hI) (hfar k (by omega)) h0 m (by omega)

theorem rankTables_length (k : ℕ) (V : List (Vec n)) (l : ℕ) :
    (rankTables cols J k V (l + 1)).length = 2 ^ k - 1 := by
  simp [rankTables, newTable]

theorem old_length_lt {k : ℕ} (hk0 : 0 < k) (l : ℕ) :
    (rankTables cols J k (tableUpTo cols J (k - 1)) l).length + 1 ≤ 2 ^ k := by
  cases l with
  | zero =>
    have h1 : (rankTables cols J k (tableUpTo cols J (k - 1)) 0).length = 2 ^ (k - 1) - 1 :=
      tableUpTo_length cols J (k - 1)
    have h2 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega
  | succ m =>
    rw [rankTables_length]
    have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Entries of the table built at level `l` (the table `l + 1`). -/
theorem rankTables_coord_le (hI : Indep cols n)
    (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    {β : ℕ} (hβ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β) {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    {l : ℕ} (hl : l ≤ J) :
    ∀ v ∈ rankTables cols J k (tableUpTo cols J (k - 1)) (l + 1), ∀ i,
      (v i).natAbs ≤ n * (k * (2 ^ (J - l) * β)) := by
  obtain ⟨G', hG'⟩ := old_isTable hI hfar hk0 hkn hl
  exact newTable_coord_le hG' (gens_coord_le hβ hkn (J - l))

theorem tableUpTo_coord_le (hI : Indep cols n)
    (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    {β : ℕ} (hβ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β) {k : ℕ} (hkn : k ≤ n) :
    ∀ v ∈ tableUpTo cols J k, ∀ i, (v i).natAbs ≤ n * (k * β) := by
  cases k with
  | zero => intro v hv; simp [tableUpTo] at hv
  | succ k =>
    intro v hv i
    have := rankTables_coord_le hI hfar hβ (Nat.succ_pos k) hkn (le_refl J) v hv i
    simpa using this

end Rank

set_option linter.unusedVariables false in
/-- Entries of the final table are bounded by `n * n * β`. -/
theorem tableUpTo_entry_bound {n : ℕ} (hn : 0 < n) (cols : ℕ → Vec n) (hI : Indep cols n) (J : ℕ)
    (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    (β : ℕ) (hβ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β) :
    ∀ v ∈ tableUpTo cols J n, ∀ i, (v i).natAbs ≤ n * n * β := by
  intro v hv i
  have := tableUpTo_coord_le hI hfar hβ (le_refl n) v hv i
  rwa [← Nat.mul_assoc] at this

/-! ## One bound for everything the slicer sees -/

/-- Bound on the absolute value of every coordinate of every table entry and of every vector
handed to the slicer. -/
def entryBound (n J β : ℕ) : ℕ := (n + 2) ^ 2 * 2 ^ J * β

/-- Everything `makeTable` needs to know at level `l` of rank `k`. -/
theorem level_facts {cols : ℕ → Vec n} {J : ℕ} (hI : Indep cols n)
    (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k))
    {β : ℕ} (hβ : ∀ j < n, ∀ i, (cols j i).natAbs ≤ β) {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n)
    {l : ℕ} (hl : l ≤ J) :
    (∃ G' : ℕ → Vec n, IsTable (lat G' (if l = 0 then k - 1 else k))
      (rankTables cols J k (tableUpTo cols J (k - 1)) l)) ∧
    (∀ v ∈ rankTables cols J k (tableUpTo cols J (k - 1)) l, ∀ i,
      (v i).natAbs ≤ entryBound n J β) ∧
    (∀ c i, (rep (gens cols k (J - l)) k c i).natAbs ≤ entryBound n J β) ∧
    (∀ c i, ((rep (gens cols k (J - l)) k c - 2 • gens cols k (J - l) (k - 1)) i).natAbs ≤
      entryBound n J β) ∧
    (∀ c i, (slicer (rankTables cols J k (tableUpTo cols J (k - 1)) l)
      (if l = 0 then k - 1 else k) (rep (gens cols k (J - l)) k c) i).natAbs ≤
        entryBound n J β) ∧
    (∀ c i, (slicer (rankTables cols J k (tableUpTo cols J (k - 1)) l)
      (if l = 0 then k - 1 else k)
        (rep (gens cols k (J - l)) k c - 2 • gens cols k (J - l) (k - 1)) i).natAbs ≤
        entryBound n J β) := by
  have hT := old_isTable hI hfar hk0 hkn hl
  obtain ⟨G', hG'⟩ := hT
  have hpow : 2 ^ (J - l) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le J l)
  have hpos : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hg := gens_coord_le hβ hkn (J - l)
  -- the two slicer inputs are bounded by `(n + 2) * (2 ^ J * β)`
  have hM1 : ∀ c i, (rep (gens cols k (J - l)) k c i).natAbs ≤ (n + 2) * (2 ^ J * β) := by
    intro c i
    calc (rep (gens cols k (J - l)) k c i).natAbs ≤ k * (2 ^ (J - l) * β) := rep_coord_le hg c i
      _ ≤ (n + 2) * (2 ^ J * β) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hpow)
  have hM2 : ∀ c i, ((rep (gens cols k (J - l)) k c - 2 • gens cols k (J - l) (k - 1)) i).natAbs ≤
      (n + 2) * (2 ^ J * β) := by
    intro c i
    have h1 : (rep (gens cols k (J - l)) k c i).natAbs ≤ k * (2 ^ (J - l) * β) :=
      rep_coord_le hg c i
    have h2 : (gens cols k (J - l) (k - 1) i).natAbs ≤ 2 ^ (J - l) * β := hg (k - 1) (by omega) i
    have e : (rep (gens cols k (J - l)) k c - 2 • gens cols k (J - l) (k - 1)) i =
        rep (gens cols k (J - l)) k c i - 2 * gens cols k (J - l) (k - 1) i := by
      simp [Pi.sub_apply]
    rw [e]
    have h3 := Int.natAbs_sub_le (rep (gens cols k (J - l)) k c i)
      (2 * gens cols k (J - l) (k - 1) i)
    rw [Int.natAbs_mul] at h3
    have h4 : (2 : ℤ).natAbs = 2 := rfl
    rw [h4] at h3
    have h5 : k * (2 ^ (J - l) * β) + 2 * (2 ^ (J - l) * β) ≤ (n + 2) * (2 ^ J * β) := by
      calc k * (2 ^ (J - l) * β) + 2 * (2 ^ (J - l) * β) = (k + 2) * (2 ^ (J - l) * β) := by ring
        _ ≤ (n + 2) * (2 ^ J * β) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hpow)
    omega
  have hX1 : (n + 2) * (2 ^ J * β) ≤ entryBound n J β := by
    unfold entryBound
    calc (n + 2) * (2 ^ J * β) = 1 * ((n + 2) * (2 ^ J * β)) := (Nat.one_mul _).symm
      _ ≤ (n + 2) * ((n + 2) * (2 ^ J * β)) := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ 2 * 2 ^ J * β := by ring
  have hX2 : n * ((n + 2) * (2 ^ J * β)) ≤ entryBound n J β := by
    unfold entryBound
    calc n * ((n + 2) * (2 ^ J * β)) ≤ (n + 2) * ((n + 2) * (2 ^ J * β)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ 2 * 2 ^ J * β := by ring
  refine ⟨⟨G', hG'⟩, ?_, fun c i => (hM1 c i).trans hX1, fun c i => (hM2 c i).trans hX1,
    fun c i => (slicer_coord_le hG' (hM1 c) i).trans hX2,
    fun c i => (slicer_coord_le hG' (hM2 c) i).trans hX2⟩
  -- the entries of the table being read
  intro v hv i
  cases l with
  | zero =>
    have h1 : (v i).natAbs ≤ n * ((k - 1) * β) :=
      tableUpTo_coord_le hI hfar hβ (by omega) v hv i
    refine h1.trans (le_trans ?_ hX2)
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) ?_)
    calc β = 1 * β := (Nat.one_mul _).symm
      _ ≤ 2 ^ J * β := Nat.mul_le_mul_right _ hpos
  | succ m =>
    have h1 := rankTables_coord_le hI hfar hβ hk0 hkn (show m ≤ J by omega) v hv i
    refine h1.trans (le_trans ?_ hX2)
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ ?_))
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le J m)

/-! ## Sizes -/

theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_le_self (a : ℕ) : Nat.size a ≤ a :=
  Nat.size_le.2 Nat.lt_two_pow_self

theorem size_two_pow_le (J : ℕ) : Nat.size (2 ^ J) ≤ J + 1 :=
  Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self J))

/-- The number of bits of the quantities the slicer handles. -/
theorem size_entryBound_le (n J β : ℕ) :
    Nat.size (n * entryBound n J β) + 2 ≤ 4 * (J + Nat.size β + n + 2) := by
  unfold entryBound
  have h1 := size_mul_le n ((n + 2) ^ 2 * 2 ^ J * β)
  have h2 := size_mul_le ((n + 2) ^ 2 * 2 ^ J) β
  have h3 := size_mul_le ((n + 2) ^ 2) (2 ^ J)
  have h4 : Nat.size ((n + 2) ^ 2) ≤ Nat.size (n + 2) + Nat.size (n + 2) := by
    rw [pow_two]; exact size_mul_le _ _
  have h5 := size_le_self n
  have h6 := size_le_self (n + 2)
  have h7 := size_two_pow_le J
  omega

end HermiteSVP.Candidate
