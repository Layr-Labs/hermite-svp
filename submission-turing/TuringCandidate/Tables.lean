import TuringCandidate.VoronoiSlicer

/-!
# Building coset-minimum tables: tower step, base step, rank recursion
-/

namespace HermiteSVP.Candidate

open Matrix

variable {n : ℕ}

/-! ## Integer combinations -/

theorem comb_succ (G : ℕ → Vec n) (k : ℕ) (z : ℕ → ℤ) :
    comb G (k + 1) z = comb G k z + z k • G k :=
  Finset.sum_range_succ _ _

theorem comb_two (G : ℕ → Vec n) (k : ℕ) (w : ℕ → ℤ) :
    comb G k (fun i => 2 * w i) = comb G k w + comb G k w := by
  rw [← comb_add]; apply comb_congr; intro i _; ring

theorem comb_zero_coeff (G : ℕ → Vec n) (k : ℕ) : comb G k (fun _ => 0) = 0 := by
  simp [comb]

theorem comb_single {G : ℕ → Vec n} {k j : ℕ} (hj : j < k) (a : ℤ) :
    comb G k (fun i => if i = j then a else 0) = a • G j := by
  unfold comb
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

theorem comb_update_smul (G : ℕ → Vec n) (j : ℕ) (c : ℤ) (k : ℕ) (z : ℕ → ℤ) :
    comb (Function.update G j (c • G j)) k z = comb G k (Function.update z j (c * z j)) := by
  unfold comb
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = j
  · rw [h, Function.update_self, Function.update_self, smul_smul, mul_comm]
  · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem lat_update_le (G : ℕ → Vec n) (j : ℕ) (c : ℤ) (k : ℕ) :
    lat (Function.update G j (c • G j)) k ≤ lat G k := by
  rintro v ⟨z, rfl⟩
  exact ⟨_, comb_update_smul G j c k z⟩

theorem mem_lat_update {G : ℕ → Vec n} {j : ℕ} {c : ℤ} {k : ℕ} {w : ℕ → ℤ} {a : ℤ}
    (hw : w j = c * a) : comb G k w ∈ lat (Function.update G j (c • G j)) k := by
  refine ⟨Function.update w j a, ?_⟩
  rw [comb_update_smul]
  congr 1
  funext i
  by_cases h : i = j
  · subst h; simp [hw]
  · simp [h]

theorem comb_extend {G : ℕ → Vec n} {j k : ℕ} (h : j ≤ k) (z : ℕ → ℤ) :
    comb G k (fun i => if i < j then z i else 0) = comb G j z := by
  unfold comb
  rw [← Finset.sum_subset (Finset.range_subset_range.2 h)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [if_pos (Finset.mem_range.1 hi)]
  · intro i _ hi
    have hij : ¬ i < j := fun h' => hi (Finset.mem_range.2 h')
    simp only [if_neg hij, zero_smul]

theorem lat_mono {G : ℕ → Vec n} {j k : ℕ} (h : j ≤ k) : lat G j ≤ lat G k := by
  rintro v ⟨z, rfl⟩
  exact ⟨_, (comb_extend h z).symm⟩

theorem lat_congr {G G' : ℕ → Vec n} {k : ℕ} (h : ∀ i < k, G i = G' i) :
    lat G k = lat G' k := by
  have e : ∀ z, comb G k z = comb G' k z := fun z =>
    Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]
  ext v
  simp only [mem_lat, e]

/-! ## Independence -/

theorem indep_mono {G : ℕ → Vec n} {j k : ℕ} (h : j ≤ k) (hI : Indep G k) : Indep G j := by
  intro z hz i hi
  have := hI (fun i => if i < j then z i else 0) (by rw [comb_extend h, hz]) i (by omega)
  simpa [hi] using this

theorem indep_update {G : ℕ → Vec n} {k : ℕ} (hI : Indep G k) (j : ℕ) {c : ℤ} (hc : c ≠ 0) :
    Indep (Function.update G j (c • G j)) k := by
  intro z hz i hi
  rw [comb_update_smul] at hz
  have := hI _ hz i hi
  by_cases h : i = j
  · subst h; simpa [hc] using this
  · simpa [h] using this

/-! ## Bits and coset representatives -/

theorem bit_cases (c i : ℕ) : bit c i = 0 ∨ bit c i = 1 := by
  unfold bit
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ i) with h | h <;> simp [h]

theorem bit_zero_eq (c : ℕ) : bit c 0 = ((c % 2 : ℕ) : ℤ) := by simp [bit]

theorem bit_succ (c i : ℕ) : bit c (i + 1) = bit (c / 2) i := by
  unfold bit
  rw [pow_succ', Nat.div_div_eq_div_mul]

theorem bits_zero : ∀ (k c : ℕ), c < 2 ^ k → (∀ i < k, bit c i = 0) → c = 0 := by
  intro k
  induction k with
  | zero => intro c hc _; simpa using hc
  | succ k ih =>
    intro c hc h
    have h0 := h 0 (by omega)
    rw [bit_zero_eq] at h0
    have h0' : c % 2 = 0 := by exact_mod_cast h0
    have := ih (c / 2) (by rw [pow_succ] at hc; omega)
      (fun i hi => by rw [← bit_succ]; exact h (i + 1) (by omega))
    omega

theorem exists_bits : ∀ (k : ℕ) (z : ℕ → ℤ), ∃ c < 2 ^ k, ∀ i < k, (2 : ℤ) ∣ z i - bit c i := by
  intro k
  induction k with
  | zero => intro z; exact ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro z
    obtain ⟨c, hc, h⟩ := ih (fun i => z (i + 1))
    have ht : (z 0 % 2).toNat < 2 := by omega
    refine ⟨2 * c + (z 0 % 2).toNat, by rw [pow_succ]; omega, ?_⟩
    intro i hi
    cases i with
    | zero => rw [bit_zero_eq]; omega
    | succ i =>
      rw [bit_succ]
      have e : (2 * c + (z 0 % 2).toNat) / 2 = c := by omega
      rw [e]
      exact h i (by omega)

theorem rep_mem (G : ℕ → Vec n) (k c : ℕ) : rep G k c ∈ lat G k := ⟨_, rfl⟩

theorem rep_zero (G : ℕ → Vec n) (k : ℕ) : rep G k 0 = 0 := by
  unfold rep
  rw [← comb_zero_coeff G k]
  apply comb_congr
  intro i _
  simp [bit]

theorem rep_not_inTwo {G : ℕ → Vec n} {k : ℕ} (hG : Indep G k) {c : ℕ} (hc0 : 0 < c)
    (hc : c < 2 ^ k) : ¬ InTwo (lat G k) (rep G k c) := by
  intro h
  obtain ⟨x, ⟨z, rfl⟩, hx⟩ := inTwo_iff.1 h
  have h0 : comb G k (fun i => bit c i - 2 * z i) = 0 := by
    rw [comb_sub G k (bit c) (fun i => 2 * z i), comb_two]
    exact sub_eq_zero.2 hx
  have := bits_zero k c hc (fun i hi => by
    have e : bit c i - 2 * z i = 0 := hG _ h0 i hi
    rcases bit_cases c i with e' | e' <;> omega)
  omega

/-! ## `shorter` -/

theorem shorter_cases (a b : Vec n) : shorter a b = a ∨ shorter a b = b := by
  unfold shorter; split_ifs <;> simp

theorem shorter_le_left (a b : Vec n) : (shorter a b) ⬝ᵥ (shorter a b) ≤ a ⬝ᵥ a := by
  unfold shorter; split_ifs with h
  · exact le_rfl
  · exact (not_le.1 h).le

theorem shorter_le_right (a b : Vec n) : (shorter a b) ⬝ᵥ (shorter a b) ≤ b ⬝ᵥ b := by
  unfold shorter; split_ifs with h
  · exact h
  · exact le_rfl

/-! ## The table-building step, in general form -/

theorem newTable_isTable {G : ℕ → Vec n} {k : ℕ} (hk : 0 < k) (hG : Indep G k)
    {L' : AddSubgroup (Vec n)} (hL' : L' ≤ lat G k) {V : List (Vec n)} {kV : ℕ}
    (hsl : ∀ u, InTwo L' (slicer V kV u - u))
    (hmin : ∀ u y, InTwo L' (y - u) → (slicer V kV u) ⬝ᵥ (slicer V kV u) ≤ y ⬝ᵥ y)
    (hcov : ∀ c < 2 ^ k, ∀ z w : ℕ → ℤ, (∀ i < k, z i = bit c i + 2 * w i) →
      ∃ y', y' ⬝ᵥ y' ≤ (comb G k z) ⬝ᵥ (comb G k z) ∧
        (InTwo L' (y' - rep G k c) ∨ InTwo L' (y' - (rep G k c - 2 • G (k - 1))))) :
    IsTable (lat G k) (newTable V kV G k) := by
  have hg : G (k - 1) ∈ lat G k :=
    ⟨fun i => if i = k - 1 then 1 else 0, by rw [comb_single (by omega), one_smul]⟩
  have h2g : InTwo (lat G k) (2 • G (k - 1)) := ⟨_, hg, rfl⟩
  have hent : ∀ c, InTwo (lat G k) (shorter (slicer V kV (rep G k c))
      (slicer V kV (rep G k c - 2 • G (k - 1))) - rep G k c) := by
    intro c
    rcases shorter_cases (slicer V kV (rep G k c))
      (slicer V kV (rep G k c - 2 • G (k - 1))) with e | e <;> rw [e]
    · exact (hsl _).mono hL'
    · have := ((hsl (rep G k c - 2 • G (k - 1))).mono hL').sub h2g
      convert this using 1
      abel
  have hmemT : ∀ v, v ∈ newTable V kV G k ↔ ∃ i < 2 ^ k - 1,
      shorter (slicer V kV (rep G k (i + 1)))
        (slicer V kV (rep G k (i + 1) - 2 • G (k - 1))) = v := by
    intro v
    simp [newTable]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := (hmemT v).1 hv
    have := (lat G k).add_mem (hent (i + 1)).mem (rep_mem G k (i + 1))
    rwa [sub_add_cancel] at this
  · intro v hv h0
    obtain ⟨i, hi, rfl⟩ := (hmemT v).1 hv
    have := (hent (i + 1)).neg
    rw [h0, zero_sub, neg_neg] at this
    exact rep_not_inTwo hG (by omega) (by omega) this
  · intro y hyL hy2
    obtain ⟨z, rfl⟩ := hyL
    obtain ⟨c, hc, hdvd⟩ := exists_bits k z
    have hw : ∀ i < k, z i = bit c i + 2 * ((z i - bit c i) / 2) := fun i hi => by
      have := Int.mul_ediv_cancel' (hdvd i hi)
      linarith
    have hyr : InTwo (lat G k) (comb G k z - rep G k c) := by
      refine inTwo_iff.2 ⟨comb G k (fun i => (z i - bit c i) / 2), ⟨_, rfl⟩, ?_⟩
      unfold rep
      rw [← comb_two, ← comb_sub]
      apply comb_congr
      intro i hi
      have := hw i hi
      linarith
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [rep_zero, sub_zero] at hyr
      exact hy2 hyr
    obtain ⟨y', hle, hcase⟩ := hcov c hc z _ hw
    obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := Nat.exists_eq_succ_of_ne_zero hc0
    refine ⟨_, (hmemT _).2 ⟨i, by omega, rfl⟩, ?_, ?_⟩
    · have := hyr.sub (hent (i + 1))
      rwa [sub_sub_sub_cancel_right] at this
    · rcases hcase with h | h
      · exact (shorter_le_left _ _).trans ((hmin _ _ h).trans hle)
      · exact (shorter_le_right _ _).trans ((hmin _ _ h).trans hle)

/-! ## Tower step and base step -/

theorem newTable_tower {G : ℕ → Vec n} {k : ℕ} (hk : 0 < k) (hG : Indep G k)
    {V : List (Vec n)}
    (hV : IsTable (lat (Function.update G (k - 1) ((2 : ℤ) • G (k - 1))) k) V) :
    IsTable (lat G k) (newTable V k G k) := by
  apply newTable_isTable hk hG (lat_update_le G (k - 1) 2 k)
    (fun u => (slicer_spec hV u).2.1) (fun u y h => slicer_min hV u y h)
  intro c hc z w hzw
  refine ⟨comb G k z, le_rfl, ?_⟩
  have hyr : comb G k z - rep G k c = comb G k w + comb G k w := by
    unfold rep
    rw [← comb_two, ← comb_sub]
    apply comb_congr
    intro i hi
    rw [hzw i hi]; ring
  rcases Int.emod_two_eq_zero_or_one (w (k - 1)) with h | h
  · left
    rw [hyr]
    exact inTwo_iff.2 ⟨comb G k w, mem_lat_update (a := w (k - 1) / 2) (by omega), rfl⟩
  · right
    have hg : comb G k (fun i => w i + if i = k - 1 then 1 else 0) = comb G k w + G (k - 1) := by
      rw [comb_add, comb_single (by omega), one_smul]
    have hmem : comb G k (fun i => w i + if i = k - 1 then 1 else 0) ∈
        lat (Function.update G (k - 1) ((2 : ℤ) • G (k - 1))) k := by
      apply mem_lat_update (a := (w (k - 1) + 1) / 2)
      show w (k - 1) + (if k - 1 = k - 1 then 1 else 0) = _
      rw [if_pos rfl]; omega
    refine inTwo_iff.2 ⟨_, hmem, ?_⟩
    have e : comb G k z - (rep G k c - 2 • G (k - 1)) =
        (comb G k z - rep G k c) + (G (k - 1) + G (k - 1)) := by
      rw [two_nsmul]; abel
    rw [e, hyr, hg]
    abel

theorem newTable_base {G : ℕ → Vec n} {k : ℕ} (hk : 0 < k) (hG : Indep G k)
    {V : List (Vec n)} (hV : IsTable (lat G (k - 1)) V)
    (hfar : Far (lat G (k - 1)) (G (k - 1))) :
    IsTable (lat G k) (newTable V (k - 1) G k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hV hfar ⊢
  apply newTable_isTable (Nat.succ_pos j) hG (lat_mono (Nat.le_succ j))
    (fun u => (slicer_spec hV u).2.1) (fun u y h => slicer_min hV u y h)
  intro c hc z w hzw
  show ∃ y', y' ⬝ᵥ y' ≤ (comb G (j + 1) z) ⬝ᵥ (comb G (j + 1) z) ∧
    (InTwo (lat G j) (y' - rep G (j + 1) c) ∨
      InTwo (lat G j) (y' - (rep G (j + 1) c - 2 • G j)))
  have hrep : rep G (j + 1) c = comb G j (bit c) + bit c j • G j := comb_succ G j (bit c)
  have hmr : InTwo (lat G j) (comb G j z - comb G j (bit c)) := by
    refine inTwo_iff.2 ⟨comb G j w, ⟨_, rfl⟩, ?_⟩
    rw [← comb_two, ← comb_sub]
    apply comb_congr
    intro i hi
    rw [hzw i (by omega)]; ring
  have hμ := hzw j (by omega)
  have hred : ∃ m' ∈ lat G j, ∃ μ' : ℤ, |μ'| ≤ 1 ∧ (∃ h : ℤ, z j - μ' = 2 * h) ∧
      InTwo (lat G j) (comb G j z - m') ∧
      (m' + μ' • G j) ⬝ᵥ (m' + μ' • G j) ≤
        (comb G j z + z j • G j) ⬝ᵥ (comb G j z + z j • G j) := by
    by_cases hz : 2 ≤ |z j|
    · exact hfar _ ⟨_, rfl⟩ _ hz
    · exact ⟨comb G j z, ⟨_, rfl⟩, z j, by omega, ⟨0, by ring⟩,
        by rw [sub_self]; exact inTwo_zero _, le_rfl⟩
  obtain ⟨m', hm', μ', hμ', ⟨h, hh⟩, hmm, hle⟩ := hred
  refine ⟨m' + μ' • G j, by rw [comb_succ]; exact hle, ?_⟩
  have hm'r : InTwo (lat G j) (m' - comb G j (bit c)) := by
    have := hmr.sub hmm
    rwa [sub_sub_sub_cancel_left] at this
  rw [hrep]
  have hb := bit_cases c j
  have hab := abs_le.1 hμ'
  have hcases : μ' = bit c j ∨ μ' = bit c j - 2 := by omega
  rcases hcases with e | e
  · left
    rw [e]
    rwa [add_sub_add_right_eq_sub]
  · right
    rw [e]
    convert hm'r using 1
    rw [sub_smul, two_nsmul, two_smul]
    abel

/-! ## The rank recursion -/

theorem gens_succ_eq (cols : ℕ → Vec n) (k j : ℕ) :
    gens cols (k + 1) j = Function.update cols k ((2 : ℤ) ^ j • cols k) := by
  simp [gens]

theorem gens_zero (cols : ℕ → Vec n) (k : ℕ) : gens cols (k + 1) 0 = cols := by
  rw [gens_succ_eq]; simp

theorem gens_double (cols : ℕ → Vec n) (k j : ℕ) :
    Function.update (gens cols (k + 1) j) k ((2 : ℤ) • gens cols (k + 1) j k) =
      gens cols (k + 1) (j + 1) := by
  rw [gens_succ_eq, gens_succ_eq, Function.update_self, Function.update_idem, smul_smul,
    ← pow_succ']

theorem lat_gens (cols : ℕ → Vec n) (k j : ℕ) : lat (gens cols (k + 1) j) k = lat cols k :=
  lat_congr fun i hi => by rw [gens_succ_eq, Function.update_of_ne (by omega)]

theorem indep_gens {cols : ℕ → Vec n} {k : ℕ} (hI : Indep cols (k + 1)) (j : ℕ) :
    Indep (gens cols (k + 1) j) (k + 1) := by
  rw [gens_succ_eq]
  exact indep_update hI k (pow_ne_zero _ two_ne_zero)

theorem rankTables_isTable {cols : ℕ → Vec n} {J k : ℕ} (hI : Indep cols (k + 1))
    (hfar : Far (lat cols k) ((2 : ℤ) ^ J • cols k)) {V : List (Vec n)}
    (hV : IsTable (lat cols k) V) :
    ∀ m ≤ J, IsTable (lat (gens cols (k + 1) (J - m)) (k + 1))
      (rankTables cols J (k + 1) V (m + 1)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h1 : IsTable (lat (gens cols (k + 1) J) (k + 1 - 1)) V := by
      rw [Nat.add_sub_cancel, lat_gens]; exact hV
    have h2 : Far (lat (gens cols (k + 1) J) (k + 1 - 1)) (gens cols (k + 1) J (k + 1 - 1)) := by
      rw [Nat.add_sub_cancel, lat_gens, gens_succ_eq, Function.update_self]; exact hfar
    exact newTable_base (Nat.succ_pos k) (indep_gens hI J) h1 h2
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have e : J - m = (J - (m + 1)) + 1 := by omega
    rw [e, ← gens_double] at ih'
    have := newTable_tower (Nat.succ_pos k) (indep_gens hI (J - (m + 1))) ih'
    show IsTable (lat (gens cols (k + 1) (J - (m + 1))) (k + 1))
      (newTable (rankTables cols J (k + 1) V (m + 1)) (if m + 1 = 0 then k + 1 - 1 else k + 1)
        (gens cols (k + 1) (J - (m + 1))) (k + 1))
    rw [if_neg (Nat.succ_ne_zero m)]
    exact this

theorem tableUpTo_isTable {cols : ℕ → Vec n} {J : ℕ} (K : ℕ) (hI : Indep cols K)
    (hfar : ∀ k < K, Far (lat cols k) ((2 : ℤ) ^ J • cols k)) :
    ∀ k ≤ K, IsTable (lat cols k) (tableUpTo cols J k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [tableUpTo], by simp [tableUpTo], ?_⟩
    rintro y ⟨z, rfl⟩ h2
    exact (h2 (by simpa [comb] using inTwo_zero (lat cols 0))).elim
  | succ k ih =>
    intro hk
    have := rankTables_isTable (indep_mono hk hI) (hfar k (by omega)) (ih (by omega)) J le_rfl
    rw [Nat.sub_self, gens_zero] at this
    exact this

theorem tableUpTo_length (cols : ℕ → Vec n) (J k : ℕ) :
    (tableUpTo cols J k).length = 2 ^ k - 1 := by
  cases k with
  | zero => simp [tableUpTo]
  | succ k => simp [tableUpTo, rankTables, newTable]

/-! ## The shortest entry -/

theorem foldl_shorter_spec : ∀ (V : List (Vec n)) (b : Vec n),
    (V.foldl shorter b = b ∨ V.foldl shorter b ∈ V) ∧
    ∀ v ∈ b :: V, (V.foldl shorter b) ⬝ᵥ (V.foldl shorter b) ≤ v ⬝ᵥ v := by
  intro V
  induction V with
  | nil =>
    intro b
    refine ⟨Or.inl rfl, ?_⟩
    intro v hv
    rw [List.mem_singleton] at hv
    subst hv
    exact le_rfl
  | cons v V ih =>
    intro b
    obtain ⟨hr, hall⟩ := ih (shorter b v)
    rw [List.foldl_cons]
    have hmid := hall _ (List.mem_cons_self ..)
    refine ⟨?_, ?_⟩
    · rcases hr with e | e
      · rcases shorter_cases b v with e' | e'
        · exact Or.inl (e.trans e')
        · exact Or.inr (by rw [e, e']; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ e)
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hmid.trans (shorter_le_left _ _)
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact hmid.trans (shorter_le_right _ _)
        · exact hall w (List.mem_cons_of_mem _ hw)

theorem shortest_spec {V : List (Vec n)} (hV : V ≠ []) :
    shortest V ∈ V ∧ ∀ v ∈ V, (shortest V) ⬝ᵥ (shortest V) ≤ v ⬝ᵥ v := by
  cases V with
  | nil => exact absurd rfl hV
  | cons v V =>
    obtain ⟨hr, hall⟩ := foldl_shorter_spec V v
    refine ⟨?_, hall⟩
    show V.foldl shorter v ∈ v :: V
    rcases hr with e | e
    · rw [e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ e

/-- Every nonzero lattice vector is at least as long as some table entry. -/
theorem table_le {L : AddSubgroup (Vec n)} {V : List (Vec n)} (hV : IsTable L V) :
    ∀ N : ℕ, ∀ y ∈ L, y ≠ 0 → y ⬝ᵥ y < N → ∃ v ∈ V, v ⬝ᵥ v ≤ y ⬝ᵥ y := by
  intro N
  induction N with
  | zero =>
    intro y _ _ hy
    exact absurd hy (not_lt.2 (by simpa using dot_self_nonneg y))
  | succ N ih =>
    intro y hyL hy0 hyN
    have hyN' : y ⬝ᵥ y ≤ N := by push_cast at hyN; omega
    by_cases h2 : InTwo L y
    · obtain ⟨x, hxL, rfl⟩ := inTwo_iff.1 h2
      have hx0 : x ≠ 0 := by rintro rfl; exact hy0 (by simp)
      have hxpos := dot_self_pos hx0
      have hyy : (x + x) ⬝ᵥ (x + x) = 4 * (x ⬝ᵥ x) := by rw [dot_add_self]; ring
      rw [hyy] at hyN' ⊢
      obtain ⟨v, hv, hle⟩ := ih x hxL hx0 (by linarith)
      exact ⟨v, hv, by linarith⟩
    · obtain ⟨v, hv, -, hle⟩ := hV.cover y hyL h2
      exact ⟨v, hv, hle⟩

/-- The returned vector is a shortest nonzero vector of the full lattice. -/
theorem algoVec_shortest {cols : ℕ → Vec n} {J : ℕ} (hn : 0 < n) (hI : Indep cols n)
    (hfar : ∀ k < n, Far (lat cols k) ((2 : ℤ) ^ J • cols k)) :
    algoVec cols J ∈ lat cols n ∧ algoVec cols J ≠ 0 ∧
      ∀ y ∈ lat cols n, y ≠ 0 → (algoVec cols J) ⬝ᵥ (algoVec cols J) ≤ y ⬝ᵥ y := by
  have hT := tableUpTo_isTable n hI hfar n le_rfl
  have hne : tableUpTo cols J n ≠ [] := by
    intro h
    have hlen := tableUpTo_length cols J n
    rw [h, List.length_nil] at hlen
    have := Nat.one_lt_two_pow (show n ≠ 0 by omega)
    omega
  obtain ⟨hmem, hmin⟩ := shortest_spec hne
  unfold algoVec
  refine ⟨hT.mem _ hmem, hT.ne_zero _ hmem, ?_⟩
  intro y hy hy0
  have h0 := dot_self_nonneg y
  obtain ⟨v, hv, hle⟩ := table_le hT ((y ⬝ᵥ y).toNat + 1) y hy hy0 (by
    push_cast
    rw [Int.toNat_of_nonneg h0]
    linarith)
  exact (hmin v hv).trans hle

end HermiteSVP.Candidate
