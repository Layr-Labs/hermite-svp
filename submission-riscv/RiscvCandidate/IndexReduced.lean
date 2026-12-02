import RiscvCandidate.LLLLoopBound

/-!
Invariant of the integer reducer with index-dependent Lovász parameters.
For each pair index `t`, the leading `min k (t+1)` rows are LLL reduced at
the uniform parameter δ_t = p_t/96. Because `p` is nonincreasing, the pair
tested at index `k` with δ_k also satisfies every weaker δ_t with `t ≥ k`.
At the final index every row is size reduced and the pair `(t-1, t)` meets δ_t.
-/

namespace HermiteSVP.RiscvCandidate

open Hex Hex.Internal Hex.Internal.LLLState

/-- Rational Lovász parameter tested at index `k`. -/
def lovaszDelta (k : Nat) : Rat := (lovaszNumerator k : Rat) / 96

theorem lovaszDelta_anti {j k : Nat} (order : j ≤ k) : lovaszDelta k ≤ lovaszDelta j := by
  unfold lovaszDelta
  have h : (lovaszNumerator k : Rat) ≤ lovaszNumerator j := by
    exact_mod_cast lovaszNumerator_anti order
  linarith

theorem lovaszDelta_quarter (k : Nat) : (1 : Rat) / 4 < lovaszDelta k := by
  unfold lovaszDelta
  have h : (24 : Rat) < lovaszNumerator k := by exact_mod_cast lovaszNumerator_gt k
  linarith

theorem lovaszDelta_le_one (k : Nat) : lovaszDelta k ≤ 1 := by
  unfold lovaszDelta
  have h : (lovaszNumerator k : Rat) ≤ 89 := by exact_mod_cast lovaszNumerator_le k
  linarith

theorem lovaszDelta_six : lovaszDelta 6 = 3 / 4 := by
  norm_num [lovaszDelta, lovaszNumerator]

/-- Size reduction of row `k` keeps every reduced prefix of length at most `k`. -/
theorem sizeReduce_prefix_le {n m : Nat} (s : LLLState n m) (k j : Nat) (δ : Rat)
    (hj : j ≤ k) (h : prefixLLLReduced s.b j δ) :
    prefixLLLReduced (s.sizeReduce k).b j δ := by
  refine ⟨?_, ?_⟩
  · intro i l hij hin hli
    have hi_ne_k : (⟨i, hin⟩ : Fin n).val ≠ k := by change i ≠ k; omega
    have hrow := sizeReduce_coeffs_row_of_ne s k ⟨i, hin⟩ hi_ne_k
    let iFin : Fin n := ⟨i, hin⟩
    let lFin : Fin n := ⟨l, Nat.lt_trans hli hin⟩
    let μ_sr : Rat := (GramSchmidt.Int.coeffs (s.sizeReduce k).b)[iFin][lFin]
    show 4 * μ_sr * μ_sr ≤ 1
    have hμ_eq : μ_sr = (GramSchmidt.Int.coeffs s.b)[iFin][lFin] := by
      show ((GramSchmidt.Int.coeffs (s.sizeReduce k).b).row iFin)[lFin] =
        ((GramSchmidt.Int.coeffs s.b).row iFin)[lFin]
      rw [hrow]
    rw [hμ_eq]
    exact h.1 i l hij hin hli
  · intro i hij hin
    have hbasis_eq := sizeReduce_basis s k
    have hip1_ne_k : (⟨i + 1, hin⟩ : Fin n).val ≠ k := by change i + 1 ≠ k; omega
    have hrow := sizeReduce_coeffs_row_of_ne s k ⟨i + 1, hin⟩ hip1_ne_k
    have hin_i : i < n := Nat.lt_of_succ_lt hin
    let iFin : Fin n := ⟨i, hin_i⟩
    let ip1Fin : Fin n := ⟨i + 1, hin⟩
    let N_sr_i : Rat :=
      LLLCore.basisNormSq (GramSchmidt.Int.basis (s.sizeReduce k).b) iFin
    let N_sr_ip1 : Rat :=
      LLLCore.basisNormSq (GramSchmidt.Int.basis (s.sizeReduce k).b) ip1Fin
    let μ_sr : Rat :=
      (GramSchmidt.Int.coeffs (s.sizeReduce k).b)[ip1Fin][iFin]
    show δ * N_sr_i ≤ N_sr_ip1 + μ_sr * μ_sr * N_sr_i
    have hb_i : N_sr_i = LLLCore.basisNormSq (GramSchmidt.Int.basis s.b) iFin := by
      show LLLCore.basisNormSq (GramSchmidt.Int.basis (s.sizeReduce k).b) iFin = _
      rw [hbasis_eq]
    have hb_ip1 : N_sr_ip1 =
        LLLCore.basisNormSq (GramSchmidt.Int.basis s.b) ip1Fin := by
      show LLLCore.basisNormSq (GramSchmidt.Int.basis (s.sizeReduce k).b) ip1Fin = _
      rw [hbasis_eq]
    have hμ_eq : μ_sr = (GramSchmidt.Int.coeffs s.b)[ip1Fin][iFin] := by
      show ((GramSchmidt.Int.coeffs (s.sizeReduce k).b).row ip1Fin)[iFin] =
        ((GramSchmidt.Int.coeffs s.b).row ip1Fin)[iFin]
      rw [hrow]
    rw [hb_i, hb_ip1, hμ_eq]
    exact h.2 i hij hin

/-- An adjacent swap at `k` keeps every reduced prefix that ends before row `k-1`. -/
theorem swapStep_prefix_lt {n m : Nat} (s : LLLState n m) (k j : Nat) (δ : Rat)
    (hk : k < n) (hk0 : 0 < k) (hj : j < k) (h : prefixLLLReduced s.b j δ) :
    prefixLLLReduced (s.swapStep k).b j δ := by
  refine ⟨?_, ?_⟩
  · intro i l hij hin hli
    have hi_lt : i + 1 < k := by omega
    let iFin : Fin n := ⟨i, hin⟩
    let lFin : Fin n := ⟨l, Nat.lt_trans hli hin⟩
    let μ_swap : Rat := (GramSchmidt.Int.coeffs (s.swapStep k).b)[iFin][lFin]
    let μ : Rat := (GramSchmidt.Int.coeffs s.b)[iFin][lFin]
    show 4 * μ_swap * μ_swap ≤ 1
    have hcoeff : μ_swap = μ := swapStep_coeffs_below s k hk hk0 i l hi_lt hli
    rw [hcoeff]
    exact h.1 i l hij hin hli
  · intro i hij hin
    have hi_lt : i + 2 < k := by omega
    have hin_i : i < n := Nat.lt_of_succ_lt hin
    let iFin : Fin n := ⟨i, hin_i⟩
    let ip1Fin : Fin n := ⟨i + 1, hin⟩
    let N_swap_i : Rat :=
      LLLCore.basisNormSq (GramSchmidt.Int.basis (s.swapStep k).b) iFin
    let N_swap_ip1 : Rat :=
      LLLCore.basisNormSq (GramSchmidt.Int.basis (s.swapStep k).b) ip1Fin
    let N_i : Rat := LLLCore.basisNormSq (GramSchmidt.Int.basis s.b) iFin
    let N_ip1 : Rat := LLLCore.basisNormSq (GramSchmidt.Int.basis s.b) ip1Fin
    let μ_swap : Rat := (GramSchmidt.Int.coeffs (s.swapStep k).b)[ip1Fin][iFin]
    let μ : Rat := (GramSchmidt.Int.coeffs s.b)[ip1Fin][iFin]
    show δ * N_swap_i ≤ N_swap_ip1 + μ_swap * μ_swap * N_swap_i
    have hb_i : N_swap_i = N_i := swapStep_basisNormSq_below s k hk hk0 i (by omega)
    have hb_ip1 : N_swap_ip1 = N_ip1 := swapStep_basisNormSq_below s k hk hk0 (i + 1) hi_lt
    have hcoeff : μ_swap = μ :=
      swapStep_coeffs_below s k hk hk0 (i + 1) i hi_lt (Nat.lt_succ_self i)
    have hres : δ * N_i ≤ N_ip1 + μ * μ * N_i := h.2 i hij hin
    rw [hb_i, hb_ip1, hcoeff]
    exact hres

/-- A weaker Lovász parameter keeps a reduced prefix. -/
theorem prefixLLLReduced.weaken {n m : Nat} {b : Matrix Int n m} {k : Nat} {δ δ' : Rat}
    (h : prefixLLLReduced b k δ) (order : δ' ≤ δ) : prefixLLLReduced b k δ' := by
  refine ⟨h.1, ?_⟩
  intro i hik hin
  have lov := h.2 i hik hin
  have nonneg := LLLCore.basisNormSq_nonneg (GramSchmidt.Int.basis b)
    (⟨i, Nat.lt_trans (Nat.lt_succ_self i) hin⟩ : Fin n)
  have scaled := mul_le_mul_of_nonneg_right order nonneg
  exact scaled.trans lov

/-- Per-index reducedness of the leading `k` rows. -/
def IndexReduced {n m : Nat} (b : Matrix Int n m) (k : Nat) : Prop :=
  ∀ t, prefixLLLReduced b (min k (t + 1)) (lovaszDelta t)

theorem indexReduced_one {n m : Nat} (b : Matrix Int n m) : IndexReduced b 1 := by
  intro t
  rw [show min 1 (t + 1) = 1 by omega]
  exact prefixLLLReduced_one b _

/-- The integer per-index Lovász test is the rational one at δ_k. -/
theorem lovasz_check_scaled {n m : Nat} (s : LLLState n m) (k : Nat) (hk : k < n) (hk0 : 0 < k)
    (valid : s.Valid) (independent : s.b.independent)
    (passes : (96 : Int) *
        ((s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩ : Int) *
            (s.d.get ⟨k - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)⟩ : Int) +
          ((s.ν.getRow ⟨k, hk⟩).get ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩) ^ 2) ≥
        (lovaszNumerator k : Int) * (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩ : Int) ^ 2) :
    let km1Fin : Fin n := ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩
    let kFin : Fin n := ⟨k, hk⟩
    let μ : Rat := (GramSchmidt.Int.coeffs s.b)[kFin][km1Fin]
    lovaszDelta k * LLLCore.basisNormSq (GramSchmidt.Int.basis s.b) km1Fin ≤
      LLLCore.basisNormSq (GramSchmidt.Int.basis s.b) kFin +
        μ * μ * LLLCore.basisNormSq (GramSchmidt.Int.basis s.b) km1Fin := by
  intro km1Fin kFin μ
  have condition := HexLLLTheory.lovasz_check_iff_isLLLReduced_pair
    s k hk hk0 valid independent (lovaszDelta_quarter k) (lovaszDelta_le_one k)
  have scaled : ((lovaszDelta k).num : Int) * 96 =
      (lovaszNumerator k : Int) * ((lovaszDelta k).den : Int) := by
    have den : ((lovaszDelta k).den : Rat) ≠ 0 := by
      exact_mod_cast (lovaszDelta k).den_nz
    have h : ((lovaszDelta k).num : Rat) / ((lovaszDelta k).den : Rat) =
        (lovaszNumerator k : Rat) / 96 := by
      rw [Rat.num_div_den]; rfl
    rw [div_eq_div_iff den (by norm_num)] at h
    exact_mod_cast h
  have result := condition.mp (by
    set L : Int := (s.d.get ⟨k + 1, Nat.succ_lt_succ hk⟩ : Int) *
            (s.d.get ⟨k - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)⟩ : Int) +
          ((s.ν.getRow ⟨k, hk⟩).get ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩) ^ 2
    set R : Int := (s.d.get ⟨k, Nat.lt_succ_of_lt hk⟩ : Int) ^ 2
    change Int.ofNat (lovaszDelta k).den * L ≥ (lovaszDelta k).num * R
    have denPos : (0 : Int) < (lovaszDelta k).den := by exact_mod_cast (lovaszDelta k).den_pos
    have h1 : ((lovaszDelta k).den : Int) * (96 * L) ≥
        ((lovaszDelta k).den : Int) * ((lovaszNumerator k : Int) * R) :=
      Int.mul_le_mul_of_nonneg_left passes (le_of_lt denPos)
    have h2 : (96 : Int) * ((lovaszDelta k).den * L) ≥ 96 * ((lovaszDelta k).num * R) := by
      have e : (96 : Int) * ((lovaszDelta k).num * R) =
          ((lovaszDelta k).den : Int) * ((lovaszNumerator k : Int) * R) := by
        rw [← mul_assoc, mul_comm (96 : Int), scaled]; ring
      rw [e]; linarith
    change ((lovaszDelta k).den : Int) * L ≥ (lovaszDelta k).num * R
    omega)
  exact result

/-- One native outer iteration preserves per-index reducedness. -/
theorem nativeNext_indexReduced {n m : Nat} (position position' : NativePosition n m)
    (good : position.Good) (reduced : IndexReduced position.state.b position.index)
    (step : nativeNext position = some position') :
    IndexReduced position'.state.b position'.index := by
  rcases position with ⟨s, k, hk, hkn⟩
  have valid : s.Valid := good.1
  have independent : s.b.independent := good.2
  by_cases done : k = n
  · simp [nativeNext, done] at step
  · have running : k < n := by omega
    have positive : 0 < k := by omega
    have rowPrefix (t : Nat) : prefixLLLReduced (s.sizeReduce k).b (min k (t + 1)) (lovaszDelta t) :=
      sizeReduce_prefix_le s k _ _ (min_le_left _ _) (reduced t)
    simp only [nativeNext, done, ↓reduceDIte] at step
    split at step
    · rename_i passes
      cases Option.some.inj step
      intro t
      change prefixLLLReduced (s.sizeReduce k).b (min (k + 1) (t + 1)) (lovaszDelta t)
      by_cases below : t + 1 ≤ k
      · have e1 : min (k + 1) (t + 1) = t + 1 := by omega
        have e2 : min k (t + 1) = t + 1 := by omega
        have h := rowPrefix t
        rw [e2] at h
        rw [e1]
        exact h
      · have e1 : min (k + 1) (t + 1) = k + 1 := by omega
        have e2 : min k (t + 1) = k := by omega
        have h := rowPrefix t
        rw [e2] at h
        rw [e1]
        apply prefixLLLReduced.advance running h
        · intro j hj
          exact sizeReduce_size_reduced s k running valid independent j hj
        · intro _
          have sv := LLLState.sizeReduce_valid s k valid
          have si := LLLState.sizeReduce_independent s k independent valid sv
          have strong := lovasz_check_scaled (s.sizeReduce k) k running positive sv si passes
          have nonneg := LLLCore.basisNormSq_nonneg (GramSchmidt.Int.basis (s.sizeReduce k).b)
            (⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) running⟩ : Fin n)
          have order := mul_le_mul_of_nonneg_right (lovaszDelta_anti (by omega : k ≤ t)) nonneg
          exact order.trans strong
    · cases Option.some.inj step
      intro t
      change prefixLLLReduced ((s.sizeReduce k).swapStep k).b (min (max (k - 1) 1) (t + 1))
        (lovaszDelta t)
      by_cases below : t + 1 < k
      · have e1 : min (max (k - 1) 1) (t + 1) = t + 1 := by omega
        have e2 : min k (t + 1) = t + 1 := by omega
        have h := rowPrefix t
        rw [e2] at h
        rw [e1]
        exact swapStep_prefix_lt (s.sizeReduce k) k (t + 1) _ running positive below h
      · have e1 : min (max (k - 1) 1) (t + 1) = max (k - 1) 1 := by omega
        have e2 : min k (t + 1) = k := by omega
        have h := rowPrefix t
        rw [e2] at h
        rw [e1]
        exact swapStep_prefixLLLReduced (s.sizeReduce k) k _ h

theorem nativeLoop_indexReduced {n m : Nat} (position : NativePosition n m)
    (good : position.Good) (reduced : IndexReduced position.state.b position.index) (fuel : Nat) :
    IndexReduced (loopWithin nativeNext fuel position).state.b
      (loopWithin nativeNext fuel position).index := by
  induction fuel generalizing position with
  | zero => exact reduced
  | succ fuel ih =>
    cases step : nativeNext position with
    | none => simpa only [loopWithin, step] using reduced
    | some next =>
      simp only [loopWithin, step]
      exact ih next (nativeProgressRules.step position next good step).1
        (nativeNext_indexReduced position next good reduced step)

/-- The running prefix is reduced at δ = 3/4 while the index is at most seven. -/
theorem IndexReduced.threeQuarters {n m : Nat} {b : Matrix Int n m} {k : Nat}
    (h : IndexReduced b k) (small : k ≤ 7) : prefixLLLReduced b k (3 / 4) := by
  have component := h 6
  rw [show min k (6 + 1) = k by omega, lovaszDelta_six] at component
  exact component

theorem nativeLoop_memLattice_iff {n m : Nat} (position : NativePosition n m) (fuel : Nat)
    (v : _root_.Vector Int m) :
    Matrix.memLattice (loopWithin nativeNext fuel position).state.b v ↔
      Matrix.memLattice position.state.b v := by
  induction fuel generalizing position with
  | zero => rfl
  | succ fuel ih =>
    rcases position with ⟨s, k, hk, hkn⟩
    cases step : nativeNext ⟨s, k, hk, hkn⟩ with
    | none => simp only [loopWithin, step]
    | some next =>
      simp only [loopWithin, step]
      rw [ih next]
      by_cases done : k = n
      · simp [nativeNext, done] at step
      · simp only [nativeNext, done, ↓reduceDIte] at step
        split at step
        · cases Option.some.inj step
          exact LLLState.sizeReduce_memLattice_iff s k v
        · cases Option.some.inj step
          change Matrix.memLattice ((s.sizeReduce k).swapStep k).b v ↔ _
          rw [LLLState.swapStep_memLattice_iff, LLLState.sizeReduce_memLattice_iff]

end HermiteSVP.RiscvCandidate
