import Submission.ScheduleSoundness
import Submission.HermiteWindowBridge
import Submission.Blichfeldt1914
import Submission.CohnElkiesCerts

/-!
# Concrete `dim-33` DP-Tree Schedules (`k = 2..33`) and Soundness Bridges

Transcribes the exact schedules from `dim33_schedules_final.json` into `AepsTree` ASTs
(`treeSmall`, `tree29..tree33`) and deduplicated flat opcode lists (`ops29..ops33`), proves:
1. `dim33Tree_wf`, `dim33Tree_dim`, `dim33Tree_rank` for all `2 ≤ k ≤ 33`.
2. `opSpec_lll_of_subwindow` and `execOps_expand_lll`: dropping a redundant `.lll a' c'`
   when `[a', c') ⊆ [a, c)` of an immediately active LLL-reduced window preserves `ExecOps`
   semantics, bridging `ops29..ops33` to `compile false 0 k tree_k`.
3. `hermiteBound16 (d : ℕ) : ℚ` (Blichfeldt 1914 upper bound for `d ≤ 15`, Cohn–Elkies
   `1761/1000` for `d = 16`) with `hermiteWindow_dim16` via `cert_dim16_1761_1000`.
4. `gamma_treeSmall_le_459` for all `2 ≤ k ≤ 28`, and `gamma_dim33_le_459` for `k = 29..33`
   via `hermiteShortVector_of_compile`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.Dim33Schedules

open HermiteSVP.Compose HermiteSVP.ScheduleSoundness
open HermiteSVP.DualBlockNorm HermiteSVP.HermiteWindowBridge
open HermiteSVP.CohnElkies.Certs

/-! ## 1. Rational Hermite Constant Bounds for `1 ≤ d ≤ 16` -/

/-- Strict rational upper bound on the Hermite factor `√γ_d` for `1 ≤ d ≤ 16`:
Blichfeldt (1914) for `1 ≤ d ≤ 15`, and verified Cohn–Elkies `1761/1000` for `d = 16`. -/
def hermiteBound16 : ℕ → ℚ
  | 1 => 10607 / 10000
  | 2 => 11284 / 10000
  | 3 => 11907 / 10000
  | 4 => 12488 / 10000
  | 5 => 13034 / 10000
  | 6 => 13552 / 10000
  | 7 => 14045 / 10000
  | 8 => 14516 / 10000
  | 9 => 14969 / 10000
  | 10 => 15406 / 10000
  | 11 => 15828 / 10000
  | 12 => 16236 / 10000
  | 13 => 16633 / 10000
  | 14 => 17018 / 10000
  | 15 => 17394 / 10000
  | 16 => 1761 / 1000
  | _ => 2

theorem hermiteBound16_pos (d : ℕ) : 0 < (hermiteBound16 d : ℝ) := by
  have hQ : (0 : ℚ) < hermiteBound16 d := by
    match d with
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
      norm_num [hermiteBound16]
    | 0 => norm_num [hermiteBound16]
    | n + 17 => norm_num [hermiteBound16]
  exact_mod_cast hQ

/-- Real-valued Hermite bound function `R(d) = (hermiteBound16 d : ℝ)`. -/
def hermiteR (d : ℕ) : ℝ := (hermiteBound16 d : ℝ)

theorem hermiteR_pos (d : ℕ) : 0 < hermiteR d := hermiteBound16_pos d

/-- Verified Cohn–Elkies certificate discharges `HermiteWindow a (a + 16) (1761 / 1000)`. -/
theorem hermiteWindow_dim16 (a : ℕ) :
    HermiteWindow a (a + 16) ((1761 : ℝ) / (1000 : ℝ)) := by
  have hcert : HermiteSVP.CohnElkies.GaussianHermiteCert (a + 16 - a) 1761 1000 := by
    simpa only [Nat.add_sub_cancel_left] using cert_dim16_1761_1000
  exact hermiteWindow_of_cohnElkies (by omega) (by decide) (by decide) hcert

/-! ## 2. Concrete `AepsTree` Definitions (`k = 2..33`) -/

/-- Small-dimension schedule (`2 ≤ k ≤ 28`): LLL on `[0, k)` followed by SVP on `[0, min k 16)`. -/
def treeSmall (k : ℕ) : AepsTree :=
  if k ≤ 16 then
    .svp k
  else
    .left k 16 1 (.lll k 16) (.svp 16)

/-- Exact DP-tree for `k = 29` (`γ_blich_ce16 ≈ 4.426026`, `6` ops). -/
def tree29 : AepsTree :=
  .left 29 16 1
    (.right 29 14 16
      (.lll 29 14)
      (.right 15 1 2 (.svp 15) (.svp 14)))
    (.svp 16)

/-- Low-gap 1-block DP-tree for `k = 30` (`γ ≤ 454647/100000 = 4.54647 ≤ 4.59`, `10` ops). -/
def tree30 : AepsTree :=
  .left 30 16 1
    (.right 30 12 16
      (.lll 30 12)
      (.left 18 16 4
        (.lll 18 16)
        (.right 16 1 4
          (.svp 16)
          (.right 15 1 3
            (.svp 15)
            (.right 14 1 2
              (.svp 14)
              (.svp 13))))))
    (.svp 16)

/-- Low-gap DP-tree for `k = 31` (`γ ≤ 457093/100000 = 4.57093 ≤ 4.59`, `16` ops). -/
def tree31 : AepsTree :=
  .left 31 16 1
    (.right 31 9 16
      (.lll 31 9)
      (.right 22 4 7
        (.left 22 16 4
          (.lll 22 16)
          (.right 16 1 4
            (.svp 16)
            (.right 15 1 3
              (.svp 15)
              (.right 14 1 2
                (.svp 14)
                (.svp 13)))))
        (.left 18 16 3
          (.lll 18 16)
          (.right 16 1 3
            (.svp 16)
            (.right 15 1 2
              (.svp 15)
              (.svp 14))))))
    (.svp 16)

/-- Low-gap DP-tree for `k = 32` (`γ ≤ 45601/10000 = 4.56010 ≤ 4.59`, `26` ops). -/
def tree32 : AepsTree :=
  .left 32 16 1
    (.right 32 4 16
      (.lll 32 4)
      (.right 28 8 12
        (.left 28 20 8
          (.lll 28 20)
          (.right 20 4 8
            (.left 20 16 4
              (.lll 20 16)
              (.right 16 1 4
                (.svp 16)
                (.right 15 1 3
                  (.svp 15)
                  (.right 14 1 2
                    (.svp 14)
                    (.svp 13)))))
            (.right 16 1 4
              (.svp 16)
              (.right 15 1 3
                (.svp 15)
                (.right 14 1 2
                  (.svp 14)
                  (.svp 13))))))
        (.left 20 16 4
          (.lll 20 16)
          (.right 16 1 4
            (.svp 16)
            (.right 15 1 3
              (.svp 15)
              (.right 14 1 2
                (.svp 14)
                (.svp 13)))))))
    (.svp 16)

/-- Low-gap primal-only DP-tree for `k = 33` (`γ ≤ 456341/100000 = 4.56341 ≤ 4.59`, `53` ops with 1 cleanup LLL, zero dual SVP). -/
def tree33 : AepsTree :=
  .left 33 29 1
    (.lll 33 29)
    (.left 29 16 1
      (.right 29 12 16
        (.left 29 22 12
          (.right 29 13 22
            (.lll 29 13)
            (.right 16 1 9
              (.svp 16)
              (.right 15 1 8
                (.svp 15)
                (.right 14 1 7
                  (.svp 14)
                  (.right 13 1 6
                    (.svp 13)
                    (.right 12 1 5
                      (.svp 12)
                      (.right 11 1 4
                        (.svp 11)
                        (.right 10 1 3
                          (.svp 10)
                          (.right 9 1 2
                            (.svp 9)
                            (.svp 8))))))))))
          (.right 22 6 12
            (.left 22 19 6
              (.lll 22 19)
              (.right 19 3 6
                (.left 19 16 3
                  (.lll 19 16)
                  (.right 16 1 3
                    (.svp 16)
                    (.right 15 1 2
                      (.svp 15)
                      (.svp 14))))
                (.right 16 1 3
                  (.svp 16)
                  (.right 15 1 2
                    (.svp 15)
                    (.svp 14)))))
            (.right 16 1 6
              (.svp 16)
              (.right 15 1 5
                (.svp 15)
                (.right 14 1 4
                  (.svp 14)
                  (.right 13 1 3
                    (.svp 13)
                    (.right 12 1 2
                      (.svp 12)
                      (.svp 11))))))))
        (.left 17 16 4
          (.lll 17 16)
          (.right 16 1 4
            (.svp 16)
            (.right 15 1 3
              (.svp 15)
              (.right 14 1 2
                (.svp 14)
                (.svp 13))))))
      (.svp 16))

/-- Unified schedule selector for `2 ≤ k ≤ 33`. -/
def dim33Tree (k : ℕ) : AepsTree :=
  match k with
  | 29 => tree29
  | 30 => tree30
  | 31 => tree31
  | 32 => tree32
  | 33 => tree33
  | _ => treeSmall k

theorem tree29_meta : tree29.dim = 29 ∧ tree29.rank = 1 ∧ tree29.WF := by
  simp [tree29, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree30_meta : tree30.dim = 30 ∧ tree30.rank = 1 ∧ tree30.WF := by
  simp [tree30, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree31_meta : tree31.dim = 31 ∧ tree31.rank = 1 ∧ tree31.WF := by
  simp [tree31, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree32_meta : tree32.dim = 32 ∧ tree32.rank = 1 ∧ tree32.WF := by
  simp [tree32, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree33_meta : tree33.dim = 33 ∧ tree33.rank = 1 ∧ tree33.WF := by
  simp [tree33, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem treeSmall_meta {k : ℕ} (hk : 1 ≤ k) :
    (treeSmall k).dim = k ∧ (treeSmall k).rank = 1 ∧ (treeSmall k).WF := by
  unfold treeSmall
  split_ifs with h
  · exact ⟨rfl, rfl, hk⟩
  · simp [AepsTree.dim, AepsTree.rank, AepsTree.WF]; omega

theorem dim33Tree_meta {k : ℕ} (hk : 1 ≤ k) :
    (dim33Tree k).dim = k ∧ (dim33Tree k).rank = 1 ∧ (dim33Tree k).WF := by
  unfold dim33Tree
  split
  · exact tree29_meta
  · exact tree30_meta
  · exact tree31_meta
  · exact tree32_meta
  · exact tree33_meta
  · exact treeSmall_meta hk

/-! ## 3. Flat Deduplicated Opcode Lists (`ops29..ops33`) & Redundant-LLL Lemma -/

/-- A subwindow `[a', c') ⊆ [a, c)` of an LLL-reduced basis satisfies `OpSpec (.lll a' c') B B`. -/
theorem opSpec_lll_of_subwindow {N a c a' c' : ℕ} {R : ℕ → ℝ} {B : Matrix (Fin N) (Fin N) ℤ}
    (ha : a ≤ a') (hc : c' ≤ c)
    (h : ∀ i j, a ≤ i → i < j → j < c →
      ∀ (hi : i < N) (hj : j < N),
        (gsNormSq B ⟨i, hi⟩ : ℝ) ≤ (50 / 37 : ℝ) ^ (j - i) * (gsNormSq B ⟨j, hj⟩ : ℝ)) :
    OpSpec N R (.lll a' c') B B :=
  ⟨UnimodularOnWindow.refl B a' c', fun i j h1 h2 h3 hi hj =>
    h i j (ha.trans h1) h2 (lt_of_lt_of_le h3 hc) hi hj⟩

/-- Boolean check that an `AepsOp` lies strictly inside `[0, q)` with `a < c` (or `a ≤ c` for LLL). -/
def opWithinZero (q : ℕ) : AepsOp → Bool
  | .lll a c => decide (a ≤ c ∧ c ≤ q)
  | .primalSvp a c => decide (a < c ∧ c ≤ q)
  | .dualSvp a c => decide (a < c ∧ c ≤ q)

/-- Prop version of `opWithinZero`. -/
def OpWithinZeroProp (q : ℕ) : AepsOp → Prop
  | .lll a c => a ≤ c ∧ c ≤ q
  | .primalSvp a c => a < c ∧ c ≤ q
  | .dualSvp a c => a < c ∧ c ≤ q

private theorem opWithinZero_spec {q : ℕ} {op : AepsOp} (h : opWithinZero q op = true) :
    OpWithinZeroProp q op := by
  cases op <;> simpa [opWithinZero, OpWithinZeroProp] using h

/-- Split `ds` into `(mid, .lll a c, tail)` where every op in `mid` lies inside `[0, q)` and
`a ≤ q ∧ c_hi ≤ c`, so a preceding cleanup `.lll q c_hi` commutes past `mid` and merges into
`.lll a c`. -/
def splitAtCleanup (q c_hi : ℕ) : List AepsOp → Option (List AepsOp × ℕ × ℕ × List AepsOp)
  | [] => none
  | .lll a c :: rest =>
      if a ≤ q && c_hi ≤ c then some ([], a, c, rest)
      else if opWithinZero q (.lll a c) then
        match splitAtCleanup q c_hi rest with
        | some (mid, at_, ct_, tail) => some (.lll a c :: mid, at_, ct_, tail)
        | none => none
      else none
  | op :: rest =>
      if opWithinZero q op then
        match splitAtCleanup q c_hi rest with
        | some (mid, at_, ct_, tail) => some (op :: mid, at_, ct_, tail)
        | none => none
      else none

private theorem splitAtCleanup_spec {q c_hi : ℕ} :
    ∀ {ds mid tail : List AepsOp} {at_ ct_ : ℕ},
      splitAtCleanup q c_hi ds = some (mid, at_, ct_, tail) →
      ds = mid ++ .lll at_ ct_ :: tail ∧
      at_ ≤ q ∧ c_hi ≤ ct_ ∧
      (∀ op ∈ mid, OpWithinZeroProp q op)
  | [], _, _, _, _, h => by simp [splitAtCleanup] at h
  | .lll a c :: rest, mid, tail, at_, ct_, h => by
      dsimp only [splitAtCleanup] at h
      by_cases hhit : a ≤ q ∧ c_hi ≤ c
      · have hb : (decide (a ≤ q) && decide (c_hi ≤ c)) = true := by simp [hhit]
        rw [if_pos hb] at h
        injection h with h1
        obtain ⟨rfl, rfl, rfl, rfl⟩ : [] = mid ∧ a = at_ ∧ c = ct_ ∧ rest = tail := by
          simpa using h1
        exact ⟨rfl, hhit.1, hhit.2, by simp⟩
      · have hb : (decide (a ≤ q) && decide (c_hi ≤ c)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hb] at h; dsimp at h
        split at h
        · rename_i hcq
          cases hrec : splitAtCleanup q c_hi rest with
          | none => rw [hrec] at h; simp at h
          | some res =>
            rcases res with ⟨mid', at', ct', tail'⟩
            rw [hrec] at h; injection h with h1
            obtain ⟨rfl, rfl, rfl, rfl⟩ : (.lll a c :: mid') = mid ∧ at' = at_ ∧ ct' = ct_ ∧ tail' = tail := by
              simpa using h1
            obtain ⟨hds, hat, hct, hmid⟩ := splitAtCleanup_spec hrec
            refine ⟨by simp [hds], hat, hct, fun op hop => ?_⟩
            rcases List.mem_cons.mp hop with rfl | hmem
            · exact opWithinZero_spec hcq
            · exact hmid op hmem
        · simp at h
  | .primalSvp a c :: rest, mid, tail, at_, ct_, h => by
      dsimp only [splitAtCleanup] at h
      split at h
      · rename_i hcq
        cases hrec : splitAtCleanup q c_hi rest with
        | none => rw [hrec] at h; simp at h
        | some res =>
          rcases res with ⟨mid', at', ct', tail'⟩
          rw [hrec] at h; injection h with h1
          obtain ⟨rfl, rfl, rfl, rfl⟩ : (.primalSvp a c :: mid') = mid ∧ at' = at_ ∧ ct' = ct_ ∧ tail' = tail := by
            simpa using h1
          obtain ⟨hds, hat, hct, hmid⟩ := splitAtCleanup_spec hrec
          refine ⟨by simp [hds], hat, hct, fun op hop => ?_⟩
          rcases List.mem_cons.mp hop with rfl | hmem
          · exact opWithinZero_spec hcq
          · exact hmid op hmem
      · simp at h
  | .dualSvp a c :: rest, mid, tail, at_, ct_, h => by
      dsimp only [splitAtCleanup] at h
      split at h
      · rename_i hcq
        cases hrec : splitAtCleanup q c_hi rest with
        | none => rw [hrec] at h; simp at h
        | some res =>
          rcases res with ⟨mid', at', ct', tail'⟩
          rw [hrec] at h; injection h with h1
          obtain ⟨rfl, rfl, rfl, rfl⟩ : (.dualSvp a c :: mid') = mid ∧ at' = at_ ∧ ct' = ct_ ∧ tail' = tail := by
            simpa using h1
          obtain ⟨hds, hat, hct, hmid⟩ := splitAtCleanup_spec hrec
          refine ⟨by simp [hds], hat, hct, fun op hop => ?_⟩
          rcases List.mem_cons.mp hop with rfl | hmem
          · exact opWithinZero_spec hcq
          · exact hmid op hmem
      · simp at h

private theorem execOps_append_elim {N : ℕ} {R : ℕ → ℝ} :
    ∀ (ops1 ops2 : List AepsOp) {B B' : Matrix (Fin N) (Fin N) ℤ},
      ExecOps N R (ops1 ++ ops2) B B' →
      ∃ Bmid, ExecOps N R ops1 B Bmid ∧ ExecOps N R ops2 Bmid B'
  | [], _, B, _, h => ⟨B, ExecOps.nil B, h⟩
  | _ :: rest, ops2, _, _, h => by
      cases h with
      | cons h1 h2 =>
        obtain ⟨Bmid, hr, h2'⟩ := execOps_append_elim rest ops2 h2
        exact ⟨Bmid, ExecOps.cons h1 hr, h2'⟩

private theorem isWindowUnimodular_conj_right {N q c_hi a c : ℕ}
    {U1 U2 : Matrix (Fin N) (Fin N) ℤ}
    (hU1 : IsWindowUnimodular N q c_hi U1) (hU2 : IsWindowUnimodular N a c U2)
    (hcq : c ≤ q) :
    IsWindowUnimodular N q c_hi ((U2.det • U2.adjugate) * U1 * U2) ∧
    U2 * ((U2.det • U2.adjugate) * U1 * U2) = U1 * U2 := by
  let U2i : Matrix (Fin N) (Fin N) ℤ := U2.det • U2.adjugate
  have hdet_sq : U2.det * U2.det = 1 := by
    have h := congrArg (fun x : ℤ => x * x) hU2.det_abs_one
    simpa [abs_mul_abs_self] using h
  have hli : U2i * U2 = 1 := by
    change (U2.det • U2.adjugate) * U2 = 1
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet_sq, one_smul]
  have hri : U2 * U2i = 1 := by
    change U2 * (U2.det • U2.adjugate) = 1
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet_sq, one_smul]
  have hU2_col_ge : ∀ j : Fin N, q ≤ j.val → ∀ i : Fin N, U2 i j = if i = j then 1 else 0 :=
    fun j hj i => hU2.id_outside j (by omega) i
  have hU2_row_ge : ∀ i : Fin N, q ≤ i.val → ∀ j : Fin N, U2 i j = if i = j then 1 else 0 := by
    intro i hi j
    by_cases hwin : a ≤ j.val ∧ j.val < c
    · have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      rw [if_neg hne]
      exact hU2.zero_below j hwin.1 hwin.2 i (by omega)
    · exact hU2.id_outside j hwin i
  have hU2i_col_ge : ∀ j : Fin N, q ≤ j.val → ∀ i : Fin N, U2i i j = if i = j then 1 else 0 := by
    intro j hj i
    have h1 := congrFun (congrFun hli i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at h1
    · rw [hU2_col_ge j hj j, if_pos rfl, mul_one] at h1
      simpa [Matrix.one_apply] using h1
    · intro k _ hkj; rw [hU2_col_ge j hj k, if_neg hkj, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hU2i_row_ge : ∀ i : Fin N, q ≤ i.val → ∀ j : Fin N, U2i i j = if i = j then 1 else 0 := by
    intro i hi j
    have h1 := congrFun (congrFun hri i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · rw [hU2_row_ge i hi i, if_pos rfl, one_mul] at h1
      simpa [Matrix.one_apply] using h1
    · intro k _ hki; rw [hU2_row_ge i hi k, if_neg (Ne.symm hki), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨?_, ?_⟩
  · refine
      { id_outside := fun j hj i => ?_
        zero_below := fun j hqj hjc i hci => ?_
        det_abs_one := ?_ }
    · by_cases hjq : j.val < q
      · have hU1U2 : ∀ l : Fin N, (U1 * U2) l j = U2 l j := by
          intro l
          rw [Matrix.mul_apply, Finset.sum_eq_single l]
          · by_cases hlq : l.val < q
            · rw [hU1.id_outside l (by omega) l, if_pos rfl, one_mul]
            · rw [hU2_row_ge l (by omega) j, if_neg (fun h => by have := congrArg Fin.val h; omega), mul_zero]
          · intro k _ hkl
            by_cases hkq : k.val < q
            · rw [hU1.id_outside k (by omega) l, if_neg hkl.symm, zero_mul]
            · rw [hU2_row_ge k (by omega) j, if_neg (fun h => by have := congrArg Fin.val h; omega), mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h1 : (U2i * U1 * U2) i j = (U2i * U2) i j := by
          rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => by rw [hU1U2 l]
        rw [h1, hli, Matrix.one_apply]
      · have h1 : (U2i * U1 * U2) i j = (U2i * U1) i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · rw [hU2_col_ge j (by omega) j, if_pos rfl, mul_one]
          · intro k _ hkj; rw [hU2_col_ge j (by omega) k, if_neg hkj, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [hU1.id_outside j hj j, if_pos rfl, mul_one]
          exact hU2i_col_ge j (by omega) i
        · intro k _ hkj; rw [hU1.id_outside j hj k, if_neg hkj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · have h1 : (U2i * U1 * U2) i j = (U2i * U1) i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [hU2_col_ge j hqj j, if_pos rfl, mul_one]
        · intro k _ hkj; rw [hU2_col_ge j hqj k, if_neg hkj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hU2i_row_ge i (by omega) i, if_pos rfl, one_mul]
        exact hU1.zero_below j hqj hjc i hci
      · intro k _ hki; rw [hU2i_row_ge i (by omega) k, if_neg (Ne.symm hki), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hdet_i : U2i.det * U2.det = 1 := by
        rw [← Matrix.det_mul, hli, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_i, one_mul]
      exact hU1.det_abs_one
  · calc U2 * (U2i * U1 * U2) = (U2 * U2i) * (U1 * U2) := by simp [Matrix.mul_assoc]
      _ = U1 * U2 := by rw [hri, Matrix.one_mul]

private theorem gsNormSq_mul_window_eq_of_lt {N q c_hi : ℕ}
    {B U : Matrix (Fin N) (Fin N) ℤ}
    (hU : IsWindowUnimodular N q c_hi U) {j : ℕ} (hj : j < N) (hjq : j < q) :
    gsNormSq (B * U) ⟨j, hj⟩ = gsNormSq B ⟨j, hj⟩ := by
  have hq : min q N ≤ N := Nat.min_le_right q N
  have hj_min : j < min q N := Nat.lt_min.mpr ⟨hjq, hj⟩
  have hcol : prefixColsRect (B * U) (min q N) hq = prefixColsRect B (min q N) hq := by
    ext r col
    simp only [prefixColsRect, Matrix.of_apply, Matrix.mul_apply]
    have hnot : ¬(q ≤ (Fin.castLE hq col).val ∧ (Fin.castLE hq col).val < c_hi) := by
      have := col.isLt; change ¬(q ≤ col.val ∧ col.val < c_hi); omega
    rw [Finset.sum_eq_single (Fin.castLE hq col)]
    · rw [hU.id_outside (Fin.castLE hq col) hnot (Fin.castLE hq col), if_pos rfl, mul_one]
    · intro k _ hkc; rw [hU.id_outside (Fin.castLE hq col) hnot k, if_neg hkc, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  unfold gsNormSq
  rw [← gsVec_prefixColsRect (B * U) hq j hj_min, hcol, gsVec_prefixColsRect B hq j hj_min]

private theorem windowDet_mul_window_eq_of_le {N q c_hi a c : ℕ}
    {B U : Matrix (Fin N) (Fin N) ℤ}
    (hU : IsWindowUnimodular N q c_hi U) (ha : a ≤ N) (hc : c ≤ N) (haq : a ≤ q) (hcq : c ≤ q) :
    windowDet (B * U) a c ha hc = windowDet B a c ha hc := by
  unfold windowDet
  have hwin : UnimodularOnWindow B (B * U) q c_hi := ⟨U, hU, rfl⟩
  rw [hwin.prefixDet_eq_of_le hc hcq, hwin.prefixDet_eq_of_le ha haq]

private theorem execOps_commute_window_right {N q c_hi : ℕ} {R : ℕ → ℝ} :
    ∀ (mid : List AepsOp) {B B' U : Matrix (Fin N) (Fin N) ℤ},
      IsWindowUnimodular N q c_hi U →
      (∀ op ∈ mid, OpWithinZeroProp q op) →
      ExecOps N R mid (B * U) B' →
      ∃ B_mid U', IsWindowUnimodular N q c_hi U' ∧ B' = B_mid * U' ∧ ExecOps N R mid B B_mid
  | [], B, B', U, hU, _, hexec => by
      cases hexec
      exact ⟨B, U, hU, rfl, ExecOps.nil B⟩
  | op :: rest, B, B', U, hU, hwin, hexec => by
      cases hexec with
      | cons h1 h2 =>
        rename_i B1
        have hop_w : OpWithinZeroProp q op := hwin op (List.mem_cons_self ..)
        have hrest_w : ∀ o ∈ rest, OpWithinZeroProp q o := fun o ho => hwin o (List.mem_cons_of_mem _ ho)
        cases op with
        | lll a c =>
          have hcq : c ≤ q := hop_w.2
          obtain ⟨⟨U2, hU2, hB1⟩, hlll⟩ := h1
          obtain ⟨hU1', hcomm⟩ := isWindowUnimodular_conj_right hU hU2 hcq
          have hB1' : B1 = (B * U2) * ((U2.det • U2.adjugate) * U * U2) := by
            rw [hB1, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
          have h1' : OpSpec N R (.lll a c) B (B * U2) := by
            refine ⟨⟨U2, hU2, rfl⟩, fun i j hai hij hjc hi hj => ?_⟩
            have h := hlll i j hai hij hjc hi hj
            rw [hB1', gsNormSq_mul_window_eq_of_lt hU1' hi (by omega),
                gsNormSq_mul_window_eq_of_lt hU1' hj (by omega)] at h
            exact h
          rw [hB1'] at h2
          obtain ⟨B_mid, U', hU', hB', hrest⟩ :=
            execOps_commute_window_right rest hU1' hrest_w h2
          exact ⟨B_mid, U', hU', hB', ExecOps.cons h1' hrest⟩
        | primalSvp a c =>
          have hac : a < c := hop_w.1
          have hcq : c ≤ q := hop_w.2
          obtain ⟨ha, h1N, hc, ⟨U2, hU2, hB1⟩, hdet⟩ := h1
          obtain ⟨hU1', hcomm⟩ := isWindowUnimodular_conj_right hU hU2 hcq
          have hB1' : B1 = (B * U2) * ((U2.det • U2.adjugate) * U * U2) := by
            rw [hB1, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
          have h1' : OpSpec N R (.primalSvp a c) B (B * U2) := by
            refine ⟨ha, h1N, hc, ⟨U2, hU2, rfl⟩, ?_⟩
            rw [hB1', windowDet_mul_window_eq_of_le hU1' ha h1N (by omega) (by omega),
                windowDet_mul_window_eq_of_le hU ha hc (by omega) hcq] at hdet
            exact hdet
          rw [hB1'] at h2
          obtain ⟨B_mid, U', hU', hB', hrest⟩ :=
            execOps_commute_window_right rest hU1' hrest_w h2
          exact ⟨B_mid, U', hU', hB', ExecOps.cons h1' hrest⟩
        | dualSvp a c =>
          have hac : a < c := hop_w.1
          have hcq : c ≤ q := hop_w.2
          obtain ⟨ha, h1N, hc, ⟨U2, hU2, hB1⟩, hdet⟩ := h1
          obtain ⟨hU1', hcomm⟩ := isWindowUnimodular_conj_right hU hU2 hcq
          have hB1' : B1 = (B * U2) * ((U2.det • U2.adjugate) * U * U2) := by
            rw [hB1, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
          have h1' : OpSpec N R (.dualSvp a c) B (B * U2) := by
            refine ⟨ha, h1N, hc, ⟨U2, hU2, rfl⟩, ?_⟩
            rw [hB1', windowDet_mul_window_eq_of_le hU1' ha h1N (by omega) (by omega),
                windowDet_mul_window_eq_of_le hU ha hc (by omega) hcq] at hdet
            exact hdet
          rw [hB1'] at h2
          obtain ⟨B_mid, U', hU', hB', hrest⟩ :=
            execOps_commute_window_right rest hU1' hrest_w h2
          exact ⟨B_mid, U', hU', hB', ExecOps.cons h1' hrest⟩

/-- Check that `expanded` equals `dedup` with only redundant `.lll a' c'` operations omitted
inside an active LLL-reduced window `[a, c)`, or an extra disjoint cleanup `.lll q c_hi`
inserted immediately before a `[0, q)`-prefix ending in `.lll a_t c_t` (`a_t ≤ q ∧ c_hi ≤ c_t`). -/
def isRedundantExpand : Option (ℕ × ℕ) → List AepsOp → List AepsOp → Bool
  | _, [], [] => true
  | some (a, c), .lll a' c' :: es, ds =>
      if a ≤ a' && c' ≤ c then
        isRedundantExpand (some (a, c)) es ds
      else
        match ds with
        | .lll a'' c'' :: ds' => a' == a'' && c' == c'' && isRedundantExpand (some (a', c')) es ds'
        | _ => false
  | none, .lll a' c' :: es, .lll a'' c'' :: ds' =>
      if a' == a'' && c' == c'' then
        isRedundantExpand (some (a', c')) es ds'
      else if a' ≤ a'' && c'' ≤ c' then
        match ds' with
        | .lll a3 c3 :: ds3 => a' == a3 && c' == c3 && isRedundantExpand none (.lll a' c' :: es) (.lll a3 c3 :: ds3)
        | _ => false
      else if a' == 0 && c' == a'' then
        match splitAtCleanup a'' c'' ds' with
        | some _ => isRedundantExpand none (.lll a' c' :: es) ds'
        | none => false
      else false
  | _, .primalSvp a c :: es, .primalSvp a' c' :: ds' =>
      a == a' && c == c' && isRedundantExpand none es ds'
  | _, .dualSvp a c :: es, .dualSvp a' c' :: ds' =>
      a == a' && c == c' && isRedundantExpand none es ds'
  | _, _, _ => false
termination_by _ es ds => es.length + ds.length
decreasing_by all_goals (simp_wf; try omega)

/-- Soundness of redundant-LLL elimination (plus disjoint cleanup-LLL commutation):
if `isRedundantExpand st expanded dedup = true` and `B` satisfies LLL on `st`, then
`ExecOps N R dedup B B'` implies `ExecOps N R expanded B B'`. -/
theorem execOps_expand_lll {N : ℕ} {R : ℕ → ℝ} :
    ∀ (st : Option (ℕ × ℕ)) (expanded dedup : List AepsOp)
      {B B' : Matrix (Fin N) (Fin N) ℤ},
      isRedundantExpand st expanded dedup = true →
      (match st with
       | none => True
       | some (a, c) => ∀ i j, a ≤ i → i < j → j < c →
           ∀ (hi : i < N) (hj : j < N),
             (gsNormSq B ⟨i, hi⟩ : ℝ) ≤ (50 / 37 : ℝ) ^ (j - i) * (gsNormSq B ⟨j, hj⟩ : ℝ)) →
      ExecOps N R dedup B B' →
      ExecOps N R expanded B B' := by
  intro st expanded dedup B B' hok hlll hexec
  induction hlen : expanded.length + dedup.length using Nat.strong_induction_on
      generalizing st expanded dedup B B' with
  | ind n ih =>
    cases expanded with
    | nil =>
      cases dedup with
      | nil => exact hexec
      | cons d ds' => unfold isRedundantExpand at hok; simp at hok
    | cons e es =>
      cases e with
      | lll a' c' =>
        cases st with
        | some ac =>
          rcases ac with ⟨a, c⟩
          unfold isRedundantExpand at hok
          by_cases hsub : a ≤ a' ∧ c' ≤ c
          · have hb : (decide (a ≤ a') && decide (c' ≤ c)) = true := by simp [hsub]
            rw [if_pos hb] at hok
            exact ExecOps.cons (opSpec_lll_of_subwindow hsub.1 hsub.2 hlll)
              (ih (es.length + dedup.length) (by simp at hlen; omega) (some (a, c)) es dedup hok hlll hexec rfl)
          · have hb : (decide (a ≤ a') && decide (c' ≤ c)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            rw [hb, if_neg (by decide)] at hok
            cases dedup with
            | nil => simp at hok
            | cons d ds' =>
              cases d with
              | lll a'' c'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                obtain ⟨⟨rfl, rfl⟩, hok'⟩ := hok
                cases hexec with
                | cons h1 h2 =>
                  exact ExecOps.cons h1
                    (ih (es.length + ds'.length) (by simp at hlen; omega) (some (a', c')) es ds' hok' h1.2 h2 rfl)
              | primalSvp _ _ => simp at hok
              | dualSvp _ _ => simp at hok
        | none =>
          cases dedup with
          | nil => unfold isRedundantExpand at hok; simp at hok
          | cons d ds' =>
            cases d with
            | lll a'' c'' =>
              unfold isRedundantExpand at hok
              by_cases heq : a' = a'' ∧ c' = c''
              · obtain ⟨rfl, rfl⟩ := heq
                have hb : ((a' == a') && (c' == c')) = true := by simp
                rw [if_pos hb] at hok
                cases hexec with
                | cons h1 h2 =>
                  exact ExecOps.cons h1
                    (ih (es.length + ds'.length) (by simp at hlen; omega) (some (a', c')) es ds' hok h1.2 h2 rfl)
              · have hb : ((a' == a'') && (c' == c'')) = false := by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
                rw [hb, if_neg (by decide)] at hok
                by_cases hpre : a' ≤ a'' ∧ c'' ≤ c'
                · have hb_pre : (decide (a' ≤ a'') && decide (c'' ≤ c')) = true := by simp [hpre]
                  rw [if_pos hb_pre] at hok
                  cases ds' with
                  | nil => simp at hok
                  | cons d3 ds'' =>
                    cases d3 with
                    | lll a3 c3 =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hok
                      obtain ⟨⟨rfl, rfl⟩, hok'⟩ := hok
                      cases hexec with
                      | cons h1 hrest =>
                        cases hrest with
                        | cons h2 h3 =>
                          obtain ⟨⟨U1, hU1, rfl⟩, _⟩ := h1
                          obtain ⟨⟨U2, hU2, hB2⟩, hlll2⟩ := h2
                          have h12 : OpSpec N R (.lll a' c') B _ :=
                            ⟨⟨U1 * U2, (hU1.mono hpre.1 hpre.2).mul hU2, by rw [hB2, Matrix.mul_assoc]⟩, hlll2⟩
                          exact ih ((.lll a' c' :: es).length + (.lll a' c' :: ds'').length)
                            (by simp at hlen ⊢; omega) none (.lll a' c' :: es) (.lll a' c' :: ds'')
                            hok' trivial (ExecOps.cons h12 h3) rfl
                    | primalSvp _ _ => simp at hok
                    | dualSvp _ _ => simp at hok
                · have hb_pre : (decide (a' ≤ a'') && decide (c'' ≤ c')) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                  rw [hb_pre, if_neg (by decide)] at hok
                  by_cases hcln : a' = 0 ∧ c' = a''
                  · obtain ⟨rfl, rfl⟩ := hcln
                    have hb2 : ((0 == 0) && (c' == c')) = true := by simp
                    rw [if_pos hb2] at hok
                    cases hsp : splitAtCleanup c' c'' ds' with
                    | none => rw [hsp] at hok; simp at hok
                    | some res =>
                      rcases res with ⟨mid, at_, ct_, tail⟩
                      rw [hsp] at hok
                      obtain ⟨hds', hat, hct, hmid_w⟩ := splitAtCleanup_spec hsp
                      cases hexec with
                      | cons h1 h2 =>
                        obtain ⟨⟨U1, hU1, rfl⟩, _⟩ := h1
                        rw [hds'] at h2
                        obtain ⟨B2, hmid_exec, htail_exec⟩ := execOps_append_elim mid (.lll at_ ct_ :: tail) h2
                        obtain ⟨B_mid, U', hU', rfl, hmid'⟩ :=
                          execOps_commute_window_right mid hU1 hmid_w hmid_exec
                        cases htail_exec with
                        | cons ht1 ht2 =>
                          obtain ⟨⟨U3, hU3, hB3⟩, ht_lll⟩ := ht1
                          have ht1' : OpSpec N R (.lll at_ ct_) B_mid _ :=
                            ⟨⟨U' * U3, (hU'.mono hat hct).mul hU3, by rw [hB3, Matrix.mul_assoc]⟩, ht_lll⟩
                          have hds'_exec : ExecOps N R ds' B B' := by
                            rw [hds']
                            exact ExecOps.append hmid' (ExecOps.cons ht1' ht2)
                          exact ih ((.lll 0 c' :: es).length + ds'.length)
                            (by simp at hlen ⊢; omega) none (.lll 0 c' :: es) ds' hok trivial hds'_exec rfl
                  · have hb2 : ((a' == 0) && (c' == a'')) = false := by
                      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
                    rw [hb2, if_neg (by decide)] at hok; simp at hok
            | primalSvp _ _ => unfold isRedundantExpand at hok; simp at hok
            | dualSvp _ _ => unfold isRedundantExpand at hok; simp at hok
      | primalSvp a c =>
        cases dedup with
        | nil => unfold isRedundantExpand at hok; simp at hok
        | cons d ds' =>
          cases d with
          | primalSvp a' c' =>
            unfold isRedundantExpand at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨⟨rfl, rfl⟩, hok'⟩ := hok
            cases hexec with
            | cons h1 h2 =>
              exact ExecOps.cons h1
                (ih (es.length + ds'.length) (by simp at hlen; omega) none es ds' hok' trivial h2 rfl)
          | lll _ _ => unfold isRedundantExpand at hok; simp at hok
          | dualSvp _ _ => unfold isRedundantExpand at hok; simp at hok
      | dualSvp a c =>
        cases dedup with
        | nil => unfold isRedundantExpand at hok; simp at hok
        | cons d ds' =>
          cases d with
          | dualSvp a' c' =>
            unfold isRedundantExpand at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨⟨rfl, rfl⟩, hok'⟩ := hok
            cases hexec with
            | cons h1 h2 =>
              exact ExecOps.cons h1
                (ih (es.length + ds'.length) (by simp at hlen; omega) none es ds' hok' trivial h2 rfl)
          | lll _ _ => unfold isRedundantExpand at hok; simp at hok
          | primalSvp _ _ => unfold isRedundantExpand at hok; simp at hok

/-- Exact flat opcode list for `k = 29` (`6` ops, matching `dim33_schedules_final.json`). -/
def ops29 : List AepsOp :=
  [ .lll 0 29, .primalSvp 14 29, .lll 15 29, .primalSvp 15 29,
    .lll 0 16, .primalSvp 0 16 ]

/-- Low-gap flat opcode list for `k = 30` (`10` ops). -/
def ops30 : List AepsOp :=
  [ .lll 0 30, .primalSvp 12 28, .lll 13 28, .primalSvp 13 28,
    .lll 14 28, .primalSvp 14 28, .lll 15 28, .primalSvp 15 28,
    .lll 0 16, .primalSvp 0 16 ]

/-- Low-gap flat opcode list for `k = 31` (`17` ops, with 1 pre-cleanup `.lll 13 25`). -/
def ops31 : List AepsOp :=
  [ .lll 0 31, .primalSvp 9 25, .lll 10 25, .primalSvp 10 25,
    .lll 11 25, .primalSvp 11 25, .lll 12 25, .primalSvp 12 25,
    .lll 13 25, .lll 13 31, .primalSvp 13 29, .lll 14 29, .primalSvp 14 29,
    .lll 15 29, .primalSvp 15 29, .lll 0 16, .primalSvp 0 16 ]

/-- Low-gap flat opcode list for `k = 32` (`28` ops, with pre-cleanup `.lll 8 20` and `.lll 12 24`). -/
def ops32 : List AepsOp :=
  [ .lll 0 32, .primalSvp 4 20, .lll 5 20, .primalSvp 5 20,
    .lll 6 20, .primalSvp 6 20, .lll 7 20, .primalSvp 7 20,
    .lll 8 20, .lll 8 24, .primalSvp 8 24, .lll 9 24, .primalSvp 9 24,
    .lll 10 24, .primalSvp 10 24, .lll 11 24, .primalSvp 11 24,
    .lll 12 24, .lll 12 32, .primalSvp 12 28, .lll 13 28, .primalSvp 13 28,
    .lll 14 28, .primalSvp 14 28, .lll 15 28, .primalSvp 15 28,
    .lll 0 16, .primalSvp 0 16 ]

/-- Low-gap primal-only flat opcode list for `k = 33` (`56` ops, with pre-cleanup LLLs). -/
def ops33 : List AepsOp :=
  [ .lll 0 33, .primalSvp 13 29, .lll 14 29, .primalSvp 14 29,
    .lll 15 29, .primalSvp 15 29, .lll 16 29, .primalSvp 16 29,
    .lll 17 29, .primalSvp 17 29, .lll 18 29, .primalSvp 18 29,
    .lll 19 29, .primalSvp 19 29, .lll 20 29, .primalSvp 20 29,
    .lll 21 29, .primalSvp 21 29, .lll 22 29, .lll 0 22,
    .primalSvp 0 16, .lll 1 16, .primalSvp 1 16, .lll 2 16,
    .primalSvp 2 16, .lll 3 16, .lll 3 19, .primalSvp 3 19,
    .lll 4 19, .primalSvp 4 19, .lll 5 19, .primalSvp 5 19,
    .lll 6 19, .lll 6 22, .primalSvp 6 22, .lll 7 22,
    .primalSvp 7 22, .lll 8 22, .primalSvp 8 22, .lll 9 22,
    .primalSvp 9 22, .lll 10 22, .primalSvp 10 22, .lll 11 22,
    .primalSvp 11 22, .lll 12 22, .lll 12 29, .primalSvp 12 28,
    .lll 13 28, .primalSvp 13 28, .lll 14 28, .primalSvp 14 28,
    .lll 15 28, .primalSvp 15 28, .lll 0 16, .primalSvp 0 16 ]

theorem ops29_matches_compile :
    isRedundantExpand none (compile false 0 29 tree29) ops29 = true := by decide +kernel

theorem ops30_matches_compile :
    isRedundantExpand none (compile false 0 30 tree30) ops30 = true := by decide +kernel

theorem ops31_matches_compile :
    isRedundantExpand none (compile false 0 31 tree31) ops31 = true := by decide +kernel

theorem ops32_matches_compile :
    isRedundantExpand none (compile false 0 32 tree32) ops32 = true := by decide +kernel

theorem ops33_matches_compile :
    isRedundantExpand none (compile false 0 33 tree33) ops33 = true := by decide +kernel

/-! ## 4. Loss Bound `gamma hermiteR (dim33Tree k) ≤ 459 / 100` for `2 ≤ k ≤ 28` -/

/-- Helper: `x ^ ((p : ℝ) / (q : ℝ)) ≤ b` from `x ^ p ≤ b ^ q`. -/
theorem rpow_div_le_of_pow_le {x b : ℝ} {p q : ℕ}
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hq : 0 < q) (h : x ^ p ≤ b ^ q) :
    x ^ ((p : ℝ) / (q : ℝ)) ≤ b := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have htake := Real.rpow_le_rpow (pow_nonneg hx p) h (inv_nonneg.mpr hqR.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast, ← Real.rpow_mul hb,
      mul_inv_cancel₀ hqR.ne', Real.rpow_one] at htake
  simpa only [div_eq_mul_inv] using htake

theorem gamma_treeSmall_le_459 {k : ℕ} (hk1 : 1 ≤ k) (hk28 : k ≤ 28) :
    gamma hermiteR (treeSmall k) ≤ (459 : ℝ) / 100 := by
  unfold treeSmall
  split_ifs with h
  · simp only [gamma, hermiteR]
    have hQ : hermiteBound16 k ≤ 459 / 100 := by
      interval_cases k <;> norm_num [hermiteBound16]
    have hR := Rat.cast_le (K := ℝ).mpr hQ
    push_cast at hR
    exact hR
  · simp only [gamma, hermiteR, hermiteBound16]
    have hpow : ((50 : ℝ) / 37) ^ (((k - 16 : ℕ) : ℝ) / 4) ≤ ((50 : ℝ) / 37) ^ (3 : ℕ) := by
      have hle : ((k - 16 : ℕ) : ℝ) / 4 ≤ (3 : ℝ) := by
        have : k - 16 ≤ 12 := by omega
        have : ((k - 16 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast this
        linarith
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    push_cast
    calc ((50 : ℝ) / 37) ^ (((k - 16 : ℕ) : ℝ) / 4) * ((1761 : ℝ) / 1000)
        ≤ ((50 : ℝ) / 37) ^ (3 : ℕ) * ((1761 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hpow (by norm_num)
      _ ≤ (459 : ℝ) / 100 := by norm_num

/-- End-to-end bridge from executing a deduplicated schedule list `ops` matching `dim33Tree k`
to `HermiteSVP.HermiteShortVector a b B (fun i => B' i 0)`. -/
theorem hermiteShortVector_of_dedup_ops {N a b bout : ℕ}
    (t : AepsTree) (ops : List AepsOp) (hdim : t.dim = N) (hrank : t.rank = 1) (hwf : t.WF)
    (hok : isRedundantExpand none (compile false 0 N t) ops = true)
    {B B' : Matrix (Fin N) (Fin N) ℤ} (hfr : FullRank B) (hfit : EntriesFit bout B')
    (hexec : ExecOps N hermiteR ops B B')
    (hγ : gamma hermiteR t ≤ (a : ℝ) / (b : ℝ)) :
    HermiteSVP.HermiteShortVector a b B (fun i => B' i ⟨0, by
      cases t <;> dsimp [AepsTree.WF, AepsTree.dim] at hwf hdim <;> omega⟩) :=
  hermiteShortVector_of_compile hermiteR_pos t hdim hrank hwf hfr hfit
    (execOps_expand_lll none (compile false 0 N t) ops hok trivial hexec) hγ

/-! ## 5. Blichfeldt Bridge for `1 ≤ d ≤ 15` and Unified `hermiteWindow_of_dim` (`1 ≤ d ≤ 16`) -/

/-- Exact Blichfeldt (1914) squared Hermite bound for every `1 ≤ d ≤ 15`. -/
theorem blichfeldt_le_hermiteBound16 {d : ℕ} (hd1 : 1 ≤ d) (hd15 : d ≤ 15) :
    (2 / Real.pi) * (Real.Gamma ((d : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (d : ℝ)) ≤
      (hermiteR d) ^ 2 := by
  have hpi6 : (3.141592 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hdp : (2 / Real.pi) ≤ 2 / 3.141592 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi6.le
  have hsqrt_pi_le : Real.sqrt Real.pi ≤ 1.77246 := by
    have : Real.pi ≤ 1.77246 ^ 2 := by
      have := Real.pi_lt_d6; norm_num at this ⊢; linarith
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, this⟩
  have hG_half : ∀ m : ℕ, Real.Gamma ((m : ℝ) + 1 / 2) =
      (∏ i ∈ Finset.range m, ((i : ℝ) + 1 / 2)) * Real.sqrt Real.pi := by
    intro m; induction m with
    | zero => rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]; simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ,
          show (m : ℝ) + 1 + 1 / 2 = ((m : ℝ) + 1 / 2) + 1 by ring,
          Real.Gamma_add_one (by positivity), ih]
      ring
  have hG_nat : ∀ m : ℕ, Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial
  have hrpow_odd : ∀ (g C : ℝ), 0 ≤ g → 0 ≤ C → g ≤ C ^ d →
      g ^ ((2 : ℝ) / (d : ℝ)) ≤ C ^ 2 := by
    intro g C hg hC hle
    have hpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have h1 : g ^ ((2 : ℝ) / (d : ℝ)) ≤ (C ^ d) ^ ((2 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow hg hle (by positivity)
    rw [← Real.rpow_natCast C d, ← Real.rpow_mul hC,
        show (d : ℝ) * ((2 : ℝ) / (d : ℝ)) = (2 : ℕ) by field_simp; norm_num,
        Real.rpow_natCast] at h1
    exact h1
  have hrpow_even : ∀ (q : ℕ), 2 * q = d → ∀ (g C : ℝ), 0 ≤ g → 0 ≤ C → g ≤ C ^ q →
      g ^ ((2 : ℝ) / (d : ℝ)) ≤ C := by
    intro q hq g C hg hC hle
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have h1 : g ^ ((2 : ℝ) / (d : ℝ)) ≤ (C ^ q) ^ ((2 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow hg hle (by positivity)
    have hd_eq : (d : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq.symm
    rw [← Real.rpow_natCast C q, ← Real.rpow_mul hC,
        show (q : ℝ) * ((2 : ℝ) / (d : ℝ)) = 1 by rw [hd_eq]; field_simp,
        Real.rpow_one] at h1
    exact h1
  simp only [hermiteR]
  interval_cases d
  · have hG : Real.Gamma (((1 : ℕ) : ℝ) / 2 + 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((1 : ℕ) : ℝ) / 2 + 2 = (2 : ℕ) + 1 / 2 by norm_num, hG_half 2]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have hC := hrpow_odd ((3 / 4 : ℝ) * Real.sqrt Real.pi) 1.329345 (by positivity) (by norm_num)
      ((mul_le_mul_of_nonneg_left hsqrt_pi_le (by norm_num)).trans (by norm_num))
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 1.329345 ^ 2 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 1 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((2 : ℕ) : ℝ) / 2 + 2) = 2 := by
      rw [show ((2 : ℕ) : ℝ) / 2 + 2 = (2 : ℕ) + 1 by norm_num, hG_nat 2]; norm_num
    rw [hG]
    have hC := hrpow_even 1 (by decide) 2 2.0 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 2.0 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 2 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((3 : ℕ) : ℝ) / 2 + 2) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((3 : ℕ) : ℝ) / 2 + 2 = (3 : ℕ) + 1 / 2 by norm_num, hG_half 3]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have hC := hrpow_odd ((15 / 8 : ℝ) * Real.sqrt Real.pi) 1.492311 (by positivity) (by norm_num)
      ((mul_le_mul_of_nonneg_left hsqrt_pi_le (by norm_num)).trans (by norm_num))
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 1.492311 ^ 2 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 3 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 2) = 6 := by
      rw [show ((4 : ℕ) : ℝ) / 2 + 2 = (3 : ℕ) + 1 by norm_num, hG_nat 3]; norm_num
    rw [hG]
    have hC := hrpow_even 2 (by decide) 6 2.44949 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 2.44949 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 4 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((5 : ℕ) : ℝ) / 2 + 2) = (105 / 16 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((5 : ℕ) : ℝ) / 2 + 2 = (4 : ℕ) + 1 / 2 by norm_num, hG_half 4]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have hC := hrpow_odd ((105 / 16 : ℝ) * Real.sqrt Real.pi) 1.633538 (by positivity) (by norm_num)
      ((mul_le_mul_of_nonneg_left hsqrt_pi_le (by norm_num)).trans (by norm_num))
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 1.633538 ^ 2 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 5 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((6 : ℕ) : ℝ) / 2 + 2) = 24 := by
      rw [show ((6 : ℕ) : ℝ) / 2 + 2 = (4 : ℕ) + 1 by norm_num, hG_nat 4]; norm_num
    rw [hG]
    have hC := hrpow_even 3 (by decide) 24 2.8845 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 2.8845 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 6 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((7 : ℕ) : ℝ) / 2 + 2) = (945 / 32 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((7 : ℕ) : ℝ) / 2 + 2 = (5 : ℕ) + 1 / 2 by norm_num, hG_half 5]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have hC := hrpow_odd ((945 / 32 : ℝ) * Real.sqrt Real.pi) 1.760157 (by positivity) (by norm_num)
      ((mul_le_mul_of_nonneg_left hsqrt_pi_le (by norm_num)).trans (by norm_num))
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 1.760157 ^ 2 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 7 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((8 : ℕ) : ℝ) / 2 + 2) = 120 := by
      rw [show ((8 : ℕ) : ℝ) / 2 + 2 = (5 : ℕ) + 1 by norm_num, hG_nat 5]; norm_num
    rw [hG]
    have hC := hrpow_even 4 (by decide) 120 3.309751 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 3.309751 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 8 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((9 : ℕ) : ℝ) / 2 + 2) = (10395 / 64 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((9 : ℕ) : ℝ) / 2 + 2 = (6 : ℕ) + 1 / 2 by norm_num, hG_half 6]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have hC := hrpow_odd ((10395 / 64 : ℝ) * Real.sqrt Real.pi) 1.876061 (by positivity) (by norm_num)
      ((mul_le_mul_of_nonneg_left hsqrt_pi_le (by norm_num)).trans (by norm_num))
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 1.876061 ^ 2 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 9 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((10 : ℕ) : ℝ) / 2 + 2) = 720 := by
      rw [show ((10 : ℕ) : ℝ) / 2 + 2 = (6 : ℕ) + 1 by norm_num, hG_nat 6]; norm_num
    rw [hG]
    have hC := hrpow_even 5 (by decide) 720 3.72792 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 3.72792 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 10 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((11 : ℕ) : ℝ) / 2 + 2) = (135135 / 128 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((11 : ℕ) : ℝ) / 2 + 2 = (7 : ℕ) + 1 / 2 by norm_num, hG_half 7]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have hC := hrpow_odd ((135135 / 128 : ℝ) * Real.sqrt Real.pi) 1.983658 (by positivity) (by norm_num)
      ((mul_le_mul_of_nonneg_left hsqrt_pi_le (by norm_num)).trans (by norm_num))
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 1.983658 ^ 2 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 11 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((12 : ℕ) : ℝ) / 2 + 2) = 5040 := by
      rw [show ((12 : ℕ) : ℝ) / 2 + 2 = (7 : ℕ) + 1 by norm_num, hG_nat 7]; norm_num
    rw [hG]
    have hC := hrpow_even 6 (by decide) 5040 4.140681 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 4.140681 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 12 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((13 : ℕ) : ℝ) / 2 + 2) = (2027025 / 256 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((13 : ℕ) : ℝ) / 2 + 2 = (8 : ℕ) + 1 / 2 by norm_num, hG_half 8]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have hC := hrpow_odd ((2027025 / 256 : ℝ) * Real.sqrt Real.pi) 2.084564 (by positivity) (by norm_num)
      ((mul_le_mul_of_nonneg_left hsqrt_pi_le (by norm_num)).trans (by norm_num))
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 2.084564 ^ 2 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 13 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((14 : ℕ) : ℝ) / 2 + 2) = 40320 := by
      rw [show ((14 : ℕ) : ℝ) / 2 + 2 = (8 : ℕ) + 1 by norm_num, hG_nat 8]; norm_num
    rw [hG]
    have hC := hrpow_even 7 (by decide) 40320 4.549164 (by norm_num) (by norm_num) (by norm_num)
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 4.549164 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 14 : ℝ) ^ 2 := by norm_num [hermiteBound16]
  · have hG : Real.Gamma (((15 : ℕ) : ℝ) / 2 + 2) = (34459425 / 512 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((15 : ℕ) : ℝ) / 2 + 2 = (9 : ℕ) + 1 / 2 by norm_num, hG_half 9]
      norm_num [Finset.prod_range_succ]
    rw [hG]
    have hC := hrpow_odd ((34459425 / 512 : ℝ) * Real.sqrt Real.pi) 2.179923 (by positivity) (by norm_num)
      ((mul_le_mul_of_nonneg_left hsqrt_pi_le (by norm_num)).trans (by norm_num))
    calc (2 / Real.pi) * _ ≤ (2 / 3.141592) * 2.179923 ^ 2 :=
          mul_le_mul hdp hC (by positivity) (by norm_num)
      _ ≤ (hermiteBound16 15 : ℝ) ^ 2 := by norm_num [hermiteBound16]

/-- Blichfeldt (1914) discharges `DualBlockNorm.HermiteWindow a (a + d) (hermiteR d)`
for every `1 ≤ d ≤ 15` (same lower-triangular Cholesky construction as `hermiteWindow_of_cohnElkies`). -/
theorem hermiteWindow_of_blichfeldt {a d : ℕ} (hd1 : 1 ≤ d) (hd15 : d ≤ 15) :
    HermiteWindow a (a + d) (hermiteR d) := by
  intro ω T hω hT
  have hsub : a + d - a = d := by omega
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j s =>
    if s.val ≤ j.val then Real.sqrt (ω (a + j.val) : ℝ) * (T (a + s.val) (a + j.val) : ℝ) else 0
  have hM_low : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    simp only [M, Matrix.of_apply, if_neg (not_le.mpr hij')]
  have hM_diag : ∀ j : Fin d, M j j = Real.sqrt (ω (a + j.val) : ℝ) := by
    intro j
    have hjmem : a + j.val ∈ Finset.Ico a (a + d) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    simp only [M, Matrix.of_apply, le_refl, if_true, hT (a + j.val) hjmem, Rat.cast_one, mul_one]
  have hM_det : M.det = ∏ j : Fin d, Real.sqrt (ω (a + j.val) : ℝ) := by
    rw [Matrix.det_of_isLowerTriangular M hM_low]
    exact Finset.prod_congr rfl fun j _ => hM_diag j
  have hω_pos : ∀ j : Fin d, (0 : ℝ) < (ω (a + j.val) : ℝ) := fun j => by
    have hjmem : a + j.val ∈ Finset.Ico a (a + d) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact_mod_cast hω (a + j.val) hjmem
  have hM_det_pos : 0 < M.det := by
    rw [hM_det]
    exact Finset.prod_pos fun j _ => Real.sqrt_pos.mpr (hω_pos j)
  obtain ⟨cv, hcv_ne, hcv_le⟩ :=
    HermiteSVP.Blichfeldt.blichfeldt_svp_sq hd1 M hM_det_pos.ne'
  let y : ℕ → ℤ := fun t => if h : a ≤ t ∧ t < a + d then cv ⟨t - a, by omega⟩ else 0
  have hy_ne : ∃ t ∈ Finset.Ico a (a + d), y t ≠ 0 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hcv_ne
    refine ⟨a + s.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hcond : a ≤ a + s.val ∧ a + s.val < a + d := ⟨by omega, by omega⟩
    have hsub' : (⟨a + s.val - a, by omega⟩ : Fin d) = s := Fin.ext (Nat.add_sub_cancel_left a s.val)
    simp only [y, dif_pos hcond, hsub']
    exact hs
  refine ⟨y, hy_ne, ?_⟩
  have hprod_eq : |M.det| ^ 2 = ∏ j ∈ Finset.Ico a (a + d), (ω j : ℝ) := by
    rw [abs_of_pos hM_det_pos, hM_det, ← Finset.prod_pow]
    have hsq : ∏ j : Fin d, Real.sqrt (ω (a + j.val) : ℝ) ^ 2 =
        ∏ j : Fin d, (ω (a + j.val) : ℝ) :=
      Finset.prod_congr rfl fun j _ => Real.sq_sqrt (hω_pos j).le
    rw [hsq, Fin.prod_univ_eq_prod_range (fun j => (ω (a + j) : ℝ)) d]
    rw [Finset.prod_Ico_eq_prod_range (fun j => (ω j : ℝ)) a (a + d), hsub]
  have hdet_rpow : |M.det| ^ ((2 : ℝ) / (d : ℝ)) =
      (∏ j ∈ Finset.Ico a (a + d), (ω j : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
    have heq : (2 : ℝ) / (d : ℝ) = (2 : ℝ) * ((1 : ℝ) / (d : ℝ)) := by ring
    rw [heq, Real.rpow_mul (abs_nonneg _), Real.rpow_two, hprod_eq]
  have hnorm_eq : (∑ i : Fin d, (M.mulVec (fun j => (cv j : ℝ)) i) ^ 2) =
      ∑ j ∈ Finset.Ico a (a + d),
        (ω j : ℝ) * (∑ s ∈ Finset.Ico a (j + 1), (T s j : ℝ) * (y s : ℝ)) ^ 2 := by
    rw [Finset.sum_Ico_eq_sum_range (fun j =>
          (ω j : ℝ) * (∑ s ∈ Finset.Ico a (j + 1), (T s j : ℝ) * (y s : ℝ)) ^ 2) a (a + d),
        hsub,
        ← Fin.sum_univ_eq_sum_range (fun j =>
          (ω (a + j) : ℝ) * (∑ s ∈ Finset.Ico a (a + j + 1), (T s (a + j) : ℝ) * (y s : ℝ)) ^ 2) d]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∑ s : Fin d, M j s * (cv s : ℝ) =
        Real.sqrt (ω (a + j.val) : ℝ) *
          ∑ s ∈ Finset.Ico a (a + j.val + 1), (T s (a + j.val) : ℝ) * (y s : ℝ) := by
      have h1 : ∑ s : Fin d, M j s * (cv s : ℝ) =
          Real.sqrt (ω (a + j.val) : ℝ) *
            ∑ s : Fin d, (if s.val ≤ j.val then (T (a + s.val) (a + j.val) : ℝ) * (cv s : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [M, Matrix.of_apply]
        by_cases hle : s.val ≤ j.val
        · rw [if_pos hle, if_pos hle]; ring
        · rw [if_neg hle, if_neg hle]; ring
      rw [h1]
      congr 1
      have h2 : ∑ s : Fin d,
            (if s.val ≤ j.val then (T (a + s.val) (a + j.val) : ℝ) * (cv s : ℝ) else 0) =
          ∑ s ∈ Finset.range d,
            (if s ≤ j.val then (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) else 0) := by
        rw [← Fin.sum_univ_eq_sum_range _ d]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hle : s.val ≤ j.val
        · have hcond : a ≤ a + s.val ∧ a + s.val < a + d := ⟨by omega, by omega⟩
          have hsub' : (⟨a + s.val - a, by omega⟩ : Fin d) = s := Fin.ext (Nat.add_sub_cancel_left a s.val)
          simp only [if_pos hle, y, dif_pos hcond, hsub']
        · simp only [if_neg hle]
      have h3 : ∑ s ∈ Finset.range d,
            (if s ≤ j.val then (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) else 0) =
          ∑ s ∈ Finset.range (j.val + 1), (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) := by
        symm
        calc ∑ s ∈ Finset.range (j.val + 1), (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ)
            = ∑ s ∈ Finset.range (j.val + 1),
                (if s ≤ j.val then (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) else 0) :=
              Finset.sum_congr rfl fun s hs => by
                rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
          _ = ∑ s ∈ Finset.range d,
                (if s ≤ j.val then (T (a + s) (a + j.val) : ℝ) * (y (a + s) : ℝ) else 0) := by
              apply Finset.sum_subset
              · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
              · intro s _ hs'; simp only [Finset.mem_range] at hs'; rw [if_neg (by omega)]
      rw [h2, h3, Finset.sum_Ico_eq_sum_range _ a (a + j.val + 1)]
      rw [show a + j.val + 1 - a = j.val + 1 by omega]
    change (∑ s : Fin d, M j s * (cv s : ℝ)) ^ 2 = _
    rw [hinner, mul_pow, Real.sq_sqrt (hω_pos j).le]
  rw [← hnorm_eq, hsub, ← hdet_rpow]
  have hb := blichfeldt_le_hermiteBound16 hd1 hd15
  have hdet_nn : 0 ≤ |M.det| ^ ((2 : ℝ) / (d : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
  exact hcv_le.trans (mul_le_mul_of_nonneg_right hb hdet_nn)

/-- Unified `HermiteWindow` discharge for EVERY `1 ≤ d ≤ 16`:
Blichfeldt (1914) for `1 ≤ d ≤ 15` and verified Cohn–Elkies `1761/1000` for `d = 16`. -/
theorem hermiteWindow_of_dim {a d : ℕ} (hd1 : 1 ≤ d) (hd16 : d ≤ 16) :
    HermiteWindow a (a + d) (hermiteR d) := by
  by_cases hd15 : d ≤ 15
  · exact hermiteWindow_of_blichfeldt hd1 hd15
  · have hd_eq : d = 16 := by omega
    subst hd_eq
    simpa [hermiteR, hermiteBound16] using hermiteWindow_dim16 a

/-! ## 6. Verified Rational Certificates for `gamma hermiteR tree{29..33} ≤ 459 / 100` -/

/-- Numerator (over `10000`) of `hermiteBound16 d` for fast pure-`Nat` certificate checking. -/
def hermiteNum : ℕ → ℕ
  | 1 => 10607 | 2 => 11284 | 3 => 11907 | 4 => 12488
  | 5 => 13034 | 6 => 13552 | 7 => 14045 | 8 => 14516
  | 9 => 14969 | 10 => 15406 | 11 => 15828 | 12 => 16236
  | 13 => 16633 | 14 => 17018 | 15 => 17394 | 16 => 17610
  | _ => 20000

theorem hermiteR_le_hermiteNum_div (d : ℕ) : hermiteR d ≤ (hermiteNum d : ℝ) / 10000 := by
  unfold hermiteR
  match d with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    norm_num [hermiteBound16, hermiteNum]
  | 0 => norm_num [hermiteBound16, hermiteNum]
  | n + 17 => norm_num [hermiteBound16, hermiteNum]

/-- Fast binary exponentiation in `Nat` for kernel reduction. -/
def natPow (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 =>
    let half := natPow b ((e + 1) / 2)
    if (e + 1) % 2 = 0 then half * half else b * half * half
termination_by e => e

theorem natPow_eq (b : ℕ) : ∀ e : ℕ, natPow b e = b ^ e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    cases e with
    | zero => simp [natPow]
    | succ e' =>
      rw [natPow]
      have hlt : (e' + 1) / 2 < e' + 1 := Nat.div_lt_self (Nat.succ_pos e') (by decide)
      rw [ih _ hlt]
      by_cases heven : (e' + 1) % 2 = 0
      · rw [if_pos heven, ← pow_add, show (e' + 1) / 2 + (e' + 1) / 2 = e' + 1 by omega]
      · rw [if_neg heven, mul_assoc, ← pow_add, ← pow_succ',
            show (e' + 1) / 2 + (e' + 1) / 2 + 1 = e' + 1 by omega]

/-- Recursive pure-`Nat` rational upper-bound certificate mirroring `AepsTree` (`ub = p / q`). -/
inductive GammaCert : Type
  | id (n p q : ℕ)
  | lll (n r p q : ℕ)
  | svp (n p q : ℕ)
  | dual (n r p q : ℕ) (c : GammaCert)
  | left (n p r pu qu : ℕ) (c1 c2 : GammaCert)
  | right (n p r pu qu : ℕ) (c1 c2 : GammaCert)
  deriving Repr

def GammaCert.num : GammaCert → ℕ
  | .id _ p _ => p
  | .lll _ _ p _ => p
  | .svp _ p _ => p
  | .dual _ _ p _ _ => p
  | .left _ _ _ pu _ _ _ => pu
  | .right _ _ _ pu _ _ _ => pu

def GammaCert.den : GammaCert → ℕ
  | .id _ _ q => q
  | .lll _ _ _ q => q
  | .svp _ _ q => q
  | .dual _ _ _ q _ => q
  | .left _ _ _ _ qu _ _ => qu
  | .right _ _ _ _ qu _ _ => qu

def checkGammaCert : AepsTree → GammaCert → Bool
  | .id n, .id n' p q => n == n' && decide (0 < q) && decide (q ≤ p)
  | .lll n r, .lll n' r' p q =>
      n == n' && r == r' && decide (0 < q) &&
        decide (natPow 50 (n - r) * natPow q 4 ≤ natPow p 4 * natPow 37 (n - r))
  | .svp n, .svp n' p q =>
      n == n' && decide (0 < q) && decide (hermiteNum n * q ≤ p * 10000)
  | .dual n r t, .dual n' r' p q c =>
      n == n' && r == r' && decide (0 < r) && decide (0 < q) && decide (0 < c.den) &&
        decide (natPow c.num (n - r) * natPow q r ≤ natPow p r * natPow c.den (n - r)) &&
        checkGammaCert t c
  | .left n p r t1 t2, .left n' p' r' pu qu c1 c2 =>
      n == n' && p == p' && r == r' && decide (0 < qu) && decide (0 < c1.den) && decide (0 < c2.den) &&
        decide (c1.num * c2.num * qu ≤ pu * (c1.den * c2.den)) &&
        checkGammaCert t1 c1 && checkGammaCert t2 c2
  | .right n p r t1 t2, .right n' p' r' pu qu c1 c2 =>
      let e1 := p * (n - r)
      let e2 := (r - p) * (n - p)
      let eq := r * (n - p)
      n == n' && p == p' && r == r' && decide (0 < r) && decide (p < n) &&
        decide (0 < qu) && decide (0 < c1.den) && decide (0 < c2.den) &&
        decide (natPow c1.num e1 * natPow c2.num e2 * natPow qu eq ≤
                natPow pu eq * natPow c1.den e1 * natPow c2.den e2) &&
        checkGammaCert t1 c1 && checkGammaCert t2 c2
  | _, _ => false

theorem checkGammaCert_sound : ∀ (t : AepsTree) (c : GammaCert),
    checkGammaCert t c = true → gamma hermiteR t ≤ (c.num : ℝ) / (c.den : ℝ)
  | .id n, .id n' p q, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨_, hq⟩, hqp⟩ := h
      simp only [gamma, GammaCert.num, GammaCert.den]
      exact (le_div_iff₀ (by exact_mod_cast hq)).mpr (by simpa using (by exact_mod_cast hqp : (q : ℝ) ≤ (p : ℝ)))
  | .lll n r, .lll n' r' p q, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, natPow_eq] at h
      obtain ⟨⟨⟨_, _⟩, hq⟩, hineq⟩ := h
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hR : ((50 : ℝ) / 37) ^ (n - r) ≤ ((p : ℝ) / (q : ℝ)) ^ 4 := by
        rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hineq
      exact rpow_div_le_of_pow_le (by norm_num) (by positivity) (by decide) hR
  | .svp n, .svp n' p q, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨_, hq⟩, hineq⟩ := h
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hR : (hermiteNum n : ℝ) / 10000 ≤ (p : ℝ) / (q : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hqR]
        exact_mod_cast hineq
      exact (hermiteR_le_hermiteNum_div n).trans hR
  | .dual n r t, .dual n' r' p q c, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, natPow_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hr⟩, hq⟩, hcq⟩, hineq⟩, hc⟩ := h
      have ih := checkGammaCert_sound t c hc
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hcqR : (0 : ℝ) < (c.den : ℝ) := by exact_mod_cast hcq
      have hγ_nn : 0 ≤ gamma hermiteR t := gamma_nonneg (fun d => (hermiteR_pos d).le) t
      have h1 : (gamma hermiteR t) ^ (((n - r : ℕ) : ℝ) / (r : ℝ)) ≤
          ((c.num : ℝ) / (c.den : ℝ)) ^ (((n - r : ℕ) : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow hγ_nn ih (by positivity)
      have hR : ((c.num : ℝ) / (c.den : ℝ)) ^ (n - r) ≤ ((p : ℝ) / (q : ℝ)) ^ r := by
        rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hineq
      exact h1.trans (rpow_div_le_of_pow_le (by positivity) (by positivity) hr hR)
  | .left n p r t1 t2, .left n' p' r' pu qu c1 c2, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hqu⟩, hc1q⟩, hc2q⟩, hmul⟩, hc1⟩, hc2⟩ := h
      have ih1 := checkGammaCert_sound t1 c1 hc1
      have ih2 := checkGammaCert_sound t2 c2 hc2
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hγ2_nn : 0 ≤ gamma hermiteR t2 := gamma_nonneg (fun d => (hermiteR_pos d).le) t2
      have hquR : (0 : ℝ) < (qu : ℝ) := by exact_mod_cast hqu
      have hc1qR : (0 : ℝ) < (c1.den : ℝ) := by exact_mod_cast hc1q
      have hc2qR : (0 : ℝ) < (c2.den : ℝ) := by exact_mod_cast hc2q
      have h12 := mul_le_mul ih1 ih2 hγ2_nn (by positivity)
      have hR : ((c1.num : ℝ) / (c1.den : ℝ)) * ((c2.num : ℝ) / (c2.den : ℝ)) ≤ (pu : ℝ) / (qu : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hc1qR hc2qR) hquR]
        exact_mod_cast hmul
      exact h12.trans hR
  | .right n p r t1 t2, .right n' p' r' pu qu c1 c2, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, natPow_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hr⟩, hpn⟩, hqu⟩, hc1q⟩, hc2q⟩, hineq⟩, hc1⟩, hc2⟩ := h
      have ih1 := checkGammaCert_sound t1 c1 hc1
      have ih2 := checkGammaCert_sound t2 c2 hc2
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hquR : (0 : ℝ) < (qu : ℝ) := by exact_mod_cast hqu
      have hc1qR : (0 : ℝ) < (c1.den : ℝ) := by exact_mod_cast hc1q
      have hc2qR : (0 : ℝ) < (c2.den : ℝ) := by exact_mod_cast hc2q
      have hγ1_nn : 0 ≤ gamma hermiteR t1 := gamma_nonneg (fun d => (hermiteR_pos d).le) t1
      have hγ2_nn : 0 ≤ gamma hermiteR t2 := gamma_nonneg (fun d => (hermiteR_pos d).le) t2
      have h1 := Real.rpow_le_rpow hγ1_nn ih1
        (by positivity : (0 : ℝ) ≤ ((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ))
      have h2 := Real.rpow_le_rpow hγ2_nn ih2
        (by positivity : (0 : ℝ) ≤ ((r - p : ℕ) : ℝ) / (r : ℝ))
      have h12 := mul_le_mul h1 h2 (Real.rpow_nonneg hγ2_nn _) (Real.rpow_nonneg (by positivity) _)
      have hnp_pos : 0 < n - p := by omega
      have hq_pos : 0 < r * (n - p) := Nat.mul_pos hr hnp_pos
      have hq_ne : ((r * (n - p) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hpowQ : ((c1.num : ℝ) / (c1.den : ℝ)) ^ (p * (n - r)) *
            ((c2.num : ℝ) / (c2.den : ℝ)) ^ ((r - p) * (n - p)) ≤
            ((pu : ℝ) / (qu : ℝ)) ^ (r * (n - p)) := by
        rw [div_pow, div_pow, div_pow, div_mul_div_comm,
            div_le_div_iff₀ (by positivity) (by positivity)]
        have := (by exact_mod_cast hineq :
          (c1.num : ℝ) ^ (p * (n - r)) * (c2.num : ℝ) ^ ((r - p) * (n - p)) *
            (qu : ℝ) ^ (r * (n - p)) ≤
          (pu : ℝ) ^ (r * (n - p)) * (c1.den : ℝ) ^ (p * (n - r)) *
            (c2.den : ℝ) ^ ((r - p) * (n - p)))
        linarith
      have hbase : (((c1.num : ℝ) / (c1.den : ℝ)) ^ (((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ)) *
            ((c2.num : ℝ) / (c2.den : ℝ)) ^ (((r - p : ℕ) : ℝ) / (r : ℝ))) ^ (r * (n - p)) ≤
            ((pu : ℝ) / (qu : ℝ)) ^ (r * (n - p)) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have he1 : ((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ) *
            ((r * (n - p) : ℕ) : ℝ) = ((p * (n - r) : ℕ) : ℝ) := by field_simp [hq_ne]
        have he2 : ((r - p : ℕ) : ℝ) / (r : ℝ) * ((r * (n - p) : ℕ) : ℝ) =
            (((r - p) * (n - p) : ℕ) : ℝ) := by
          rw [Nat.cast_mul r (n - p), Nat.cast_mul (r - p) (n - p)]; field_simp [hr_ne]
        rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
        exact hpowQ
      have hfin := rpow_div_le_of_pow_le (p := r * (n - p)) (q := r * (n - p))
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
        (by positivity) hq_pos hbase
      rw [div_self hq_ne, Real.rpow_one] at hfin
      exact h12.trans hfin

def cert29 : GammaCert := .left 29 16 1 44263 10000 (.right 29 14 16 5027 2000 (.lll 29 14 30931 10000) (.right 15 1 2 16869 10000 (.svp 15 8697 5000) (.svp 14 8509 5000))) (.svp 16 1761 1000)
def cert30 : GammaCert := .left 30 16 1 454647 100000 (.right 30 12 16 10327 4000 (.lll 30 12 193833 50000) (.left 18 16 4 37637 20000 (.lll 18 16 14531 12500) (.right 16 1 4 80941 50000 (.svp 16 1761 1000) (.right 15 1 3 163453 100000 (.svp 15 8697 5000) (.right 14 1 2 164839 100000 (.svp 14 8509 5000) (.svp 13 16633 10000)))))) (.svp 16 1761 1000)
def cert31 : GammaCert := .left 31 16 1 457093 100000 (.right 31 9 16 64891 25000 (.lll 31 9 523873 100000) (.right 22 4 7 207183 100000 (.left 22 16 4 7947 3125 (.lll 22 16 39273 25000) (.right 16 1 4 80941 50000 (.svp 16 1761 1000) (.right 15 1 3 163453 100000 (.svp 15 8697 5000) (.right 14 1 2 164839 100000 (.svp 14 8509 5000) (.svp 13 16633 10000))))) (.left 18 16 3 6062 3125 (.lll 18 16 14531 12500) (.right 16 1 3 16687 10000 (.svp 16 1761 1000) (.right 15 1 2 84341 50000 (.svp 15 8697 5000) (.svp 14 8509 5000)))))) (.svp 16 1761 1000)
def cert32 : GammaCert := .left 32 16 1 45601 10000 (.right 32 4 16 258949 100000 (.lll 32 4 822959 100000) (.right 28 8 12 238009 100000 (.left 28 20 8 155811 50000 (.lll 28 20 22827 12500) (.right 20 4 8 170643 100000 (.left 20 16 4 218761 100000 (.lll 20 16 4223 3125) (.right 16 1 4 80941 50000 (.svp 16 1761 1000) (.right 15 1 3 163453 100000 (.svp 15 8697 5000) (.right 14 1 2 164839 100000 (.svp 14 8509 5000) (.svp 13 16633 10000))))) (.right 16 1 4 80941 50000 (.svp 16 1761 1000) (.right 15 1 3 163453 100000 (.svp 15 8697 5000) (.right 14 1 2 164839 100000 (.svp 14 8509 5000) (.svp 13 16633 10000)))))) (.left 20 16 4 218761 100000 (.lll 20 16 4223 3125) (.right 16 1 4 80941 50000 (.svp 16 1761 1000) (.right 15 1 3 163453 100000 (.svp 15 8697 5000) (.right 14 1 2 164839 100000 (.svp 14 8509 5000) (.svp 13 16633 10000))))))) (.svp 16 1761 1000)
def cert33 : GammaCert := .left 33 29 1 456341 100000 (.lll 33 29 4223 3125) (.left 29 16 1 33769 10000 (.right 29 12 16 2397 1250 (.left 29 22 12 122051 50000 (.right 29 13 22 155171 100000 (.lll 29 13 333483 100000) (.right 16 1 9 34183 25000 (.svp 16 1761 1000) (.right 15 1 8 4299 3125 (.svp 15 8697 5000) (.right 14 1 7 138399 100000 (.svp 14 8509 5000) (.right 13 1 6 69647 50000 (.svp 13 16633 10000) (.right 12 1 5 140261 100000 (.svp 12 4059 2500) (.right 11 1 4 141313 100000 (.svp 11 3957 2500) (.right 10 1 3 28493 20000 (.svp 10 7703 5000) (.right 9 1 2 71869 50000 (.svp 9 14969 10000) (.svp 8 3629 2500)))))))))) (.right 22 6 12 157311 100000 (.left 22 19 6 218503 100000 (.lll 22 19 125337 100000) (.right 19 3 6 43583 25000 (.left 19 16 3 4183 2000 (.lll 19 16 125337 100000) (.right 16 1 3 16687 10000 (.svp 16 1761 1000) (.right 15 1 2 84341 50000 (.svp 15 8697 5000) (.svp 14 8509 5000)))) (.right 16 1 3 16687 10000 (.svp 16 1761 1000) (.right 15 1 2 84341 50000 (.svp 15 8697 5000) (.svp 14 8509 5000))))) (.right 16 1 6 37957 25000 (.svp 16 1761 1000) (.right 15 1 5 153057 100000 (.svp 15 8697 5000) (.right 14 1 4 154219 100000 (.svp 14 8509 5000) (.right 13 1 3 38867 25000 (.svp 13 16633 10000) (.right 12 1 2 31363 20000 (.svp 12 4059 2500) (.svp 11 3957 2500)))))))) (.left 17 16 4 8727 5000 (.lll 17 16 107819 100000) (.right 16 1 4 80941 50000 (.svp 16 1761 1000) (.right 15 1 3 163453 100000 (.svp 15 8697 5000) (.right 14 1 2 164839 100000 (.svp 14 8509 5000) (.svp 13 16633 10000)))))) (.svp 16 1761 1000))

theorem gamma_tree29_le_459 : gamma hermiteR tree29 ≤ (459 : ℝ) / 100 :=
  (checkGammaCert_sound tree29 cert29 (by decide +kernel)).trans (by norm_num [cert29, GammaCert.num, GammaCert.den])

theorem gamma_tree30_le_459 : gamma hermiteR tree30 ≤ (459 : ℝ) / 100 :=
  (checkGammaCert_sound tree30 cert30 (by decide +kernel)).trans (by norm_num [cert30, GammaCert.num, GammaCert.den])

theorem gamma_tree31_le_459 : gamma hermiteR tree31 ≤ (459 : ℝ) / 100 :=
  (checkGammaCert_sound tree31 cert31 (by decide +kernel)).trans (by norm_num [cert31, GammaCert.num, GammaCert.den])

theorem gamma_tree32_le_459 : gamma hermiteR tree32 ≤ (459 : ℝ) / 100 :=
  (checkGammaCert_sound tree32 cert32 (by decide +kernel)).trans (by norm_num [cert32, GammaCert.num, GammaCert.den])

theorem gamma_tree33_le_459 : gamma hermiteR tree33 ≤ (459 : ℝ) / 100 :=
  (checkGammaCert_sound tree33 cert33 (by decide +kernel)).trans (by norm_num [cert33, GammaCert.num, GammaCert.den])

theorem gamma_dim33Tree_le_459 {k : ℕ} (hk1 : 1 ≤ k) (hk33 : k ≤ 33) :
    gamma hermiteR (dim33Tree k) ≤ (459 : ℝ) / 100 := by
  unfold dim33Tree
  split
  · exact gamma_tree29_le_459
  · exact gamma_tree30_le_459
  · exact gamma_tree31_le_459
  · exact gamma_tree32_le_459
  · exact gamma_tree33_le_459
  · rename_i h29 h30 h31 h32 h33
    have hk28 : k ≤ 28 := by
      by_contra hgt
      have hor : k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 := by omega
      rcases hor with rfl | rfl | rfl | rfl | rfl
      · exact h29 rfl
      · exact h30 rfl
      · exact h31 rfl
      · exact h32 rfl
      · exact h33 rfl
    exact gamma_treeSmall_le_459 hk1 hk28

/-- Unified `dim-33` top-level theorem: for any `2 ≤ k ≤ 33`, executing a deduplicated
schedule list `ops` matching `dim33Tree k` yields `HermiteShortVector 459 100 B (B' · 0)`. -/
theorem dim33_dedup_ops_bound {k bout : ℕ} (hk2 : 2 ≤ k) (hk33 : k ≤ 33)
    (ops : List AepsOp)
    (hok : isRedundantExpand none (compile false 0 k (dim33Tree k)) ops = true)
    {B B' : Matrix (Fin k) (Fin k) ℤ} (hfr : FullRank B) (hfit : EntriesFit bout B')
    (hexec : ExecOps k hermiteR ops B B') :
    HermiteSVP.HermiteShortVector 459 100 B (fun i => B' i ⟨0, by omega⟩) := by
  obtain ⟨hdim, hrank, hwf⟩ := dim33Tree_meta (by omega : 1 ≤ k)
  exact hermiteShortVector_of_dedup_ops (dim33Tree k) ops hdim hrank hwf hok hfr hfit hexec
    (gamma_dim33Tree_le_459 (by omega) hk33)

theorem gamma_treeSmall_le_4571 {k : ℕ} (hk1 : 1 ≤ k) (hk28 : k ≤ 28) :
    gamma hermiteR (treeSmall k) ≤ (4571 : ℝ) / 1000 := by
  unfold treeSmall
  split_ifs with h
  · simp only [gamma, hermiteR]
    have hQ : hermiteBound16 k ≤ 4571 / 1000 := by
      interval_cases k <;> norm_num [hermiteBound16]
    have hR := Rat.cast_le (K := ℝ).mpr hQ
    push_cast at hR
    exact hR
  · simp only [gamma, hermiteR, hermiteBound16]
    have hpow : ((50 : ℝ) / 37) ^ (((k - 16 : ℕ) : ℝ) / 4) ≤ ((50 : ℝ) / 37) ^ (3 : ℕ) := by
      have hle : ((k - 16 : ℕ) : ℝ) / 4 ≤ (3 : ℝ) := by
        have : k - 16 ≤ 12 := by omega
        have : ((k - 16 : ℕ) : ℝ) ≤ 12 := by exact_mod_cast this
        linarith
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    push_cast
    calc ((50 : ℝ) / 37) ^ (((k - 16 : ℕ) : ℝ) / 4) * ((1761 : ℝ) / 1000)
        ≤ ((50 : ℝ) / 37) ^ (3 : ℕ) * ((1761 : ℝ) / 1000) :=
          mul_le_mul_of_nonneg_right hpow (by norm_num)
      _ ≤ (4571 : ℝ) / 1000 := by norm_num

theorem gamma_dim32Tree_le_4571 {k : ℕ} (hk1 : 1 ≤ k) (hk32 : k ≤ 32) :
    gamma hermiteR (dim33Tree k) ≤ (4571 : ℝ) / 1000 := by
  unfold dim33Tree
  split
  · exact (checkGammaCert_sound tree29 cert29 (by decide +kernel)).trans
      (by norm_num [cert29, GammaCert.num, GammaCert.den])
  · exact (checkGammaCert_sound tree30 cert30 (by decide +kernel)).trans
      (by norm_num [cert30, GammaCert.num, GammaCert.den])
  · exact (checkGammaCert_sound tree31 cert31 (by decide +kernel)).trans
      (by norm_num [cert31, GammaCert.num, GammaCert.den])
  · exact (checkGammaCert_sound tree32 cert32 (by decide +kernel)).trans
      (by norm_num [cert32, GammaCert.num, GammaCert.den])
  · omega
  · rename_i h29 h30 h31 h32 h33
    have hk28 : k ≤ 28 := by
      by_contra hgt
      have hor : k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
      rcases hor with rfl | rfl | rfl | rfl
      · exact h29 rfl
      · exact h30 rfl
      · exact h31 rfl
      · exact h32 rfl
    exact gamma_treeSmall_le_4571 hk1 hk28

theorem dim32_dedup_ops_bound {k bout : ℕ} (hk2 : 2 ≤ k) (hk32 : k ≤ 32)
    (ops : List AepsOp)
    (hok : isRedundantExpand none (compile false 0 k (dim33Tree k)) ops = true)
    {B B' : Matrix (Fin k) (Fin k) ℤ} (hfr : FullRank B) (hfit : EntriesFit bout B')
    (hexec : ExecOps k hermiteR ops B B') :
    HermiteSVP.HermiteShortVector 4571 1000 B (fun i => B' i ⟨0, by omega⟩) := by
  obtain ⟨hdim, hrank, hwf⟩ := dim33Tree_meta (by omega : 1 ≤ k)
  exact hermiteShortVector_of_dedup_ops (dim33Tree k) ops hdim hrank hwf hok hfr hfit hexec
    (gamma_dim32Tree_le_4571 (by omega) hk32)

end HermiteSVP.Dim33Schedules
