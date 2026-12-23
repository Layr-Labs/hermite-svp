import Submission.Assemble

/-!
# Machine layer of the dim-3 greedy-reduction certificate

The submitted image runs, for `z = 0 .. 242`, the candidate step

  r,s,t,i,j = base-3 digits of z (i,j shifted into {-1,0,1});
  skip unless r,s,t < k and s ≠ r and t ≠ r;
  if ‖b_r + i·b_s + j·b_t‖² < ‖b_r‖² then commit and restart the scan,

and on a clean scan outputs the shortest `b_r`. Basis vectors are the columns of the
input matrix, updated in place in the input buffer.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

/-- The scan's loop invariant: short columns, the determinant, and the lattice. -/
def Inv {k : Nat} (basis : Basis k) (M : Nat → Nat → Int) : Prop :=
  (∀ c, c < k → colNorm M c k ≤ 51538821123) ∧ detK M k = basis.det ∧
    ∃ X : Nat → Nat → Int, Rel basis M X

theorem run (p k : Nat) (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    let result := Riscv.execute image cycleBound
      (riscvDimensionInitial p image basis spaceBound gNum gDen)
      (some (dimensionRegions p k image spaceBound gNum gDen))
    result.exit = .success ∧
      HermiteShortVector gNum gDen basis
        (riscvDimensionOutput p k gNum gDen result.state) ∧
      result.cycles ≤ cycleBound := by
  obtain ⟨hdet, hfit⟩ := input
  have hk3 : k ≤ 3 := le_trans hkp hp
  have hp4 : p ≤ 4 := by omega
  -- the invariant holds at entry
  have hbnd0 : ∀ c, c < k → colNorm (basisM basis) c k ≤ 51538821123 := by
    intro c hc
    have := colNorm_le (M := basisM basis) (c := c) 17179607041 (by norm_num) k
      (fun m hm => entry_sq_bound hp4 hfit m c hm hc)
    have hk' : ((k : Int)) ≤ 3 := by exact_mod_cast hk3
    nlinarith [this]
  have hInv0 : Inv basis (basisM basis) :=
    ⟨hbnd0, detK_basisM basis hk hk3, ⟨idX, rel_init basis⟩⟩
  -- the invariant survives a commit
  have hPcom : ∀ (M : Nat → Nat → Int) (z : Nat), Inv basis M → Improves M k z →
      Inv basis (commitM M (iOf z) (jOf z) (digR z) (digS z) (digT z)) := by
    rintro M z ⟨hb, hd, X, hrel⟩ ⟨⟨hr, hs, ht, hsr, htr⟩, himp⟩
    refine ⟨?_, ?_, ⟨commitM X (iOf z) (jOf z) (digR z) (digS z) (digT z),
      rel_commit hrel _ _ hr hs ht⟩⟩
    · intro c hc
      by_cases hcr : c = digR z
      · rw [hcr, colNorm_commit_self]
        have h1 := hb (digR z) hr
        omega
      · rw [colNorm_commit_other M (iOf z) (jOf z) (digR z) (digS z) (digT z) c hcr k]
        exact hb c hc
    · rw [detK_commit hk hk3 hr hs ht hsr htr, hd]
  -- run the program
  obtain ⟨f0, g0, scan0⟩ :=
    prologue (basis := basis) (S := spaceBound)
      (regions := dimensionRegions p k image spaceBound gNum gDen) hp4 hk hk3 rfl
  obtain ⟨f1, Mf, g1, hInvf, tail1, hno⟩ :=
    scan_loop hp4 hk hk3 (rfl : dimensionRegions p k image spaceBound gNum gDen = _)
      (Inv basis) (fun M hM => hM.1) hPcom
      (243 * 154616463370) (basisM basis) 0 f0 hInv0 scan0
      (fun z' hz' => absurd hz' (by omega))
      (by
        have hpot := pot_le (basisM basis) k 51538821123 (by norm_num) k hbnd0
        have hk' : ((k : Int)) ≤ 3 := by exact_mod_cast hk3
        have hle : pot (basisM basis) k k ≤ 154616463369 := by nlinarith [hpot]
        have : (pot (basisM basis) k k).toNat ≤ 154616463369 := by omega
        omega)
  obtain ⟨hbf, hdf, Xf, hrelf⟩ := hInvf
  have hdetf : detK Mf k ≠ 0 := by rw [hdf]; exact hdet
  -- the chosen column
  set bidx : Nat := bestIdx Mf k k with hbidx
  have hbk : bidx < k := bestIdx_lt' Mf k k hk
  have hposf : 0 < colNorm Mf bidx k := colNorm_pos_of_det hk hk3 hbk hdetf
  obtain ⟨f2, g2, hfetch, h5, h10, hout⟩ :=
    tail_run (p := p) (S := spaceBound) hp4 hk hk3 rfl rfl hbf tail1
  -- the machine halts within budget
  have gall : RunsWithin (dimensionRegions p k image spaceBound gNum gDen) image
      (riscvDimensionInitial p image basis spaceBound gNum gDen) f2
      (243 * 154616463370 * 255 + 256) (243 * 154616463370 * 255 + 256) :=
    ((g0.trans g1).trans g2).mono (by omega) (by omega)
  have hhalt := gall.halt hfetch h5 h10 (W := cycleBound) (by
    unfold cycleBound
    omega)
  refine ⟨hhalt.1, ?_, ?_⟩
  · rw [hhalt.2.1]
    -- the output is this column
    have hsmall : ∀ m', m' < k → -2 ^ 62 ≤ Mf m' bidx ∧ Mf m' bidx < 2 ^ 62 :=
      fun m' hm' => entry_small hm' (hbf bidx hbk)
    have hval : ∀ i : Fin k, riscvDimensionOutput p k gNum gDen f2 i = Mf (i : Nat) bidx :=
      fun i => output_eq hp4 hk3 hout hsmall i
    have hvec : riscvDimensionOutput p k gNum gDen f2
        = fun m : Fin k => Mf (m : Nat) bidx := funext hval
    rw [hvec]
    refine ⟨?_, inLattice_of_rel hrelf hbk, ?_⟩
    · -- nonzero
      intro hzero
      have : colNorm Mf bidx k = 0 := by
        rw [← squaredNorm_eq Mf bidx, hzero]
        simp [squaredNorm]
      omega
    · -- the certified length bound
      have hsq : squaredNorm (fun m : Fin k => Mf (m : Nat) bidx) = colNorm Mf bidx k :=
        squaredNorm_eq Mf bidx
      have hnoapp : ∀ r s t : Nat, r < k → s < k → t < k → s ≠ r → t ≠ r →
          ∀ i j : Int, -1 ≤ i → i ≤ 1 → -1 ≤ j → j ≤ 1 →
            colNorm Mf r k ≤ normAcc Mf i j r s t k := by
        intro r s t hr hs ht hsr htr i j hi1 hi2 hj1 hj2
        obtain ⟨ii, hii, rfl⟩ : ∃ ii : Nat, ii < 3 ∧ i = (ii : Int) - 1 :=
          ⟨(i + 1).toNat, by omega, by omega⟩
        obtain ⟨jj, hjj, rfl⟩ : ∃ jj : Nat, jj < 3 ∧ j = (jj : Int) - 1 :=
          ⟨(j + 1).toNat, by omega, by omega⟩
        have hz : r * 81 + s * 27 + t * 9 + ii * 3 + jj < 243 := by omega
        have e1 : (r * 81 + s * 27 + t * 9 + ii * 3 + jj) / 3
            = r * 27 + s * 9 + t * 3 + ii := by omega
        have e2 : (r * 27 + s * 9 + t * 3 + ii) / 3 = r * 9 + s * 3 + t := by omega
        have e3 : (r * 9 + s * 3 + t) / 3 = r * 3 + s := by omega
        have e4 : (r * 3 + s) / 3 = r := by omega
        have hdJ : digJ (r * 81 + s * 27 + t * 9 + ii * 3 + jj) = jj := by
          simp only [digJ]; omega
        have hdI : digI (r * 81 + s * 27 + t * 9 + ii * 3 + jj) = ii := by
          simp only [digI, e1]; omega
        have hdT : digT (r * 81 + s * 27 + t * 9 + ii * 3 + jj) = t := by
          simp only [digT, e1, e2]; omega
        have hdS : digS (r * 81 + s * 27 + t * 9 + ii * 3 + jj) = s := by
          simp only [digS, e1, e2, e3]; omega
        have hdR : digR (r * 81 + s * 27 + t * 9 + ii * 3 + jj) = r := by
          simp only [digR, e1, e2, e3, e4]; omega
        have hv : Valid k (r * 81 + s * 27 + t * 9 + ii * 3 + jj) := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [hdR]; exact hr
          · rw [hdS]; exact hs
          · rw [hdT]; exact ht
          · rw [hdS, hdR]; exact hsr
          · rw [hdT, hdR]; exact htr
        have := hno _ hz
        rw [Improves] at this
        have hdI' : iOf (r * 81 + s * 27 + t * 9 + ii * 3 + jj) = (ii : Int) - 1 := by
          simp only [iOf, hdI]
        have hdJ' : jOf (r * 81 + s * 27 + t * 9 + ii * 3 + jj) = (jj : Int) - 1 := by
          simp only [jOf, hdJ]
        have hgoal : ¬ (normAcc Mf ((ii : Int) - 1) ((jj : Int) - 1) r s t k
            < colNorm Mf r k) := by
          intro hlt
          refine this ⟨hv, ?_⟩
          rw [hdR, hdS, hdT, hdI', hdJ']
          exact hlt
        omega
      unfold HermiteLengthBound
      rw [hsq, ← hdf]
      have hmin : ∀ c, c < k → colNorm Mf bidx k ≤ colNorm Mf c k :=
        fun c hc => bestIdx_min Mf k k c hc
      interval_cases k
      · -- k = 1
        have hb0 : bidx = 0 := by omega
        rw [hb0, exit_one Mf]
        have := length_bound_one (detK Mf 1) hdetf
        simpa [gNum, gDen] using this
      · -- k = 2
        have hchain := exit_min_two hbk hmin hposf hnoapp
        have := length_bound_two (colNorm Mf bidx 2) (detK Mf 2)
          (le_of_lt hposf) (by omega)
        simpa [gNum, gDen] using this
      · -- k = 3
        have hchain := exit_min_three hbk hmin hposf hnoapp
        have := length_bound_three (colNorm Mf bidx 3) (detK Mf 3)
          (le_of_lt hposf) (by omega)
        simpa [gNum, gDen] using this
  · exact le_trans hhalt.2.2 (by unfold cycleBound; omega)

end HermiteSVP.Greedy
