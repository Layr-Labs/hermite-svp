import RiscvCandidate.GramBound
import RiscvCandidate.HexLLLTheory.Reduction
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
Connect the exact integer LLL reducer to the challenge's column-basis convention.
This file proves mathematical properties of the executable Lean algorithm.
A RISC-V submission must separately prove that its instructions implement it.
-/

namespace HermiteSVP.RiscvCandidate

open Hex.Internal

-- Match the algebra instances used by the polymorphic Mathlib transport lemmas.
local instance : Lean.Grind.CommRing Int := CommRing.toGrindCommRing Int
local instance : Lean.Grind.Ring Int := (CommRing.toGrindCommRing Int).toRing

theorem native_hex_det_eq {n : Nat} (b : Hex.Matrix Int n n) :
    @Hex.Matrix.det Int Lean.Grind.instCommRingInt.toRing n b =
      (HexMatrixTheory.matrixEquiv b).det := by
  trans Hex.Matrix.det b
  · unfold Hex.Matrix.det Hex.Matrix.detTerm
    rfl
  · exact HexMatrixTheory.det_eq b

/-- Hex represents basis vectors as rows, while the challenge uses columns. -/
def hexBasis {n : Nat} (basis : Basis n) : Hex.Matrix Int n n :=
  HexMatrixTheory.matrixEquiv.symm basis.transpose

/-- Read an executable coordinate vector in the challenge's function representation. -/
def fromHexVector {n : Nat} (v : _root_.Vector Int n) : Vector n :=
  HexMatrixTheory.vectorEquiv v

@[simp] theorem hexBasis_entry {n : Nat} (basis : Basis n) (i j : Fin n) :
    ((hexBasis basis).getRow i)[j.val] = basis j i := by
  exact HexMatrixTheory.matrixEquiv_symm_apply basis.transpose i j

theorem hexBasis_det {n : Nat} (basis : Basis n) :
    Hex.Matrix.det (hexBasis basis) = basis.det := by
  simpa [hexBasis] using HexMatrixTheory.det_eq (hexBasis basis)

theorem squaredNorm_fromHexVector {n : Nat} (v : _root_.Vector Int n) :
    squaredNorm (fromHexVector v) = _root_.Vector.normSq v := by
  rw [_root_.Vector.normSq, HexMatrixTheory.dotProduct_eq]
  simp only [squaredNorm, fromHexVector, dotProduct, pow_two]

theorem inLattice_fromHexVector {n : Nat} (basis : Basis n)
    (v : _root_.Vector Int n) (hv : Hex.Matrix.memLattice (hexBasis basis) v) :
    InLattice basis (fromHexVector v) := by
  obtain ⟨c, hc⟩ := hv
  refine ⟨fromHexVector c, ?_⟩
  have h := congrArg HexMatrixTheory.vectorEquiv hc
  rw [HexMatrixTheory.vectorEquiv_vecMul] at h
  intro i
  have hi := congrFun h i
  simp only [Fintype.linearCombination, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
  simpa [fromHexVector,
    Matrix.row, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hi.symm

theorem sizeReduceColumn_det {n : Nat} (s : LLLState n n)
    (j k : Fin n) (hjk : j.val < k.val) :
    Hex.Matrix.det (s.sizeReduceColumn j k hjk).b = Hex.Matrix.det s.b := by
  unfold LLLState.sizeReduceColumn
  dsimp only
  split
  · change Hex.Matrix.det (Hex.GramSchmidt.Int.sizeReduce s.b j k _) = _
    unfold Hex.GramSchmidt.Int.sizeReduce
    apply Hex.Matrix.det_rowAdd
    exact fun h => (Nat.ne_of_lt hjk) (congrArg Fin.val h)
  · rfl

theorem sizeReduce_det {n : Nat} (s : LLLState n n) (k : Nat) :
    Hex.Matrix.det (s.sizeReduce k).b = Hex.Matrix.det s.b := by
  unfold LLLState.sizeReduce
  split
  · rename_i hk
    rw [Fin.foldr_eq_finRange_foldr]
    generalize (List.finRange k) = xs
    induction xs with
    | nil => rfl
    | cons j js ih =>
        simp only [List.foldr_cons]
        rw [sizeReduceColumn_det, ih]
  · rfl

theorem swapStep_det_sq {n : Nat} (s : LLLState n n) (k : Nat) :
    Hex.Matrix.det (s.swapStep k).b ^ 2 = Hex.Matrix.det s.b ^ 2 := by
  unfold LLLState.swapStep
  split
  · rename_i hk
    split
    · rename_i hk0
      change Hex.Matrix.det (Hex.GramSchmidt.Int.adjacentSwap s.b ⟨k, hk⟩ hk0) ^ 2 = _
      unfold Hex.GramSchmidt.Int.adjacentSwap
      rw [Hex.Matrix.det_rowSwap]
      · ring
      · apply Fin.ne_of_val_ne
        change k - 1 ≠ k
        omega
    · rfl
  · rfl

theorem lllLoop_det_sq {n : Nat} (s : LLLState n n) (k : Nat) (δ : Rat)
    (hδ : 1 / 4 < δ) (hδ' : δ ≤ 1) (hk : 1 ≤ k) (hkn : k ≤ n) (fuel : Nat) :
    Hex.Matrix.det (lllLoop s k δ hδ hδ' hk hkn fuel) ^ 2 =
      Hex.Matrix.det s.b ^ 2 := by
  induction fuel generalizing s k with
  | zero => rfl
  | succ fuel ih =>
      rw [lllLoop]
      split
      · rfl
      · dsimp only
        split
        · rw [ih, sizeReduce_det]
        · rw [ih, swapStep_det_sq, sizeReduce_det]

theorem lllNative_det_sq {n : Nat} (b : Hex.Matrix Int n n) (hn : 1 ≤ n) :
    Hex.Matrix.det (Hex.lllNative b (77 / 96) (by norm_num) (by norm_num) hn) ^ 2 =
      Hex.Matrix.det b ^ 2 := by
  unfold Hex.lllNative lllAux
  exact lllLoop_det_sq _ _ _ _ _ _ _ _

theorem matrixEquiv_gram {n m : Nat} (b : Hex.Matrix Int n m) :
    HexMatrixTheory.matrixEquiv (Hex.Matrix.gramMatrix b) =
      HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b).transpose := by
  ext i j
  rw [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_gramMatrix,
    HexMatrixTheory.dotProduct_eq]
  simp [Matrix.mul_apply, dotProduct, Hex.Matrix.row, HexMatrixTheory.vectorEquiv_apply]

theorem matrixEquiv_principal {n : Nat} (b : Hex.Matrix Int n n)
    (k : Nat) (hk : k ≤ n) :
    HexMatrixTheory.matrixEquiv (Hex.Matrix.principalSubmatrix b k hk) =
      (HexMatrixTheory.matrixEquiv b).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  rw [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_principalSubmatrix]
  simp [HexMatrixTheory.matrixEquiv_apply, Fin.castLE]

theorem gramDet_full {n : Nat} (b : Hex.Matrix Int n n) :
    (Hex.GramSchmidt.Int.gramDet b n (Nat.le_refl n) : Rat) =
      ((Hex.Matrix.det b : Int) : Rat) ^ 2 := by
  have hd := Hex.GramSchmidt.Int.leadingGramMatrixInt_det_eq_gramDet_int
    b n (Nat.le_refl n)
  have he : Hex.GramSchmidt.leadingGramMatrixInt b n (Nat.le_refl n) =
      Hex.Matrix.gramMatrix b := by
    apply Hex.Matrix.ext_getElem
    intro i j
    rw [Hex.GramSchmidt.leadingGramMatrixInt, Hex.Matrix.getElem_ofFn,
      Hex.Matrix.getElem_gramMatrix]
    rfl
  rw [he, native_hex_det_eq, matrixEquiv_gram, Matrix.det_mul,
    Matrix.det_transpose] at hd
  rw [HexMatrixTheory.det_eq]
  exact_mod_cast (by simpa [pow_two] using hd.symm)

/-- Nonzero determinant makes every leading Gram determinant positive. -/
theorem hex_independent_of_det_ne_zero {n : Nat} (b : Hex.Matrix Int n n)
    (hb : (HexMatrixTheory.matrixEquiv b).det ≠ 0) :
    Hex.Matrix.independent b := by
  let a : Matrix (Fin n) (Fin n) Real := (HexMatrixTheory.matrixEquiv b).map (Int.castRingHom Real)
  have ha : a.det ≠ 0 := by
    change ((Int.castRingHom Real).mapMatrix (HexMatrixTheory.matrixEquiv b)).det ≠ 0
    rw [← RingHom.map_det]
    change (((HexMatrixTheory.matrixEquiv b).det : Int) : Real) ≠ 0
    exact_mod_cast hb
  have hu : IsUnit a := (Matrix.isUnit_iff_isUnit_det a).mpr (isUnit_iff_ne_zero.mpr ha)
  have hp : (a * a.transpose).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self a (Matrix.vecMul_injective_of_isUnit hu)
  apply Hex.GramSchmidt.Int.independent_of_det_positive
  intro k hk _
  have hsub := hp.submatrix (Fin.castLE_injective hk)
  have hpos := hsub.det_pos
  rw [native_hex_det_eq, matrixEquiv_principal, matrixEquiv_gram]
  have hcast :
      ((HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b).transpose).submatrix
        (Fin.castLE hk) (Fin.castLE hk)).map (Int.castRingHom Real) =
      (a * a.transpose).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext i j
    simp [a, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply,
      Matrix.transpose_apply]
  rw [← hcast] at hpos
  change 0 < ((Int.castRingHom Real).mapMatrix _).det at hpos
  rw [← RingHom.map_det] at hpos
  change (0 : Real) < ((_ : Int) : Real) at hpos
  exact_mod_cast hpos

theorem hexBasis_independent {n : Nat} (basis : Basis n) (hb : basis.det ≠ 0) :
    Hex.Matrix.independent (hexBasis basis) := by
  apply hex_independent_of_det_ne_zero
  simpa [hexBasis] using hb

/-- Squared Gram–Schmidt norms, extended by zero outside the finite basis. -/
noncomputable def gramNorm {n : Nat} (b : Hex.Matrix Int n n) (i : Nat) : Rat :=
  if hi : i < n then Hex.Internal.LLLCore.basisNormSq
    (Hex.GramSchmidt.Int.basis b) ⟨i, hi⟩ else 0

theorem gramNorm_prod_range {n : Nat} (b : Hex.Matrix Int n n)
    (k : Nat) (hk : k ≤ n) :
    (∏ i ∈ Finset.range k, gramNorm b i) =
      Hex.GramSchmidt.Int.gramSchmidtNormProduct b k hk := by
  induction k with
  | zero => simp [Hex.GramSchmidt.Int.gramSchmidtNormProduct, Fin.foldl, Fin.foldl.loop]
  | succ k ih =>
    rw [Finset.prod_range_succ, Hex.GramSchmidt.Int.gramSchmidtNormProduct_succ,
      ih (by omega)]
    simp [gramNorm, show k < n by omega, Hex.Internal.LLLCore.basisNormSq]

theorem gramNorm_prod {n : Nat} (b : Hex.Matrix Int n n)
    (hind : Hex.Matrix.independent b) :
    (∏ i : Fin n, gramNorm b i.val) = ((Hex.Matrix.det b : Int) : Rat) ^ 2 := by
  rw [Fin.prod_univ_eq_prod_range (gramNorm b), gramNorm_prod_range b n (Nat.le_refl n),
    ← Hex.GramSchmidt.Int.gramDet_eq_prod_normSq b hind, gramDet_full]

theorem gramNorm_first {n : Nat} (b : Hex.Matrix Int n n) (hn : 0 < n) :
    gramNorm b 0 = (squaredNorm (fromHexVector (b.row ⟨0, hn⟩)) : Rat) := by
  rw [gramNorm, dif_pos hn, squaredNorm_fromHexVector]
  exact Hex.Internal.LLLCore.basisNormSq_zero b hn

theorem gramNorm_step {n : Nat} (b : Hex.Matrix Int n n)
    (hred : Hex.isLLLReduced b (77 / 96) (1 / 2)) :
    ∀ k : Nat, k + 1 < n → 53 * gramNorm b k ≤ 96 * gramNorm b (k + 1) := by
  intro k hk
  have h := Hex.Internal.LLLCore.stepBound b hred (by norm_num) k hk
  simp only [gramNorm, dif_pos hk, dif_pos (show k < n by omega)]
  norm_num at h
  linarith

theorem firstVector_norm_pos {n : Nat} (b : Hex.Matrix Int n n) (hn : 0 < n)
    (hind : Hex.Matrix.independent b) :
    0 < squaredNorm (fromHexVector (b.row ⟨0, hn⟩)) := by
  have hd := Hex.GramSchmidt.Int.gramDet_pos b hind 1 (by omega) (by omega)
  have h := Hex.Internal.LLLCore.basisNormSq_zero b hn
  unfold Hex.Internal.LLLCore.basisNormSq at h
  rw [Hex.GramSchmidt.Int.basis_normSq b hind 0 hn,
    Hex.GramSchmidt.Int.gramDet_zero] at h
  norm_num at h
  rw [squaredNorm_fromHexVector]
  have hd' : (0 : Rat) < (Hex.GramSchmidt.Int.gramDet b 1 (by omega) : Rat) := by
    exact_mod_cast hd
  rw [h] at hd'
  exact_mod_cast hd'

/-- The exact integer reducer at Lovász parameter 77/96. -/
def lllBasis {n : Nat} (basis : Basis n) (hn : 0 < n) : Hex.Matrix Int n n :=
  Hex.lllNative (hexBasis basis) (77 / 96) (by norm_num) (by norm_num) hn

/-- Candidate output in ambient lattice coordinates. -/
def lllVector {n : Nat} (basis : Basis n) (hn : 0 < n) : Vector n :=
  fromHexVector ((lllBasis basis hn).row ⟨0, hn⟩)

theorem lllVector_lllLengthBound {n : Nat} (basis : Basis n) (hn : 0 < n)
    (hb : basis.det ≠ 0) : LLLLengthBound basis (lllVector basis hn) := by
  have hi := hexBasis_independent basis hb
  have hind := Hex.lllNative_independent (hexBasis basis) (77 / 96)
    (by norm_num) (by norm_num) hn hi
  have hred := Hex.lllNative_isLLLReduced (hexBasis basis) (77 / 96)
    (by norm_num) (by norm_num) hn hi
  apply lllLengthBound_of_gram basis (lllVector basis hn) (gramNorm (lllBasis basis hn))
  · exact gramNorm_first (lllBasis basis hn) hn
  · exact gramNorm_step (lllBasis basis hn) hred
  · rw [gramNorm_prod (lllBasis basis hn) hind]
    have hdet := lllNative_det_sq (hexBasis basis) hn
    rw [hexBasis_det] at hdet
    exact_mod_cast hdet

/-- The pure integer algorithm meets the protected finite Hermite-SVP specification.
The separate machine proof must implement this algorithm and bound its cycles. -/
theorem lllVector_shortVector {n : Nat} (basis : Basis n) (hn : 0 < n)
    (hmax : n ≤ 8) (hb : basis.det ≠ 0) :
    ShortVector basis (lllVector basis hn) := by
  have hi := hexBasis_independent basis hb
  have hind := Hex.lllNative_independent (hexBasis basis) (77 / 96)
    (by norm_num) (by norm_num) hn hi
  refine ⟨?_, ?_, lengthBound_of_lll hn hmax basis (lllVector basis hn)
    (lllVector_lllLengthBound basis hn hb)⟩
  · intro hz
    have hp := firstVector_norm_pos (lllBasis basis hn) hn hind
    change 0 < squaredNorm (lllVector basis hn) at hp
    rw [hz] at hp
    simpa [squaredNorm] using hp
  · apply inLattice_fromHexVector basis
    apply (Hex.lllNative_memLattice_iff (hexBasis basis) (77 / 96)
      (by norm_num) (by norm_num) hn _).mp
    exact Hex.Matrix.row_memLattice (lllBasis basis hn) ⟨0, hn⟩

end HermiteSVP.RiscvCandidate
