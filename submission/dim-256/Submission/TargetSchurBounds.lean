import Submission.TargetBounds

/-! Polynomial temporary bounds for the actual Schur initializer at cutoff1024.
Completed coefficients use canonical Gram bounds. The sigma chain is allowed
larger temporary precision, avoiding an exponential recurrence in bit length. -/
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace HermiteSVP.Lll.TargetSchurBounds
open LLLBounds LLLGeometry TargetBounds Hex.GramSchmidt.Int

def sigmaExponent (p : Nat) : Nat := (p+1)*(p+2)/2+1
def sigmaCap (p : Nat) : Int := 2^p*TargetBounds.A^(sigmaExponent p)

theorem sigmaExponent_succ (p : Nat) : sigmaExponent (p+1)=sigmaExponent p+(p+2) := by
  unfold sigmaExponent
  have product : (p+1+1)*(p+1+2)=(p+1)*(p+2)+2*(p+2) := by ring
  rw [product]
  omega

theorem sigmaExponent_lower (p : Nat) : p+2  ≤  sigmaExponent p := by
  have product : (p+1)*2  ≤  (p+1)*(p+2) := Nat.mul_le_mul_left _ (by omega)
  have divided : p+1  ≤  (p+1)*(p+2)/2 := (Nat.le_div_iff_mul_le (by decide)).mpr product
  unfold sigmaExponent
  omega

theorem sigmaCap_positive (p : Nat) : 0 < sigmaCap p := by
  unfold sigmaCap TargetBounds.A
  positivity

theorem sigmaCap_succ (p : Nat) : sigmaCap (p+1)=2*TargetBounds.A^(p+2)*sigmaCap p := by
  unfold sigmaCap
  rw [sigmaExponent_succ,pow_add,pow_succ]
  ring

theorem sigmaCap_lower (p : Nat) : TargetBounds.A^(p+2) ≤ sigmaCap p := by
  have exponent : TargetBounds.A^(p+2) ≤ TargetBounds.A^(sigmaExponent p) :=
    pow_le_pow_right₀ (by norm_num [TargetBounds.A]) (sigmaExponent_lower p)
  have factor : (1:Int) ≤ 2^p := one_le_pow₀ (by decide)
  have weighted := mul_le_mul_of_nonneg_right factor
    (pow_nonneg (by norm_num [TargetBounds.A] : (0:Int) ≤ TargetBounds.A) (sigmaExponent p))
  unfold sigmaCap
  exact exponent.trans (by simpa using weighted)

private theorem abs_product {a b X Y : Int} (ha : |a| ≤ X) (hb : |b| ≤ Y) : |a*b| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem abs_quotient (a b : Int) : |Hex.Matrix.exactDiv a b| ≤ |a| := by
  change |a/b| ≤ |a|
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_ediv_le_natAbs a b

/-- The two actual products fit the next polynomial sigma capacity. -/
theorem sigma_product_budget (p : Nat) (pivot sigma x y : Int)
    (hp : |pivot| ≤ TargetBounds.A^(p+2)) (hs : |sigma| ≤ sigmaCap p)
    (hx : |x| ≤ TargetBounds.A^(p+2)) (hy : |y| ≤ TargetBounds.A^(p+2)) :
    |pivot*sigma|+|x*y| ≤ sigmaCap (p+1) := by
  have first := abs_product hp hs
  have second := abs_product hx hy
  have widen := mul_le_mul_of_nonneg_left (sigmaCap_lower p)
    (pow_nonneg (by norm_num [TargetBounds.A] : (0:Int) ≤ TargetBounds.A) (p+2))
  rw [sigmaCap_succ]
  nlinarith

theorem sigma_step (p : Nat) (pivot sigma x y denominator : Int)
    (hp : |pivot| ≤ TargetBounds.A^(p+2)) (hs : |sigma| ≤ sigmaCap p)
    (hx : |x| ≤ TargetBounds.A^(p+2)) (hy : |y| ≤ TargetBounds.A^(p+2)) :
    |Hex.Matrix.exactDiv (pivot*sigma+x*y) denominator| ≤ sigmaCap (p+1) := by
  exact (abs_quotient _ _).trans ((abs_add_le _ _).trans (sigma_product_budget p pivot sigma x y hp hs hx hy))

/-- The largest sigma through 1023 columns needs at most 575108169 magnitude bits. -/
theorem sigmaCap_bound (p : Nat) (small : p ≤ 1022) : sigmaCap p  <  2^575108169 := by
  have exponent : sigmaExponent p ≤ 523777 := by
    have product := Nat.mul_le_mul (show p+1 ≤ 1023 by omega) (show p+2 ≤ 1024 by omega)
    unfold sigmaExponent
    omega
  have left : (2:Int)^p ≤ 2^1022 := pow_le_pow_right₀ (by decide) small
  have right : TargetBounds.A^(sigmaExponent p) ≤ TargetBounds.A^523777 :=
    pow_le_pow_right₀ (by norm_num [TargetBounds.A]) exponent
  have combined := mul_le_mul left right (by unfold TargetBounds.A; positivity) (by positivity : (0:Int) ≤ 2^1022)
  have rewrite : (2:Int)^1022*TargetBounds.A^523777=2^575108168 := by
    rw [TargetBounds.A,← pow_mul,← pow_add]
  have step : (2:Int)^575108168  <  2^575108169 := pow_lt_pow_right₀ (by decide) (by decide)
  exact (by simpa only [sigmaCap,rewrite] using combined : sigmaCap p ≤ 2^575108168).trans_lt step

/-- Every canonical initial lower coefficient has its Gram minor bound. -/
theorem initial_coefficient {n m : Nat} (basis : Hex.Matrix Int n m) (width : m ≤ 1024)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (i j : Fin n) (below : j.val < i.val) :
    |Nu (Core.initial basis) i j| ≤ TargetBounds.A^(j.val+1) := by
  have boundary := TargetBounds.Boundary.initial basis width bounded independent
  have projection := scaled_coefficient_square (Core.initial basis) boundary.valid boundary.independent i j below
  change (Nu (Core.initial basis) i j)^2  ≤  rowNorm basis i*
    D (Core.initial basis) j.castSucc*D (Core.initial basis) j.succ at projection
  have row := TargetBounds.initial_rows basis width bounded i
  have dj : D (Core.initial basis) j.castSucc ≤ TargetBounds.A^j.val := by
    calc
      _ = dAt (Core.initial basis) j.castSucc.val := (dAt_fin _ _).symm
      _  ≤  _ := boundary.gram.power _ (by omega)
  have dj1 : D (Core.initial basis) j.succ ≤ TargetBounds.A^(j.val+1) := by
    calc
      _ = dAt (Core.initial basis) j.succ.val := (dAt_fin _ _).symm
      _  ≤  _ := boundary.gram.power _ (by omega)
  have first := mul_le_mul row dj (boundary.determinant j.castSucc).1.le
    (by norm_num [TargetBounds.A] : (0:Int) ≤ TargetBounds.A)
  have second := mul_le_mul first dj1 (boundary.determinant j.succ).1.le
    (by unfold TargetBounds.A; positivity : (0:Int) ≤ TargetBounds.A*TargetBounds.A^j.val)
  have square : (Nu (Core.initial basis) i j)^2 ≤ (TargetBounds.A^(j.val+1))^2 := by
    have power : TargetBounds.A*TargetBounds.A^j.val*TargetBounds.A^(j.val+1)=
        (TargetBounds.A^(j.val+1))^2 := by rw [pow_succ]; ring
    exact projection.trans (second.trans_eq power)
  exact (sq_le_sq₀ (abs_nonneg _) (show (0:Int) ≤ TargetBounds.A^(j.val+1) by unfold TargetBounds.A; positivity)).mp
    (by simpa only [sq_abs] using square)

theorem canonical_diagonal {n m : Nat} (basis : Hex.Matrix Int n m) (j : Nat) (inside : j < n) :
    getArrayEntry (scaledCoeffRowsSchur basis) j j=D (Core.initial basis) ⟨j+1,by omega⟩ := by
  rw [← scaledCoeffs_entry_eq_getArrayEntry basis ⟨j,inside⟩ ⟨j,inside⟩,scaledCoeffs_diag]
  exact congrArg Int.ofNat ((Core.initial_valid basis).d_eq (j+1) (by omega)).symm

theorem canonical_bound {n m : Nat} (basis : Hex.Matrix Int n m) (width : m ≤ 1024)
    (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (i j : Nat) (inside : i < n) (below : j ≤ i) :
    |getArrayEntry (scaledCoeffRowsSchur basis) i j| ≤ TargetBounds.A^(j+1) := by
  by_cases diagonal : i=j
  · subst i
    rw [canonical_diagonal basis j inside]
    have boundary := TargetBounds.Boundary.initial basis width bounded independent
    have positive := boundary.gram.positive (j+1) (by omega)
    have bound := boundary.gram.power (j+1) (by omega)
    have same : dAt (Core.initial basis) (j+1)=D (Core.initial basis) ⟨j+1,by omega⟩ :=
      dAt_fin (Core.initial basis) (⟨j+1,by omega⟩ : Fin (n+1))
    rw [same] at positive bound
    rw [abs_of_pos positive]
    exact bound
  · have jj : j < n := by omega
    have numeric := initial_coefficient basis width bounded independent ⟨i,inside⟩ ⟨j,jj⟩ (by change j < i; omega)
    have canonical : Nu (Core.initial basis) ⟨i,inside⟩ ⟨j,jj⟩=
        getArrayEntry (scaledCoeffRowsSchur basis) i j := by
      rw [← scaledCoeffs_entry_eq_getArrayEntry basis ⟨i,inside⟩ ⟨j,jj⟩]
      exact (Core.initial_valid basis).ν_eq i j inside jj (by omega)
    rw [canonical] at numeric
    exact numeric

/-- The exact body used by the pinned Schur sigma loop. -/
def sigmaUpdate (rows : Array (Array Int)) (i j : Nat) (sigma : Int) (p : Nat) : Int :=
  Hex.Matrix.exactDiv (getArrayEntry rows p p*sigma+
    getArrayEntry rows i p*getArrayEntry rows j p) (getArrayEntry rows (p-1) (p-1))

def sigmaFold (rows : Array (Array Int)) (i j steps : Nat) : Int :=
  (List.range' 1 steps).foldl (sigmaUpdate rows i j)
    (getArrayEntry rows i 0*getArrayEntry rows j 0)

theorem sigmaFold_succ (rows : Array (Array Int)) (i j steps : Nat) :
    sigmaFold rows i j (steps+1)=sigmaUpdate rows i j (sigmaFold rows i j steps) (steps+1) := by
  unfold sigmaFold
  rw [← List.range'_append_1 (s:=1) (m:=steps) (n:=1),List.foldl_append]
  simp [List.range'_succ,Nat.add_comm]

/-- Bounds hold at every actual internal sigma loop prefix. -/
theorem sigmaFold_bound (rows : Array (Array Int)) (i j steps : Nat)
    (cells : ∀ p, p ≤ steps →
      |getArrayEntry rows p p| ≤ TargetBounds.A^(p+1) ∧
      |getArrayEntry rows i p| ≤ TargetBounds.A^(p+1) ∧
      |getArrayEntry rows j p| ≤ TargetBounds.A^(p+1)) :
    |sigmaFold rows i j steps| ≤ sigmaCap steps := by
  induction steps with
  | zero =>
    have initial := abs_product (cells 0 (by omega)).2.1 (cells 0 (by omega)).2.2
    simpa [sigmaFold,sigmaCap,sigmaExponent,pow_two] using initial
  | succ steps ih =>
    have previous := ih (by intro p hp; exact cells p (by omega))
    rw [sigmaFold_succ]
    unfold sigmaUpdate
    apply sigma_step steps
    · simpa using (cells (steps+1) (by omega)).1
    · exact previous
    · simpa using (cells (steps+1) (by omega)).2.1
    · simpa using (cells (steps+1) (by omega)).2.2

/-- Convert the pinned imperative loop to its exact list fold. -/
theorem schurSigma_eq_fold (rows : Array (Array Int)) (i j : Nat) :
    schurSigma rows i j=sigmaFold rows i j (j-1) := by
  simp [schurSigma,sigmaFold,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  rfl

/-- Any row-major prefix with canonical completed entries has a polynomial sigma bound. -/
theorem schurSigma_bound (rows : Array (Array Int)) (i j : Nat) (positive : 0 < j)
    (small : j ≤ 1023)
    (cells : ∀ p, p < j →
      |getArrayEntry rows p p| ≤ TargetBounds.A^(p+1) ∧
      |getArrayEntry rows i p| ≤ TargetBounds.A^(p+1) ∧
      |getArrayEntry rows j p| ≤ TargetBounds.A^(p+1)) :
    |schurSigma rows i j| < 2^575108169 := by
  rw [schurSigma_eq_fold]
  exact (sigmaFold_bound rows i j (j-1) (by intro p hp; exact cells p (by omega))).trans_lt
    (sigmaCap_bound (j-1) (by omega))

theorem canonical_sigma_bound {n m : Nat} (basis : Hex.Matrix Int n m) (small : n ≤ 1024)
    (width : m ≤ 1024) (bounded : TargetBounds.EntryBound basis) (independent : basis.independent)
    (i j : Nat) (inside : i < n) (positive : 0 < j) (below : j ≤ i) :
    |schurSigma (scaledCoeffRowsSchur basis) i j| < 2^575108169 := by
  apply schurSigma_bound _ i j positive (by omega)
  intro p hp
  exact ⟨canonical_bound basis width bounded independent p p (by omega) (by omega),
    canonical_bound basis width bounded independent i p inside (by omega),
    canonical_bound basis width bounded independent j p (by omega) (by omega)⟩

/-- Final temporary subtraction is bounded separately from its persistent result.
Its narrowed persistent output is bounded separately by the canonical coefficient theorem. -/
theorem final_subtraction_budget (j : Nat) (small : j ≤ 1023) (pivot gram sigma : Int)
    (hp : |pivot| ≤ TargetBounds.A^j) (hg : |gram| ≤ TargetBounds.A)
    (hs : |sigma| < 2^575108169) : |pivot*gram|+|sigma| < 2^575108170 := by
  have product := abs_product hp hg
  have exponent : TargetBounds.A^(j+1) ≤ TargetBounds.A^1024 :=
    pow_le_pow_right₀ (by norm_num [TargetBounds.A]) (by omega)
  have equality : TargetBounds.A^1024=(2:Int)^1124352 := by rw [TargetBounds.A,← pow_mul]
  have scale : (2:Int)^1124352 < 2^575108169 := pow_lt_pow_right₀ (by decide) (by decide)
  have scaleBound : TargetBounds.A^1024 < 2^575108169 := by rw [equality]; exact scale
  have left : |pivot*gram| < 2^575108169 :=
    (by simpa only [pow_succ] using product : |pivot*gram| ≤ TargetBounds.A^(j+1)).trans_lt
      (exponent.trans_lt scaleBound)
  have sum := add_lt_add left hs
  have doubling (exponent : Nat) : (2:Int)^exponent+2^exponent=2^(exponent+1) := by
    rw [pow_succ]
    ring
  have double : (2:Int)^575108169+2^575108169=2^575108170 :=
    doubling 575108169
  rw [double] at sum
  exact sum

end HermiteSVP.Lll.TargetSchurBounds
