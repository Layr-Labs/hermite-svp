import Challenge

namespace HermiteSVP.PlanarWitness

/-- A near-hexagonal integer basis built from `2642885282² − 3·1525870529² = 1`. -/
def basis : Basis 2 := !![3051741058,1525870529;0,2642885282]

private theorem det_eq : basis.det = 3051741058*2642885282 := by
  simp [basis,Matrix.det_fin_two]

/-- Every coordinate is admissible and the determinant is nonzero. -/
theorem allowed : RiscvDimensionInput basis := by
  constructor
  · rw [det_eq]; decide
  · intro i j; fin_cases i <;> fin_cases j <;> decide

/-- The first column attains the minimum squared norm of the integer lattice. -/
theorem norm_floor (x : Vector 2) (nx : x ≠ 0) (hx : InLattice basis x) :
    (3051741058:Int)^2 ≤ squaredNorm x := by
  obtain ⟨z,w⟩ := hx
  let i := z 0; let j := z 1
  have x0 : x 0 = 1525870529*(2*i+j) := by rw [w 0]; simp [basis,i,j,Fin.sum_univ_two]; ring
  have x1 : x 1 = 2642885282*j := by simpa [basis,i,j,Fin.sum_univ_two] using w 1
  simp only [squaredNorm,Fin.sum_univ_two]; rw [x0,x1]
  by_cases high : 2 ≤ |j|
  · have jj := pow_le_pow_left₀ (by decide : (0:Int) ≤ 2) high 2; rw [sq_abs] at jj
    nlinarith [sq_nonneg (1525870529*(2*i+j))]
  by_cases zero : j=0
  · have ij : i ≠ 0 := by
      intro hi; apply nx; funext k; fin_cases k
      · change x 0 = 0; rw [x0,hi,zero]; decide
      · change x 1 = 0; rw [x1,zero]; decide
    have big : 1 ≤ |i| := by have := abs_pos.mpr ij; omega
    have ii := pow_le_pow_left₀ (by decide : (0:Int) ≤ 1) big 2; rw [sq_abs] at ii
    rw [zero]; nlinarith
  · have jsmall := abs_lt.mp (not_le.mp high); have jp : j = -1 ∨ j = 1 := by omega
    have odd : 2*i+j ≠ 0 := by rcases jp with h | h <;> omega
    have ob : 1 ≤ |2*i+j| := by have := abs_pos.mpr odd; omega
    have oo := pow_le_pow_left₀ (by decide : (0:Int) ≤ 1) ob 2; rw [sq_abs] at oo
    rcases jp with h | h <;> rw [h] at oo ⊢ <;> nlinarith only [oo]

/-- `6843991421526635 / 9007199254740992` is the largest binary64 strictly
 below the challenge score. This admissible input rules out that any solver
 can meet this multiplier on all two-dimensional lattices. -/
theorem preceding_float_impossible (x : Vector 2) :
    ¬ ScaledShortVector 6843991421526635 9007199254740992 basis x := by
  rintro ⟨nz,mem,bound⟩
  have floor := norm_floor x nz mem
  have floor2 := pow_le_pow_left₀ (by positivity : 0 ≤ (3051741058:Int)^2) floor 2
  change (9007199254740992:Int)^4*squaredNorm x^2 ≤ 6843991421526635^4*2^2*basis.det^2 at bound
  rw [det_eq] at bound
  nlinarith only [bound,floor2]

end HermiteSVP.PlanarWitness
