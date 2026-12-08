import Submission.HermiteExact

namespace HermiteSVP.PlanarReduction
private theorem nonnegN (x : Point) : 0 ≤ norm2 x := by unfold norm2; nlinarith [sq_nonneg x.x,sq_nonneg x.y]
private theorem eachChoice (q r : Point) : let b := norm2 (chosen q r)
    b ≤ norm2 q ∧ b ≤ norm2 r ∧ b ≤ norm2 (plus r q) ∧ b ≤ norm2 (minus r q) := by
  have e (a b : Point) : norm2 (shorter a b) ≤ norm2 a ∧ norm2 (shorter a b) ≤ norm2 b := by
    unfold shorter; split <;> omega
  dsimp only [chosen]; have := e q r; have := e (shorter q r) (plus r q)
  have := e (shorter (shorter q r) (plus r q)) (minus r q); omega

private theorem dot_estimate {u v z w : Int} (dom : |v| ≤ |u|) (high : 17*|u| ≤ 18*|w|) :
    2*|u*z + v*w| ≤ 3*(z*z+w*w) := by
  have triangle := abs_add_le (u*z) (v*w); rw [abs_mul,abs_mul] at triangle
  have more := mul_le_mul_of_nonneg_right dom (abs_nonneg w)
  have hz := sq_nonneg (3*|z|-|u|)
  have hw := mul_nonneg (show 0 ≤ 18*|w|-17*|u| by omega) (show 0 ≤ 18*|w|+5*|u| by positivity)
  have z2 := sq_abs z; have w2 := sq_abs w; have u2 := sq_abs u
  nlinarith [sq_nonneg |u|]

private theorem pivot_large (u v z w i j : Int) (d : |v| ≤ |u|) (err : 2*|z| ≤ |u|)
    (jn : 0 ≤ j) (far : 3 ≤ 2*|i| - j) :
    u*u+v*v ≤ (i*u+j*z)^2+(i*v+j*w)^2 := by
  have tr : |i*u| ≤ |i*u+j*z|+|j*z| := by simpa using (abs_sub (i*u+j*z) (j*z))
  rw [abs_mul,abs_mul,abs_of_nonneg jn] at tr
  have est := mul_le_mul_of_nonneg_left err jn
  have lower := mul_le_mul_of_nonneg_right far (abs_nonneg u)
  have bound : 3*|u| ≤ 2*|i*u+j*z| := by linarith
  have squares := pow_le_pow_left₀ (show 0 ≤ 3*|u| by positivity) bound 2
  have vsq := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at squares; rw [sq_abs,sq_abs] at vsq
  nlinarith [sq_nonneg u,sq_nonneg (i*v+j*w)]

private theorem isometryCoordinate (q r : Point) (i j : Int) :
    norm2 (combo q r i j) = (i*q.x+j*r.x)^2 + (i*q.y+j*r.y)^2 := by unfold norm2 combo; ring

private theorem exact_nonnegative {B : Basis 2} {p q : Point} (v : Valid B p q) (halt : ¬ Shrinks p q)
    (i j : Int) (jn : 0 ≤ j) (nz : i ≠ 0 ∨ j ≠ 0) :
    norm2 (chosen q (remainder p q)) ≤ norm2 (combo q (remainder p q) i j) := by
  let r := remainder p q
  let b := norm2 (chosen q r)
  let best := chosen q r
  have eb := eachChoice q r
  change b ≤ norm2 q ∧ b ≤ norm2 r ∧ b ≤ norm2 (plus r q) ∧ b ≤ norm2 (minus r q) at eb
  change b ≤ norm2 (combo q r i j)
  have ne : 17*magnitude q < 18*magnitude r := by change ¬ 18*magnitude r ≤ 17*magnitude q at halt; omega
  have domBounds : (|q.y| ≤ |q.x| ∧ 2*|r.x| ≤ |q.x| ∧ 17*|q.x| ≤ 18*|r.y|) ∨
      (|q.x| ≤ |q.y| ∧ 2*|r.y| ≤ |q.y| ∧ 17*|q.y| ≤ 18*|r.x|) := by
    by_cases d : |q.y| ≤ |q.x|
    · have mag : magnitude q = |q.x| := max_eq_left d
      have pos : 0 < |q.x| := mag ▸ magnitude_pos v
      have er : 2*|r.x| ≤ |q.x| := by simpa [r,remainder,quotient,d] using nearest_error p.x q.x (abs_pos.mp pos)
      rw [mag] at ne; unfold magnitude at ne; exact Or.inl ⟨d,er,by omega⟩
    · have ss := le_of_not_ge d; have mag : magnitude q = |q.y| := max_eq_right ss
      have pos : 0 < |q.y| := mag ▸ magnitude_pos v
      have er : 2*|r.y| ≤ |q.y| := by simpa [r,remainder,quotient,d] using nearest_error p.y q.y (abs_pos.mp pos)
      rw [mag] at ne; unfold magnitude at ne; exact Or.inr ⟨ss,er,by omega⟩
  have farPivot (far : 3 ≤ 2*|i| - j) : b ≤ norm2 (combo q r i j) := by
    apply eb.1.trans; rw [isometryCoordinate]; unfold norm2
    rcases domBounds with ⟨h,er,_⟩ | ⟨h,er,_⟩
    · exact pivot_large _ _ _ _ _ _ h er jn far
    · simpa only [add_comm] using pivot_large q.y q.x r.y r.x i j h er jn far
  by_cases many : 3 ≤ j
  · let a := norm2 q; let d := |B.det|
    have dp : 0 < d := abs_pos.mpr v.fullRank
    have cp : |cross q r| = d := by rw [show cross q r = -cross p q by dsimp [r,cross,remainder]; ring, abs_neg,v.determinant]
    have na : 0 < a := by
      have hh := magnitude_pos v; dsimp [magnitude] at hh
      by_cases hx : q.x = 0
      · have hy : q.y ≠ 0 := by intro h; simp [hx,h] at hh
        dsimp [a,norm2]; nlinarith [sq_pos_of_ne_zero hy,sq_nonneg q.x]
      · dsimp [a,norm2]; nlinarith [sq_pos_of_ne_zero hx,sq_nonneg q.y]
    have bB := (chosen_short v halt).2.2; have aB := (stopped_short v halt).2.2
    have nv (x : Point) : squaredNorm x.vector = norm2 x := by simp [squaredNorm,Point.vector,norm2,Fin.sum_univ_two,pow_two]
    change (6:Int)^4*squaredNorm best.vector^2 ≤ 5^4*2^2*B.det^2 at bB
    change (2:Int)^4*squaredNorm q.vector^2 ≤ 3^4*2^2*B.det^2 at aB
    rw [nv,←sq_abs B.det] at bB aB
    have posB := nonnegN best; change 0 ≤ b at posB
    change (6:Int)^4*b^2 ≤ 5^4*2^2*d^2 at bB; change (2:Int)^4*a^2 ≤ 3^4*2^2*d^2 at aB
    have ub : b ≤ 2*d := by by_contra! no; nlinarith [mul_pos (show 0<b-2*d by omega) (show 0<b+2*d by omega)]
    have ua : 2*a ≤ 9*d := by by_contra! no; nlinarith [mul_pos (show 0<2*a-9*d by omega) (show 0<2*a+9*d by omega)]
    have prod : a*b ≤ 9*d^2 := by nlinarith [mul_le_mul_of_nonneg_left ub na.le,mul_le_mul_of_nonneg_right ua dp.le]
    have ident : a*norm2 (combo q r i j) = (q.x*(i*q.x+j*r.x)+q.y*(i*q.y+j*r.y))^2 + j^2*d^2 := by
      rw [←cp,sq_abs]; unfold a norm2 combo cross; ring
    have jd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by decide : (0:Int) ≤ 3) many 2) (sq_nonneg d)
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_left bad na,sq_nonneg (q.x*(i*q.x+j*r.x)+q.y*(i*q.y+j*r.y))]
  by_cases far : 3 ≤ 2*|i| - j
  · exact farPivot far
  have dot2 : 2*|q.x*r.x+q.y*r.y| ≤ 3*norm2 r := by
    rcases domBounds with ⟨h,_,hr⟩|⟨h,_,hr⟩
    · exact dot_estimate h hr
    · simpa only [norm2,add_comm] using dot_estimate (u:=q.y) (v:=q.x) (z:=r.y) (w:=r.x) h hr
  have abs1 := le_abs_self (q.x*r.x+q.y*r.y); have abs2 := neg_le_abs (q.x*r.x+q.y*r.y)
  have nq := nonnegN q; have nr := nonnegN r; have np := nonnegN (plus r q); have nm := nonnegN (minus r q)
  obtain ⟨eq',eR,eP,eM⟩ := eb
  have il := neg_le_abs i; have iu := le_abs_self i
  have ilow : -2 ≤ i := by omega
  have itop : i ≤ 2 := by omega
  have jb : j ≤ 2 := by omega
  interval_cases j <;> interval_cases i <;> first | omega | (simp only [norm2,combo,plus,minus] at *; nlinarith)

theorem exact_combination {B : Basis 2} {p q : Point} (v : Valid B p q) (halt : ¬ Shrinks p q)
    (i j : Int) (nz : i ≠ 0 ∨ j ≠ 0) :
    norm2 (chosen q (remainder p q)) ≤ norm2 (combo q (remainder p q) i j) := by
  by_cases sign : 0 ≤ j
  · exact exact_nonnegative v halt i j sign nz
  · have h := exact_nonnegative v halt (-i) (-j) (by omega) (by omega)
    rw [isometryCoordinate] at h ⊢; convert h using 1; ring

/-- Both columns are an integer basis of the original lattice throughout reduction. -/
def Spans (B : Basis 2) (p q : Point) : Prop :=
  ∀ x : Vector 2, InLattice B x → ∃ i j : Int, (combo p q i j).vector = x

theorem spans_initial (B : Basis 2) : Spans B (column B 0) (column B 1) := by
  intro x h; obtain ⟨c, hc⟩ := h; refine ⟨c 0, c 1, ?_⟩; funext t; rw [hc t]
  fin_cases t <;> simp [Point.vector,combo,column,Fin.sum_univ_two] <;> ring

theorem spans_step {B : Basis 2} {p q : Point} (h : Spans B p q) : Spans B q (remainder p q) := by
  intro x m; obtain ⟨i,j,hx⟩ := h x m; refine ⟨j+i*(quotient p q),i,?_⟩; rw [←hx]
  have eq : combo q (remainder p q) (j+i*(quotient p q)) i = combo p q i j := by
    unfold combo remainder; congr 1 <;> ring
  rw [eq]

/-- The machine's output does not exceed the squared length of any nonzero input lattice vector. -/
def Minimal (B : Basis 2) (x : Vector 2) : Prop :=
  ∀ y : Vector 2, y ≠ 0 → InLattice B y → squaredNorm x ≤ squaredNorm y

private theorem vectorNorm (x : Point) : squaredNorm x.vector = norm2 x := by
  simp [squaredNorm, Point.vector, norm2, Fin.sum_univ_two,pow_two]

theorem chosen_minimal {B : Basis 2} {p q : Point} (v : Valid B p q) (halt : ¬ Shrinks p q) (sp : Spans B p q) :
    Minimal B (chosen q (remainder p q)).vector := by
  intro y yn ym; obtain ⟨i,j,hij⟩ := spans_step sp y ym
  have nz : i ≠ 0 ∨ j ≠ 0 := by
    by_contra! both; obtain ⟨rfl,rfl⟩ := both; apply yn; rw [←hij]
    funext t; fin_cases t <;> simp [Point.vector,combo]
  rw [←hij,vectorNorm,vectorNorm]; exact exact_combination v halt i j nz

/-- The four exit vectors are individually primitive, and each has a determinant-preserving mate. -/
private theorem primitiveMate (q r : Point) : let x := chosen q r
    ∃ y, (cross x y)^2 = (cross q r)^2 ∧
      ∀ j, ∃ i k : Int, (i ≠ 0 ∨ k ≠ 0) ∧ combo y x 1 j = combo q r i k := by
  have opts : chosen q r = q ∨ chosen q r = r ∨ chosen q r = plus r q ∨ chosen q r = minus r q := by
    unfold chosen shorter; split_ifs <;> simp_all
  rcases opts with h | h | h | h <;> dsimp only <;> rw [h]
  · refine ⟨r,rfl,fun j => ⟨j,1,by simp,?_⟩⟩; unfold combo; congr 1 <;> ring
  · refine ⟨q,?_,fun j => ⟨1,j,by simp,rfl⟩⟩; unfold cross; ring
  · refine ⟨q,?_,fun j => ⟨1+j,j,by omega,?_⟩⟩
    · unfold cross plus; ring
    · unfold combo plus; congr 1 <;> ring
  · refine ⟨q,?_,fun j => ⟨1-j,j,by omega,?_⟩⟩
    · unfold cross minus; ring
    · unfold combo minus; congr 1 <;> ring

abbrev exactNumerator : Nat := 189958921412898137
abbrev exactDenominator : Nat := 250000000000000000

theorem optimum_short {B : Basis 2} {p q : Point} (v : Valid B p q) (halt : ¬ Shrinks p q) :
    ScaledShortVector exactNumerator exactDenominator B (chosen q (remainder p q)).vector := by
  let r := remainder p q; let x := chosen q r
  have prev := chosen_short v halt
  obtain ⟨y,area,reps⟩ := primitiveMate q r
  have positive : 0 < norm2 x := by
    by_contra! h; have hx := nonnegN x
    have xx : x.x = 0 := by by_contra hz; change x.x*x.x+x.y*x.y ≤ 0 at h; nlinarith [sq_pos_of_ne_zero hz,sq_nonneg x.y]
    have yy : x.y = 0 := by by_contra hz; change x.x*x.x+x.y*x.y ≤ 0 at h; nlinarith [sq_pos_of_ne_zero hz,sq_nonneg x.x]
    apply prev.1; change x.vector = 0; funext t; fin_cases t <;> simp [Point.vector,xx,yy]
  have hermite := reduced_hermite x y positive (fun j => by
    obtain ⟨i,k,h,e⟩ := reps j; rw [e]; exact exact_combination v halt i k h)
  have determinant : (cross q r)^2 = B.det^2 := by
    rw [show cross q r = -cross p q by unfold r cross remainder; ring,←sq_abs (-cross p q),abs_neg,v.determinant,sq_abs]
  rw [area, determinant] at hermite
  refine ⟨prev.1,prev.2.1,?_⟩
  change (exactDenominator:Int)^4 * squaredNorm x.vector^2 ≤ (exactNumerator:Int)^4 * 2^2 * B.det^2
  rw [vectorNorm]
  have rounding : (exactDenominator:Int)^4 ≤ 3*(exactNumerator:Int)^4 := by decide
  calc (exactDenominator:Int)^4 * norm2 x^2 ≤ (3*(exactNumerator:Int)^4) * norm2 x^2 := mul_le_mul_of_nonneg_right rounding (sq_nonneg _)
    _ = (exactNumerator:Int)^4 * (3*norm2 x^2) := by ring
    _ ≤ (exactNumerator:Int)^4*(4*B.det^2) := mul_le_mul_of_nonneg_left hermite (by positivity)
    _ = _ := by ring

end HermiteSVP.PlanarReduction
