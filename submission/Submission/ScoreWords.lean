import Submission.ReduceWords
import Submission.ReduceChoice

namespace HermiteSVP.PlanarReduction
open RiscvZkvm.Rv64

def scoreLo (p : Point) : Word := w p.x * w p.x + w p.y * w p.y

def scoreHi (p : Point) : Word :=
  rv64_mulh (w p.x) (w p.x) + rv64_mulh (w p.y) (w p.y) +
    (if (scoreLo p).ult (w p.x * w p.x) then 1 else 0)

def scoreLess (a b : Point) : Prop := (scoreHi a).ult (scoreHi b) = true ∨
    (scoreHi a = scoreHi b ∧ (scoreLo a).ult (scoreLo b) = true)

private theorem squareWords (z : Int) (h : |z| < 2^35) :
    let lo := (w z * w z).toNat
    let hi := (rv64_mulh (w z) (w z)).toNat
    hi < 64 ∧ z*z = (2^64 : Int) * hi + lo := by
  have signed : (w z).toInt = z := by
    obtain ⟨a,b⟩ := abs_lt.mp h
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  have zbound : z*z < (2: Int)^70 := by
    calc
      z*z = |z| * |z| := by rw [← sq, ← sq, sq_abs]
      _ < (2^35 : Int)*(2^35) := mul_self_lt_mul_self (abs_nonneg z) h
      _ = _ := by norm_num
  have zpos : 0 ≤ z*z := mul_self_nonneg z
  rw [rv64_mulh, BitVec.signExtend, signed, ← BitVec.ofInt_mul, ← BitVec.ofInt_mul]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  norm_num1
  omega

/-- The high and low words contain the unsigned squared Euclidean norm. -/
theorem scoreWords (p : Point) (hp : magnitude p < 2^35) :
    p.x*p.x + p.y*p.y = (2^64 : Int) * (scoreHi p).toNat + (scoreLo p).toNat := by
  have sx := squareWords p.x ((le_max_left _ _).trans_lt hp)
  have sy := squareWords p.y ((le_max_right _ _).trans_lt hp)
  dsimp only at sx sy
  have bl := (w p.x * w p.x).isLt
  have br := (w p.y * w p.y).isLt
  unfold scoreHi scoreLo BitVec.ult
  simp only [BitVec.toNat_add] at *
  by_cases wraps : (w p.x * w p.x).toNat + (w p.y * w p.y).toNat < 2^64
  · rw [if_neg (by simp only [decide_eq_true_eq]; omega)]; simp only [show (0 : Word).toNat = 0 from rfl]; omega
  · rw [if_pos (by simp only [decide_eq_true_eq]; omega)]; simp only [show (1 : Word).toNat = 1 from rfl]; omega

theorem scoreLess_iff {a b : Point} (ha : magnitude a < 2^35) (hb : magnitude b < 2^35) :
    scoreLess a b ↔ norm2 a < norm2 b := by
  unfold norm2
  rw [scoreWords _ ha, scoreWords _ hb]
  have aLow := (scoreLo a).isLt
  have bLow := (scoreLo b).isLt
  simp only [scoreLess, BitVec.ult, decide_eq_true_eq, ← BitVec.toNat_inj]
  omega

end HermiteSVP.PlanarReduction
