import Submission.LimbArithmetic
import Submission.WordMultiply

namespace HermiteSVP.Lll.LimbArithmetic

open RiscvZkvm.Rv64 WordArithmetic

def mulWord (a : Word) : List Word → Word → List Word × Word
  | [], c => ([], c)
  | x::xs, c =>
      let result := mulWord a xs (mulAddCarry a x c)
      ((a*x+c)::result.1, result.2)

theorem mulWord_length (a : Word) (ws : List Word) (c : Word) :
    (mulWord a ws c).1.length=ws.length := by
  induction ws generalizing c with
  | nil => rfl
  | cons w ws ih => simp [mulWord, ih]

theorem mulWord_exact (a : Word) (ws : List Word) (c : Word) :
    value (mulWord a ws c).1+(mulWord a ws c).2.toNat*radix^ws.length =
      a.toNat*value ws+c.toNat := by
  induction ws generalizing c with
  | nil => simp [mulWord, value]
  | cons w ws ih =>
    have hr := ih (mulAddCarry a w c)
    have hw := mulAdd_exact a w c
    simp only [mulWord, value, List.length_cons]
    calc
      (a*w+c).toNat+radix*value (mulWord a ws (mulAddCarry a w c)).1+
          (mulWord a ws (mulAddCarry a w c)).2.toNat*radix^(ws.length+1)
        = (a*w+c).toNat+radix*(value (mulWord a ws (mulAddCarry a w c)).1+
            (mulWord a ws (mulAddCarry a w c)).2.toNat*radix^ws.length) := by ring
      _ = (a*w+c).toNat+radix*(a.toNat*value ws+(mulAddCarry a w c).toNat) := by rw [hr]
      _ = ((a*w+c).toNat+(mulAddCarry a w c).toNat*radix)+radix*a.toNat*value ws := by ring
      _ = a.toNat*(w.toNat+radix*value ws)+c.toNat := by rw [hw]; ring

theorem value_append (a b : List Word) :
    value (a++b)=value a+radix^a.length*value b := by
  induction a with
  | nil => simp [value]
  | cons w ws ih => simp only [List.cons_append, value, List.length_cons, ih]; ring

theorem value_zeroes (n : Nat) : value (List.replicate n (0 : Word))=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0+radix*value (List.replicate n (0 : Word))=0
    rw [ih]
    simp

def fullRow (a : Word) (b : List Word) : List Word :=
  let result := mulWord a b 0
  result.1++[result.2]

theorem fullRow_length (a : Word) (b : List Word) : (fullRow a b).length=b.length+1 := by
  simp [fullRow, mulWord_length]

theorem fullRow_exact (a : Word) (b : List Word) : value (fullRow a b)=a.toNat*value b := by
  have h := mulWord_exact a b 0
  simpa [fullRow, value_append, value, mulWord_length, Nat.mul_comm] using h

/-- Schoolbook multiplication; an n-by-m product occupies exactly n+m words. -/
def multiply : List Word → List Word → List Word
  | [], b => List.replicate b.length 0
  | x::xs, b =>
      let row := fullRow x b ++ List.replicate xs.length 0
      let rest := 0::multiply xs b
      (addWords row rest 0).1

theorem multiply_length (a b : List Word) : (multiply a b).length=a.length+b.length := by
  induction a with
  | nil => simp [multiply]
  | cons x xs ih =>
    have hlen : (fullRow x b ++ List.replicate xs.length (0 : Word)).length =
        (0::multiply xs b).length := by
      simp only [List.length_append, fullRow_length, List.length_replicate, List.length_cons, ih]
      omega
    rw [multiply, addWords_length _ _ _ hlen]
    simp only [List.length_append, fullRow_length, List.length_replicate, List.length_cons]
    omega

theorem multiply_exact (a b : List Word) : value (multiply a b)=value a*value b := by
  induction a with
  | nil =>
    change value (List.replicate b.length (0 : Word))=0*value b
    rw [value_zeroes]
    simp
  | cons x xs ih =>
    let row := fullRow x b ++ List.replicate xs.length (0 : Word)
    let rest := (0 : Word)::multiply xs b
    have hrow : value row=x.toNat*value b := by
      dsimp only [row]
      rw [value_append, value_zeroes, fullRow_exact]
      simp
    have hrest : value rest=radix*(value xs*value b) := by simp [rest, value, ih]
    have hrowlen : row.length=(x::xs).length+b.length := by
      simp only [row, List.length_append, fullRow_length, List.length_replicate, List.length_cons]
      omega
    have hlen : row.length=rest.length := by
      rw [hrowlen]
      simp only [rest, List.length_cons, multiply_length]
      omega
    have hsum : value row+value rest+(0 : Word).toNat=value (x::xs)*value b := by
      rw [hrow, hrest]
      simp only [value]
      change x.toNat*value b+radix*(value xs*value b)+0 = (x.toNat+radix*value xs)*value b
      ring
    have hfit : value row+value rest+(0 : Word).toNat < radix^row.length := by
      rw [hsum, hrowlen, Nat.pow_add]
      exact Nat.mul_lt_mul'' (value_lt (x::xs)) (value_lt b)
    have he := (addWords_no_overflow row rest 0 hlen hfit).2
    change value (addWords row rest 0).1 = _
    rw [he, hsum]

end HermiteSVP.Lll.LimbArithmetic

#print axioms HermiteSVP.Lll.LimbArithmetic.multiply_exact
