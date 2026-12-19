import Submission.WordArithmetic

/-! Executable least-significant-word-first arithmetic for fixed LLL buffers.
The scalar operations are the exact operations of the proved RV kernels.
Memory-loop refinement is a separate obligation.
-/

namespace HermiteSVP.Lll.LimbArithmetic

open RiscvZkvm.Rv64 WordArithmetic

def value : List Word → Nat
  | [] => 0
  | w::ws => w.toNat + radix*value ws

def addWords : List Word → List Word → Word → List Word × Word
  | x::xs, y::ys, c =>
      let result := addWords xs ys (adcCarry x y c)
      ((x+y+c)::result.1, result.2)
  | _, _, c => ([], c)

def subWords : List Word → List Word → Word → List Word × Word
  | x::xs, y::ys, c =>
      let result := subWords xs ys (sbcBorrow x y c)
      ((x-y-c)::result.1, result.2)
  | _, _, c => ([], c)

theorem value_lt (ws : List Word) : value ws < radix^ws.length := by
  induction ws with
  | nil => simp [value]
  | cons w ws ih =>
    have hw : w.toNat < radix := w.isLt
    have hr : 0 < radix := by decide
    simp only [value, List.length_cons, Nat.pow_succ]
    nlinarith

theorem addWords_length (a b : List Word) (c : Word) (h : a.length=b.length) :
    (addWords a b c).1.length = a.length := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [addWords]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simpa only [addWords, List.length_cons] using congrArg Nat.succ (ih ys (adcCarry x y c) h)

theorem subWords_length (a b : List Word) (c : Word) (h : a.length=b.length) :
    (subWords a b c).1.length = a.length := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [subWords]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simpa only [subWords, List.length_cons] using congrArg Nat.succ (ih ys (sbcBorrow x y c) h)

theorem addWords_exact (a b : List Word) (c : Word) (h : a.length=b.length) :
    value (addWords a b c).1 + (addWords a b c).2.toNat*radix^a.length =
      value a+value b+c.toNat := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [addWords, value]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hr := ih ys (adcCarry x y c) h
      have hw := adc_exact x y c
      simp only [addWords, value, List.length_cons]
      calc
        (x+y+c).toNat+radix*value (addWords xs ys (adcCarry x y c)).1 +
            (addWords xs ys (adcCarry x y c)).2.toNat*radix^(xs.length+1)
          = (x+y+c).toNat + radix*(value (addWords xs ys (adcCarry x y c)).1 +
              (addWords xs ys (adcCarry x y c)).2.toNat*radix^xs.length) := by ring
        _ = (x+y+c).toNat + radix*(value xs+value ys+(adcCarry x y c).toNat) := by rw [hr]
        _ = ((x+y+c).toNat+(adcCarry x y c).toNat*radix) + radix*(value xs+value ys) := by ring
        _ = (x.toNat+radix*value xs)+(y.toNat+radix*value ys)+c.toNat := by rw [hw]; ring

theorem subWords_exact (a b : List Word) (c : Word) (h : a.length=b.length) :
    value (subWords a b c).1 + value b+c.toNat =
      value a+(subWords a b c).2.toNat*radix^a.length := by
  induction a generalizing b c with
  | nil => cases b <;> simp_all [subWords, value]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hr := ih ys (sbcBorrow x y c) h
      have hw := sbc_exact x y c
      simp only [subWords, value, List.length_cons]
      calc
        (x-y-c).toNat+radix*value (subWords xs ys (sbcBorrow x y c)).1 +
            (y.toNat+radix*value ys)+c.toNat
          = ((x-y-c).toNat+y.toNat+c.toNat) +
              radix*(value (subWords xs ys (sbcBorrow x y c)).1+value ys) := by ring
        _ = x.toNat+radix*(value (subWords xs ys (sbcBorrow x y c)).1+value ys+
              (sbcBorrow x y c).toNat) := by rw [hw]; ring
        _ = x.toNat+radix*(value xs+(subWords xs ys (sbcBorrow x y c)).2.toNat*radix^xs.length) := by rw [hr]
        _ = x.toNat+radix*value xs+(subWords xs ys (sbcBorrow x y c)).2.toNat*radix^(xs.length+1) := by ring

theorem addWords_no_overflow (a b : List Word) (c : Word) (h : a.length=b.length)
    (hfit : value a+value b+c.toNat < radix^a.length) :
    (addWords a b c).2.toNat=0 ∧ value (addWords a b c).1=value a+value b+c.toNat := by
  have he := addWords_exact a b c h
  have hz : (addWords a b c).2.toNat=0 := by
    by_contra hn
    have hp : 1 ≤ (addWords a b c).2.toNat := by omega
    nlinarith
  exact ⟨hz, by simpa [hz] using he⟩

theorem subWords_no_borrow (a b : List Word) (c : Word) (h : a.length=b.length)
    (hfit : value b+c.toNat ≤ value a) :
    (subWords a b c).2.toNat=0 ∧ value (subWords a b c).1=value a-(value b+c.toNat) := by
  have he := subWords_exact a b c h
  have hv := value_lt (subWords a b c).1
  rw [subWords_length a b c h] at hv
  have hz : (subWords a b c).2.toNat=0 := by
    by_contra hn
    have hp : 1 ≤ (subWords a b c).2.toNat := by omega
    nlinarith
  refine ⟨hz, ?_⟩
  simp only [hz, Nat.zero_mul, Nat.add_zero] at he
  omega

end HermiteSVP.Lll.LimbArithmetic

#print axioms HermiteSVP.Lll.LimbArithmetic.addWords_exact
#print axioms HermiteSVP.Lll.LimbArithmetic.subWords_exact
