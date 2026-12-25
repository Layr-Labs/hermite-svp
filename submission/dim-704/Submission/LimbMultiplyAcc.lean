import Submission.LimbMultiply
import Submission.WordMultiplyAcc

namespace HermiteSVP.Lll.LimbArithmetic
open RiscvZkvm.Rv64 WordArithmetic

def macWords (a : Word) : List Word → List Word → Word → List Word × Word
  | x::xs, y::ys, c =>
      let tail := macWords a xs ys (macCarry a x c y)
      ((a*x+c+y)::tail.1, tail.2)
  | _, _, c => ([],c)

theorem macWords_length (a : Word) (b acc : List Word) (c : Word)
    (hlen : b.length=acc.length) : (macWords a b acc c).1.length=b.length := by
  induction b generalizing acc c with
  | nil => simp [macWords]
  | cons x xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons y ys => simp only [macWords, List.length_cons, ih ys _ (by simpa using hlen)]

theorem macWords_exact (a : Word) (b acc : List Word) (c : Word)
    (hlen : b.length=acc.length) :
    value (macWords a b acc c).1+(macWords a b acc c).2.toNat*radix^b.length=
      a.toNat*value b+value acc+c.toNat := by
  induction b generalizing acc c with
  | nil => cases acc <;> simp_all [macWords, value]
  | cons x xs ih =>
    cases acc with
    | nil => simp at hlen
    | cons y ys =>
      have he := ih ys (macCarry a x c y) (by simpa using hlen)
      have hw := mac_exact a x c y
      simp only [macWords, value, List.length_cons]
      calc
        (a*x+c+y).toNat+radix*value (macWords a xs ys (macCarry a x c y)).1+
            (macWords a xs ys (macCarry a x c y)).2.toNat*radix^(xs.length+1)
          = (a*x+c+y).toNat+radix*(value (macWords a xs ys (macCarry a x c y)).1+
              (macWords a xs ys (macCarry a x c y)).2.toNat*radix^xs.length) := by ring
        _ = (a*x+c+y).toNat+radix*(a.toNat*value xs+value ys+(macCarry a x c y).toNat) := by rw [he]
        _ = ((a*x+c+y).toNat+(macCarry a x c y).toNat*radix)+radix*(a.toNat*value xs+value ys) := by ring
        _ = a.toNat*(x.toNat+radix*value xs)+(y.toNat+radix*value ys)+c.toNat := by rw [hw]; ring

def fullMac (a : Word) (b acc : List Word) (c : Word) : List Word :=
  let row := macWords a b acc c
  row.1++[row.2]

theorem fullMac_length (a : Word) (b acc : List Word) (c : Word)
    (hlen : b.length=acc.length) : (fullMac a b acc c).length=b.length+1 := by
  simp [fullMac, macWords_length a b acc c hlen]

theorem fullMac_exact (a : Word) (b acc : List Word) (c : Word)
    (hlen : b.length=acc.length) :
    value (fullMac a b acc c)=a.toNat*value b+value acc+c.toNat := by
  rw [fullMac, value_append, macWords_length a b acc c hlen]
  simpa only [value, Nat.mul_zero, Nat.add_zero, Nat.mul_comm] using macWords_exact a b acc c hlen

theorem value_head_tail (ws : List Word) :
    value ws=(ws.headD 0).toNat+radix*value ws.tail := by
  cases ws <;> simp [value]

def fourProduct (a0 a1 a2 a3 : Word) (b : List Word) : List Word :=
  let r0 := fullMac a0 b (List.replicate b.length 0) 0
  let r1 := fullMac a1 b r0.tail 0
  let r2 := fullMac a2 b r1.tail 0
  let r3 := fullMac a3 b r2.tail 0
  [r0.headD 0,r1.headD 0,r2.headD 0]++r3

theorem fourProduct_length (a0 a1 a2 a3 : Word) (b : List Word) :
    (fourProduct a0 a1 a2 a3 b).length=b.length+4 := by
  have h0 := fullMac_length a0 b (List.replicate b.length 0) 0 (by simp)
  have h1 := fullMac_length a1 b (fullMac a0 b (List.replicate b.length 0) 0).tail 0 (by simp only [List.length_tail, h0, Nat.add_sub_cancel])
  have h2 := fullMac_length a2 b (fullMac a1 b (fullMac a0 b (List.replicate b.length 0) 0).tail 0).tail 0 (by simp only [List.length_tail, h1, Nat.add_sub_cancel])
  have h3 := fullMac_length a3 b (fullMac a2 b (fullMac a1 b (fullMac a0 b (List.replicate b.length 0) 0).tail 0).tail 0).tail 0 (by simp only [List.length_tail, h2, Nat.add_sub_cancel])
  simp only [fourProduct, List.length_append, List.length_cons, List.length_nil, h3]
  omega

theorem fourProduct_exact (a0 a1 a2 a3 : Word) (b : List Word) :
    value (fourProduct a0 a1 a2 a3 b)=
      (a0.toNat+radix*a1.toNat+radix^2*a2.toNat+radix^3*a3.toNat)*value b := by
  let r0 := fullMac a0 b (List.replicate b.length 0) 0
  let r1 := fullMac a1 b r0.tail 0
  let r2 := fullMac a2 b r1.tail 0
  let r3 := fullMac a3 b r2.tail 0
  have l0 : r0.length=b.length+1 := fullMac_length _ _ _ _ (by simp)
  have l1 : r1.length=b.length+1 := fullMac_length _ _ _ _ (by simp [l0])
  have l2 : r2.length=b.length+1 := fullMac_length _ _ _ _ (by simp [l1])
  have h0 : value r0=a0.toNat*value b := by
    have h := fullMac_exact a0 b (List.replicate b.length 0) 0 (by simp)
    rw [value_zeroes] at h
    change value r0=a0.toNat*value b+0+0 at h
    simpa only [Nat.add_zero] using h
  have h1 : value r1=a1.toNat*value b+value r0.tail := by
    have h := fullMac_exact a1 b r0.tail 0 (by simp [l0])
    change value r1=a1.toNat*value b+value r0.tail+0 at h
    simpa only [Nat.add_zero] using h
  have h2 : value r2=a2.toNat*value b+value r1.tail := by
    have h := fullMac_exact a2 b r1.tail 0 (by simp [l1])
    change value r2=a2.toNat*value b+value r1.tail+0 at h
    simpa only [Nat.add_zero] using h
  have h3 : value r3=a3.toNat*value b+value r2.tail := by
    have h := fullMac_exact a3 b r2.tail 0 (by simp [l2])
    change value r3=a3.toNat*value b+value r2.tail+0 at h
    simpa only [Nat.add_zero] using h
  change (r0.headD 0).toNat+radix*((r1.headD 0).toNat+
    radix*((r2.headD 0).toNat+radix*value r3))=_
  calc
    _ = (r0.headD 0).toNat+radix*((r1.headD 0).toNat+
        radix*(value r2+radix*a3.toNat*value b)) := by
      rw [h3, value_head_tail r2]
      ring
    _ = (r0.headD 0).toNat+radix*(value r1+
        radix*a2.toNat*value b+radix^2*a3.toNat*value b) := by
      rw [h2, value_head_tail r1]
      ring
    _ = value r0+radix*a1.toNat*value b+radix^2*a2.toNat*value b+
        radix^3*a3.toNat*value b := by
      rw [h1, value_head_tail r0]
      ring
    _ = _ := by rw [h0]; ring

end HermiteSVP.Lll.LimbArithmetic

#print axioms HermiteSVP.Lll.LimbArithmetic.macWords_exact
#print axioms HermiteSVP.Lll.LimbArithmetic.fourProduct_exact
