import Submission.WideOutput
import Submission.Digit32ShiftMemory
import SignedEncoding

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice
open LimbMemory SignedMemory

def pair (ws : List Word) : Word := ws[0]?.getD 0 ||| (ws[1]?.getD 0 <<< 32)
def mask (negative : Bool) : Word := if negative then BitVec.allOnes 64 else 0
def initialCarry (negative : Bool) : Word := if negative then 1 else 0
def nextCarry (x c : Word) : Word := if (x+c).ult x then 1 else 0
def remaining (negative : Bool) (magnitude : Nat) (c : Word) : Int :=
  (if negative then -(magnitude:Int)-1 else (magnitude:Int)) + c.toNat

theorem pair_split (ws : List Word) (digits : Digit32.Digits ws) :
    Digit32.value ws=(pair ws).toNat+2^64*Digit32.value (ws.drop 2) := by
  match ws with
  | [] => rfl
  | [a] => simp [pair,Digit32.value]
  | a::b::tail =>
    have exactPair := Digit32ShiftMemory.rightCombined_toNat a b (digits a (by simp)) (digits b (by simp))
    change Digit32.value (a::b::tail) = (a ||| b <<< 32).toNat+2^64*Digit32.value tail
    unfold Digit32ShiftMemory.rightCombined at exactPair
    rw [BitVec.or_comm,exactPair]
    simp only [Digit32.value, Digit32.base]
    ring

theorem remaining_zero (neg : Bool) (ws : List Word) :
    remaining neg (Digit32.value ws) (initialCarry neg)=Digit32Cell.signedValue neg ws := by
  cases neg <;> simp [remaining,initialCarry,Digit32Cell.signedValue]

theorem next_small (x c : Word) : (nextCarry x c).toNat≤1 := by
  unfold nextCarry
  split <;> decide

theorem carry_split (w c : Word) (small : c.toNat≤1) :
    w.toNat+c.toNat=(w+c).toNat+2^64*(nextCarry w c).toNat := by
  simp only [nextCarry,BitVec.ult_iff_lt,BitVec.lt_def,BitVec.toNat_add]
  split <;> norm_num <;> omega

theorem convert (ws : List Word) (digits : Digit32.Digits ws) (neg : Bool)
    (c : Word) (small : c.toNat≤1) :
    let w := pair ws ^^^ mask neg
    let z := remaining neg (Digit32.value ws) c
    w+c=BitVec.ofInt 64 z ∧ remaining neg (Digit32.value (ws.drop 2)) (nextCarry w c)=z/(2^64) := by
  let w := pair ws ^^^ mask neg
  let z := remaining neg (Digit32.value ws) c
  let zz := remaining neg (Digit32.value (ws.drop 2)) (nextCarry w c)
  have splitNat := pair_split ws digits
  have carried := carry_split w c small
  have equation : z=((w+c).toNat:Int)+2^64*zz := by
    unfold z zz remaining
    have masked : w.toNat=if neg then 2^64-1-(pair ws).toNat else (pair ws).toNat := by
      cases neg
      · simp [w,mask]
      · change (pair ws ^^^ BitVec.allOnes 64).toNat = 2^64-1-(pair ws).toNat
        rw [BitVec.xor_allOnes,BitVec.toNat_not]
    split <;> split_ifs at * <;> omega
  change (w+c)=BitVec.ofInt 64 z ∧ zz=z/(2^64)
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    norm_num
    omega
  · omega

def shifted (x : Int) (k : Nat) : Int := x / 2^(64*k)

theorem shifted_zero (x : Int) : shifted x 0=x := by simp [shifted]
theorem shifted_succ (x : Int) (k : Nat) : shifted x (k+1)=shifted x k/2^64 := by
  unfold shifted
  rw [Int.ediv_ediv_of_nonneg (by positivity), Nat.mul_succ, pow_add]

theorem shifted_word (x : Int) (k : Nat) : BitVec.ofInt 64 (shifted x k)=signedLimb x k := by
  cases k
  · rw [shifted_zero,signedLimb]
  · rfl

theorem read_pair (s : State) (p : Word) (used i : Nat) :
    pair ((s.readWords p used).drop i)=
      (if i<used then s.getMem (atOffset p i) else 0) |||
      ((if i+1<used then s.getMem (atOffset p (i+1)) else 0) <<< 32) := by
  have entry (j : Nat) : (s.readWords p used)[j]?.getD 0 = if j<used then s.getMem (atOffset p j) else 0 := by
    split
    · rename_i h
      rw [List.getElem?_eq_getElem (by rw [readWords_length];exact h)]
      exact readWords_get s p used j h
    · rename_i h
      rw [List.getElem?_eq_none (by rw [readWords_length];omega)]
      rfl
  simp only [pair,List.getElem?_drop, Nat.add_zero,entry]

end HermiteSVP.Lll.WideOutput
