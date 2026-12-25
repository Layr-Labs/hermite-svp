import Submission.NormalizedPrefixMath
import Submission.NormalizedRoundMemory

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace HermiteSVP.Lll.NormalizedPrefixInputMemory
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32 SignedMemory LimbMemory
open NormalizedEstimate

def numerator (s : State) (m : Nat) : Nat := value (s.readWords (s.getReg .x24) (m+1))
def denominator (s : State) (m : Nat) : Nat := value (s.readWords (s.getReg .x19) m)

theorem digit_mem (s : State) (address : Word) (count i : Nat) (inside : i < count)
    (digits : Digits (s.readWords address count)) : Digit (s.getMem (address+BitVec.ofNat 64 (8*i))) := by
  rw [← readWords_get s address count i inside]
  exact digits _ (List.getElem_mem _)

theorem digit_at (s : State) (address : Word) (count i : Nat) (inside : i < count)
    (digits : Digits (s.readWords address count)) :
    (s.getMem (address+BitVec.ofNat 64 (8*i))).toNat =
      (value (s.readWords address count)/base^i)%base := by
  have member : i < (s.readWords address count).length := by simpa only [readWords_length] using inside
  have small := digits _ (List.getElem_mem member)
  rw [← value_drop _ digits i,List.drop_eq_getElem_cons member,value]
  rw [← readWords_get s address count i inside]
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem last_digit (s : State) (address : Word) (count : Nat) (positive : 0 < count)
    (digits : Digits (s.readWords address count)) :
    (s.getMem (address+BitVec.ofNat 64 (8*(count-1)))).toNat =
      value (s.readWords address count)/base^(count-1) := by
  have width := value_bound _ digits
  rw [readWords_length] at width
  have small : value (s.readWords address count)/base^(count-1) < base := by
    apply (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mpr
    have exponent : count-1+1 = count := by omega
    rw [Nat.mul_comm,← pow_succ,exponent]
    exact width
  rw [digit_at s address count (count-1) (by omega) digits,Nat.mod_eq_of_lt small]

theorem pair_address (s : State) (m : Nat) (dimension : s.getReg .x22 = BitVec.ofNat 64 m) :
    pairAddress s = s.getReg .x24+BitVec.ofNat 64 (8*m) := by
  rw [pairAddress,dimension,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 m*BitVec.ofNat 64 8+s.getReg .x24 = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm m 8,BitVec.add_comm]

theorem pair_previous (s : State) (m : Nat) (dimension : s.getReg .x22 = BitVec.ofNat 64 m)
    (positive : 0 < m) :
    pairAddress s+signExtend12 (-8 : BitVec 12) = s.getReg .x24+BitVec.ofNat 64 (8*(m-1)) := by
  rw [pair_address s m dimension]
  have equation : 8*m = 8*(m-1)+8 := by omega
  rw [equation,BitVec.ofNat_add,← BitVec.add_assoc]
  change ((s.getReg .x24+BitVec.ofNat 64 (8*(m-1)))+8#64)+(-8#64) = _
  rw [BitVec.add_assoc]
  rw [show (8#64)+(-8#64)=0#64 by decide,BitVec.add_zero]

theorem pair_previous_two (s : State) (m : Nat) (dimension : s.getReg .x22 = BitVec.ofNat 64 m)
    (two : 2 ≤ m) :
    pairAddress s+signExtend12 (-16 : BitVec 12) = s.getReg .x24+BitVec.ofNat 64 (8*(m-2)) := by
  rw [pair_address s m dimension]
  have equation : 8*m = 8*(m-2)+16 := by omega
  rw [equation,BitVec.ofNat_add,← BitVec.add_assoc]
  change ((s.getReg .x24+BitVec.ofNat 64 (8*(m-2)))+16#64)+(-16#64) = _
  rw [BitVec.add_assoc]
  rw [show (16#64)+(-16#64)=0#64 by decide,BitVec.add_zero]

theorem pair_value (s : State) (m : Nat) (dimension : s.getReg .x22 = BitVec.ofNat 64 m)
    (positive : 0 < m) (digits : Digits (s.readWords (s.getReg .x24) (m+1))) :
    (pairWord s).toNat = numerator s m/base^(m-1) := by
  have high := digit_mem s (s.getReg .x24) (m+1) m (by omega) digits
  have lower := digit_mem s (s.getReg .x24) (m+1) (m-1) (by omega) digits
  have highValue := last_digit s (s.getReg .x24) (m+1) (by omega) digits
  simp only [Nat.add_sub_cancel] at highValue
  have lowerValue := digit_at s (s.getReg .x24) (m+1) (m-1) (by omega) digits
  rw [pairWord,pair_previous s m dimension positive,pair_address s m dimension,
    digit_pair_value _ _ high lower,highValue,lowerValue]
  have split := prefix_step (numerator s m) (m-1)
  rw [show m-1+1=m by omega] at split
  exact split.symm

theorem from_memory (s : State) (m : Nat) (positive : 0 < m)
    (dimension : s.getReg .x22 = BitVec.ofNat 64 m)
    (nowrap : (s.getReg .x24).toNat+8*(m+1) ≤ 2^64)
    (mask : s.getReg .x25 = BitVec.ofNat 64 (base-1))
    (uDigits : Digits (s.readWords (s.getReg .x24) (m+1)))
    (vDigits : Digits (s.readWords (s.getReg .x19) m))
    (top : s.getReg .x27 = s.getMem (s.getReg .x19+BitVec.ofNat 64 (8*(m-1))))
    (next : 2 ≤ m → s.getReg .x28 = s.getMem (s.getReg .x19+BitVec.ofNat 64 (8*(m-2))))
    (normalized : base/2 ≤ (s.getReg .x27).toNat)
    (window : numerator s m < denominator s m*base) :
    NormalizedPrefix.Input s (numerator s m) (denominator s m) m := by
  have topValue : (s.getReg .x27).toNat = denominator s m/base^(m-1) := by
    rw [top]
    exact last_digit s (s.getReg .x19) m positive vDigits
  have topSmall : denominator s m/base^(m-1) < base := by
    rw [← topValue,top]
    exact digit_mem s (s.getReg .x19) m (m-1) (by omega) vDigits
  have denPositive : 0 < denominator s m := by
    have half : 0 < base/2 := by decide
    have quotientPositive : 0 < denominator s m/base^(m-1) := by omega
    exact Nat.pos_of_div_pos quotientPositive
  refine ⟨positive,denPositive,?_,?_,topValue,topSmall,?_,window,
    pair_value s m dimension positive uDigits,?_,?_⟩
  · rw [dimension,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : m < 2^64)]
  · rw [mask]
    rfl
  · rwa [← topValue]
  · intro two
    rw [next two]
    exact digit_at s (s.getReg .x19) m (m-2) (by omega) vDigits
  · intro two
    rw [pair_previous_two s m dimension two]
    exact digit_at s (s.getReg .x24) (m+1) (m-2) (by omega) uDigits

theorem digits_prefix (s : State) (address : Word) (n m : Nat) (within : m ≤ n)
    (digits : Digits (s.readWords address n)) : Digits (s.readWords address m) := by
  induction m generalizing n address with
  | zero => simp [MachineState.readWords,Digits]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [MachineState.readWords_succ] at digits ⊢
      intro w member
      rcases List.mem_cons.mp member with equal|tail
      · subst w;exact digits _ (by simp)
      · exact ih (address+8) n (by omega) (fun v hv => digits v (List.mem_cons_of_mem _ hv)) w tail

theorem prefix_read (s : State) (address : Word) (n : Nat) :
    (NormalizedPrefix.state s).readWords address n = s.readWords address n :=
  readWords_of_mem_eq _ _ (NormalizedPrefix.state_memory s) _ _

theorem prefix_getMem (s : State) (address : Word) :
    (NormalizedPrefix.state s).getMem address = s.getMem address :=
  congrArg (fun mem => mem address) (NormalizedPrefix.state_memory s)

theorem prefix_quotientAddress (s : State) :
    NormalizedRound.quotientAddress (NormalizedPrefix.state s) = NormalizedRound.quotientAddress s := by
  rw [NormalizedRound.quotientAddress,NormalizedPrefix.state_reserved s .x23 (by decide),
    NormalizedPrefix.state_reserved s .x21 (by decide)]
  rfl

theorem prefix_inputs (s : State) (m : Nat) :
    NormalizedRoundMemory.inputLow (NormalizedPrefix.state s) m = NormalizedRoundMemory.inputLow s m ∧
    NormalizedRoundMemory.inputDivisor (NormalizedPrefix.state s) m = NormalizedRoundMemory.inputDivisor s m ∧
    NormalizedRoundMemory.inputTop (NormalizedPrefix.state s) m = NormalizedRoundMemory.inputTop s m := by
  constructor
  · rw [NormalizedRoundMemory.inputLow,NormalizedPrefix.state_reserved s .x24 (by decide),prefix_read]
    rfl
  constructor
  · rw [NormalizedRoundMemory.inputDivisor,NormalizedPrefix.state_reserved s .x19 (by decide),prefix_read]
    rfl
  · rw [NormalizedRoundMemory.inputTop,NormalizedPrefix.state_reserved s .x24 (by decide),prefix_getMem]
    rfl

theorem prefix_layout (s : State) (m : Nat)
    (layout : NormalizedRoundMemory.Layout (s.getReg .x24) (s.getReg .x19) (NormalizedRound.quotientAddress s) m) :
    NormalizedRoundMemory.Layout ((NormalizedPrefix.state s).getReg .x24)
      ((NormalizedPrefix.state s).getReg .x19) (NormalizedRound.quotientAddress (NormalizedPrefix.state s)) m := by
  rw [NormalizedPrefix.state_reserved s .x24 (by decide),NormalizedPrefix.state_reserved s .x19 (by decide),
    prefix_quotientAddress]
  exact layout

theorem prefix_round_exact (s : State) (m : Nat)
    (input : NormalizedPrefix.Input s (numerator s m) (denominator s m) m)
    (layout : NormalizedRoundMemory.Layout (s.getReg .x24) (s.getReg .x19) (NormalizedRound.quotientAddress s) m)
    (uDigits : Digits (s.readWords (s.getReg .x24) (m+1)))
    (vDigits : Digits (s.readWords (s.getReg .x19) m)) :
    let finalState := NormalizedRound.state (NormalizedPrefix.state s) m
    Digits (finalState.readWords (s.getReg .x24) m) ∧
      value (finalState.readWords (s.getReg .x24) m) = numerator s m%denominator s m ∧
      finalState.getMem (NormalizedRoundMemory.highAddress (s.getReg .x24) m) = 0 ∧
      Digit (finalState.getMem (NormalizedRound.quotientAddress s)) ∧
      (finalState.getMem (NormalizedRound.quotientAddress s)).toNat = numerator s m/denominator s m ∧
      finalState.readWords (s.getReg .x19) m = s.readWords (s.getReg .x19) m := by
  have fields := prefix_inputs s m
  have mask : (NormalizedPrefix.state s).getReg .x25 = BitVec.ofNat 64 (base-1) := by
    rw [NormalizedPrefix.state_reserved s .x25 (by decide)]
    apply BitVec.eq_of_toNat_eq
    exact input.mask
  have htop : Digit (NormalizedRoundMemory.inputTop (NormalizedPrefix.state s) m) := by
    rw [fields.2.2]
    exact digit_mem s (s.getReg .x24) (m+1) m (by omega) uDigits
  have hlow : Digits (NormalizedRoundMemory.inputLow (NormalizedPrefix.state s) m) := by
    rw [fields.1]
    exact digits_prefix s (s.getReg .x24) (m+1) m (by omega) uDigits
  have hdivisor : Digits (NormalizedRoundMemory.inputDivisor (NormalizedPrefix.state s) m) := by
    rw [fields.2.1]
    exact vDigits
  have divisor : value (NormalizedRoundMemory.inputDivisor (NormalizedPrefix.state s) m) = denominator s m := by
    rw [fields.2.1]
    rfl
  have numeratorEq : NormalizedWindowArithmetic.window (NormalizedRoundMemory.inputLow (NormalizedPrefix.state s) m)
      (NormalizedRoundMemory.inputTop (NormalizedPrefix.state s) m) = numerator s m := by
    rw [fields.1,fields.2.2,NormalizedRoundMemory.inputWindow_value]
    rfl
  have range := input.quotient_range
  have result := NormalizedRoundMemory.state_exact (NormalizedPrefix.state s) m (prefix_layout s m layout)
    mask range.2.2 htop hlow hdivisor (by rw [divisor];exact input.vPositive)
    (by rw [numeratorEq,divisor];exact ⟨range.1,range.2.1⟩)
  dsimp only at result ⊢
  simpa only [numeratorEq,divisor,NormalizedPrefix.state_reserved s .x24 (by decide),
    NormalizedPrefix.state_reserved s .x19 (by decide),prefix_quotientAddress,fields.2.1,
    NormalizedRoundMemory.inputDivisor,prefix_read,denominator] using result

theorem prefix_round_window (s : State) (m : Nat)
    (input : NormalizedPrefix.Input s (numerator s m) (denominator s m) m)
    (layout : NormalizedRoundMemory.Layout (s.getReg .x24) (s.getReg .x19) (NormalizedRound.quotientAddress s) m)
    (uDigits : Digits (s.readWords (s.getReg .x24) (m+1)))
    (vDigits : Digits (s.readWords (s.getReg .x19) m)) :
    value ((NormalizedRound.state (NormalizedPrefix.state s) m).readWords (s.getReg .x24) (m+1)) =
      numerator s m%denominator s m := by
  have result := prefix_round_exact s m input layout uDigits vDigits
  dsimp only at result
  rw [NormalizedRoundMemory.readWindow_value,result.2.2.1]
  simpa only [show (0:Word).toNat=0 from rfl,Nat.mul_zero,Nat.add_zero] using result.2.1

theorem prefix_round_frame (s : State) (m : Nat)
    (layout : NormalizedRoundMemory.Layout (s.getReg .x24) (s.getReg .x19) (NormalizedRound.quotientAddress s) m) :
    NormalizedRoundMemory.Frame s (NormalizedRound.state (NormalizedPrefix.state s) m)
      (s.getReg .x24) (NormalizedRound.quotientAddress s) m := by
  have frame := NormalizedRoundMemory.state_frame (NormalizedPrefix.state s) m (prefix_layout s m layout)
  rw [NormalizedPrefix.state_reserved s .x24 (by decide),prefix_quotientAddress] at frame
  intro a hq hu
  exact (frame a hq hu).trans (prefix_getMem s a)

theorem prefix_round_global (s : State) (m : Nat) (r : Reg)
    (reserved : NormalizedRoundMemory.Reserved r) (apart : r ≠ .x31) :
    (NormalizedRound.state (NormalizedPrefix.state s) m).getReg r = s.getReg r := by
  rw [NormalizedRoundMemory.state_global _ _ _ reserved]
  exact NormalizedPrefix.state_reserved s r (by simp_all [NormalizedRoundMemory.Reserved])

end HermiteSVP.Lll.NormalizedPrefixInputMemory
