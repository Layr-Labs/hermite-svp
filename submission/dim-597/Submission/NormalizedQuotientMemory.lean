import Submission.NormalizedQuotient
import Submission.NormalizedBufferInvariant

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HermiteSVP.Lll.NormalizedQuotientMemory
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32 Digit32MemorySplice SignedMemory LimbMemory
open NormalizedBufferInvariant

theorem tail_read (s : State) (m : Nat) (address : Word) (count : Nat) :
    (NormalizedQuotient.state s m).readWords address count =
      (NormalizedQuotient.reducedState s m).readWords address count :=
  readWords_of_mem_eq _ _ (NormalizedQuotient.state_memory s m) _ _

theorem tail_mem (s : State) (m : Nat) (address : Word) :
    (NormalizedQuotient.state s m).getMem address =
      (NormalizedQuotient.reducedState s m).getMem address :=
  congrArg (fun mem => mem address) (NormalizedQuotient.state_memory s m)

theorem current_layout {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV) :
    NormalizedRoundMemory.Layout (s.getReg .x24) (s.getReg .x19) (NormalizedRound.quotientAddress s) m := by
  have inside : j < k := by have bound := current.remaining_le;omega
  rw [current.header.window (by omega),Nat.add_sub_cancel,current.header.divisor,current.header.quotientAddress]
  exact layout.window j inside

theorem current_frame {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV) :
    NormalizedRoundMemory.Frame s (NormalizedQuotient.state s m) (atOffset u j) (atOffset q j) m := by
  have frame := (NormalizedPrefixInputMemory.prefix_round_frame s m (current_layout layout current)).of_mem
    (NormalizedQuotient.state_memory s m)
  rw [current.header.window (by omega),Nat.add_sub_cancel,current.header.quotientAddress] at frame
  exact frame

theorem u_outside {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV) :
    Outside s (NormalizedQuotient.state s m) u (m+k) j (m+1) := by
  have inside : j < k := by have bound := current.remaining_le;omega
  intro i hi outside
  apply current_frame layout current
  · exact (layout.qu j inside i hi).symm
  · intro h hh
    change atOffset u i ≠ atOffset (atOffset u j) h
    rw [offset_add]
    apply Digit32Loop.word_apart u (m+k) layout.uFits i (j+h) hi (by omega)
    rcases outside with below|above <;> omega

theorem q_outside {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV) :
    Outside s (NormalizedQuotient.state s m) q k j 1 := by
  have inside : j < k := by have bound := current.remaining_le;omega
  intro i hi outside
  apply current_frame layout current
  · apply Digit32Loop.word_apart q k layout.qFits i j hi inside
    rcases outside with below|above <;> omega
  · intro h hh
    change atOffset q i ≠ atOffset (atOffset u j) h
    rw [offset_add]
    exact layout.qu i hi (j+h) (by omega)

theorem divisor_frame {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV)
    (i : Nat) (inside : i < m) :
    (NormalizedQuotient.state s m).getMem (atOffset v i) = s.getMem (atOffset v i) := by
  have stage : j < k := by have bound := current.remaining_le;omega
  apply current_frame layout current
  · exact (layout.qv j stage i inside).symm
  · intro h hh
    change atOffset v i ≠ atOffset (atOffset u j) h
    rw [offset_add]
    exact (layout.uv (j+h) (by omega) i inside).symm

theorem next_header {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV) :
    Header (NormalizedQuotient.state s m) u v q m j := by
  have stage : j < k := by have bound := current.remaining_le;omega
  have counter : s.getReg .x23 = BitVec.ofNat 64 j := by simpa using current.header.counter (by omega)
  have window : s.getReg .x24 = atOffset u j := by simpa using current.header.window (by omega)
  have nonzero (positive : 0 < j) : s.getReg .x23 ≠ 0 := by
    rw [counter]
    intro same
    have equal := congrArg BitVec.toNat same
    have fits : j < 2^64 := by have bound := layout.qFits;omega
    have zero : j = 0 := by simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,show (0:Word).toNat=0 from rfl] using equal
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [NormalizedQuotient.state_reserved s m .x19 (by simp [NormalizedQuotient.Reserved]) (by decide)];exact current.header.divisor
  · rw [NormalizedQuotient.state_reserved s m .x21 (by simp [NormalizedQuotient.Reserved]) (by decide)];exact current.header.quotient
  · rw [NormalizedQuotient.state_reserved s m .x22 (by simp [NormalizedQuotient.Reserved]) (by decide)];exact current.header.dimension
  · rw [NormalizedQuotient.state_reserved s m .x25 (by simp [NormalizedQuotient.Reserved]) (by decide)];exact current.header.mask
  · rw [NormalizedQuotient.state_reserved s m .x27 (by simp [NormalizedQuotient.Reserved]) (by decide),
      divisor_frame layout current (m-1) (by have positive := layout.mPositive;omega)]
    exact current.header.top
  · intro two
    rw [NormalizedQuotient.state_reserved s m .x28 (by simp [NormalizedQuotient.Reserved]) (by decide),
      divisor_frame layout current (m-2) (by omega)]
    exact current.header.next two
  · rw [NormalizedQuotient.state_reserved s m .x27 (by simp [NormalizedQuotient.Reserved]) (by decide)]
    exact current.header.normalized
  · intro positive
    rw [NormalizedQuotient.state_counter s m (nonzero positive),counter]
    have equation : j = (j-1)+1 := by omega
    conv_lhs => rw [equation,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · intro positive
    rw [NormalizedQuotient.state_window s m (nonzero positive),window]
    unfold atOffset
    have equation : 8*j = 8*(j-1)+8 := by omega
    rw [equation,BitVec.ofNat_add,← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _

theorem step {s : State} {u v q : Word} {m k j originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k (j+1) originalN originalV) :
    Invariant (NormalizedQuotient.state s m) u v q m k j originalN originalV := by
  have inside : j < k := by have bound := current.remaining_le;omega
  have window : s.getReg .x24 = atOffset u j := by simpa using current.header.window (by omega)
  have uDigits : Digits (s.readWords (s.getReg .x24) (m+1)) := by
    rw [window]
    exact digits_window s u (m+k) j (m+1) (by omega) current.uDigits
  have vDigits : Digits (s.readWords (s.getReg .x19) m) := by rw [current.header.divisor];exact current.vDigits
  have exactResult := NormalizedPrefixInputMemory.prefix_round_exact s m (current.input layout)
    (current_layout layout current) uDigits vDigits
  have wholeWindow := NormalizedPrefixInputMemory.prefix_round_window s m (current.input layout)
    (current_layout layout current) uDigits vDigits
  have divisorEq : NormalizedPrefixInputMemory.denominator s m = originalV := by
    rw [NormalizedPrefixInputMemory.denominator,current.header.divisor,current.divisorValue]
  have numeratorEq : NormalizedPrefixInputMemory.numerator s m = value (s.readWords u (m+k))/base^j := by
    rw [NormalizedPrefixInputMemory.numerator,window]
    exact window_div s u (m+k) j (m+1) (by omega) current.uDigits current.high_zero
  dsimp only at exactResult
  rw [window,current.header.divisor,current.header.quotientAddress,divisorEq,numeratorEq] at exactResult
  rw [window,divisorEq,numeratorEq] at wholeWindow
  have lowDigits : Digits ((NormalizedQuotient.state s m).readWords (atOffset u j) m) := by
    rw [tail_read]
    exact exactResult.1
  have highZero : (NormalizedQuotient.state s m).getMem (NormalizedRoundMemory.highAddress (atOffset u j) m) = 0 := by
    rw [tail_mem]
    exact exactResult.2.2.1
  apply current.step_of_window layout (next_header layout current) (u_outside layout current) (q_outside layout current)
  · rw [tail_read]
    exact exactResult.2.2.2.2.2
  · apply digits_of_mem
    intro i hi
    by_cases low : i < m
    · exact NormalizedPrefixInputMemory.digit_mem _ (atOffset u j) m i low lowDigits
    · have index : i = m := by omega
      subst i
      change Digit ((NormalizedQuotient.state s m).getMem (NormalizedRoundMemory.highAddress (atOffset u j) m))
      rw [highZero]
      change (0:Nat) < base
      decide
  · rw [tail_mem]
    exact exactResult.2.2.2.1
  · rw [tail_read]
    exact wholeWindow
  · rw [tail_mem]
    exact exactResult.2.2.2.2.1

def run (m : Nat) : Nat → State → State
  | 0,s => s
  | remaining+1,s => run m remaining (NormalizedQuotient.state s m)

theorem run_invariant {s : State} {u v q : Word} {m k remaining originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k remaining originalN originalV) :
    Invariant (run m remaining s) u v q m k 0 originalN originalV := by
  induction remaining generalizing s with
  | zero => exact current
  | succ remaining ih => exact ih (step layout current)

theorem run_exact {s : State} {u v q : Word} {m k remaining originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k remaining originalN originalV) :
    value ((run m remaining s).readWords q k) = originalN/originalV ∧
      value ((run m remaining s).readWords u (m+k)) = originalN%originalV :=
  (run_invariant layout current).complete

theorem run_frame {s : State} {u v q : Word} {m k remaining originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k remaining originalN originalV)
    (address : Word) (outsideU : ∀ i < m+k, address ≠ atOffset u i)
    (outsideQ : ∀ i < k, address ≠ atOffset q i) :
    (run m remaining s).getMem address = s.getMem address := by
  induction remaining generalizing s with
  | zero => rfl
  | succ j ih =>
    have inside : j < k := by have bound := current.remaining_le;omega
    have first : (NormalizedQuotient.state s m).getMem address = s.getMem address := by
      apply current_frame layout current address (outsideQ j inside)
      intro i hi
      change address ≠ atOffset (atOffset u j) i
      rw [offset_add]
      exact outsideU (j+i) (by omega)
    exact (ih (step layout current)).trans first

theorem run_divisor {s : State} {u v q : Word} {m k remaining originalN originalV : Nat}
    (layout : Layout u v q m k) (current : Invariant s u v q m k remaining originalN originalV) :
    (run m remaining s).readWords v m = s.readWords v m := by
  apply readWords_of_frame
  intro i hi
  apply run_frame layout current
  · intro j hj;exact (layout.uv j hj i hi).symm
  · intro j hj;exact (layout.qv j hj i hi).symm

theorem run_register (s : State) (m remaining : Nat) (r : Reg)
    (reserved : NormalizedQuotient.Reserved r) (apart : r ≠ .x23 ∧ r ≠ .x24) :
    (run m remaining s).getReg r = s.getReg r := by
  induction remaining generalizing s with
  | zero => rfl
  | succ remaining ih =>
    exact (ih (NormalizedQuotient.state s m)).trans (NormalizedQuotient.state_reserved s m r reserved apart)

end HermiteSVP.Lll.NormalizedQuotientMemory
