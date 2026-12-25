import Submission.Digit32MultiplyPrepare

namespace HermiteSVP.Lll.Digit32FullMultiply
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution SignedMemory LimbMemory Digit32MultiplyRow
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

private theorem rows_last_pointer (m n : Nat) (positive : 0<m) (s : State) :
    (rows m n s).getReg .x20=s.getReg .x27+BitVec.ofNat 64 (8*(m+n-1)) := by
  induction m generalizing s with
  | zero => omega
  | succ m ih =>
    rw [rows_succ]
    by_cases empty : m=0
    · subst m
      rw [rows_zero,Digit32MultiplyRow.row,finish_register _ .x20 (by simp),core_pointer]
      congr 2 <;> omega
    · have h := ih (by omega) (Digit32MultiplyRow.row n s)
      rw [(row_pointers n s).2.1] at h
      rw [h]
      have eq : 8+8*(m+n-1)=8*((m+1)+n-1) := by omega
      simpa [BitVec.ofNat_add,BitVec.add_assoc] using congrArg (fun k => s.getReg .x27+BitVec.ofNat 64 k) eq

theorem magnitude_register (m n : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x18,.x19,.x20,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x31]) :
    (magnitudeState m n s).getReg r=s.getReg r := by
  rw [magnitudeState,rows_register m n (prepareState m n s) r (by simp_all),prepare_register m n s r (by simp_all)]

theorem magnitude_base (m n : Nat) (s : State) : (magnitudeState m n s).getReg .x19=s.getReg .x20 := by
  rw [magnitudeState,rows_register m n (prepareState m n s) .x19 (by simp),(prepare_pointers m n s).2.2.1]

theorem magnitude_pointer (m n : Nat) (positive : 0<m) (s : State) :
    (magnitudeState m n s).getReg .x20=s.getReg .x20+BitVec.ofNat 64 (8*(m+n-1)) := by
  rw [magnitudeState,rows_last_pointer m n positive,(prepare_pointers m n s).2.2.2]

theorem magnitude_count (m n : Nat) (s : State)
    (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n) :
    (magnitudeState m n s).getReg .x31=BitVec.ofNat 64 (m+n) := by
  rw [magnitudeState,rows_register m n (prepareState m n s) .x31 (by simp),(prepare_counts m n s am bn).2.2]

theorem magnitude_sign (m n : Nat) (s : State) : (magnitudeState m n s).getReg .x28=
    LimbArithmetic.bitWord (wordSign (s.getMem (s.getReg .x18-8)) ^^ wordSign (s.getMem (s.getReg .x19-8))) := by
  rw [magnitudeState,rows_register m n (prepareState m n s) .x28 (by simp),prepare_sign]

theorem magnitude_pc (m n : Nat) (mp : 0<m) (np : 0<n) (bound : m+n<2^64)
    (s : State) (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (start : Nat) (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (magnitudeState m n s).pc=BitVec.ofNat 64 (4096+4*(start+40)) := by
  exact rows_pc start m n np (by omega) (by omega) (prepareState m n s)
    (prepare_counts m n s am bn).1 (prepare_counts m n s am bn).2.1
    (by simpa only [rowsPC,show m≠0 by omega,ite_false] using prepare_pc m n (by omega) bound s am bn start pc)

theorem magnitude_at (outer : Image) (start : Nat) (bounded : start+53<2^40)
    (codeAt : ∀ j<53,outer.code[start+j]?=image.code[j]?)
    (m n : Nat) (mp : 0<m) (np : 0<n) (bound : m+n<2^64)
    (s : State) (am : s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 m)
    (bn : s.getMem (s.getReg .x19-16)=BitVec.ofNat 64 n)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat) (regions : Option MemoryRegions)
    (a : HeaderAccess outer regions (s.getReg .x18)) (b : HeaderAccess outer regions (s.getReg .x19))
    (zeroAccess : Digit32ZeroLoop.Access outer regions (s.getReg .x20) (m+n))
    (rowAccess : RowsAccess outer regions (s.getReg .x18) (s.getReg .x19) (s.getReg .x20) m n) :
    execute outer (13+4*(m+n)+(13*n+10)*m+fuel) s regions=
      (execute outer fuel (magnitudeState m n s) regions).charge (13+4*(m+n)+(14*n+10)*m) := by
  have count := prepare_counts m n s am bn
  have access : RowsAccess outer regions ((prepareState m n s).getReg .x24) ((prepareState m n s).getReg .x25)
      ((prepareState m n s).getReg .x27) m n := by
    rw [(prepare_pointers m n s).1,(prepare_pointers m n s).2.1,(prepare_pointers m n s).2.2.2]
    exact rowAccess
  have last := rows_at outer start bounded codeAt regions m n np (by omega) (by omega) (prepareState m n s)
    count.1 count.2.1 (by simpa only [rowsPC,show m≠0 by omega,ite_false] using prepare_pc m n (by omega) bound s am bn start pc)
    access fuel
  rw [show 13+4*(m+n)+(13*n+10)*m+fuel=13+4*(m+n)+((13*n+10)*m+fuel) by omega,
    prepare_at outer start bounded codeAt m n (by omega) bound s am bn pc _ regions a b zeroAccess,last,charge_add]
  rfl

theorem magnitude_values (m n : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*(m+n)≤2^64)
    (apartA : Apart (s.getReg .x20) (m+n) (s.getReg .x18) m)
    (apartB : Apart (s.getReg .x20) (m+n) (s.getReg .x19) n)
    (digitsA : Digit32.Digits (s.readWords (s.getReg .x18) m))
    (digitsB : Digit32.Digits (s.readWords (s.getReg .x19) n)) :
    Digit32.Digits ((magnitudeState m n s).readWords (s.getReg .x20) (m+n)) ∧
    Digit32.value ((magnitudeState m n s).readWords (s.getReg .x20) (m+n))=
      Digit32.value (s.readWords (s.getReg .x18) m)*Digit32.value (s.readWords (s.getReg .x19) n) := by
  have p := prepare_pointers m n s
  have aa : Apart ((prepareState m n s).getReg .x27) (n+m) ((prepareState m n s).getReg .x24) m := by
    rw [p.2.2.2,p.1,Nat.add_comm n m];exact apartA
  have ab : Apart ((prepareState m n s).getReg .x27) (n+m) ((prepareState m n s).getReg .x25) n := by
    rw [p.2.2.2,p.2.1,Nat.add_comm n m];exact apartB
  have da : Digit32.Digits ((prepareState m n s).readWords ((prepareState m n s).getReg .x24) m) := by
    rw [p.1,prepare_reads m n s _ m apartA];exact digitsA
  have db : Digit32.Digits ((prepareState m n s).readWords ((prepareState m n s).getReg .x25) n) := by
    rw [p.2.1,prepare_reads m n s _ n apartB];exact digitsB
  have dz : Digit32.Digits ((prepareState m n s).readWords ((prepareState m n s).getReg .x27) n) := by
    rw [p.2.2.2,prepare_zero_prefix m n s nowrap n (by omega)]
    simp [Digit32.Digits,Digit32.Digit,Digit32.base]
  have h := rows_values m n (prepareState m n s) (by rw [p.2.2.2,Nat.add_comm n m];exact nowrap) aa ab da db dz
  rw [p.2.2.2,p.1,p.2.1,prepare_reads m n s _ m apartA,prepare_reads m n s _ n apartB,
    prepare_zero_prefix m n s nowrap n (by omega),Digit32Cell.value_zeroes,Nat.zero_add] at h
  exact h

theorem magnitude_frame (m n : Nat) (s : State)
    (nowrap : (s.getReg .x20).toNat+8*(m+n)≤2^64)
    (apartB : Apart (s.getReg .x20) (m+n) (s.getReg .x19) n)
    (address : Word) (outside : ∀ i<m+n,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) :
    (magnitudeState m n s).getMem address=s.getMem address := by
  have p := prepare_pointers m n s
  have ab : Apart ((prepareState m n s).getReg .x27) (n+m) ((prepareState m n s).getReg .x25) n := by
    rw [p.2.2.2,p.2.1,Nat.add_comm n m];exact apartB
  have h := rows_frame m n (prepareState m n s) (by rw [p.2.2.2,Nat.add_comm n m];exact nowrap) ab address
    (by rw [p.2.2.2,Nat.add_comm n m];exact outside)
  exact h.trans (prepare_frame m n s address outside)

end HermiteSVP.Lll.Digit32FullMultiply
