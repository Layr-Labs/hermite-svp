import RiscvCandidate.ProgramLeafShiftMath
import RiscvCandidate.ProgramDivLoop
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramDivSeed

def packedDigits (n : Nat) : List Nat :=
  if n / limbBase ≠ 0 then [n % limbBase, n / limbBase]
  else if n ≠ 0 then [n] else []

theorem packedDigits_length (n : Nat) :
    (packedDigits n).length = (if n = 0 then 0 else 1) + (if n / limbBase = 0 then 0 else 1) := by
  unfold packedDigits
  by_cases z : n = 0
  · simp [z]
  · by_cases high : n / limbBase = 0 <;> simp [z,high]

theorem packedDigits_spec (n : Nat) (fits : n < 2^64) :
    ValidLimbs (packedDigits n) ∧
    ((packedDigits n) ≠ [] → (packedDigits n).getLast! ≠ 0) ∧ limbValue (packedDigits n) = n := by
  have hbase : 0 < limbBase := by decide
  have high : n / limbBase < limbBase := by
    apply (Nat.div_lt_iff_lt_mul hbase).2
    simpa [limbBase] using fits
  have low := Nat.mod_lt n hbase
  have total := Nat.div_add_mod n limbBase
  by_cases noHigh : n / limbBase = 0
  · have small : n < limbBase := by
      rw [noHigh,Nat.mul_zero,Nat.zero_add] at total
      rwa [total] at low
    by_cases zero : n = 0
    · simp [zero,packedDigits,ValidLimbs,limbValue]
    · simp [packedDigits,noHigh,zero,ValidLimbs,small,limbValue]
  · simp [packedDigits,noHigh,ValidLimbs,high,low,limbValue]
    omega

theorem packedWord_divrem (a b : Word) (positive : b.toNat > 0) :
    (rv64_divu a b).toNat = a.toNat / b.toNat ∧
    (rv64_remu a b).toNat = a.toNat % b.toNat := by
  have nz : b ≠ 0#64 := by rintro rfl; contradiction
  simp [rv64_divu,rv64_remu,nz,BitVec.toNat_udiv,BitVec.toNat_umod]

theorem pack_exact (hi lo : Nat) :
    (BitVec.ofNat 64 hi <<< (32 : Nat)) + BitVec.ofNat 64 lo =
      BitVec.ofNat 64 (limbBase * hi + lo) := by
  rw [wordShift, ← BitVec.ofNat_add]
  congr 1
  simp [limbBase,Nat.mul_comm]

end HermiteSVP.RiscvCandidate

namespace HermiteSVP.RiscvCandidate.PackedDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDiv ProgramDivBody
open ProgramDivSeed (memSetMem regSetMem regSetReg regZero pcSet ordinary_load ordinary_store wordNat wordLess)
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

inductive Destination where
  | quotient
  | remainder

private abbrev valueReg : Destination → Reg
  | .quotient => .x11
  | .remainder => .x12
private abbrev baseReg : Destination → Reg
  | .quotient => .x16
  | .remainder => .x10
private abbrev baseIndex : Destination → Nat
  | .quotient => 1024
  | .remainder => 1033

private def low (w : Word) : Word := w &&& 4294967295#64
private def high (w : Word) : Word := w >>> (32 : Nat)
private def indicator (w : Word) : Word := if (0#64).ult w then 1#64 else 0#64
private def lengthWord (w : Word) : Word := indicator w + indicator (high w)

private def storeInstructions (out : Destination) : List Instr :=
  let val := valueReg out
  let base := baseReg out
  [.AND .x5 val .x15, .SRLI .x6 val 32, .SD base .x5 16, .SD base .x6 24,
    .SLTU .x5 .x0 val, .SLTU .x6 .x0 .x6, .ADD .x5 .x5 .x6, .SD base .x5 8, .SD base .x0 0]

private def storeEnd (out : Destination) (s : State) : State :=
  (storeInstructions out).foldl execInstrBr s

private theorem sltu_zero (w : Word) :
    indicator w = (if w=0#64 then 0 else 1) := by
  have condition : (0#64).ult w = decide (w ≠ 0#64) := by
    simp only [BitVec.ult, BitVec.toNat_zero]
    congr 1
    apply propext
    constructor
    · intro positive zero
      rw [zero] at positive
      simp at positive
    · intro nonzero
      by_contra! h
      apply nonzero
      apply BitVec.eq_of_toNat_eq
      simpa using h
  unfold indicator
  by_cases zero : w=0#64 <;> simp [condition,zero]

private theorem store_frame (out : Destination) (s : State) (reg : Reg)
    (r5 : reg ≠ .x5) (r6 : reg ≠ .x6) :
    (storeEnd out s).getReg reg = s.getReg reg := by
  cases out <;> simp [storeEnd,storeInstructions,baseReg,valueReg,execInstrBr,
    MachineState.getReg_setPC,regSetReg,regSetMem,r5,r6]

private theorem store_pc (out : Destination) (s : State)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*baseIndex out)) :
    (storeEnd out s).pc = BitVec.ofNat 64 (4096+4*(baseIndex out+9)) := by
  cases out <;> simp [storeEnd,storeInstructions,baseReg,valueReg,execInstrBr,
    MachineState.pc_setReg,MachineState.pc_setMem,pcSet,baseIndex] at pc ⊢ <;> rw [pc] <;> rfl

private theorem store_memory (out : Destination) (s : State) (address : Word)
    (mask : s.getReg .x15 = 4294967295#64) :
    let base := s.getReg (baseReg out)
    let val := s.getReg (valueReg out)
    (storeEnd out s).getMem address =
      if address=base then 0
      else if address=base+8 then lengthWord val
      else if address=base+24 then high val
      else if address=base+16 then low val
      else s.getMem address := by
  cases out <;> simp [storeEnd,storeInstructions,baseReg,valueReg,execInstrBr,
    MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.getReg_setPC,
    memSetMem,regSetMem,regSetReg,regZero,signExtend12,mask,low,high,lengthWord,indicator] <;> rfl

private theorem run_store (out : Destination) (s : State)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*baseIndex out))
    (safe : SlotSafe (s.getReg (baseReg out))) :
    Runs Program.image s (storeEnd out s) 9 9 := by
  have atSign : accessValid (s.getReg (baseReg out)+0) 8 = true := by
    simpa [wordAddress] using slotWord_access safe 0 (by decide)
  have atLen : accessValid (s.getReg (baseReg out)+8) 8 = true :=
    slotWord_access safe 1 (by decide)
  have atLo : accessValid (s.getReg (baseReg out)+16) 8 = true :=
    slotLimb_access safe 0 (by decide)
  have atHi : accessValid (s.getReg (baseReg out)+24) 8 = true :=
    slotLimb_access safe 1 (by decide)
  apply run_path (storeInstructions out) (List.range' (baseIndex out) 9) s (by cases out <;> rfl)
  · intro i; cases out <;> fin_cases i <;> rfl
  · intro i
    cases out <;> fin_cases i <;>
      simp [storeInstructions,baseReg,valueReg,baseIndex,execInstrBr,MachineState.pc_setReg,
        MachineState.pc_setMem,pcSet] at pc ⊢ <;> rw [pc] <;> rfl
  · intro i; cases out <;> fin_cases i <;> norm_num [baseIndex, List.range']
  · intro i
    cases out <;> fin_cases i <;> try rfl
    all_goals
      apply ordinary_store
      simp [storeInstructions,baseReg,valueReg,execInstrBr,MachineState.getReg_setPC,
        regSetMem,regSetReg,signExtend12] at atSign atLen atLo atHi ⊢
      assumption
  · intro i; cases out <;> fin_cases i <;> rfl

private theorem high_value (w : Word) : (high w).toNat = w.toNat / limbBase := by
  rw [high,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,limbBase]

private theorem low_value (w : Word) : (low w).toNat = w.toNat % limbBase := by
  rw [low,BitVec.toNat_and]
  change (w.toNat &&& (2^32-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,limbBase]

private theorem indicator_value (w : Word) :
    indicator w = BitVec.ofNat 64 (if w.toNat = 0 then 0 else 1) := by
  have equivalence : w.toNat = 0 ↔ w = 0#64 := by
    constructor
    · intro zero
      apply BitVec.eq_of_toNat_eq
      simpa using zero
    · rintro rfl
      rfl
  rw [sltu_zero]
  by_cases zero : w=0#64
  · simp [zero]
  · have noNat : w.toNat ≠ 0 := fun h => zero (equivalence.mp h)
    simp [zero,noNat]

private theorem length_word (w : Word) :
    lengthWord w = BitVec.ofNat 64 (packedDigits w.toNat).length := by
  rw [lengthWord,indicator_value,indicator_value,high_value,packedDigits_length,BitVec.ofNat_add]

private theorem packedDigits_at (w : Word) (i : Nat) (inside : i < (packedDigits w.toNat).length) :
    i < 2 ∧ BitVec.ofNat 64 (packedDigits w.toNat)[i] = if i=0 then low w else high w := by
  by_cases highZero : w.toNat / limbBase = 0
  · by_cases zero : w.toNat = 0
    · simp [packedDigits,zero] at inside
    · have atZero : i=0 := by simp [packedDigits,highZero,zero] at inside; omega
      subst i
      refine ⟨by decide,?_⟩
      rw [if_pos rfl]
      apply BitVec.eq_of_toNat_eq
      have h := Nat.div_add_mod w.toNat limbBase
      rw [highZero,Nat.mul_zero,Nat.zero_add] at h
      simpa [packedDigits,highZero,zero,low_value,Nat.mod_eq_of_lt w.isLt] using h.symm
  · have small : i<2 := by simpa [packedDigits,highZero] using inside
    refine ⟨small,?_⟩
    apply BitVec.eq_of_toNat_eq
    have here : i=0 ∨ i=1 := by omega
    rcases here with rfl | rfl
    · simp [packedDigits,highZero,low_value,wordNat ((Nat.mod_lt _ (by decide : 0 < limbBase)).trans (by decide : limbBase < 2^64))]
    · have bound : w.toNat / limbBase < 2^64 := (Nat.div_le_self _ _).trans_lt w.isLt
      simp [packedDigits,highZero,high_value,wordNat bound]

private theorem stored_result (out : Destination) (s : State)
    (safe : SlotSafe (s.getReg (baseReg out)))
    (mask : s.getReg .x15 = 4294967295#64) :
    Stores (storeEnd out s) (s.getReg (baseReg out)) false
      (packedDigits (s.getReg (valueReg out)).toNat) := by
  let base := s.getReg (baseReg out)
  let value := s.getReg (valueReg out)
  have spec := packedDigits_spec value.toNat value.isLt
  refine ⟨?_,?_,?_,spec.1,fun _ => rfl,spec.2.1,?_⟩
  · change (storeEnd out s).getMem base = 0#64
    rw [store_memory out s base mask]
    simp [base]
  · change (storeEnd out s).getMem (base+8) = BitVec.ofNat 64 (packedDigits value.toNat).length
    have distinct : base+8 ≠ base := by
      have h := (wordAddress_injective safe 8 0 (by decide) (by decide)).not.mpr (by decide : (8:Nat) ≠ 0)
      simpa [wordAddress] using h
    rw [store_memory out s (base+8) mask]
    change (if base+8=base then 0 else if base+8=base+8 then lengthWord value else _) = _
    rw [if_neg distinct,if_pos rfl,length_word]
  · change (packedDigits value.toNat).length ≤ 256
    rw [packedDigits_length]
    split <;> split <;> decide
  · intro i
    change (storeEnd out s).getMem (limbAddress base i.val) = BitVec.ofNat 64 (packedDigits value.toNat)[i.val]
    rw [store_memory out s _ mask]
    have digit := packedDigits_at value i.val i.isLt
    have parts := limb_ne_headers safe i.val (by omega : i.val < 256)
    change (if limbAddress base i.val=base then _ else if limbAddress base i.val=base+8 then _
      else if limbAddress base i.val=base+24 then high value else if limbAddress base i.val=base+16 then low value else _) = _
    have notSign : limbAddress base i.val ≠ base := parts.1
    have notLength : limbAddress base i.val ≠ base+8 := parts.2
    rw [if_neg notSign,if_neg notLength,digit.2]
    have iCases : i.val=0 ∨ i.val=1 := by have := digit.1; omega
    rcases iCases with h | h
    · rw [h,if_pos rfl]
      have different : base+16 ≠ base+24 := by
        have h := (wordAddress_injective safe 16 24 (by decide) (by decide)).not.mpr (by decide : (16:Nat) ≠ 24)
        simpa [wordAddress] using h
      change (if base+16=base+24 then _ else if base+16=base+16 then _ else _) = _
      rw [if_neg different,if_pos rfl]
    · rw [h,if_neg (by decide : (1:Nat) ≠ 0)]
      change (if base+24=base+24 then _ else _) = _
      rw [if_pos rfl]

private def numeratorInstructions (n : Fin 3) : List Instr :=
  [.ADDI .x8 .x0 0, .BEQ .x20 .x0 24] ++
    (if n.val = 0 then [] else [.LD .x8 .x17 16, .BNE .x20 .x7 16]) ++
    (if n.val = 2 then [.LD .x9 .x17 24, .SLLI .x9 .x9 32, .ADD .x8 .x9 .x8] else [])

private def numeratorEnd (s : State) (n : Fin 3) : State :=
  (numeratorInstructions n).foldl execInstrBr s

private theorem numerator_fields (s : State) (n : Fin 3)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1008))
    (count : s.getReg .x20 = BitVec.ofNat 64 (32*n.val)) (limit : s.getReg .x7 = 64#64) :
    (numeratorEnd s n).pc = BitVec.ofNat 64 (4096+4*1015) ∧
    (numeratorEnd s n).getReg .x8 =
      (if n.val = 0 then 0
       else if n.val = 1 then s.getMem (s.getReg .x17+16)
       else (s.getMem (s.getReg .x17+24) <<< (32:Nat)) + s.getMem (s.getReg .x17+16)) ∧
    (∀ reg, reg≠.x8 → reg≠.x9 → (numeratorEnd s n).getReg reg = s.getReg reg) ∧
    (∀ address, (numeratorEnd s n).getMem address = s.getMem address) := by
  fin_cases n <;> simp [numeratorEnd,numeratorInstructions,execInstrBr,MachineState.getReg_setPC,
    MachineState.getMem_setPC,MachineState.getMem_setReg,regSetReg,regZero,pcSet,pc,count,limit,
    beq_iff_eq,bne_iff_ne,signExtend12,signExtend13]
  all_goals intro reg h8 h9; simp [h8,h9]

private theorem run_numerator (s : State) (n : Fin 3)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1008))
    (count : s.getReg .x20 = BitVec.ofNat 64 (32*n.val)) (limit : s.getReg .x7 = 64#64)
    (safe : SlotSafe (s.getReg .x17)) :
    Runs Program.image s (numeratorEnd s n) (numeratorInstructions n).length (numeratorInstructions n).length := by
  apply run_path _ (List.range' 1008 (numeratorInstructions n).length) _ (by simp)
  · intro i; fin_cases n <;> fin_cases i <;> rfl
  · intro i; fin_cases n <;> fin_cases i <;>
      simp [numeratorInstructions,execInstrBr,MachineState.getReg_setPC,
        regSetReg,regZero,pcSet,pc,count,limit,beq_iff_eq,bne_iff_ne,signExtend13]
  · intro i; fin_cases n <;> fin_cases i <;> norm_num [List.range', numeratorInstructions]
  · intro i; fin_cases n <;> fin_cases i <;> try rfl
    all_goals
      apply ordinary_load
      simp [numeratorInstructions,execInstrBr,signExtend12,MachineState.getReg_setPC,regSetReg,regZero,
        beq_iff_eq,bne_iff_ne,count,limit]
      first
      | exact slotLimb_access safe 0 (by decide)
      | exact slotLimb_access safe 1 (by decide)
  · intro i; fin_cases n <;> fin_cases i <;> rfl

private def divisorInstructions (two : Bool) : List Instr :=
  [.LD .x9 .x18 16, .BNE .x5 .x6 16] ++
    (if two then [.LD .x11 .x18 24, .SLLI .x11 .x11 32, .ADD .x9 .x11 .x9] else [])

private def divisorEnd (s : State) (two : Bool) : State :=
  (divisorInstructions two).foldl execInstrBr s

private theorem divisor_fields (s : State) (two : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1015))
    (count : s.getReg .x5 = if two then 2#64 else 1#64) (limit : s.getReg .x6 = 2#64) :
    (divisorEnd s two).pc = BitVec.ofNat 64 (4096+4*1020) ∧
    (divisorEnd s two).getReg .x9 =
      (if two then (s.getMem (s.getReg .x18+24) <<< (32:Nat)) + s.getMem (s.getReg .x18+16)
       else s.getMem (s.getReg .x18+16)) ∧
    (∀ reg, reg≠.x9 → reg≠.x11 → (divisorEnd s two).getReg reg = s.getReg reg) ∧
    (∀ address, (divisorEnd s two).getMem address = s.getMem address) := by
  cases two <;> simp [divisorEnd,divisorInstructions,execInstrBr,MachineState.getReg_setPC,
    MachineState.getMem_setPC,MachineState.getMem_setReg,regSetReg,pcSet,pc,count,limit,
    bne_iff_ne,signExtend12,signExtend13]
  all_goals intro reg h9 h11; simp [h9,h11]

private theorem run_divisor (s : State) (two : Bool)
    (pc : s.pc = BitVec.ofNat 64 (4096+4*1015))
    (count : s.getReg .x5 = if two then 2#64 else 1#64) (limit : s.getReg .x6 = 2#64)
    (safe : SlotSafe (s.getReg .x18)) :
    Runs Program.image s (divisorEnd s two) (divisorInstructions two).length (divisorInstructions two).length := by
  apply run_path _ (List.range' 1015 (divisorInstructions two).length) _ (by simp)
  · intro i; cases two <;> fin_cases i <;> rfl
  · intro i; cases two <;> fin_cases i <;>
      simp [divisorInstructions,execInstrBr,MachineState.getReg_setPC,
        regSetReg,pcSet,pc,count,limit,bne_iff_ne,signExtend13]
  · intro i; cases two <;> fin_cases i <;> norm_num [List.range', divisorInstructions]
  · intro i; cases two <;> fin_cases i <;> try rfl
    all_goals
      apply ordinary_load
      simp [divisorInstructions,execInstrBr,signExtend12,MachineState.getReg_setPC,regSetReg,
        bne_iff_ne,count,limit]
      first
      | exact slotLimb_access safe 0 (by decide)
      | exact slotLimb_access safe 1 (by decide)
  · intro i; cases two <;> fin_cases i <;> rfl

private def readPacked (s : State) (base : Word) (length : Nat) : Word :=
  if length=0 then 0
  else if length=1 then s.getMem (base+16)
  else (s.getMem (base+24) <<< (32:Nat)) + s.getMem (base+16)

private theorem read_packed (s : State) (base : Word) (negative : Bool) (digits : List Nat)
    (short : digits.length ≤ 2) (stored : Stores s base negative digits) :
    (readPacked s base digits.length).toNat = limbValue digits := by
  cases digits with
  | nil => simp [readPacked,limbValue]
  | cons lo tail =>
    cases tail with
    | nil =>
      have word : s.getMem (base+16) = BitVec.ofNat 64 lo := stored.2.2.2.2.2.2 ⟨0,by simp⟩
      have loBound : lo < limbBase := stored.2.2.2.1 lo (by simp)
      change (s.getMem (base+16)).toNat = _
      rw [word,
        wordNat (loBound.trans (by decide : limbBase < 2^64))]
      simp [limbValue]
    | cons hi tail =>
      cases tail with
      | nil =>
        have loWord : s.getMem (base+16) = BitVec.ofNat 64 lo := stored.2.2.2.2.2.2 ⟨0,by simp⟩
        have hiWord : s.getMem (base+24) = BitVec.ofNat 64 hi := stored.2.2.2.2.2.2 ⟨1,by simp⟩
        have loBound : lo < limbBase := stored.2.2.2.1 lo (by simp)
        have hiBound : hi < limbBase := stored.2.2.2.1 hi (by simp)
        have fits : limbBase*hi+lo < 2^64 := by unfold limbBase at *; omega
        change (((s.getMem (base+24)) <<< (32:Nat)) + s.getMem (base+16)).toNat = _
        rw [hiWord,loWord,
          pack_exact,wordNat fits]
        simp [limbValue,Nat.add_comm]
      | cons _ _ => simp at short

private def divBlock (s : State) : State :=
  [Instr.DIVU .x11 .x8 .x9, .REMU .x12 .x8 .x9, .ADDI .x15 .x0 (-1), .SRLI .x15 .x15 32].foldl execInstrBr s

private theorem run_divBlock (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1020)) :
    Runs Program.image s (divBlock s) 4 10 := by
  let q := execInstrBr s (.DIVU .x11 .x8 .x9)
  let r := execInstrBr q (.REMU .x12 .x8 .x9)
  let a := execInstrBr r (.ADDI .x15 .x0 (-1))
  let b := execInstrBr a (.SRLI .x15 .x15 32)
  have qPc : q.pc = BitVec.ofNat 64 (4096+4*1021) := by simp [q,execInstrBr,pcSet,pc]
  have rPc : r.pc = BitVec.ofNat 64 (4096+4*1022) := by simp [r,execInstrBr,pcSet,qPc]
  have aPc : a.pc = BitVec.ofNat 64 (4096+4*1023) := by simp [a,execInstrBr,pcSet,rPc]
  have qRun : Runs Program.image s q 1 4 :=
    Runs.ordinary (fetch_fast Program.image s 1020 _ (by decide) pc (by rfl)) (by rfl)
  have rRun : Runs Program.image q r 1 4 :=
    Runs.ordinary (fetch_fast Program.image q 1021 _ (by decide) qPc (by rfl)) (by rfl)
  have aRun : Runs Program.image r a 1 1 :=
    Runs.ordinary (fetch_fast Program.image r 1022 _ (by decide) rPc (by rfl)) (by rfl)
  have bRun : Runs Program.image a b 1 1 :=
    Runs.ordinary (fetch_fast Program.image a 1023 _ (by decide) aPc (by rfl)) (by rfl)
  exact ((qRun.thenDo rRun).thenDo aRun).thenDo bRun

private theorem div_fields (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1020)) :
    (divBlock s).pc = BitVec.ofNat 64 (4096+4*1024) ∧
    (divBlock s).getReg .x11 = rv64_divu (s.getReg .x8) (s.getReg .x9) ∧
    (divBlock s).getReg .x12 = rv64_remu (s.getReg .x8) (s.getReg .x9) ∧
    (divBlock s).getReg .x15 = 4294967295#64 ∧
    (∀ reg, reg≠.x11 → reg≠.x12 → reg≠.x15 → (divBlock s).getReg reg = s.getReg reg) ∧
    (∀ address, (divBlock s).getMem address = s.getMem address) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [divBlock,execInstrBr,pcSet,pc]
  · simp [divBlock,execInstrBr,MachineState.getReg_setPC,regSetReg]
  · simp [divBlock,execInstrBr,MachineState.getReg_setPC,regSetReg]
  · simp [divBlock,execInstrBr,MachineState.getReg_setPC,regSetReg,regZero,signExtend12]
  · intro reg q r mask
    simp [divBlock,execInstrBr,MachineState.getReg_setPC,regSetReg,q,r,mask]
  · intro address; rfl

private def returnInstructions : List Instr := [.ADDI .x20 .x0 0, .JAL .x0 (-700)]
private def returnEnd (s : State) : State := returnInstructions.foldl execInstrBr s

private theorem run_return (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1042)) :
    Runs Program.image s (returnEnd s) 2 2 := by
  apply run_path returnInstructions [1042,1043] s rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp [returnInstructions,execInstrBr,pcSet,pc]
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl

private theorem return_fields (s : State) (pc : s.pc = BitVec.ofNat 64 (4096+4*1042)) :
    (returnEnd s).pc = BitVec.ofNat 64 (4096+4*868) ∧ (returnEnd s).getReg .x20 = 0 ∧
    (∀ reg, reg≠.x20 → (returnEnd s).getReg reg = s.getReg reg) ∧
    (∀ address, (returnEnd s).getMem address = s.getMem address) := by
  simp [returnEnd,returnInstructions,execInstrBr,pcSet,pc,signExtend12,signExtend21,regZero,regSetReg,
    MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.getReg_setPC]
  intro reg different
  simp [different]

private theorem store_outside (kind : Destination) (s : State) (address : Word)
    (mask : s.getReg .x15 = 4294967295#64)
    (outside : OutsideSlot address (s.getReg (baseReg kind))) :
    (storeEnd kind s).getMem address = s.getMem address := by
  rw [store_memory kind s address mask]
  have sign : address ≠ s.getReg (baseReg kind) := by simpa [wordAddress] using outside 0 (by decide)
  have header : address ≠ s.getReg (baseReg kind)+8 := outside 8 (by decide)
  have highDigit : address ≠ s.getReg (baseReg kind)+24 := outside 24 (by decide)
  have lowDigit : address ≠ s.getReg (baseReg kind)+16 := outside 16 (by decide)
  rw [if_neg sign,if_neg header,if_neg highDigit,if_neg lowDigit]

theorem run_packed (entry : State) (negative : Bool) (numerator divisor : List Nat)
    (pc : entry.pc = BitVec.ofNat 64 (4096+4*1008))
    (counter : entry.getReg .x20 = BitVec.ofNat 64 (32*numerator.length))
    (dcounter : entry.getReg .x5 = BitVec.ofNat 64 divisor.length)
    (limit : entry.getReg .x6 = 2#64) (limitN : entry.getReg .x7 = 64#64)
    (destination : entry.getReg .x10 = remainderAddress)
    (ns : Stores entry (entry.getReg .x17) negative numerator)
    (ds : Stores entry (entry.getReg .x18) false divisor)
    (positive : 0 < limbValue divisor) (shortN : numerator.length ≤ 2) (shortD : divisor.length ≤ 2)
    (layout : LoopLayout entry) :
    ∃ finish steps cycles outputQ outputR, Runs Program.image entry finish steps cycles ∧
      cycles ≤ 42 ∧ LoopResult entry finish negative numerator divisor outputQ outputR := by
  let n : Fin 3 := ⟨numerator.length,by omega⟩
  let two : Bool := decide (divisor.length=2)
  have divisorHasLimb : 0 < divisor.length := by
    apply List.length_pos_of_ne_nil
    intro empty
    simp [empty,limbValue] at positive
  let scannedN := numeratorEnd entry n
  let scannedD := divisorEnd scannedN two
  have nf := numerator_fields entry n pc counter limitN
  have dCount : scannedN.getReg .x5 = if two then 2#64 else 1#64 := by
    change (numeratorEnd entry n).getReg .x5 = _
    rw [nf.2.2.1 .x5 (by decide) (by decide),dcounter]
    by_cases d2 : divisor.length=2
    · simp [two,d2]
    · have d1 : divisor.length=1 := by omega
      simp [two,d1]
  have dLimit : scannedN.getReg .x6 = 2#64 :=
    (nf.2.2.1 .x6 (by decide) (by decide)).trans limit
  have df := divisor_fields scannedN two nf.1 dCount dLimit
  have dRun := run_divisor scannedN two nf.1 dCount dLimit (by
    change SlotSafe ((numeratorEnd entry n).getReg .x18)
    rw [nf.2.2.1 .x18 (by decide) (by decide)]
    exact layout.divisorSafe)
  have numWord : (scannedD.getReg .x8).toNat = limbValue numerator := by
    change ((divisorEnd scannedN two).getReg .x8).toNat = _
    rw [df.2.2.1 .x8 (by decide) (by decide)]
    change ((numeratorEnd entry n).getReg .x8).toNat = _
    rw [nf.2.1]
    exact read_packed entry _ _ numerator shortN ns
  have denWord : (scannedD.getReg .x9).toNat = limbValue divisor := by
    change ((divisorEnd scannedN two).getReg .x9).toNat = _
    rw [df.2.1]
    have mem (address : Word) : scannedN.getMem address = entry.getMem address := nf.2.2.2 address
    have denReg : scannedN.getReg .x18 = entry.getReg .x18 := nf.2.2.1 _ (by decide) (by decide)
    rw [denReg,mem,mem]
    have exactValue := read_packed entry _ _ divisor shortD ds
    by_cases d2 : divisor.length=2
    · simpa [two,d2,readPacked] using exactValue
    · have d1 : divisor.length=1 := by omega
      simpa [two,d1,readPacked] using exactValue
  have values := packedWord_divrem (scannedD.getReg .x8) (scannedD.getReg .x9) (by rwa [denWord])
  let calculated := divBlock scannedD
  have div := div_fields scannedD df.1
  have regs (reg : Reg) (h8 : reg≠.x8) (h9 : reg≠.x9)
      (h11 : reg≠.x11) (h12 : reg≠.x12) (h15 : reg≠.x15) :
      calculated.getReg reg = entry.getReg reg :=
    (div.2.2.2.2.1 _ h11 h12 h15).trans
      ((df.2.2.1 _ h9 h11).trans (nf.2.2.1 _ h8 h9))
  have qPointer : calculated.getReg (baseReg .quotient) = entry.getReg .x16 :=
    regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have rPointer : calculated.getReg (baseReg .remainder) = remainderAddress :=
    (regs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans destination
  let qStored := storeEnd .quotient calculated
  let rStored := storeEnd .remainder qStored
  have qs : SlotSafe (calculated.getReg (baseReg .quotient)) := by rw [qPointer]; exact layout.quotientSafe
  have rPointer' : qStored.getReg (baseReg .remainder) = remainderAddress :=
    (store_frame .quotient calculated _ (by decide) (by decide)).trans rPointer
  have rs : SlotSafe (qStored.getReg (baseReg .remainder)) := by rw [rPointer']; exact layout.remainderSafe
  have maskQ := div.2.2.2.1
  have maskR := (store_frame .quotient calculated .x15 (by decide) (by decide)).trans maskQ
  have qPC := store_pc .quotient calculated div.1
  have rPC := store_pc .remainder qStored qPC
  let qDigits := packedDigits (calculated.getReg .x11).toNat
  let rDigits := packedDigits (qStored.getReg .x12).toNat
  let finish := returnEnd rStored
  have ret := return_fields rStored rPC
  have memory (address : Word) (qOutside : OutsideSlot address (entry.getReg .x16))
      (rOutside : OutsideSlot address remainderAddress) : finish.getMem address = entry.getMem address := by
    rw [ret.2.2.2 address,store_outside .remainder qStored address maskR (by rwa [rPointer']),
      store_outside .quotient calculated address maskQ (by rwa [qPointer]),
      div.2.2.2.2.2 address,df.2.2.2 address,nf.2.2.2 address]
  have qWord := stored_result .quotient calculated qs maskQ
  have rWord := stored_result .remainder qStored rs maskR
  have qValue : limbValue qDigits = limbValue numerator / limbValue divisor := by
    change limbValue (packedDigits (calculated.getReg .x11).toNat) = _
    rw [(packedDigits_spec _ (calculated.getReg .x11).isLt).2.2,div.2.1,values.1,numWord,denWord]
  have rValue : limbValue rDigits = limbValue numerator % limbValue divisor := by
    change limbValue (packedDigits (qStored.getReg .x12).toNat) = _
    rw [(packedDigits_spec _ (qStored.getReg .x12).isLt).2.2,
      store_frame .quotient calculated .x12 (by decide) (by decide),div.2.2.1,values.2,numWord,denWord]
  have boundedN : (numeratorInstructions n).length ≤ 7 := by
    generalize hn : n = nn
    fin_cases nn <;> decide
  have boundedD : (divisorInstructions two).length ≤ 5 := by
    cases two <;> decide
  let prefixRun := (run_numerator entry n pc counter limitN layout.numeratorSafe).thenDo dRun
  let writeRun := ((run_divBlock scannedD df.1).thenDo (run_store .quotient calculated div.1 qs)).thenDo
    (run_store .remainder qStored qPC rs)
  refine ⟨finish,_,_,qDigits,rDigits,(prefixRun.thenDo writeRun).thenDo (run_return rStored rPC),by omega,?_⟩
  refine ⟨ret.1,?_,?_,?_,?_,qValue,rValue,?_,ret.2.1,fun address q r _ _ => memory address q r⟩
  · rw [qPointer] at qWord
    apply stores_of_slot_memory qStored finish _ false qDigits qWord
    intro offset inside
    rw [ret.2.2.2]
    exact store_outside .remainder qStored _ maskR (by
      rw [rPointer']
      exact outside_of_disjoint layout.quotientSafe layout.remainderSafe layout.quotientRemainder offset inside)
  · rw [rPointer'] at rWord
    exact ProgramAddSubFrame.stores_mem_eq rStored finish _ false _ rWord ret.2.2.2
  · apply stores_of_slot_memory entry finish _ negative numerator ns
    intro offset inside
    exact memory _ (outside_of_disjoint layout.numeratorSafe layout.quotientSafe layout.numeratorQuotient offset inside)
      (outside_of_disjoint layout.numeratorSafe layout.remainderSafe layout.numeratorRemainder offset inside)
  · apply stores_of_slot_memory entry finish _ false divisor ds
    intro offset inside
    exact memory _ (outside_of_disjoint layout.divisorSafe layout.quotientSafe layout.quotientDivisor.symm offset inside)
      (outside_of_disjoint layout.divisorSafe layout.remainderSafe layout.divisorRemainder offset inside)
  · intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl <;>
      rw [ret.2.2.1 _ (by decide),store_frame .remainder qStored _ (by decide) (by decide),
        store_frame .quotient calculated _ (by decide) (by decide),
        regs _ (by decide) (by decide) (by decide) (by decide) (by decide)]

end HermiteSVP.RiscvCandidate.PackedDivision
