import RiscvCandidate.ExactDivTheory

/-!
The quotient window of an exact division from the top limbs of numerator and
divisor: the window drops one limb when the numerator's top limb is below the
divisor's, and it never exceeds `qBits/32 + 1` limbs for a quotient below `2^qBits`.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def Keep (a b : State) : Prop :=
  ∀ reg, (MainRegister reg ∨ reg = .x1 ∨ reg = .x10) → b.getReg reg = a.getReg reg

theorem Keep.refl (a : State) : Keep a a := fun _ _ => rfl
theorem Keep.trans {a b c : State} (ab : Keep a b) (bc : Keep b c) : Keep a c :=
  fun reg h => (bc reg h).trans (ab reg h)


theorem wordAddress_zero (base : BitVec 64) : wordAddress base 0 = base := by
  unfold wordAddress; simp

theorem ws_ne (first second p q : Nat) (hf : first < 288) (hs : second < 288) (hp : p < 4096) (hq : q < 4096)
    (different : first ≠ second) :
    wordAddress (workSlot first) p ≠ wordAddress (workSlot second) q :=
  slots_ne first second p q hf hs hp hq different

/-- The zero-numerator path. -/
theorem run_exactDiv_zero (state : State) (dest num : Nat) (negative : Bool) (nd : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1377))
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = workSlot num)
    (numStored : Stores state (workSlot num) negative nd) (hd : dest < 280) (hn : num < 280)
    (empty : nd = []) :
    ∃ finish steps, Runs Program.image state finish steps 5 ∧
      Stores finish (workSlot dest) false [] ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ Keep state finish ∧
      MemFrame state finish [dest, 280, 281] := by
  subst empty
  have length : state.getMem (workSlot num + 8#64) = BitVec.ofNat 64 0 := numStored.2.1
  have f1 := entryLoad_fields state pc
  have run1 := run_entryLoad state num (by omega) pc r11
  let s1 := entryLoad state
  have x13 : s1.getReg .x13 = s1.getReg .x0 := by rw [f1.2.1, r11, length]; rfl
  have run2 := run_beq_taken s1 1378 .x13 .x0 472 f1.1 (by decide) rfl x13
  let s2 := s1.setPC (s1.pc + signExtend13 472)
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1496) := by
    show s1.pc + signExtend13 472 = _; rw [f1.1]; decide
  have x10 : s2.getReg .x10 = workSlot dest := by
    rw [reg_pc, f1.2.2.2 .x10 (by decide), r10]
  have run3 := run_zeroPath s2 dest (by omega) pc2 x10
  have f3 := zeroPath_fields s2
  refine ⟨zeroPath s2, _, (run1.thenDo run2).thenDo run3, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by simp [Program.limbCapacity], by simp [ValidLimbs], fun _ => rfl, by simp, ?_⟩
    · rw [f3.2.1, x10]
      have : workSlot dest ≠ workSlot dest + 8#64 := by
        have := wordAddress_ne dest 0 8 (by omega) (by decide) (by decide) (by decide)
        rwa [wordAddress_zero] at this
      simp [this]
    · rw [f3.2.1, x10]; simp
    · intro i; exact absurd i.isLt (by simp)
  · rw [f3.1, reg_pc, f1.2.2.2 .x1 (by decide)]
  · intro reg _
    rw [f3.2.2, reg_pc, f1.2.2.2 reg (by rintro rfl; rcases ‹_› with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)|h|h <;> cases h)]
  · intro address outside
    rw [f3.2.1, x10]
    have h8 := outside dest (by simp) 8 (by decide)
    have h0 := outside dest (by simp) 0 (by decide)
    rw [wordAddress_zero] at h0
    unfold wordAddress at h8
    rw [if_neg h8, if_neg h0, mem_pc, f1.2.2.1]

/-- The first nonzero limb of a nonempty canonical divisor. -/
theorem first_nonzero (dd : List Nat) (nonempty : dd ≠ []) (top : dd.getLast! ≠ 0) :
    ∃ a, a < dd.length ∧ (∀ k < a, dd.getD k 0 = 0) ∧ dd.getD a 0 ≠ 0 := by
  classical
  have ex : ∃ k, dd.getD k 0 ≠ 0 := by
    refine ⟨dd.length - 1, ?_⟩
    rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?] at top
    rw [List.getD_eq_getElem?_getD]
    exact top
  refine ⟨Nat.find ex, ?_, fun k hk => ?_, Nat.find_spec ex⟩
  · by_contra h
    exact Nat.find_spec ex (List.getD_eq_default _ _ (by omega))
  · have := Nat.find_min ex hk
    simpa using this

/-- Registers outside `x1`, `x2`, `x10`, `x16..x31`. -/
def Scratch (reg : Reg) : Prop :=
  reg = .x3 ∨ reg = .x4 ∨ reg = .x5 ∨ reg = .x6 ∨ reg = .x7 ∨ reg = .x8 ∨ reg = .x9 ∨ reg = .x11 ∨
    reg = .x12 ∨ reg = .x13 ∨ reg = .x14 ∨ reg = .x15

theorem keep_scratch {a b : State} (frame : ∀ reg, ¬ Scratch reg → b.getReg reg = a.getReg reg) : Keep a b := by
  intro reg saved
  apply frame
  unfold Scratch
  rcases saved with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)|h|h <;> subst h <;> decide

theorem notScratch {reg : Reg} (h : ¬ Scratch reg) :
    reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x11 ∧
      reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
  unfold Scratch at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> exact h (by simp [e])

theorem ofNat_ne_zero_of_lt (n : Nat) (h0 : n ≠ 0) (h : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  exact h0 this

theorem stores_digits {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) :
    ∀ k < digits.length, state.getMem (wordAddress address (16 + 8 * k)) = BitVec.ofNat 64 (digits.getD k 0) := by
  intro k hk
  rw [List.getD_eq_getElem _ _ hk]
  exact stored.2.2.2.2.2.2 ⟨k, hk⟩

theorem keep_main {a b : State} (keep : Keep a b) : MainPreserved a b :=
  fun reg h => keep reg (Or.inl h)

theorem B_pow (e : Nat) : B ^ e = 2 ^ (32 * e) := by
  rw [pow_mul]; rfl

theorem length_le_bits (digits : List Nat) (bits : Nat) (nonempty : digits ≠ [])
    (top : digits.getLast! ≠ 0) (bound : limbValue digits ≤ 2 ^ bits) :
    digits.length ≤ bits / 32 + 1 := by
  have lower := limbValue_last_lower' digits nonempty top
  rw [B_pow] at lower
  have : 32 * (digits.length - 1) ≤ bits :=
    (Nat.pow_le_pow_iff_right (by norm_num)).1 (lower.trans bound)
  omega

theorem window_le_bits (V Dv q N D qBits : Nat) (hV : B ^ (N - 1) ≤ V) (hDv : Dv < B ^ D)
    (hq : V = Dv * q) (hqb : q ≤ 2 ^ qBits) : N - D + 1 ≤ qBits / 32 + 2 := by
  by_cases small : N ≤ D + 1
  · omega
  · obtain ⟨e, he⟩ : ∃ e, N - 1 = e + D := ⟨N - 1 - D, by omega⟩
    rw [he, pow_add] at hV
    have qpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; rw [hq, Nat.mul_zero] at hV
        have := Nat.mul_pos (pow_pos B_pos e) (pow_pos B_pos D); omega
      · exact h
    have lt : B ^ e * B ^ D < B ^ D * q := by
      calc B ^ e * B ^ D ≤ V := hV
        _ = Dv * q := hq
        _ < B ^ D * q := Nat.mul_lt_mul_of_pos_right hDv qpos
    have lt' : B ^ e < q := by
      rw [mul_comm] at lt
      exact Nat.lt_of_mul_lt_mul_left lt
    rw [B_pow] at lt'
    have : 32 * e < qBits :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_lt_of_le lt' hqb)
    omega

theorem dtop_address (den D : Nat) (hv : den < 288) (hD1 : 1 ≤ D) (hD : D ≤ 256) :
    BitVec.ofNat 64 D * 8#64 + workSlot den + 8#64 = wordAddress (workSlot den) (16 + 8 * (D - 1)) := by
  unfold wordAddress workSlot indexedSlot Program.basisBase
  bv_omega

theorem ntop_address (num N : Nat) (hn : num < 288) (hN1 : 1 ≤ N) (hN : N ≤ 256) :
    wordAddress (workSlot num) (8 * N) + 8#64 = wordAddress (workSlot num) (16 + 8 * (N - 1)) := by
  unfold wordAddress workSlot indexedSlot Program.basisBase
  bv_omega

/-! ### Quotient window from the top limbs -/

open ExactDivMath

/-- The most significant limb of a limb list. -/
def topLimb (digits : List Nat) : Nat := digits.getD (digits.length - 1) 0

theorem top_bounds (digits : List Nat) (valid : ValidLimbs digits) :
    topLimb digits * B ^ (digits.length - 1) ≤ limbValue digits ∧
      limbValue digits < (topLimb digits + 1) * B ^ (digits.length - 1) := by
  set V := limbValue digits
  set k := digits.length - 1
  have hlt : V < B ^ digits.length := limbValue_lt_pow digits valid
  have hdig := limbValue_digit digits valid k
  have hdivlt : V / B ^ k < B := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos _)]
    calc V < B ^ digits.length := hlt
      _ ≤ B ^ (k + 1) := Nat.pow_le_pow_right B_pos (by omega)
      _ = B * B ^ k := by ring
  rw [Nat.mod_eq_of_lt hdivlt] at hdig
  have top : V / B ^ k = topLimb digits := hdig
  rw [← top]
  constructor
  · exact Nat.div_mul_le_self V _
  · have := Nat.lt_div_mul_add (a := V) (pow_pos B_pos k)
    calc V < V / B ^ k * B ^ k + B ^ k := this
      _ = (V / B ^ k + 1) * B ^ k := by ring

theorem window_cases (V Dv q N D nT dT : ℕ) (hq : V = Dv * q) (hD : 1 ≤ D) (hDN : D ≤ N)
    (nlo : nT * B ^ (N - 1) ≤ V) (nhi : V < (nT + 1) * B ^ (N - 1))
    (dlo : dT * B ^ (D - 1) ≤ Dv) (dhi : Dv < (dT + 1) * B ^ (D - 1)) (hdT : 1 ≤ dT) :
    (nT < dT → q < B ^ (N - D)) ∧ (dT ≤ nT → B ^ (N - D) < 2 * q) := by
  have split : B ^ (N - 1) = B ^ (N - D) * B ^ (D - 1) := by rw [← pow_add]; congr 1; omega
  set X := B ^ (N - D)
  set Y := B ^ (D - 1)
  have Ypos : 0 < Y := pow_pos B_pos _
  have Dpos : 0 < Dv := lt_of_lt_of_le (Nat.mul_pos (by omega) Ypos) dlo
  rw [split] at nlo nhi
  constructor
  · intro lt
    have h1 : Dv * q < Dv * X := by
      calc Dv * q = V := hq.symm
        _ < (nT + 1) * (X * Y) := nhi
        _ ≤ dT * (X * Y) := Nat.mul_le_mul_right _ lt
        _ = (dT * Y) * X := by ring
        _ ≤ Dv * X := Nat.mul_le_mul_right _ dlo
    exact Nat.lt_of_mul_lt_mul_left h1
  · intro le
    have h1 : X * Dv < (2 * q) * Dv := by
      calc X * Dv < X * ((dT + 1) * Y) := Nat.mul_lt_mul_of_pos_left dhi (pow_pos B_pos _)
        _ = (dT + 1) * (X * Y) := by ring
        _ ≤ (2 * dT) * (X * Y) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 * nT) * (X * Y) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (nT * (X * Y)) := by ring
        _ ≤ 2 * V := Nat.mul_le_mul_left _ nlo
        _ = (2 * q) * Dv := by rw [hq]; ring
    exact Nat.lt_of_mul_lt_mul_right h1

/-- The quotient window the prepared entry extracts: one limb fewer when the numerator's
top limb is below the divisor's. -/
def preWindow (nd dd : List Nat) : Nat :=
  nd.length - dd.length + 1 - (if topLimb nd < topLimb dd then 1 else 0)

theorem preWindow_spec (nd dd : List Nat) (nvalid : ValidLimbs nd) (dvalid : ValidLimbs dd)
    (nonzero : nd ≠ []) (nonempty : dd ≠ []) (dtop : dd.getLast! ≠ 0) (ntop : nd.getLast! ≠ 0)
    (dvd : limbValue dd ∣ limbValue nd) :
    0 < preWindow nd dd ∧ preWindow nd dd ≤ nd.length - dd.length + 1 ∧
      limbValue nd / limbValue dd < B ^ preWindow nd dd ∧
      ∀ qBits, limbValue nd / limbValue dd ≤ 2 ^ qBits → preWindow nd dd ≤ qBits / 32 + 1 := by
  set N := nd.length
  set D := dd.length
  set V := limbValue nd
  set Dv := limbValue dd
  have hNpos : 0 < N := List.length_pos_of_ne_nil nonzero
  have hDpos : 0 < D := List.length_pos_of_ne_nil nonempty
  have hVlt : V < B ^ N := limbValue_lt_pow nd nvalid
  have hVge : B ^ (N - 1) ≤ V := limbValue_last_lower' nd nonzero ntop
  have hDge : B ^ (D - 1) ≤ Dv := limbValue_last_lower' dd nonempty dtop
  have hV0 : V ≠ 0 := by have := pow_pos B_pos (N - 1); omega
  obtain ⟨hDN, hqQ, hqpos⟩ := quotient_lengths V Dv N D hVlt hDge hDpos dvd hV0
  obtain ⟨q, hq⟩ := dvd
  have Dpos : 0 < Dv := lt_of_lt_of_le (pow_pos B_pos _) hDge
  have qeq : V / Dv = q := by rw [hq, Nat.mul_div_cancel_left _ Dpos]
  rw [qeq] at hqQ hqpos ⊢
  obtain ⟨nlo, nhi⟩ := top_bounds nd nvalid
  obtain ⟨dlo, dhi⟩ := top_bounds dd dvalid
  have hdT : 1 ≤ topLimb dd := by
    by_contra h
    have h0 : topLimb dd = 0 := by omega
    rw [h0, zero_add, one_mul] at dhi
    exact absurd hDge (not_le.mpr dhi)
  obtain ⟨c1, c2⟩ := window_cases V Dv q N D (topLimb nd) (topLimb dd) hq (by omega) hDN nlo nhi dlo dhi hdT
  unfold preWindow
  by_cases lt : topLimb nd < topLimb dd
  · have qlt := c1 lt
    have hND : 1 ≤ N - D := by
      by_contra h
      have : N - D = 0 := by omega
      rw [this, pow_zero] at qlt
      omega
    simp only [lt, if_true]
    refine ⟨by omega, by omega, by rwa [show N - D + 1 - 1 = N - D by omega], ?_⟩
    intro qBits hqb
    have := window_le_bits V Dv q N D qBits hVge (limbValue_lt_pow dd dvalid) hq hqb
    omega
  · simp only [lt, if_false, Nat.sub_zero]
    refine ⟨by omega, le_rfl, hqQ, ?_⟩
    intro qBits hqb
    have big := c2 (by omega)
    rw [B_pow] at big
    have : 2 * q ≤ 2 ^ (qBits + 1) := by rw [pow_succ]; omega
    have h2 : 2 ^ (32 * (N - D)) < 2 ^ (qBits + 1) := lt_of_lt_of_le big this
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    omega

end HermiteSVP.RiscvCandidate.ExactDiv
