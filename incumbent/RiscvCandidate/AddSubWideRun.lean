import RiscvCandidate.MulWideRun
import RiscvCandidate.AddSubWideCode

/-!
The full `addsub` block: frame-free signed addition and subtraction.
-/
namespace HermiteSVP.RiscvCandidate.AddSubWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def signW (s : Bool) : BitVec 64 := if s then 1 else 0

/-- A canonical digit string from an array whose top digit is nonzero. -/
theorem canon_digits (g : ℕ → ℕ) (hg : ∀ x, g x < B) (n : ℕ) (top : 1 ≤ n → g (n - 1) ≠ 0) :
    ValidLimbs (digitList g 0 n) ∧ limbValue (digitList g 0 n) = arrVal g n ∧
    (digitList g 0 n ≠ [] → (digitList g 0 n).getLast! ≠ 0) ∧ (digitList g 0 n).length = n := by
  refine ⟨digitList_valid g hg 0 n, by rw [digitList_value, winVal_zero_start], fun ne => ?_,
    digitList_length _ _ _⟩
  have : 1 ≤ n := by
    by_contra h; apply ne; rw [show n = 0 by omega]; rfl
  rw [digitList_getLast g n this]; exact top this

theorem top_of_lower (g : ℕ → ℕ) (hg : ∀ x, g x < B) (n V : ℕ) (hV : arrVal g n = V)
    (lo : 1 ≤ n → B ^ (n - 1) ≤ V) : 1 ≤ n → g (n - 1) ≠ 0 := by
  intro h z
  have e : arrVal g n = arrVal g (n - 1) := by
    rw [show n = (n - 1) + 1 by omega, arrVal, Nat.add_sub_cancel, z, zero_mul, add_zero]
  have := arrVal_lt g (n - 1) (fun j _ => hg j)
  have := lo h
  omega

def dig (d : List Nat) : ℕ → ℕ := fun k => d.getD k 0

theorem dig_lt (d : List Nat) (valid : ValidLimbs d) (x : ℕ) : dig d x < B := getD_lt d valid x

theorem dig_zero (d : List Nat) (x : ℕ) (h : d.length ≤ x) : dig d x = 0 := by
  unfold dig; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem arrVal_dig (d : List Nat) (valid : ValidLimbs d) (n : ℕ) (hn : d.length ≤ n) :
    arrVal (dig d) n = limbValue d := by
  rw [← arrVal_stored d valid n hn]
  apply arrVal_congr; intro j _; unfold fz dig; split
  · rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-! ### Addition exit -/

theorem add_after_go (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (a b : ℕ → ℕ) (ha : ∀ x, a x < B) (hb : ∀ x, b x < B) (la lb : Nat) (hla : la < 256) (hle : lb ≤ la)
    (hb0 : ∀ x, lb ≤ x → b x = 0) (s : Bool) (VA VB : Nat)
    (hVA : arrVal a la = VA) (hVB : arrVal b lb = VB) (lowA : 1 ≤ la → B ^ (la - 1) ≤ VA)
    (zeroSign : la = 0 → s = false)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * goBase false))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 la) (r8 : state.getReg .x8 = BitVec.ofNat 64 lb)
    (r5 : state.getReg .x5 = signW s)
    (xmem : ∀ x < la, state.getMem (limbA X x) = BitVec.ofNat 64 (a x))
    (ymem : ∀ x < lb, state.getMem (limbA Y x) = BitVec.ofNat 64 (b x)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps = 19 + 11 * lb + 8 * (la - lb) ∧
      (∃ out, Stores finish D s out ∧ limbValue out = VA + VB ∧ out.length ≤ la + 1) ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧
      (∀ reg, ¬ MulScratch reg → finish.getReg reg = state.getReg reg) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
        finish.getMem address = state.getMem address) := by
  obtain ⟨s1, run1, pc1, x14, x4, memD, dmem, frame1, regs1⟩ :=
    run_go false state D X Y sD sX sY sepX sepY a b ha hb la lb hla hle hb0 pc r10 r11 r12 r7 r8 xmem ymem
  obtain ⟨c1, dl, _, val⟩ := addStep_spec a b ha hb la
  set o := (addStep a b la).1
  set c := (addStep a b la).2
  have opE : opStep false a b la = addStep a b la := rfl
  rw [opE] at x4 dmem
  have x10 : s1.getReg .x10 = D := by
    rw [regs1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r10]
  have x7 : s1.getReg .x7 = BitVec.ofNat 64 la := by
    rw [regs1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r7]
  have fF := afinEnd_fields s1 D x10
  have runF := run_afin s1 D sD la hla (by rw [pc1]; rfl) x10 x14
  have run := run1.thenDo runF
  have bfull : arrVal b la = VB := by
    rw [← hVB, show la = lb + (la - lb) by omega]
    exact arrVal_trunc b lb (la - lb) (fun x h1 _ => hb0 x h1)
  have total : arrVal o la + c * B ^ la = VA + VB := by rw [val, hVA, bfull]
  let g := Function.update o la c
  let n := la + c
  have hg : ∀ x, g x < B := by
    intro x; by_cases h : x = la
    · subst h; show Function.update o x c x < B; rw [Function.update_self]; have := B_eq; omega
    · show Function.update o la c x < B; rw [Function.update_of_ne h]; exact dl x
  have gval : arrVal g n = VA + VB := by
    rw [← total]
    rcases (show c = 0 ∨ c = 1 by omega) with h | h
    · show arrVal g (la + c) = _; rw [h, Nat.add_zero, zero_mul, add_zero]
      exact arrVal_update_low o la c
    · show arrVal g (la + c) = _; rw [h, arrVal, arrVal_update_low]
      show _ + Function.update o la c la * _ = _; rw [Function.update_self, h]
  have glow : 1 ≤ n → B ^ (n - 1) ≤ VA + VB := by
    intro hn
    rcases (show c = 0 ∨ c = 1 by omega) with h | h
    · have e : n = la + c := rfl
      have := lowA (by omega)
      show B ^ (la + c - 1) ≤ _; rw [h, Nat.add_zero]; omega
    · show B ^ (la + c - 1) ≤ _; rw [← total, h, Nat.add_sub_cancel, one_mul]; exact Nat.le_add_left _ _
  obtain ⟨valid, value, last, len⟩ := canon_digits g hg n (top_of_lower g hg n _ gval glow)
  have nD : ∀ x, x < 500 → limbA D x ≠ D := fun x hx e =>
    wa_ne sD (16 + 8 * x) 0 (by omega) (by omega) (by omega) (by rw [D_wa]; exact e)
  have nD8 : ∀ x, x < 500 → limbA D x ≠ D + 8#64 := fun x hx e =>
    wa_ne sD (16 + 8 * x) 8 (by omega) (by omega) (by omega) e
  have D8 : D ≠ D + 8#64 := fun e => wa_ne sD 0 8 (by omega) (by omega) (by omega) (by rw [D_wa]; exact e)
  refine ⟨_, _, run, by omega, ⟨digitList g 0 n, ⟨?_, ?_, ?_, valid, ?_, last, ?_⟩, value.trans gval, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [fF.2.1, if_neg D8, if_neg (by rw [x14]; exact fun e => nD la (by omega) e.symm), memD, r5]
    cases s <;> rfl
  · rw [fF.2.1, if_pos (show D + 8 = D + 8#64 from rfl), x7, x4, len, BitVec.ofNat_add_ofNat]
  · rw [len]; show la + c ≤ 256; omega
  · intro e
    have : n = 0 := by rw [← len, e]; rfl
    have e2 : n = la + c := rfl
    exact zeroSign (by omega)
  · rintro ⟨iv, ih⟩
    have hi : iv < n := by rw [len] at ih; exact ih
    have e2 : n = la + c := rfl
    show (afinEnd s1).getMem (limbA D iv) = _
    rw [digitList_getElem, Nat.zero_add, fF.2.1, if_neg (nD8 iv (by omega)), x14]
    by_cases h : iv = la
    · subst h; rw [if_pos rfl, x4]; show _ = BitVec.ofNat 64 (Function.update o iv c iv)
      rw [Function.update_self]
    · rw [if_neg (limbA_ne' sD iv la (by omega) (by omega) h), dmem iv (by omega)]
      show _ = BitVec.ofNat 64 (Function.update o la c iv); rw [Function.update_of_ne h]
  · rw [len]; show la + c ≤ la + 1; omega
  · rw [fF.1, regs1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
  · intro reg h
    simp only [MulScratch, not_or] at h
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := h
    rw [fF.2.2 reg h7, regs1 reg h3 h4 h5 h6 h9 h11 h12 h14 h15]
  · intro address o'
    rw [fF.2.1, if_neg (show address ≠ D + 8#64 from o' 8 (by omega)),
      if_neg (by rw [x14]; exact o' (16 + 8 * la) (by omega)),
      frame1 address (by rw [← D_wa D]; exact o' 0 (by omega)) (fun x _ => o' (16 + 8 * x) (by omega))]

theorem arrVal_eq_zero (o : ℕ → ℕ) : ∀ k, (∀ x < k, o x = 0) → arrVal o k = 0
  | 0, _ => rfl
  | k + 1, h => by
    rw [arrVal, arrVal_eq_zero o k (fun x hx => h x (by omega)), h k (by omega)]; simp

/-! ### Subtraction exit -/

theorem sub_after_go (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (a b : ℕ → ℕ) (ha : ∀ x, a x < B) (hb : ∀ x, b x < B) (la lb : Nat) (hla : la < 256) (hle : lb ≤ la)
    (hb0 : ∀ x, lb ≤ x → b x = 0) (s : Bool) (VA VB : Nat)
    (hVA : arrVal a la = VA) (hVB : arrVal b lb = VB) (gt : VB < VA)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * goBase true))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 la) (r8 : state.getReg .x8 = BitVec.ofNat 64 lb)
    (r5 : state.getReg .x5 = signW s)
    (xmem : ∀ x < la, state.getMem (limbA X x) = BitVec.ofNat 64 (a x))
    (ymem : ∀ x < lb, state.getMem (limbA Y x) = BitVec.ofNat 64 (b x)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 21 + 11 * lb + 8 * (la - lb) + 3 * la ∧
      (∃ out, Stores finish D s out ∧ limbValue out + VB = VA ∧ out.length ≤ la) ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧
      (∀ reg, ¬ MulScratch reg → finish.getReg reg = state.getReg reg) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
        finish.getMem address = state.getMem address) := by
  obtain ⟨s1, run1, pc1, x14, _, memD, dmem, frame1, regs1⟩ :=
    run_go true state D X Y sD sX sY sepX sepY a b ha hb la lb hla hle hb0 pc r10 r11 r12 r7 r8 xmem ymem
  have opE : opStep true a b la = subStep a b la := rfl
  rw [opE] at dmem
  obtain ⟨_, dl, _, val⟩ := subStep_spec a b ha hb la
  have bfull : arrVal b la = VB := by
    rw [← hVB, show la = lb + (la - lb) by omega]
    exact arrVal_trunc b lb (la - lb) (fun x h1 _ => hb0 x h1)
  have nb := subStep_no_borrow a b ha hb la (by omega)
  set o := (subStep a b la).1
  rw [nb, zero_mul, add_zero, hVA, bfull] at val
  have nz : ∃ x < la, o x ≠ 0 := by
    by_contra h; push Not at h
    have := arrVal_eq_zero o la h; omega
  have x10 : s1.getReg .x10 = D := by
    rw [regs1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r10]
  have x7 : s1.getReg .x7 = BitVec.ofNat 64 la := by
    rw [regs1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r7]
  obtain ⟨s2', st2, run2, mem2', regs2', pc2', t', t1, tle, top, zer, stE, x14'⟩ :=
    run_trim D sD o dl la s1 hla (by rw [pc1]; rfl) x14 dmem nz
  have x10'' : s2'.getReg .x10 = D := by rw [regs2' .x10 (by decide) (by decide), x10]
  obtain ⟨s2, runL, pc2, x7', memL, regsL⟩ := run_tlen s2' D (t' - 1) (by omega) pc2' x10'' x14'
  rw [show t' - 1 + 1 = t' by omega] at x7'
  have mem2 : ∀ address, s2.getMem address = s1.getMem address := fun a => by rw [memL, mem2']
  have regs2 : ∀ reg, reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x14 → s2.getReg reg = s1.getReg reg :=
    fun reg a b c => by rw [regsL reg b, regs2' reg a c]
  have x10' : s2.getReg .x10 = D := by rw [regs2 .x10 (by decide) (by decide) (by decide), x10]
  have fF := sfinEnd_fields s2 D x10'
  have runF := run_sfin s2 D sD pc2 x10'
  have run := ((run1.thenDo run2).thenDo runL).thenDo runF
  have D8 : D ≠ D + 8#64 := fun e => wa_ne sD 0 8 (by omega) (by omega) (by omega) (by rw [D_wa]; exact e)
  have nD8 : ∀ x, x < 500 → limbA D x ≠ D + 8#64 := fun x hx e =>
    wa_ne sD (16 + 8 * x) 8 (by omega) (by omega) (by omega) e
  have oval : arrVal o t' = arrVal o la := by
    rw [show la = t' + (la - t') by omega]
    exact (arrVal_trunc o t' (la - t') (fun x h1 h2 => zer x h1 (by omega))).symm
  have len := digitList_length o 0 t'
  refine ⟨_, _, run, by omega, ⟨digitList o 0 t', ⟨?_, ?_, ?_, digitList_valid o dl 0 t', ?_, ?_, ?_⟩, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [fF.2.1, if_neg D8, mem2, memD, r5]; cases s <;> rfl
  · rw [fF.2.1, if_pos (show D + 8 = D + 8#64 from rfl), x7', len]
  · rw [len]; show t' ≤ 256; omega
  · intro e; exact absurd e (digitList_ne_nil _ _ t1)
  · intro _; rw [digitList_getLast o t' t1]; exact top
  · rintro ⟨iv, ih⟩
    have hi : iv < t' := by rw [len] at ih; exact ih
    show (sfinEnd s2).getMem (limbA D iv) = _
    rw [digitList_getElem, Nat.zero_add, fF.2.1, if_neg (nD8 iv (by omega)), mem2, dmem iv (by omega)]
  · rw [digitList_value, winVal_zero_start, oval]; exact val
  · rw [len]; exact tle
  · rw [fF.1, regs2 .x1 (by decide) (by decide) (by decide), regs1 .x1 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · intro reg h
    simp only [MulScratch, not_or] at h
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := h
    rw [fF.2.2 reg, regs2 reg h5 h7 h14, regs1 reg h3 h4 h5 h6 h9 h11 h12 h14 h15]
  · intro address o'
    rw [fF.2.1, if_neg (show address ≠ D + 8#64 from o' 8 (by omega)), mem2,
      frame1 address (by rw [← D_wa D]; exact o' 0 (by omega)) (fun x _ => o' (16 + 8 * x) (by omega))]

/-! ### The common result shape -/

def Out (state finish : State) (D : BitVec 64) (V : Int) (m : Nat) : Prop :=
  (∃ s out, Stores finish D s out ∧ signedLimbValue s out = V ∧ out.length ≤ m) ∧
  finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧
  (∀ reg, ¬ MulScratch reg → finish.getReg reg = state.getReg reg) ∧
  (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
    finish.getMem address = state.getMem address)

theorem Out_pre {state s1 finish : State} {D : BitVec 64} {V : Int} {m : Nat}
    (regs : ∀ reg, ¬ MulScratch reg → s1.getReg reg = state.getReg reg)
    (mem : ∀ address, s1.getMem address = state.getMem address)
    (h : Out s1 finish D V m) : Out state finish D V m := by
  obtain ⟨st, pc, rg, mm⟩ := h
  refine ⟨st, by rw [pc, regs .x1 (by simp [MulScratch])], fun reg hr => by rw [rg reg hr, regs reg hr],
    fun address o => by rw [mm address o, mem]⟩

theorem Out_mono {state finish : State} {D : BitVec 64} {V : Int} {m m' : Nat} (le : m ≤ m')
    (h : Out state finish D V m) : Out state finish D V m' := by
  obtain ⟨⟨s, out, st, v, l⟩, rest⟩ := h
  exact ⟨⟨s, out, st, v, by omega⟩, rest⟩

theorem Out_val {state finish : State} {D : BitVec 64} {V V' : Int} {m : Nat} (e : V = V')
    (h : Out state finish D V m) : Out state finish D V' m := e ▸ h

theorem signW_eq (s : Bool) : signW s = if s then 1 else 0 := rfl

theorem stores_mem {state : State} {X : BitVec 64} {s : Bool} {d : List Nat} (st : Stores state X s d) :
    ∀ x < d.length, state.getMem (limbA X x) = BitVec.ofNat 64 (dig d x) := stores_limb st

theorem stores_lower {state : State} {X : BitVec 64} {s : Bool} {d : List Nat} (st : Stores state X s d) :
    1 ≤ d.length → B ^ (d.length - 1) ≤ limbValue d := fun h =>
  limbValue_last_lower d (fun e => by rw [e] at h; simp at h) (st.2.2.2.2.2.1 (fun e => by rw [e] at h; simp at h))

/-! ### Ordered addition and subtraction -/

theorem add_ordered (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D) (s t u : Bool) (A Bd : List Nat)
    (stA : Stores state X u A) (stB : Stores state Y t Bd) (hla : A.length < 256)
    (hle : Bd.length ≤ A.length) (zs : A = [] → s = false)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * goBase false))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 A.length) (r8 : state.getReg .x8 = BitVec.ofNat 64 Bd.length)
    (r5 : state.getReg .x5 = signW s) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps = 19 + 11 * Bd.length + 8 * (A.length - Bd.length) ∧
      Out state finish D (signedLimbValue s A + signedLimbValue s Bd) (A.length + 1) := by
  obtain ⟨f, steps, run, st, ⟨out, so, v, l⟩, p, rg, mm⟩ :=
    add_after_go state D X Y sD sX sY sepX sepY (dig A) (dig Bd) (dig_lt A stA.2.2.2.1)
      (dig_lt Bd stB.2.2.2.1) A.length Bd.length hla hle (dig_zero Bd) s (limbValue A) (limbValue Bd)
      (arrVal_dig A stA.2.2.2.1 _ le_rfl) (arrVal_dig Bd stB.2.2.2.1 _ le_rfl) (stores_lower stA)
      (fun e => zs (List.length_eq_zero_iff.mp e)) pc r10 r11 r12 r7 r8 r5
      (stores_mem stA) (stores_mem stB)
  refine ⟨f, steps, run, st, ⟨s, out, so, ?_, l⟩, p, rg, mm⟩
  cases s <;> simp only [signedLimbValue, v, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring

theorem sub_ordered (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D) (s t u : Bool) (A Bd : List Nat)
    (stA : Stores state X u A) (stB : Stores state Y t Bd) (hla : A.length < 256)
    (hle : Bd.length ≤ A.length) (gt : limbValue Bd < limbValue A)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * goBase true))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 A.length) (r8 : state.getReg .x8 = BitVec.ofNat 64 Bd.length)
    (r5 : state.getReg .x5 = signW s) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 21 + 11 * Bd.length + 8 * (A.length - Bd.length) + 3 * A.length ∧
      Out state finish D (signedLimbValue s A + signedLimbValue (!s) Bd) A.length := by
  obtain ⟨f, steps, run, st, ⟨out, so, v, l⟩, p, rg, mm⟩ :=
    sub_after_go state D X Y sD sX sY sepX sepY (dig A) (dig Bd) (dig_lt A stA.2.2.2.1)
      (dig_lt Bd stB.2.2.2.1) A.length Bd.length hla hle (dig_zero Bd) s (limbValue A) (limbValue Bd)
      (arrVal_dig A stA.2.2.2.1 _ le_rfl) (arrVal_dig Bd stB.2.2.2.1 _ le_rfl) gt pc r10 r11 r12 r7 r8 r5
      (stores_mem stA) (stores_mem stB)
  refine ⟨f, steps, run, st, ⟨s, out, so, ?_, l⟩, p, rg, mm⟩
  have e : (limbValue out : Int) = limbValue A - limbValue Bd := by omega
  cases s <;> simp only [signedLimbValue, e, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.not_true] <;> ring

theorem sub_top (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D) (s t u : Bool) (A Bd : List Nat)
    (stA : Stores state X u A) (stB : Stores state Y t Bd) (hla : A.length < 256)
    (heq : Bd.length = A.length) (i : Nat) (hi : i < A.length) (top : dig Bd i < dig A i)
    (above : ∀ x, i < x → x < A.length → dig A x = dig Bd x)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * goBase true))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 (i + 1)) (r8 : state.getReg .x8 = BitVec.ofNat 64 (i + 1))
    (r5 : state.getReg .x5 = signW s) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 35 + 14 * i ∧
      Out state finish D (signedLimbValue s A + signedLimbValue (!s) Bd) A.length := by
  let b' : ℕ → ℕ := fun x => if x < i + 1 then dig Bd x else 0
  have hb' : ∀ x, b' x < B := by
    intro x; show (if x < i + 1 then dig Bd x else 0) < B; split
    · exact dig_lt Bd stB.2.2.2.1 x
    · exact B_pos
  have b'v : arrVal b' (i + 1) = arrVal (dig Bd) (i + 1) :=
    arrVal_congr _ _ _ (fun j hj => by show (if j < i + 1 then _ else _) = _; rw [if_pos hj])
  have lt := arrVal_lt_top (dig Bd) (dig A) (dig_lt Bd stB.2.2.2.1) i top
  obtain ⟨f, steps, run, st, ⟨out, so, v, l⟩, p, rg, mm⟩ :=
    sub_after_go state D X Y sD sX sY sepX sepY (dig A) b' (dig_lt A stA.2.2.2.1) hb' (i + 1) (i + 1)
      (by omega) le_rfl (fun x hx => by show (if x < i + 1 then _ else _) = 0; rw [if_neg (by omega)])
      s _ _ rfl rfl (by rw [b'v]; exact lt) pc r10 r11 r12 r7 r8 r5
      (fun x hx => stores_mem stA x (by omega))
      (fun x hx => by
        show _ = BitVec.ofNat 64 (if x < i + 1 then _ else _); rw [if_pos hx]
        exact stores_mem stB x (by omega))
  have cancel := arrVal_top_cancel (dig A) (dig Bd) A.length i hi above
  rw [arrVal_dig A stA.2.2.2.1 _ le_rfl, arrVal_dig Bd stB.2.2.2.1 A.length (by omega)] at cancel
  rw [b'v] at v
  refine ⟨f, steps, run, by omega, ⟨s, out, so, ?_, by omega⟩, p, rg, mm⟩
  have e : (limbValue out : Int) = limbValue A - limbValue Bd := by omega
  cases s <;> simp only [signedLimbValue, e, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.not_true] <;> ring

theorem ult_ofNat (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  have hx' : x % 18446744073709551616 = x := Nat.mod_eq_of_lt hx
  have hy' : y % 18446744073709551616 = y := Nat.mod_eq_of_lt hy
  simp [BitVec.ult, hx', hy']

theorem scratch_ne {reg : Reg} (h : ¬ MulScratch reg) :
    reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x11 ∧
      reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
  simpa only [MulScratch, not_or] using h

/-! ### The addition branch, from the length comparison at 1718 -/

theorem add_branch (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D) (s t : Bool) (A Bd : List Nat)
    (stA : Stores state X s A) (stB : Stores state Y t Bd) (hA : A.length < 256) (hB : Bd.length < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1718))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 A.length) (r8 : state.getReg .x8 = BitVec.ofNat 64 Bd.length)
    (r5 : state.getReg .x5 = signW s) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 27 + 11 * max A.length Bd.length ∧
      Out state finish D (signedLimbValue s A + signedLimbValue s Bd) (max A.length Bd.length + 1) := by
  by_cases lt : A.length < Bd.length
  · have run1 := run_bltu_taken state 1718 .x7 .x8 156 pc (by decide) rfl
      (by rw [r7, r8, ult_ofNat _ _ (by omega) (by omega)]; simpa using lt)
    let s1 := state.setPC (state.pc + signExtend13 156)
    have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * swapBase false) := by
      show state.pc + _ = _; rw [pc]; decide
    have fS := swapEnd_fields false s1 pc1
    have run2 := run_swap false s1 pc1
    let s2 := swapEnd false s1
    have run3 := run_jal s2 1763 (BitVec.ofInt 21 (-176)) (by rw [fS.1]; rfl) (by decide) rfl
    let s3 := execInstrBr s2 (.JAL .x0 (BitVec.ofInt 21 (-176)))
    have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * goBase false) := by
      rw [jal_pc, fS.1]; decide
    have mem3 : ∀ a, s3.getMem a = state.getMem a := by
      intro a; rw [jal_mem, fS.2.2.2.2.2.2.1, mem_pc]
    have regs3 : ∀ reg, ¬ MulScratch reg → s3.getReg reg = state.getReg reg := by
      intro reg h; obtain ⟨_, _, h5, _, h7, h8, h9, h11, h12, _⟩ := scratch_ne h
      rw [jal_regs, fS.2.2.2.2.2.2.2 reg h5 h7 h8 h9 h11 h12, reg_pc]
    obtain ⟨f, st, run4, stE, out⟩ :=
      add_ordered s3 D Y X sD sY sX sepY sepX s s t Bd A (stores_congr mem3 _ _ _ stB)
        (stores_congr mem3 _ _ _ stA) hB (by omega) (fun e => by rw [e] at lt; simp at lt) pc3
        (by rw [regs3 .x10 (by simp [MulScratch]), r10])
        (by rw [jal_regs, fS.2.1, reg_pc, r12]) (by rw [jal_regs, fS.2.2.1, reg_pc, r11])
        (by rw [jal_regs, fS.2.2.2.1, reg_pc, r8]) (by rw [jal_regs, fS.2.2.2.2.1, reg_pc, r7])
        (by rw [jal_regs, fS.2.2.2.2.2.1]; rw [if_neg (by decide), reg_pc, r5])
    refine ⟨f, _, ((run1.thenDo run2).thenDo run3).thenDo run4, ?_, Out_pre regs3 mem3 ?_⟩
    · rw [stE]; show 1 + 6 + 1 + _ ≤ _; omega
    · exact Out_val (by ring) (Out_mono (by omega) out)
  · have run1 := run_bltu_fall state 1718 .x7 .x8 156 pc (by decide) rfl
      (by rw [r7, r8, ult_ofNat _ _ (by omega) (by omega)]; simpa using lt)
    let s1 := state.setPC (BitVec.ofNat 64 (4096 + 4 * (1718 + 1)))
    have mem1 : ∀ a, s1.getMem a = state.getMem a := fun _ => rfl
    have regs1 : ∀ reg, ¬ MulScratch reg → s1.getReg reg = state.getReg reg := fun _ _ => rfl
    obtain ⟨f, st, run2, stE, out⟩ :=
      add_ordered s1 D X Y sD sX sY sepX sepY s t s A Bd (stores_congr mem1 _ _ _ stA)
        (stores_congr mem1 _ _ _ stB) hA (by omega) stA.2.2.2.2.1 rfl r10 r11 r12 r7 r8 r5
    refine ⟨f, _, run1.thenDo run2, ?_, Out_pre regs1 mem1 (Out_mono (by omega) out)⟩
    rw [stE]; omega

theorem zero_out (s : State) (D : BitVec 64) (sD : SlotSafe D) (r10 : s.getReg .x10 = D)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1829)) (m : Nat) :
    Runs Program.image s (MulWide.zeroEnd s) 3 3 ∧ Out s (MulWide.zeroEnd s) D 0 m := by
  have zf := MulWide.zeroEnd_fields s D r10
  have nD8 : D ≠ D + 8#64 := fun e =>
    wa_ne sD 0 8 (by omega) (by omega) (by omega) (by rw [D_wa]; exact e)
  refine ⟨run_szero s D sD pc r10, ⟨false, [], ⟨?_, ?_, by decide, by simp [ValidLimbs], fun _ => rfl,
    fun h => absurd rfl h, fun i => i.elim0⟩, by simp [signedLimbValue, limbValue], by simp⟩,
    zf.1, fun reg _ => zf.2.2 reg, ?_⟩
  · rw [zf.2.1, if_neg nD8, if_pos rfl]; rfl
  · rw [zf.2.1, if_pos (show (D + 8 : BitVec 64) = D + 8#64 from rfl)]; rfl
  · intro address o
    rw [zf.2.1, if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
      if_neg (by rw [← D_wa D]; exact o 0 (by omega))]

theorem dig_lt64 (d : List Nat) (valid : ValidLimbs d) (x : Nat) : dig d x < 2 ^ 64 := by
  have := dig_lt d valid x; rw [B_eq] at this; omega

/-! ### The subtraction branch, from the length comparison at 1764 -/

theorem sub_branch (state : State) (D X Y : BitVec 64) (sD : SlotSafe D) (sX : SlotSafe X)
    (sY : SlotSafe Y) (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D) (s t u : Bool) (A Bd : List Nat)
    (stA : Stores state X u A) (stB : Stores state Y t Bd) (hA : A.length < 256) (hB : Bd.length < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1764))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r7 : state.getReg .x7 = BitVec.ofNat 64 A.length) (r8 : state.getReg .x8 = BitVec.ofNat 64 Bd.length)
    (r5 : state.getReg .x5 = signW s) (r6 : state.getReg .x6 = signW (!s)) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ 45 + 14 * max A.length Bd.length ∧
      Out state finish D (signedLimbValue s A + signedLimbValue (!s) Bd) (max A.length Bd.length + 1) := by
  have vA := stA.2.2.2.1
  have vB := stB.2.2.2.1
  by_cases lt : A.length < Bd.length
  · have run1 := run_bltu_taken state 1764 .x7 .x8 228 pc (by decide) rfl
      (by rw [r7, r8, ult_ofNat _ _ (by omega) (by omega)]; simpa using lt)
    let s1 := state.setPC (state.pc + signExtend13 228)
    have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * swapBase true) := by
      show state.pc + _ = _; rw [pc]; decide
    have fS := swapEnd_fields true s1 pc1
    have run2 := run_swap true s1 pc1
    let s2 := swapEnd true s1
    have run3 := run_jal s2 1828 (BitVec.ofInt 21 (-192)) (by rw [fS.1]; rfl) (by decide) rfl
    let s3 := execInstrBr s2 (.JAL .x0 (BitVec.ofInt 21 (-192)))
    have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * goBase true) := by
      rw [jal_pc, fS.1]; decide
    have mem3 : ∀ a, s3.getMem a = state.getMem a := by
      intro a; rw [jal_mem, fS.2.2.2.2.2.2.1, mem_pc]
    have regs3 : ∀ reg, ¬ MulScratch reg → s3.getReg reg = state.getReg reg := by
      intro reg h; obtain ⟨_, _, h5, _, h7, h8, h9, h11, h12, _⟩ := scratch_ne h
      rw [jal_regs, fS.2.2.2.2.2.2.2 reg h5 h7 h8 h9 h11 h12, reg_pc]
    have gt : limbValue A < limbValue Bd := by
      have l1 : limbValue A < B ^ A.length := limbValue_lt_pow A vA
      have l2 := stores_lower stB (by omega)
      have l3 : B ^ A.length ≤ B ^ (Bd.length - 1) := Nat.pow_le_pow_right B_pos (by omega)
      have : limbBase = B := rfl
      omega
    obtain ⟨f, st, run4, stE, out⟩ :=
      sub_ordered s3 D Y X sD sY sX sepY sepX (!s) u t Bd A (stores_congr mem3 _ _ _ stB)
        (stores_congr mem3 _ _ _ stA) hB (by omega) gt pc3
        (by rw [regs3 .x10 (by simp [MulScratch]), r10])
        (by rw [jal_regs, fS.2.1, reg_pc, r12]) (by rw [jal_regs, fS.2.2.1, reg_pc, r11])
        (by rw [jal_regs, fS.2.2.2.1, reg_pc, r8]) (by rw [jal_regs, fS.2.2.2.2.1, reg_pc, r7])
        (by rw [jal_regs, fS.2.2.2.2.2.1, if_pos rfl, reg_pc, r6])
    refine ⟨f, _, ((run1.thenDo run2).thenDo run3).thenDo run4, ?_, Out_pre regs3 mem3 ?_⟩
    · show 1 + 7 + 1 + st ≤ _; omega
    · rw [Bool.not_not] at out; exact Out_val (by ring) (Out_mono (by omega) out)
  · have run1 := run_bltu_fall state 1764 .x7 .x8 228 pc (by decide) rfl
      (by rw [r7, r8, ult_ofNat _ _ (by omega) (by omega)]; simpa using lt)
    let s1 := state.setPC (BitVec.ofNat 64 (4096 + 4 * (1764 + 1)))
    by_cases gtl : Bd.length < A.length
    · have run2 := run_bltu_taken s1 1765 .x8 .x7 60 rfl (by decide) rfl
        (by rw [reg_pc, reg_pc, r7, r8, ult_ofNat _ _ (by omega) (by omega)]; simpa using gtl)
      let s2 := s1.setPC (s1.pc + signExtend13 60)
      have mem2 : ∀ a, s2.getMem a = state.getMem a := fun _ => rfl
      have regs2 : ∀ reg, ¬ MulScratch reg → s2.getReg reg = state.getReg reg := fun _ _ => rfl
      have gt : limbValue Bd < limbValue A := by
        have l1 : limbValue Bd < B ^ Bd.length := limbValue_lt_pow Bd vB
        have l2 := stores_lower stA (by omega)
        have l3 : B ^ Bd.length ≤ B ^ (A.length - 1) := Nat.pow_le_pow_right B_pos (by omega)
        have : limbBase = B := rfl
        omega
      obtain ⟨f, st, run3, stE, out⟩ :=
        sub_ordered s2 D X Y sD sX sY sepX sepY s t u A Bd (stores_congr mem2 _ _ _ stA)
          (stores_congr mem2 _ _ _ stB) hA (by omega) gt (by show s1.pc + _ = _; rw [pc_set]; decide) r10 r11 r12 r7 r8 r5
      refine ⟨f, _, (run1.thenDo run2).thenDo run3, ?_, Out_pre regs2 mem2 (Out_mono (by omega) out)⟩
      omega
    · have eqL : Bd.length = A.length := by omega
      have run2 := run_bltu_fall s1 1765 .x8 .x7 60 rfl (by decide) rfl
        (by rw [reg_pc, reg_pc, r7, r8, ult_ofNat _ _ (by omega) (by omega)]; simpa using gtl)
      let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (1765 + 1)))
      have f3 := cmpPre_fields s2 X Y A.length (by omega) rfl r11 r12 r7
      have run3 := run_cmpPre s2 rfl
      let s3 := cmpPre s2
      obtain ⟨s4, st4, run4, mem4, regs4, res⟩ :=
        run_cmp X Y sX sY (dig A) (dig Bd) (dig_lt A vA) (dig_lt Bd vB) A.length hA A.length s3 le_rfl f3.1
          (by rw [f3.2.2.2.2 .x11 (by decide) (by decide) (by decide)]; exact r11)
          (by rw [f3.2.2.2.2 .x12 (by decide) (by decide) (by decide)]; exact r12)
          f3.2.1 f3.2.2.1
          (fun x hx => by rw [f3.2.2.2.1]; exact stores_mem stA x hx)
          (fun x hx => by rw [f3.2.2.2.1]; exact stores_mem stB x (by omega))
      have M4 : ∀ a, s4.getMem a = state.getMem a := fun a => by rw [mem4, f3.2.2.2.1]; rfl
      have R4 : ∀ reg, reg ≠ .x4 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 → s4.getReg reg = state.getReg reg :=
        fun reg a b c d => by rw [regs4 reg a b c d, f3.2.2.2.2 reg b c d]; rfl
      have regs4' : ∀ reg, ¬ MulScratch reg → s4.getReg reg = state.getReg reg := by
        intro reg h; obtain ⟨_, h4, _, _, _, _, h9, _, _, _, h14, h15⟩ := scratch_ne h
        exact R4 reg h4 h9 h14 h15
      rcases res with ⟨stE, pc4, eqs⟩ | ⟨i, hi, stE, pc4, ne, eqa, x4, x9, x14⟩
      · obtain ⟨run5, out⟩ := zero_out s4 D sD (by rw [R4 .x10 (by decide) (by decide) (by decide) (by decide), r10])
          pc4 (max A.length Bd.length + 1)
        refine ⟨_, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, ?_, Out_pre regs4' M4 ?_⟩
        · rw [stE]; omega
        · refine Out_val ?_ out
          have e1 := arrVal_dig A vA A.length le_rfl
          have e2 := arrVal_dig Bd vB A.length (by omega)
          have e3 := arrVal_congr (dig A) (dig Bd) A.length eqs
          have e : limbValue A = limbValue Bd := by omega
          cases s <;> simp [signedLimbValue, e]
      · have fP := cmpPost_fields s4 X i (by omega) pc4
          (by rw [R4 .x11 (by decide) (by decide) (by decide) (by decide), r11]) x14
        have run5 := run_cmpPost s4 pc4
        let s5 := cmpPost s4
        have x4' : s5.getReg .x4 = BitVec.ofNat 64 (dig A i) := by rw [fP.2.2.2.2 .x4 (by decide) (by decide), x4]
        have x9' : s5.getReg .x9 = BitVec.ofNat 64 (dig Bd i) := by rw [fP.2.2.2.2 .x9 (by decide) (by decide), x9]
        have M5 : ∀ a, s5.getMem a = state.getMem a := fun a => by rw [fP.2.2.2.1, M4]
        have R5 : ∀ reg, reg ≠ .x4 → reg ≠ .x9 → reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x7 → reg ≠ .x8 →
            s5.getReg reg = state.getReg reg :=
          fun reg a b c d e g => by rw [fP.2.2.2.2 reg e g, R4 reg a b c d]
        have regs5 : ∀ reg, ¬ MulScratch reg → s5.getReg reg = state.getReg reg := by
          intro reg h; obtain ⟨_, h4, _, _, h7, h8, h9, _, _, _, h14, h15⟩ := scratch_ne h
          exact R5 reg h4 h9 h14 h15 h7 h8
        by_cases lt2 : dig A i < dig Bd i
        · have run6 := run_bltu_taken s5 1779 .x4 .x9 168 fP.1 (by decide) rfl
            (by rw [x4', x9', ult_ofNat _ _ (dig_lt64 A vA i) (dig_lt64 Bd vB i)]; simpa using lt2)
          let s6 := s5.setPC (s5.pc + signExtend13 168)
          have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * swapBase true) := by
            show s5.pc + _ = _; rw [fP.1]; decide
          have fS := swapEnd_fields true s6 pc6
          have run7 := run_swap true s6 pc6
          let s7 := swapEnd true s6
          have run8 := run_jal s7 1828 (BitVec.ofInt 21 (-192)) (by rw [fS.1]; rfl) (by decide) rfl
          let s8 := execInstrBr s7 (.JAL .x0 (BitVec.ofInt 21 (-192)))
          have pc8 : s8.pc = BitVec.ofNat 64 (4096 + 4 * goBase true) := by
            rw [jal_pc, fS.1]; decide
          have mem8 : ∀ a, s8.getMem a = state.getMem a := by
            intro a; rw [jal_mem, fS.2.2.2.2.2.2.1, mem_pc, M5]
          have regs8 : ∀ reg, ¬ MulScratch reg → s8.getReg reg = state.getReg reg := by
            intro reg h; obtain ⟨_, _, h5, _, h7, h8, h9, h11, h12, _⟩ := scratch_ne h
            rw [jal_regs, fS.2.2.2.2.2.2.2 reg h5 h7 h8 h9 h11 h12, reg_pc, regs5 reg h]
          obtain ⟨f, st, run9, stE9, out⟩ :=
            sub_top s8 D Y X sD sY sX sepY sepX (!s) u t Bd A (stores_congr mem8 _ _ _ stB)
              (stores_congr mem8 _ _ _ stA) hB (by omega) i (by omega) lt2
              (fun x h1 h2 => (eqa x h1 (by omega)).symm) pc8
              (by rw [regs8 .x10 (by simp [MulScratch]), r10])
              (by rw [jal_regs, fS.2.1, reg_pc, R5 .x12 (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), r12])
              (by rw [jal_regs, fS.2.2.1, reg_pc, R5 .x11 (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide), r11])
              (by rw [jal_regs, fS.2.2.2.1, reg_pc, fP.2.2.1])
              (by rw [jal_regs, fS.2.2.2.2.1, reg_pc, fP.2.1])
              (by rw [jal_regs, fS.2.2.2.2.2.1, if_pos rfl, reg_pc, R5 .x6 (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide), r6])
          refine ⟨f, _, (((((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo
            run7).thenDo run8).thenDo run9, ?_, Out_pre regs8 mem8 ?_⟩
          · show 1 + 1 + 3 + st4 + 4 + 1 + 7 + 1 + st ≤ _; rw [stE]
            have : 6 * (A.length - i) + 8 * i ≤ 6 * A.length + 8 * (A.length - 1) := by omega
            omega
          · rw [Bool.not_not] at out; exact Out_val (by ring) (Out_mono (by omega) out)
        · have run6 := run_bltu_fall s5 1779 .x4 .x9 168 fP.1 (by decide) rfl
            (by rw [x4', x9', ult_ofNat _ _ (dig_lt64 A vA i) (dig_lt64 Bd vB i)]; simpa using lt2)
          let s6 := s5.setPC (BitVec.ofNat 64 (4096 + 4 * (1779 + 1)))
          have mem6 : ∀ a, s6.getMem a = state.getMem a := fun a => M5 a
          have regs6 : ∀ reg, ¬ MulScratch reg → s6.getReg reg = state.getReg reg := fun reg h => regs5 reg h
          obtain ⟨f, st, run7, stE7, out⟩ :=
            sub_top s6 D X Y sD sX sY sepX sepY s t u A Bd (stores_congr mem6 _ _ _ stA)
              (stores_congr mem6 _ _ _ stB) hA eqL i hi (by omega) (fun x h1 h2 => eqa x h1 h2) rfl
              (by rw [regs6 .x10 (by simp [MulScratch]), r10])
              (by rw [reg_pc, R5 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11])
              (by rw [reg_pc, R5 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12])
              (by rw [reg_pc, fP.2.1]) (by rw [reg_pc, fP.2.2.1])
              (by rw [reg_pc, R5 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r5])
          refine ⟨f, _, (((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5).thenDo run6).thenDo run7,
            ?_, Out_pre regs6 mem6 (Out_mono (by omega) out)⟩
          show 1 + 1 + 3 + st4 + 4 + 1 + st ≤ _; rw [stE]
          have : 6 * (A.length - i) + 8 * i ≤ 6 * A.length + 8 * (A.length - 1) := by omega
          omega

/-! ### The whole block -/

def addsubCycles (m : Nat) : Nat := 14 * m + 51

theorem flip_value (flag sb : Bool) (Bd : List Nat) :
    (if flag then -signedLimbValue sb Bd else signedLimbValue sb Bd) = signedLimbValue (sb ^^ flag) Bd := by
  cases flag <;> cases sb <;> simp [signedLimbValue]

/-- The frame-free addition/subtraction block from its entry at index 1712.
`x13` selects subtraction (1) or addition (0). -/
theorem run_addsub64 (state : State) (D X Y : BitVec 64) (flag sa sb : Bool) (A Bd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (stA : Stores state X sa A) (stB : Stores state Y sb Bd) (hA : A.length < 256) (hB : Bd.length < 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1712))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (r13 : state.getReg .x13 = signW flag) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps ≤ addsubCycles (max A.length Bd.length) ∧
      Out state finish D (signedLimbValue sa A +
        if flag then -signedLimbValue sb Bd else signedLimbValue sb Bd) (max A.length Bd.length + 1) := by
  rw [flip_value]
  have hF := headEnd_fields state pc
  have run0 := run_head state X Y sX sY pc r11 r12
  let h := headEnd state
  have hmem : ∀ a, h.getMem a = state.getMem a := hF.2.2.2.2.2.1
  have hregs : ∀ reg, ¬ MulScratch reg → h.getReg reg = state.getReg reg := by
    intro reg hr; obtain ⟨_, _, h5, h6, h7, h8, _⟩ := scratch_ne hr
    exact hF.2.2.2.2.2.2 reg h5 h6 h7 h8
  have h5 : h.getReg .x5 = signW sa := by rw [hF.2.1, r11, stA.1]; rfl
  have h6 : h.getReg .x6 = signW (sb ^^ flag) := by
    rw [hF.2.2.1, r12, stB.1, r13]; cases sb <;> cases flag <;> rfl
  have h7 : h.getReg .x7 = BitVec.ofNat 64 A.length := by rw [hF.2.2.2.1, r11]; exact stA.2.1
  have h8 : h.getReg .x8 = BitVec.ofNat 64 Bd.length := by rw [hF.2.2.2.2.1, r12]; exact stB.2.1
  have h10 : h.getReg .x10 = D := by rw [hregs .x10 (by simp [MulScratch]), r10]
  have h11 : h.getReg .x11 = X := by rw [hF.2.2.2.2.2.2 .x11 (by decide) (by decide) (by decide) (by decide), r11]
  have h12 : h.getReg .x12 = Y := by rw [hF.2.2.2.2.2.2 .x12 (by decide) (by decide) (by decide) (by decide), r12]
  have stA' := stores_congr hmem _ _ _ stA
  have stB' := stores_congr hmem _ _ _ stB
  by_cases same : sa = (sb ^^ flag)
  · have run1 := run_bne_fall h 1717 .x5 .x6 188 hF.1 (by decide) rfl (by rw [h5, h6, same])
    let s1 := h.setPC (BitVec.ofNat 64 (4096 + 4 * (1717 + 1)))
    obtain ⟨f, st, run2, stE, out⟩ :=
      add_branch s1 D X Y sD sX sY sepX sepY sa sb A Bd stA' stB' hA hB rfl h10 h11 h12 h7 h8 h5
    refine ⟨f, _, (run0.thenDo run1).thenDo run2, ?_, Out_pre hregs hmem (Out_pre (s1 := s1) (fun reg _ => reg_pc _ _ reg)
      (fun a => mem_pc _ _ a) ?_)⟩
    · unfold addsubCycles; omega
    · rw [← same]; exact out
  · have sb' : (sb ^^ flag) = !sa := by cases sa <;> cases sb <;> cases flag <;> simp_all
    have run1 := run_bne_taken h 1717 .x5 .x6 188 hF.1 (by decide) rfl
      (by rw [h5, h6, sb']; cases sa <;> decide)
    let s1 := h.setPC (h.pc + signExtend13 188)
    have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 1764) := by
      rw [pc_set, hF.1]; decide
    have m1 : ∀ a, s1.getMem a = h.getMem a := fun a => mem_pc _ _ a
    have g1 : ∀ reg, s1.getReg reg = h.getReg reg := fun reg => reg_pc _ _ reg
    obtain ⟨f, st, run2, stE, out⟩ :=
      sub_branch s1 D X Y sD sX sY sepX sepY sa sb sa A Bd (stores_congr m1 _ _ _ stA')
        (stores_congr m1 _ _ _ stB') hA hB pc1 (by rw [g1, h10]) (by rw [g1, h11]) (by rw [g1, h12])
        (by rw [g1, h7]) (by rw [g1, h8]) (by rw [g1, h5]) (by rw [g1, h6, sb'])
    refine ⟨f, _, (run0.thenDo run1).thenDo run2, ?_, Out_pre hregs hmem (Out_pre (s1 := s1) (fun reg _ => reg_pc _ _ reg)
      (fun a => mem_pc _ _ a) ?_)⟩
    · unfold addsubCycles; omega
    · rw [sb']; exact out

end HermiteSVP.RiscvCandidate.AddSubWide
