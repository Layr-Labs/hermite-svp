import RiscvCandidate.MulWideCode

/-!
The full `mul64` block: signed limb multiplication through packed 64-bit words.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Output digits -/

theorem digitList_getLast (g : ℕ → ℕ) (n : ℕ) (h : 1 ≤ n) : (digitList g 0 n).getLast! = g (n - 1) := by
  rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, digitList_length]
  rw [List.getElem?_eq_getElem (by rw [digitList_length]; omega)]
  simp only [Option.getD_some]
  rw [digitList_getElem, Nat.zero_add]

theorem digitList_ne_nil (g : ℕ → ℕ) (n : ℕ) (h : 1 ≤ n) : digitList g 0 n ≠ [] := by
  intro e; have := congrArg List.length e; rw [digitList_length] at this; simp at this; omega

theorem out_digits (g : ℕ → ℕ) (hg : ∀ x, g x < B) (N L : ℕ) (hL : L ≤ N) (h2 : 2 ≤ L) (V : ℕ)
    (hv : arrVal g N = V) (lo : B ^ (L - 2) ≤ V) (hi : V < B ^ L) :
    limbValue (digitList g 0 (if g (L - 1) = 0 then L - 1 else L)) = V ∧
    (digitList g 0 (if g (L - 1) = 0 then L - 1 else L)).getLast! ≠ 0 := by
  have zeros := high_digit_zero g hg N L hL (hv ▸ hi)
  have full : arrVal g L = V := by
    rw [← hv, show N = L + (N - L) by omega]
    exact (arrVal_trunc g L (N - L) (fun x a b => zeros x a (by omega))).symm
  have val : ∀ n, limbValue (digitList g 0 n) = arrVal g n := by
    intro n; rw [digitList_value, winVal_zero_start]
  by_cases top : g (L - 1) = 0
  · rw [if_pos top]
    have e : arrVal g L = arrVal g (L - 1) := by
      rw [show L = (L - 1) + 1 by omega, arrVal, Nat.add_sub_cancel, top, zero_mul, add_zero]
    refine ⟨by rw [val, ← e, full], ?_⟩
    rw [digitList_getLast g _ (by omega)]
    intro z
    have e2 : arrVal g (L - 1) = arrVal g (L - 2) := by
      rw [show L - 1 = (L - 2) + 1 by omega, arrVal]
      rw [show L - 1 - 1 = L - 2 by omega] at z
      rw [z, zero_mul, add_zero]
    have := arrVal_lt g (L - 2) (fun j _ => hg j)
    omega
  · rw [if_neg top]
    exact ⟨by rw [val, full], by rw [digitList_getLast g _ (by omega)]; exact top⟩

/-! ### Address separation helpers -/

theorem D_wa (D : BitVec 64) : wordAddress D 0 = D := by simp [wordAddress]

theorem limbX_ne_D {X D : BitVec 64} (sX : SlotSafe X) (sD : SlotSafe D) (sep : SlotsDisjoint X D)
    (k off : Nat) (hk : k < 256) (ho : off < 4096) : limbA X k ≠ wordAddress D off := by
  unfold limbA; exact wa_sep sX sD sep _ _ (by omega) ho

/-- Registers the block may overwrite. -/
def MulScratch (reg : Reg) : Prop :=
  reg = .x3 ∨ reg = .x4 ∨ reg = .x5 ∨ reg = .x6 ∨ reg = .x7 ∨ reg = .x8 ∨ reg = .x9 ∨ reg = .x11 ∨
    reg = .x12 ∨ reg = .x13 ∨ reg = .x14 ∨ reg = .x15

def mul64Cycles (l r : Nat) : Nat :=
  37 + 21 * ((l + 1) / 2 + (r + 1) / 2) + 20 * ((l + 1) / 2) * ((r + 1) / 2)

theorem stores_limb {state : State} {X : BitVec 64} {s : Bool} {d : List Nat} (st : Stores state X s d) :
    ∀ k < d.length, state.getMem (limbA X k) = BitVec.ofNat 64 (d.getD k 0) := by
  intro k hk
  have := st.2.2.2.2.2.2 ⟨k, hk⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact this

theorem sign_xor (a b : Bool) :
    ((if a then (1 : BitVec 64) else 0) ^^^ (if b then (1 : BitVec 64) else 0)) =
      (if xor a b then 1 else 0) := by
  cases a <;> cases b <;> decide

/-- The nonzero path, from just after the two zero-length tests. -/
theorem run_main (s : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (fit : ld.length + rd.length ≤ 256) (n1 : 1 ≤ ld.length) (n2 : 1 ≤ rd.length)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1630))
    (r10 : s.getReg .x10 = D) (r11 : s.getReg .x11 = X) (r12 : s.getReg .x12 = Y)
    (r13 : s.getReg .x13 = BitVec.ofNat 64 ld.length) (r14 : s.getReg .x14 = BitVec.ofNat 64 rd.length)
    (left : Stores s X ls ld) (right : Stores s Y rs rd) :
    ∃ finish steps cycles, Runs Program.image s finish steps cycles ∧
      cycles = 33 + 21 * ((ld.length + 1) / 2 + (rd.length + 1) / 2) +
        20 * ((ld.length + 1) / 2) * ((rd.length + 1) / 2) ∧
      (∃ outSign outDigits, Stores finish D outSign outDigits ∧
        signedLimbValue outSign outDigits = signedLimbValue ls ld * signedLimbValue rs rd ∧
        outDigits.length ≤ ld.length + rd.length) ∧
      finish.pc = s.getReg .x1 &&& ~~~(1#64) ∧
      (∀ reg, ¬ MulScratch reg → finish.getReg reg = s.getReg reg) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
        finish.getMem address = s.getMem address) := by
  generalize hL1 : ld.length = L1 at *
  generalize hL2 : rd.length = L2 at *
  let E : ℕ → ℕ := fun k => ld.getD k 0
  let F : ℕ → ℕ := fun k => rd.getD k 0
  have hE : ∀ x, E x < B := fun x => getD_lt ld left.2.2.2.1 x
  have hF : ∀ x, F x < B := fun x => getD_lt rd right.2.2.2.1 x
  have xmem0 := stores_limb left; rw [hL1] at xmem0
  have ymem0 := stores_limb right; rw [hL2] at ymem0
  -- setup
  have fA := setupEnd_fields s D X Y L2 (by omega) pc r10 r11 r12 r14
  have runA := run_setup s D X Y sD sX sY pc r10 r11 r12
  let sA := setupEnd s
  have regA : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → sA.getReg reg = s.getReg reg :=
    fA.2.2.2.2.2
  have frameA : ∀ address, address ≠ D → sA.getMem address = s.getMem address := by
    intro address h; rw [fA.2.2.2.2.1, if_neg h]
  -- packing B
  obtain ⟨sB, runB, pcB, x7B, bmemB, frameB, regB⟩ :=
    run_pb D Y sD sY sepY L2 (by omega) F hF ((L2 + 1) / 2) 0 sA (by omega) (by omega)
      fA.1 fA.2.2.1 fA.2.2.2.1 fA.2.1
      (by
        intro k hk
        rw [frameA _ (by rw [← D_wa D]; exact limbX_ne_D sY sD sepY k 0 (by omega) (by omega)), ymem0 k hk])
      (by intro x hx; omega)
  -- clearing
  have pcC := (clPre_fields sB D pcB (by
    rw [regB .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      regA .x10 (by decide) (by decide) (by decide) (by decide), r10])).1
  have fC := clPre_fields sB D pcB (by
    rw [regB .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      regA .x10 (by decide) (by decide) (by decide) (by decide), r10])
  have runC := run_clPre sB pcB
  let sC := clPre sB
  obtain ⟨sD', runD, pcD, zeroD, frameD, regD⟩ :=
    run_cl D sD ((L2 + 1) / 2) (by omega) ((L2 + 1) / 2 + 1) 0 sC (by omega) (by omega) fC.1 fC.2.2.1
      (by rw [fC.2.1, x7B])
  -- registers before the prep segment
  have regBD : ∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x15 → sD'.getReg reg = s.getReg reg := by
    intro reg a b c d e f g
    rw [regD reg d, fC.2.2.2.2 reg d e, regB reg a c d f g, regA reg b c d e]
  have memBD' : ∀ address, (∀ x < (L2 + 1) / 2, address ≠ bA D x) →
      (∀ x, x ≤ (L2 + 1) / 2 → address ≠ pA D x) → sD'.getMem address = sA.getMem address := by
    intro address h2 h3
    rw [frameD address (fun x _ hx => h3 x hx), fC.2.2.2.1, frameB address h2]
  have memBD : ∀ address, address ≠ D → (∀ x < (L2 + 1) / 2, address ≠ bA D x) →
      (∀ x, x ≤ (L2 + 1) / 2 → address ≠ pA D x) → sD'.getMem address = s.getMem address := by
    intro address h1 h2 h3
    rw [memBD' address h2 h3, frameA address h1]
  -- prep
  have fE := prepEnd_fields sD' D X L1 L2 (by omega) pcD
    (by rw [regBD .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
    (by rw [regBD .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11])
    (by rw [regBD .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r13])
    (by rw [regBD .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r14])
  have runE := run_prep sD' D sD pcD
    (by rw [regBD .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
  let sE := prepEnd sD'
  have regE : ∀ reg, reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x14 → sE.getReg reg = sD'.getReg reg :=
    fE.2.2.2.2.2
  have memE : ∀ address, address ≠ D + 8#64 → sE.getMem address = sD'.getMem address := by
    intro address h; rw [fE.2.2.2.2.1, if_neg h]
  have x8E : sE.getReg .x8 = bA D ((L2 + 1) / 2) := by
    rw [regE .x8 (by decide) (by decide) (by decide) (by decide), regD .x8 (by decide), fC.2.1, x7B]
  -- rows
  let A := pack (fz E L1)
  let Bf := pack (fz F L2)
  let P0 : ℕ → ℕ := fun _ => 0
  obtain ⟨sF, stepsF, runF, pcF, x13F, memF, frameF, regF⟩ :=
    run_rows D X sD sX sepX L1 (by omega) E hE Bf (pack_lt _ (fz_lt F L2 hF)) ((L2 + 1) / 2) (by omega)
      (by omega) P0 (fun _ => by show 0 < 2 ^ 64; positivity) (fun _ _ => rfl) ((L1 + 1) / 2) 0 sE
      (by omega) (by omega) fE.1
      (by rw [regE .x10 (by decide) (by decide) (by decide) (by decide),
        regBD .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
      fE.2.2.1 fE.2.1 fE.2.2.2.1 x8E
      (by
        intro k hk
        rw [memE (limbA X k) (fun e => limbX_ne_D sX sD sepX k 8 (by omega) (by omega) e),
          memBD (limbA X k) (by rw [← D_wa D]; exact limbX_ne_D sX sD sepX k 0 (by omega) (by omega))
            (fun x _ => limbX_ne_D sX sD sepX k (24 + 16 * x) (by omega) (by omega))
            (fun x _ => limbX_ne_D sX sD sepX k (16 + 16 * x) (by omega) (by omega)), xmem0 k hk])
      (by
        intro x hx
        rw [memE (bA D x) (fun e => wa_ne sD (24 + 16 * x) 8 (by omega) (by omega) (by omega) e), frameD (bA D x)
          (fun y _ _ e => pA_bA sD y x (by omega) (by omega) e.symm), fC.2.2.2.1, bmemB x hx])
      (by
        intro x hx
        rw [memE (pA D x) (fun e => wa_ne sD (16 + 16 * x) 8 (by omega) (by omega) (by omega) e),
          zeroD x (by omega) (by omega)]; rfl)
  -- unpack
  let N := (L1 + 1) / 2 + (L2 + 1) / 2
  let P := rows P0 A Bf ((L2 + 1) / 2) ((L1 + 1) / 2)
  obtain ⟨valP, hP⟩ := rows_spec P0 A Bf ((L2 + 1) / 2) (fun _ => by show 0 < 2 ^ 64; positivity)
    (fun _ _ => rfl) (pack_lt _ (fz_lt E L1 hE)) (pack_lt _ (fz_lt F L2 hF)) ((L1 + 1) / 2)
  have x10F : sF.getReg .x10 = D := by
    rw [regF .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), regE .x10 (by decide) (by decide) (by decide) (by decide),
      regBD .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10]
  have fG := upPre_fields sF D N pcF x10F (by rw [x13F]; congr 1; omega) (by omega)
  have runG := run_upPre sF pcF
  let sG := upPre sF
  obtain ⟨sH, runH, pcH, memH, frameH, regH⟩ :=
    run_up D sD P hP N (by omega) N 0 sG (by omega) (by omega) fG.1 fG.2.2.1 fG.2.1 fG.2.2.2.1
      (by intro x _ hx; rw [fG.2.2.2.2.1]; exact memF x hx)
  -- final
  let L := L1 + L2
  let t := unpack P (L - 1)
  have x10H : sH.getReg .x10 = D := by
    rw [regH .x10 (by decide) (by decide) (by decide), fG.2.2.2.2.2 .x10 (by decide) (by decide) (by decide), x10F]
  have frameFH : ∀ address, (∀ k < 2 * N, address ≠ limbA D k) → (∀ x < N, address ≠ pA D x) →
      sH.getMem address = sE.getMem address := by
    intro address h1 h2
    rw [frameH address (fun k _ hk => h1 k hk), fG.2.2.2.2.1, frameF address h2]
  have lenH : sH.getMem (D + 8#64) = BitVec.ofNat 64 L := by
    rw [frameFH (D + 8#64) (fun k _ e => wa_ne sD 8 (16 + 8 * k) (by omega) (by omega) (by omega) e)
      (fun x _ e => wa_ne sD 8 (16 + 16 * x) (by omega) (by omega) (by omega) e), fE.2.2.2.2.1, if_pos rfl]
  have topH : sH.getMem (limbA D (L - 1)) = BitVec.ofNat 64 t := memH (L - 1) (by omega) (by omega)
  have fI := finEnd_fields sH D L t (by omega) (by omega) (unpack_lt P hP _) x10H lenH topH
  have runI := run_fin sH D sD L (by omega) (by omega) pcH x10H lenH
  have run := ((((((((runA.thenDo runB).thenDo runC).thenDo runD).thenDo runE).thenDo runF).thenDo runG).thenDo
    runH).thenDo runI)
  -- value of the product
  have valA : val64 A ((L1 + 1) / 2) = limbValue ld := by
    rw [val64_pack]; have := arrVal_stored ld left.2.2.2.1 (2 * ((L1 + 1) / 2)) (by omega)
    rw [hL1] at this; exact this
  have valB : val64 Bf ((L2 + 1) / 2) = limbValue rd := by
    rw [val64_pack]; have := arrVal_stored rd right.2.2.2.1 (2 * ((L2 + 1) / 2)) (by omega)
    rw [hL2] at this; exact this
  have total : arrVal (unpack P) (2 * N) = limbValue ld * limbValue rd := by
    rw [arrVal_unpack]; show val64 P ((L1 + 1) / 2 + (L2 + 1) / 2) = _; rw [valP, valA, valB]
  have neL : ld ≠ [] := by intro e; rw [e] at hL1; simp at hL1; omega
  have neR : rd ≠ [] := by intro e; rw [e] at hL2; simp at hL2; omega
  have lowL := limbValue_last_lower ld neL (left.2.2.2.2.2.1 neL)
  have lowR := limbValue_last_lower rd neR (right.2.2.2.2.2.1 neR)
  have hiL := limbValue_lt_pow ld left.2.2.2.1
  have hiR := limbValue_lt_pow rd right.2.2.2.1
  rw [hL1] at lowL hiL; rw [hL2] at lowR hiR
  have lo : B ^ (L - 2) ≤ limbValue ld * limbValue rd := by
    rw [show L - 2 = (L1 - 1) + (L2 - 1) by omega, pow_add]; exact Nat.mul_le_mul lowL lowR
  have hi : limbValue ld * limbValue rd < B ^ L := by
    rw [show L = L1 + L2 from rfl, pow_add]
    exact Nat.mul_lt_mul'' hiL hiR
  obtain ⟨outVal, outTop⟩ := out_digits (unpack P) (unpack_lt P hP) (2 * N) L (by omega) (by omega) _
    total lo hi
  let Lout := if unpack P (L - 1) = 0 then L - 1 else L
  let out := digitList (unpack P) 0 Lout
  have outLen : out.length = Lout := digitList_length _ _ _
  have hL2' : 2 ≤ L := by show 2 ≤ L1 + L2; omega
  have hLout : 1 ≤ Lout ∧ Lout ≤ L := by
    by_cases h : unpack P (L - 1) = 0
    · have : Lout = L - 1 := if_pos h
      omega
    · have : Lout = L := if_neg h
      omega
  have hN : L ≤ 2 * N := by show L1 + L2 ≤ 2 * ((L1 + 1) / 2 + (L2 + 1) / 2); omega
  have regAll : ∀ reg, ¬ MulScratch reg → sH.getReg reg = s.getReg reg := by
    intro reg h
    simp only [MulScratch, not_or] at h
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := h
    rw [regH reg h6 h14 h15, fG.2.2.2.2.2 reg h3 h6 h8, regF reg h3 h4 h5 h6 h7 h9 h11 h13 h14 h15,
      regE reg h7 h11 h12 h14, regBD reg h3 h5 h6 h7 h8 h9 h15]
  have d8 : (D + 8 : BitVec 64) = D + 8#64 := rfl
  have notL : ∀ k, k < 400 → limbA D k ≠ D + 8#64 :=
    fun k h1 e => wa_ne sD (16 + 8 * k) 8 (by omega) (by omega) (by omega) e
  refine ⟨finEnd sH, _, _, run, by ring, ⟨xor ls rs, out, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the stored result
    refine ⟨?_, ?_, ?_, digitList_valid _ (unpack_lt P hP) 0 Lout, ?_, fun _ => outTop, ?_⟩
    · have nD : ∀ off, off < 4096 → off ≠ 0 → D ≠ wordAddress D off := fun off h1 h2 e =>
        wa_ne sD 0 off (by omega) h1.le (Ne.symm h2) (by rw [D_wa]; exact e)
      have nD8 : D ≠ D + 8#64 := nD 8 (by omega) (by omega)
      rw [fI.2.1, if_neg nD8,
        frameFH D (fun k _ => nD (16 + 8 * k) (by omega) (by omega))
          (fun x _ => nD (16 + 16 * x) (by omega) (by omega)),
        memE D nD8,
        memBD' D (fun x _ => nD (24 + 16 * x) (by omega) (by omega))
          (fun x _ => nD (16 + 16 * x) (by omega) (by omega)),
        fA.2.2.2.2.1, if_pos rfl, left.1, right.1, sign_xor]
    · rw [fI.2.1, d8, if_pos rfl, outLen]
    · rw [outLen]; show Lout ≤ 256; omega
    · intro e; exact absurd e (digitList_ne_nil _ _ hLout.1)
    · intro i
      have hi : i.val < Lout := by rw [← outLen]; exact i.isLt
      show (finEnd sH).getMem (limbA D i.val) = _
      rw [fI.2.1, if_neg (notL i.val (by omega))]
      rw [memH i.val (by omega) (by omega), digitList_getElem, Nat.zero_add]
  · have ov : limbValue out = limbValue ld * limbValue rd := outVal
    simp only [signedLimbValue, ov]
    cases ls <;> cases rs <;> simp <;> ring
  · rw [outLen]; omega
  · rw [fI.1, regAll .x1 (by simp [MulScratch])]
  · intro reg h
    simp only [MulScratch, not_or] at h
    rw [fI.2.2 reg h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2, regAll reg (by
      simp only [MulScratch, not_or]; exact h)]
  · intro address outside
    have o : ∀ off, off < 4096 → address ≠ wordAddress D off := outside
    rw [fI.2.1, if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
      frameFH address (fun k _ => o (16 + 8 * k) (by omega)) (fun x _ => o (16 + 16 * x) (by omega)),
      memE address (o 8 (by omega)),
      memBD address (by rw [← D_wa D]; exact o 0 (by omega)) (fun x _ => o (24 + 16 * x) (by omega))
        (fun x _ => o (16 + 16 * x) (by omega))]

theorem stores_congr {a b : State} (h : ∀ x, a.getMem x = b.getMem x) (base : BitVec 64) (n : Bool)
    (d : List Nat) (st : Stores b base n d) : Stores a base n d := by
  unfold Stores at *; simp only [h]; exact st

theorem ofNat_ne_zero_of (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2 ^ 20) : BitVec.ofNat 64 n ≠ 0#64 := by
  intro e; have := congrArg BitVec.toNat e; simp at this; omega

/-- The zero-product exit. -/
theorem zero_result (s : State) (D : BitVec 64) (sD : SlotSafe D) (r10 : s.getReg .x10 = D)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1709)) (ls rs : Bool) (ld rd : List Nat)
    (zero : ld = [] ∨ rd = []) :
    Runs Program.image s (zeroEnd s) 3 3 ∧
      (∃ outSign outDigits, Stores (zeroEnd s) D outSign outDigits ∧
        signedLimbValue outSign outDigits = signedLimbValue ls ld * signedLimbValue rs rd ∧
        outDigits.length ≤ ld.length + rd.length) ∧
      (zeroEnd s).pc = s.getReg .x1 &&& ~~~(1#64) ∧
      (∀ reg, (zeroEnd s).getReg reg = s.getReg reg) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
        (zeroEnd s).getMem address = s.getMem address) := by
  have zf := zeroEnd_fields s D r10
  have nD8 : D ≠ D + 8#64 := fun e =>
    wa_ne sD 0 8 (by omega) (by omega) (by omega) (by rw [D_wa]; exact e)
  refine ⟨run_zero s D sD pc r10, ⟨false, [], ⟨?_, ?_, by decide, by simp [ValidLimbs], fun _ => rfl,
    fun h => absurd rfl h, fun i => i.elim0⟩, ?_, by simp⟩, zf.1, zf.2.2, ?_⟩
  · rw [zf.2.1, if_neg nD8, if_pos rfl]; rfl
  · rw [zf.2.1, if_pos (show (D + 8 : BitVec 64) = D + 8#64 from rfl)]; rfl
  · rcases zero with e | e <;> subst e <;> simp [signedLimbValue, limbValue]
  · intro address o
    rw [zf.2.1, if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
      if_neg (by rw [← D_wa D]; exact o 0 (by omega))]

/-- The whole `mul64` block from its entry at index 1626. -/
theorem run_mul64 (state : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (sepX : SlotsDisjoint X D) (sepY : SlotsDisjoint Y D)
    (fit : ld.length + rd.length ≤ 256)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1626))
    (r10 : state.getReg .x10 = D) (r11 : state.getReg .x11 = X) (r12 : state.getReg .x12 = Y)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ mul64Cycles ld.length rd.length ∧
      (∃ outSign outDigits, Stores finish D outSign outDigits ∧
        signedLimbValue outSign outDigits = signedLimbValue ls ld * signedLimbValue rs rd ∧
        outDigits.length ≤ ld.length + rd.length) ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧
      (∀ reg, ¬ MulScratch reg → finish.getReg reg = state.getReg reg) ∧
      (∀ address, (∀ offset < 4096, address ≠ wordAddress D offset) →
        finish.getMem address = state.getMem address) := by
  have f1 := entryEnd_fields state pc
  have run1 := run_entry state X Y sX sY pc r11 r12
  let s1 := entryEnd state
  have x13 : s1.getReg .x13 = BitVec.ofNat 64 ld.length := by rw [f1.2.1, r11]; exact left.2.1
  have x14 : s1.getReg .x14 = BitVec.ofNat 64 rd.length := by rw [f1.2.2.1, r12]; exact right.2.1
  have mem1 : ∀ address, s1.getMem address = state.getMem address := f1.2.2.2.1
  have reg1 : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → s1.getReg reg = state.getReg reg := f1.2.2.2.2
  have keep1 : ∀ reg, ¬ MulScratch reg → s1.getReg reg = state.getReg reg := by
    intro reg h; simp only [MulScratch, not_or] at h
    exact reg1 reg h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1
  have x10_1 : s1.getReg .x10 = D := by rw [reg1 .x10 (by decide) (by decide), r10]
  have budget : 37 ≤ mul64Cycles ld.length rd.length := by unfold mul64Cycles; omega
  by_cases z1 : ld.length = 0
  · have run2 := run_beq_taken s1 1628 .x13 .x0 324 f1.1 (by decide) rfl
      (by rw [x13, z1, reg_zero])
    let s2 := s1.setPC (s1.pc + signExtend13 324)
    have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1709) := by
      show (entryEnd state).pc + _ = _; rw [f1.1]; decide
    obtain ⟨run3, res, rpc, rreg, rmem⟩ := zero_result s2 D sD (by rw [reg_pc, x10_1]) pc2 ls rs ld rd
      (Or.inl (List.length_eq_zero_iff.mp z1))
    refine ⟨_, _, _, (run1.thenDo run2).thenDo run3, by omega, res, ?_, ?_, ?_⟩
    · rw [rpc, reg_pc, keep1 .x1 (by simp [MulScratch])]
    · intro reg h; rw [rreg, reg_pc, keep1 reg h]
    · intro address o; rw [rmem address o, mem_pc, mem1]
  · have run2 := run_beq_fall s1 1628 .x13 .x0 324 f1.1 (by decide) rfl
      (by rw [x13, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
    let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (1628 + 1)))
    by_cases z2 : rd.length = 0
    · have run3 := run_beq_taken s2 1629 .x14 .x0 320 rfl (by decide) rfl
        (by rw [reg_pc, x14, z2, reg_zero])
      let s3 := s2.setPC (s2.pc + signExtend13 320)
      have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 1709) := by
        show BitVec.ofNat 64 (4096 + 4 * (1628 + 1)) + _ = _; decide
      obtain ⟨run4, res, rpc, rreg, rmem⟩ := zero_result s3 D sD (by rw [reg_pc, reg_pc, x10_1]) pc3 ls rs ld rd
        (Or.inr (List.length_eq_zero_iff.mp z2))
      refine ⟨_, _, _, ((run1.thenDo run2).thenDo run3).thenDo run4, by omega, res, ?_, ?_, ?_⟩
      · rw [rpc, reg_pc, reg_pc, keep1 .x1 (by simp [MulScratch])]
      · intro reg h; rw [rreg, reg_pc, reg_pc, keep1 reg h]
      · intro address o; rw [rmem address o, mem_pc, mem_pc, mem1]
    · have run3 := run_beq_fall s2 1629 .x14 .x0 320 rfl (by decide) rfl
        (by rw [reg_pc, x14, reg_zero]; exact ofNat_ne_zero_of _ (by omega) (by omega))
      let s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (1629 + 1)))
      have mem3 : ∀ x, s3.getMem x = state.getMem x := by intro x; rw [mem_pc, mem_pc, mem1]
      obtain ⟨finish, steps, cycles, run4, cyc, res, rpc, rreg, rmem⟩ :=
        run_main s3 D X Y ls rs ld rd sD sX sY sepX sepY fit (by omega) (by omega) rfl
          (by rw [reg_pc, reg_pc, x10_1])
          (by rw [reg_pc, reg_pc, reg1 .x11 (by decide) (by decide), r11])
          (by rw [reg_pc, reg_pc, reg1 .x12 (by decide) (by decide), r12])
          (by rw [reg_pc, reg_pc, x13]) (by rw [reg_pc, reg_pc, x14])
          (stores_congr mem3 X ls ld left) (stores_congr mem3 Y rs rd right)
      refine ⟨_, _, _, ((run1.thenDo run2).thenDo run3).thenDo run4, ?_, res, ?_, ?_, ?_⟩
      · rw [cyc]; unfold mul64Cycles; omega
      · rw [rpc, reg_pc, reg_pc, keep1 .x1 (by simp [MulScratch])]
      · intro reg h; rw [rreg reg h, reg_pc, reg_pc, keep1 reg h]
      · intro address o; rw [rmem address o, mem3]

end HermiteSVP.RiscvCandidate.MulWide
