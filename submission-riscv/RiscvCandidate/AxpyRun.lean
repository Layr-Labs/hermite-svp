import RiscvCandidate.AxpyCode
import RiscvCandidate.ExactDivWork

/-!
The complete fused update `T ← T - q·S` from the shared entry at image index 1548:
stored result, cycle bound, preserved registers, and the memory frame.
-/
namespace HermiteSVP.RiscvCandidate.Axpy

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDiv
  ExactDivMath AxpyMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem getD_lt (d : List Nat) (valid : ValidLimbs d) (k : Nat) : d.getD k 0 < B := by
  rw [← limbValue_digit d valid k]; exact Nat.mod_lt _ B_pos

theorem fz_lt (f : ℕ → ℕ) (L : ℕ) (hf : ∀ x, f x < B) : ∀ x, fz f L x < B := by
  intro x; unfold fz; split
  · exact hf x
  · exact B_pos

theorem arrVal_stored (d : List Nat) (valid : ValidLimbs d) (n : Nat) (hn : d.length ≤ n) :
    arrVal (fz (fun k => d.getD k 0) d.length) n = limbValue d := by
  have fzEq : ∀ k, fz (fun k => d.getD k 0) d.length k = limbValue d / B ^ k % B := by
    intro k; unfold fz; rw [limbValue_digit d valid k]; split
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]
  rw [arrVal_congr _ _ n (fun j _ => fzEq j), arrVal_digits]
  apply Nat.mod_eq_of_lt
  have h := limbValue_lt_pow d valid
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hn)

theorem arrVal_zero_tail (g : ℕ → ℕ) (L : ℕ) : ∀ m, (∀ x, L ≤ x → x < L + m → g x = 0) →
    arrVal g (L + m) = arrVal g L
  | 0, _ => rfl
  | m + 1, h => by
    rw [← Nat.add_assoc, arrVal, h (L + m) (by omega) (by omega), zero_mul, add_zero]
    exact arrVal_zero_tail g L m (fun x a b => h x a (by omega))

theorem arrVal_pos (g : ℕ → ℕ) (L : ℕ) (h : g L ≠ 0) : 0 < arrVal g (L + 1) := by
  rw [arrVal]
  have : 0 < g L * B ^ L := Nat.mul_pos (Nat.pos_of_ne_zero h) (pow_pos B_pos _)
  omega

theorem trim_exists (g : ℕ → ℕ) : ∀ k, ∃ m ≤ k, (∀ z < m, g (k - 1 - z) = 0) ∧ (m = k ∨ g (k - 1 - m) ≠ 0)
  | 0 => ⟨0, le_rfl, by simp, Or.inl rfl⟩
  | k + 1 => by
    by_cases h : g k = 0
    · obtain ⟨m, hm, z, s⟩ := trim_exists g k
      refine ⟨m + 1, by omega, ?_, ?_⟩
      · intro z' hz'
        cases z' with
        | zero => simpa using h
        | succ z' => rw [show k + 1 - 1 - (z' + 1) = k - 1 - z' by omega]; exact z z' (by omega)
      · rcases s with s | s
        · left; omega
        · right; rw [show k + 1 - 1 - (m + 1) = k - 1 - m by omega]; exact s
    · exact ⟨0, by omega, by simp, Or.inr (by simpa using h)⟩

theorem axpy_sign (sigma rho : Bool) (q : ℤ) (a b V L : ℕ)
    (hV : (V : ℤ) = |(a : ℤ) + effective q sigma rho * b|) (hL : L = 0 ↔ V = 0) :
    (if (sigma ^^ decide ((a : ℤ) + effective q sigma rho * b < 0)) && decide (L ≠ 0)
      then -(V : ℤ) else V) =
      (if sigma then -(a : ℤ) else a) - q * (if rho then -(b : ℤ) else b) := by
  by_cases hL0 : L = 0
  · have V0 : V = 0 := hL.1 hL0
    subst V0
    have R0 : (a : ℤ) + effective q sigma rho * b = 0 := by
      have := hV.symm; simpa using this
    simp only [hL0, ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_eq_true,
      ↓reduceIte, Nat.cast_zero]
    unfold effective at R0
    cases sigma <;> cases rho <;> simp at R0 ⊢ <;> linarith
  · simp only [hL0, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
    rcases lt_or_ge ((a : ℤ) + effective q sigma rho * b) 0 with h | h
    · rw [abs_of_neg h] at hV
      have hd : decide ((a : ℤ) + effective q sigma rho * b < 0) = true := by simp [h]
      rw [hd]
      unfold effective at hV
      cases sigma <;> cases rho <;> simp at hV ⊢ <;> linarith
    · rw [abs_of_nonneg h] at hV
      have hd : decide ((a : ℤ) + effective q sigma rho * b < 0) = false := by simp; exact h
      rw [hd]
      unfold effective at hV
      cases sigma <;> cases rho <;> simp at hV ⊢ <;> linarith

theorem ofInt_toNat (a : ℤ) (h : 0 ≤ a) : BitVec.ofInt 64 a = BitVec.ofNat 64 a.toNat := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
  simp

theorem bitWord_eq (b : Bool) : bitWord b = if b then 1 else 0 := by cases b <;> rfl

theorem keepOf {a b : State} {regs : List Reg} (h : ∀ reg, reg ∉ regs → b.getReg reg = a.getReg reg)
    (scratch : ∀ reg ∈ regs, Scratch reg) : Keep a b :=
  keep_scratch (fun reg hs => h reg (fun m => hs (scratch reg m)))

theorem run_axpyCore (state : State) (T S : Nat) (sigma rho : Bool) (dT dS : List Nat) (q : ℤ) (N : Nat)
    (hT : T < 288) (hS : S < 288) (TS : T ≠ S)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1548))
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot S)
    (r9 : state.getReg .x9 = BitVec.ofInt 64 q)
    (tStored : Stores state (workSlot T) sigma dT) (sStored : Stores state (workSlot S) rho dS)
    (hq : q.natAbs ≤ 2 ^ 30) (hN1 : 1 ≤ N) (hN : N ≤ 255) (hLT : dT.length ≤ N) (hLS : dS.length ≤ N) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 55 + 34 * N ∧
      StoresInt finish (workSlot T) (signedLimbValue sigma dT - q * signedLimbValue rho dS) ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ Keep state finish ∧ MemFrame state finish [T] := by
  set LT := dT.length with hLTdef
  set LS := dS.length with hLSdef
  set n := max (max LT LS) 1 with hndef
  have hn1 : 1 ≤ n := le_max_right _ _
  have hnN : n ≤ N := by omega
  set e := effective q sigma rho with hedef
  have he1 : -((2 ^ 30 : ℕ) : ℤ) ≤ e := by unfold e effective; split <;> push_cast <;> omega
  have he2 : e ≤ ((2 ^ 30 : ℕ) : ℤ) := by unfold e effective; split <;> push_cast <;> omega
  set tf : ℕ → ℕ := fun k => dT.getD k 0 with htf
  set sf : ℕ → ℕ := fun k => dS.getD k 0 with hsf
  have ht : ∀ x, tf x < B := fun x => getD_lt dT tStored.2.2.2.1 x
  have hs : ∀ x, sf x < B := fun x => getD_lt dS sStored.2.2.2.1 x
  set F := fz tf LT with hF
  set G := fz sf LS with hG
  have hFl : ∀ x, F x < B := fz_lt tf LT ht
  have hGl : ∀ x, G x < B := fz_lt sf LS hs
  -- setup
  have mT : state.getMem (workSlot T) = bitWord sigma := by rw [tStored.1, bitWord_eq]
  have mS : state.getMem (workSlot S) = bitWord rho := by rw [sStored.1, bitWord_eq]
  have fA := setupA_fields state T S sigma rho LT LS q pc r10 r11 r9 mT mS tStored.2.1 sStored.2.1
  have runA := run_setupA state T S hT hS pc r10 r11
  set sA := setupA state with hsA
  have kA : Keep state sA := keepOf (regs := [.x5, .x6, .x7, .x9, .x12, .x13])
    (fun reg h => fA.2.2.2.2.2.2 reg (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      (by simp_all) (by simp_all)) (by simp [Scratch])
  have fB := setupB_fields sA LT LS (by omega) (by omega) fA.1 fA.2.2.2.1 fA.2.2.2.2.1
  have runB := run_setupB sA fA.1
  set sB := setupB sA with hsB
  have kB : Keep sA sB := keepOf (regs := [.x14, .x15])
    (fun reg h => fB.2.2.2 reg (by simp_all) (by simp_all)) (by simp [Scratch])
  have bReg : ∀ reg, reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 →
      reg ≠ .x12 → reg ≠ .x13 → sB.getReg reg = state.getReg reg := by
    intro reg a b c d f g h i
    rw [fB.2.2.2 reg a b, fA.2.2.2.2.2.2 reg c d f g h i]
  have fC := setupC_fields sB T S LT LS n fB.1
    (by rw [bReg .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r10])
    (by rw [bReg .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r11])
    (by rw [fB.2.2.2 .x12 (by decide) (by decide), fA.2.2.2.1])
    (by rw [fB.2.2.2 .x13 (by decide) (by decide), fA.2.2.2.2.1]) fB.2.1
  have runC := run_setupC sB fB.1
  set sC := setupC sB with hsC
  have kC : Keep sB sC := keepOf (regs := [.x3, .x4, .x6, .x7, .x12, .x13, .x14])
    (fun reg h => fC.2.2.2.2.2.2.2.2.2 reg (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      (by simp_all) (by simp_all) (by simp_all)) (by simp [Scratch])
  have memC : ∀ address, sC.getMem address = state.getMem address := by
    intro address; rw [fC.2.2.2.2.2.2.2.2.1, fB.2.2.1, fA.2.2.2.2.2.1]
  have x9C : sC.getReg .x9 = BitVec.ofInt 64 e := by
    rw [fC.2.2.2.2.2.2.2.2.2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), fB.2.2.2 .x9 (by decide) (by decide), fA.2.2.1]
  -- first pass
  obtain ⟨s1, st1, run1, pc1, x4_1, mem1, frame1, regs1⟩ :=
    run_pass1 T S LT LS n hT hS TS (by omega) (by omega) (by omega) tf sf ht hs e (2 ^ 30) he1 he2
      (by norm_num) n 0 sC (by omega) (by omega) fC.1 fC.2.2.2.2.2.2.2.1 x9C fC.2.1 fC.2.2.1 fC.2.2.2.1
      fC.2.2.2.2.1 fC.2.2.2.2.2.1 (by rw [fC.2.2.2.2.2.2.1]; rfl) (by intro x hx; omega)
      (by intro x _ hx; rw [memC]; exact stores_digits tStored x hx)
      (by intro x hx; rw [memC]; exact stores_digits sStored x hx)
  have k1 : Keep sC s1 := keepOf (regs := [.x4, .x6, .x7, .x8, .x11, .x15])
    (fun reg h => regs1 reg (by simp_all) (by simp_all) (by simp_all) (by simp_all) (by simp_all)
      (by simp_all)) (by simp [Scratch])
  obtain ⟨vfin, dfin, sgn, cb1, cb2, top⟩ :=
    finalDigits_spec F G e (2 ^ 30) n hFl hGl he1 he2 (le_refl _)
  set c := (p1 F G e n).2 with hc
  set W := (p1 F G e n).1 with hW
  obtain ⟨_, hWl, _, _⟩ := p1_spec F G e (2 ^ 30) hFl hGl he1 he2 n
  -- between the passes
  have k01 : Keep state s1 := kA.trans (kB.trans (kC.trans k1))
  have x10_1 : s1.getReg .x10 = workSlot T := by rw [k01 .x10 (by simp), r10]
  have fM := midEnd_fields s1 T c (by omega) (by omega) pc1 x4_1 x10_1
  have runM := run_mid s1 pc1
  set sM := midEnd s1 with hsM
  have kM : Keep s1 sM := keepOf (regs := [.x4, .x6, .x8, .x15])
    (fun reg h => fM.2.2.2.2.2.2 reg (by simp_all) (by simp_all) (by simp_all) (by simp_all))
    (by simp [Scratch])
  have x14_1 : s1.getReg .x14 = tAddr T n := by
    rw [regs1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fC.2.2.2.1]
  have x3_1 : s1.getReg .x3 = mask32 := by
    rw [regs1 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fC.2.2.2.2.2.2.2.1]
  -- second pass
  have x15M : sM.getReg .x15 = BitVec.ofInt 64 (if decide (c < 0) then -1 else 0) := by
    rw [fM.2.1]; unfold signMask; by_cases h : c < 0 <;> simp [h]
  obtain ⟨s2, st2, run2, pc2, x8_2, mem2, frame2, regs2⟩ :=
    run_pass2 T n hT (by omega) W hWl (decide (c < 0)) n 0 sM (by omega) (by omega) fM.1
      (by rw [fM.2.2.2.2.2.2 .x3 (by decide) (by decide) (by decide) (by decide), x3_1]) x15M
      (by rw [fM.2.2.2.2.2.2 .x14 (by decide) (by decide) (by decide) (by decide), x14_1])
      fM.2.2.2.1 (by rw [fM.2.2.2.2.1]; rfl) (by intro x hx; omega)
      (by intro x _ hx; rw [fM.2.2.2.2.2.1]; exact mem1 x hx)
  have k2 : Keep sM s2 := keepOf (regs := [.x6, .x8, .x11, .x13])
    (fun reg h => regs2 reg (by simp_all) (by simp_all) (by simp_all) (by simp_all)) (by simp [Scratch])
  have k02 : Keep state s2 := k01.trans (kM.trans k2)
  have x14_2 : s2.getReg .x14 = tAddr T n := by
    rw [regs2 .x14 (by decide) (by decide) (by decide) (by decide),
      fM.2.2.2.2.2.2 .x14 (by decide) (by decide) (by decide) (by decide), x14_1]
  -- top digit
  have fP := postEnd_fields s2 T n pc2 x14_2 (by rw [k02 .x10 (by simp), r10])
  have runP := run_post s2 T n hT (by omega) pc2 x14_2
  set sP := postEnd s2 with hsP
  have kP : Keep s2 sP := keepOf (regs := [.x4, .x12, .x14])
    (fun reg h => fP.2.2.2.2 reg (by simp_all) (by simp_all) (by simp_all)) (by simp [Scratch])
  set g := finalDigits F G e n with hg
  have gLow : ∀ x < n, g x = (p2 W (decide (c < 0)) n).1 x := by
    intro x hx
    simp only [hg, finalDigits]
    rw [Function.update_of_ne (by omega)]
  have gTop : g n = (|c| + (p2 W (decide (c < 0)) n).2).toNat := by
    simp only [hg, finalDigits]
    rw [Function.update_self]
  have memP : ∀ x ≤ n, sP.getMem (tAddr T x) = BitVec.ofNat 64 (g x) := by
    intro x hx
    rw [fP.2.2.2.1]
    by_cases hxn : x = n
    · subst hxn
      rw [if_pos rfl, regs2 .x4 (by decide) (by decide) (by decide) (by decide), fM.2.2.1, x8_2,
        ← BitVec.ofInt_add, gTop]
      exact ofInt_toNat _ top
    · rw [if_neg (tAddr_ne T x n hT (by omega) (by omega) hxn), mem2 x (by omega), gLow x (by omega)]
  -- trimming
  obtain ⟨m, hm, zeros, stop⟩ := trim_exists g (n + 1)
  have gB : ∀ x, g x < B := dfin
  obtain ⟨sT, stT, cT, runT, costT, pcT, x14T, memT, regsT⟩ :=
    run_axTrim T hT m (n + 1) sP (by omega) hm fP.1 fP.2.1 fP.2.2.1
      (by intro z hz; rw [memP _ (by omega), zeros z hz])
      (by
        rcases stop with h | h
        · left; exact h
        · right; rw [memP _ (by omega)]
          exact ofNat_ne_zero_of_lt _ h (lt_trans (gB _) (by decide)))
  have kT : Keep sP sT := keepOf (regs := [.x13, .x14])
    (fun reg h => regsT reg (by simp_all) (by simp_all)) (by simp [Scratch])
  set L := n + 1 - m with hL
  -- length, sign, return
  have k0T : Keep state sT := k02.trans (kP.trans kT)
  have x5T : sT.getReg .x5 = bitWord sigma := by
    rw [regsT .x5 (by decide) (by decide), fP.2.2.2.2 .x5 (by decide) (by decide) (by decide),
      regs2 .x5 (by decide) (by decide) (by decide) (by decide),
      fM.2.2.2.2.2.2 .x5 (by decide) (by decide) (by decide) (by decide),
      regs1 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fC.2.2.2.2.2.2.2.2.2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), fB.2.2.2 .x5 (by decide) (by decide), fA.2.1]
  have x15T : sT.getReg .x15 = BitVec.ofInt 64 (signMask c) := by
    rw [regsT .x15 (by decide) (by decide), fP.2.2.2.2 .x15 (by decide) (by decide) (by decide),
      regs2 .x15 (by decide) (by decide) (by decide) (by decide), fM.2.1]
  have fL := lenEnd_fields sT T L sigma c (by omega) pcT (by rw [k0T .x10 (by simp), r10])
    (by rw [regsT .x12 (by decide) (by decide), fP.2.2.1]) x14T x5T x15T
  have runL := run_len sT T hT pcT (by rw [k0T .x10 (by simp), r10])
  set finish := lenEnd sT with hfinish
  have kL : Keep sT finish := keepOf (regs := [.x5, .x13, .x15])
    (fun reg h => fL.2.2 reg (by simp_all) (by simp_all) (by simp_all)) (by simp [Scratch])
  have keep : Keep state finish := k0T.trans kL
  -- memory frame
  have mf1 : MemFrame sC s1 [T] := fun address outside =>
    frame1 address (fun x hx => outside T (by simp) _ (by omega))
  have mf2 : MemFrame sM s2 [T] := fun address outside =>
    frame2 address (fun x hx => outside T (by simp) _ (by omega))
  have mfP : MemFrame s2 sP [T] := by
    intro address outside
    have h := outside T (by simp) (16 + 8 * n) (by omega)
    rw [fP.2.2.2.1, if_neg (show address ≠ tAddr T n from h)]
  have mfL : MemFrame sT finish [T] := by
    intro address outside
    have h0 := outside T (by simp) 0 (by decide)
    have h8 := outside T (by simp) 8 (by decide)
    rw [wordAddress_zero] at h0
    rw [fL.2.1, if_neg h0, if_neg (show address ≠ workSlot T + 8#64 from h8)]
  have memFrame : MemFrame state finish [T] :=
    (MemFrame.of_eq memC).trans <| mf1.trans <| (MemFrame.of_eq fM.2.2.2.2.2.1).trans <| mf2.trans <|
      mfP.trans <| (MemFrame.of_eq memT).trans mfL
  -- the stored result
  set D := digitList g 0 L with hD
  have dlen : D.length = L := digitList_length _ _ _
  have tail : arrVal g (n + 1) = arrVal g L := by
    rw [show n + 1 = L + m by omega]
    apply arrVal_zero_tail
    intro x h1 h2
    have := zeros (n - x) (by omega)
    rwa [show n + 1 - 1 - (n - x) = x by omega] at this
  have value : limbValue D = arrVal g L := by rw [digitList_value, winVal_zero_start]
  have Lzero : L = 0 ↔ limbValue D = 0 := by
    constructor
    · intro h; rw [value, h]; rfl
    · intro h
      by_contra hne
      rcases stop with s | s
      · omega
      · rw [value, show L = (n + 1 - 1 - m) + 1 by omega] at h
        have := arrVal_pos g _ s
        omega
  have stored : Stores finish (workSlot T) ((sigma ^^ decide (c < 0)) && decide (L ≠ 0)) D := by
    refine ⟨?_, ?_, ?_, digitList_valid g gB 0 L, ?_, ?_, ?_⟩
    · rw [fL.2.1, if_pos rfl, bitWord_eq]
    · rw [dlen]
      have ne : workSlot T + 8 ≠ workSlot T := by
        have := wordAddress_ne T 8 0 hT (by decide) (by decide) (by decide)
        rwa [wordAddress_zero] at this
      rw [fL.2.1, if_neg (show workSlot T + 8 ≠ workSlot T from ne),
        if_pos (show workSlot T + 8 = workSlot T + 8#64 from rfl)]
    · rw [dlen]; show L ≤ 256; omega
    · intro h; have := dlen; rw [h] at this; simp at this; simp [← this]
    · intro hne
      have Lpos : 0 < L := by rw [← dlen]; exact List.length_pos_of_ne_nil hne
      rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by rw [dlen]; omega), Option.getD_some, digitList_getElem, dlen, zero_add]
      rcases stop with s | s
      · omega
      · rwa [show L - 1 = n + 1 - 1 - m by omega]
    · intro i
      have hi : i.val < L := lt_of_lt_of_eq i.isLt dlen
      show finish.getMem (wordAddress (workSlot T) (16 + 8 * i.val)) = BitVec.ofNat 64 D[i.val]
      rw [digitList_getElem, zero_add]
      have n0 : wordAddress (workSlot T) (16 + 8 * i.val) ≠ workSlot T := by
        have := wordAddress_ne T (16 + 8 * i.val) 0 hT (by omega) (by decide) (by omega)
        rwa [wordAddress_zero] at this
      have n8 : wordAddress (workSlot T) (16 + 8 * i.val) ≠ workSlot T + 8#64 :=
        wordAddress_ne T (16 + 8 * i.val) 8 hT (by omega) (by decide) (by omega)
      rw [fL.2.1, if_neg n0, if_neg n8, memT]
      exact memP i.val (by omega)
  refine ⟨finish, _, _, runA.thenDo (runB.thenDo (runC.thenDo (run1.thenDo (runM.thenDo
    (run2.thenDo (runP.thenDo (runT.thenDo runL))))))), by nlinarith, ?_, ?_, keep, memFrame⟩
  · refine ⟨_, D, stored, ?_⟩
    have R := vfin
    rw [arrVal_stored dT tStored.2.2.2.1 n (by omega), arrVal_stored dS sStored.2.2.2.1 n (by omega)] at R
    rw [tail, ← value] at R
    rw [sgn, arrVal_stored dT tStored.2.2.2.1 n (by omega), arrVal_stored dS sStored.2.2.2.1 n (by omega)]
    unfold signedLimbValue
    exact axpy_sign sigma rho q (limbValue dT) (limbValue dS) (limbValue D) L R Lzero
  · rw [fL.1, k0T .x1 (by simp)]

theorem stores_of_mem {a b : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (same : ∀ x, b.getMem x = a.getMem x) (stored : Stores a address negative digits) :
    Stores b address negative digits := by
  unfold Stores at *
  simp only [same]
  exact stored

theorem stores_length {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) (bits : Nat)
    (bound : (signedLimbValue negative digits).natAbs ≤ 2 ^ bits) : digits.length ≤ bits / 32 + 1 := by
  by_cases h : digits = []
  · subst h; simp
  · exact length_le_bits digits bits h (stored.2.2.2.2.2.1 h) (by rwa [signedLimbValue_natAbs] at bound)

/-- The shared part from the quotient decode at index 1539. -/
theorem run_axpyQ (state : State) (T S : Nat) (quotient source target : ℤ) (bits : Nat)
    (hT : T < 288) (hS : S < 288) (TS : T ≠ S)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1539))
    (r10 : state.getReg .x10 = workSlot T) (r11 : state.getReg .x11 = workSlot S)
    (qStored : StoresInt state (workSlot 272) quotient)
    (sourceStored : StoresInt state (workSlot S) source)
    (targetStored : StoresInt state (workSlot T) target)
    (qBound : quotient.natAbs ≤ 2 ^ 29) (sourceBound : source.natAbs ≤ 2 ^ bits)
    (targetBound : target.natAbs ≤ 2 ^ bits) (bitsCap : bits ≤ 8000) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 64 + 34 * (bits / 32 + 1) ∧
      StoresInt finish (workSlot T) (target - quotient * source) ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ MainPreserved state finish ∧
      MemFrame state finish [T] := by
  obtain ⟨qn, qd, qS, qv⟩ := qStored
  obtain ⟨sn, sd, sS, sv⟩ := sourceStored
  obtain ⟨tn, td, tS, tv⟩ := targetStored
  have fQ := qEnd_fields state pc
  have runQ := run_q state pc
  have qlen : qd.length ≤ 1 := by
    have := stores_length qS 29 (by rw [qv]; exact qBound); simpa using this
  have x9 : (qEnd state).getReg .x9 = BitVec.ofInt 64 quotient := by
    rw [fQ.2.1, shortWord_value qS qlen, qv]
  have tS' := stores_of_mem fQ.2.2.1 tS
  have sS' := stores_of_mem fQ.2.2.1 sS
  obtain ⟨finish, steps, cycles, run, cost, stored, fpc, keep, frame⟩ :=
    run_axpyCore (qEnd state) T S tn sn td sd quotient (bits / 32 + 1) hT hS TS fQ.1
      (by rw [fQ.2.2.2 .x10 (by decide) (by decide) (by decide) (by decide), r10])
      (by rw [fQ.2.2.2 .x11 (by decide) (by decide) (by decide) (by decide), r11])
      x9 tS' sS' (by omega) (by omega) (by omega)
      (stores_length tS bits (by rw [tv]; exact targetBound))
      (stores_length sS bits (by rw [sv]; exact sourceBound))
  have k0 : Keep state (qEnd state) := keepOf (regs := [.x5, .x6, .x7, .x9])
    (fun reg h => fQ.2.2.2 reg (by simp_all) (by simp_all) (by simp_all) (by simp_all)) (by simp [Scratch])
  refine ⟨finish, _, _, runQ.thenDo run, by omega, ?_, ?_, keep_main (k0.trans keep),
    (MemFrame.of_eq fQ.2.2.1).trans frame⟩
  · rw [← tv, ← sv]; exact stored
  · rw [fpc, k0 .x1 (by simp)]

theorem jal_fields (state : State) (off : BitVec 21) :
    (execInstrBr state (.JAL .x0 off)).pc = state.pc + signExtend21 off ∧
    (∀ address, (execInstrBr state (.JAL .x0 off)).getMem address = state.getMem address) ∧
    (∀ reg, (execInstrBr state (.JAL .x0 off)).getReg reg = state.getReg reg) := by
  simp only [execInstrBr, pc_set, reg_pc, reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq,
    ↓reduceIte]
  refine ⟨?_, fun _ => ?_, fun reg => ?_⟩
  all_goals try (first | rfl | trivial)
  cases reg <;> simp_all [reg_zero]

/-- Coefficient coordinate update `ν[k][i] -= q·ν[j][i]`, entered at index 242. -/
theorem run_axpyNu (state : State) (k j i : Nat) (quotient source target : ℤ) (bits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 242))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (ri : state.getReg .x21 = BitVec.ofNat 64 i)
    (hk : k < 8) (hj : j < 8) (hi : i < 8) (hjk : j ≠ k)
    (qStored : StoresInt state (workSlot 272) quotient)
    (sourceStored : StoresInt state (reduceRowSlot true j i) source)
    (targetStored : StoresInt state (reduceRowSlot true k i) target)
    (qBound : quotient.natAbs ≤ 2 ^ 29) (sourceBound : source.natAbs ≤ 2 ^ bits)
    (targetBound : target.natAbs ≤ 2 ^ bits) (bitsCap : bits ≤ 8000) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 77 + 34 * (bits / 32 + 1) ∧
      StoresInt finish (reduceRowSlot true k i) (target - quotient * source) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 265) ∧
      WorkEffect state finish [reduceRowWork true k i] := by
  set s0 := execInstrBr state (.JAL .x0 5100) with hs0
  have run0 : Runs Program.image state s0 1 1 :=
    Runs.ordinary (fetch_of_code Program.image state 242 _ (by decide) pc (by rfl)) (by rfl)
  have f0 := jal_fields state 5100
  have pc0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 1517) := by rw [f0.1, pc]; decide
  have fN := nuEnd_fields s0 k j i pc0 (by rw [f0.2.2, rk]) (by rw [f0.2.2, rj]) (by rw [f0.2.2, ri])
  have runN := run_nu s0 pc0
  have memN : ∀ x, (nuEnd s0).getMem x = state.getMem x := fun x => by rw [fN.2.2.2.2.1, f0.2.1]
  have T8 := reduceRowWork_lt true k i hk hi
  have S8 := reduceRowWork_lt true j i hj hi
  obtain ⟨finish, steps, cycles, run, cost, stored, fpc, main, frame⟩ :=
    run_axpyQ (nuEnd s0) (reduceRowWork true k i) (reduceRowWork true j i) quotient source target bits
      (by omega) (by omega) (by simp [reduceRowWork]; omega) fN.1
      (by rw [fN.2.1, reduceRowSlot_work]) (by rw [fN.2.2.1, reduceRowSlot_work])
      (qStored.frame (fun _ _ => memN _))
      ((by rw [← reduceRowSlot_work]; exact sourceStored.frame (fun _ _ => memN _)))
      ((by rw [← reduceRowSlot_work]; exact targetStored.frame (fun _ _ => memN _)))
      qBound sourceBound targetBound bitsCap
  have main0 : MainPreserved state (nuEnd s0) := by
    intro reg h
    rw [fN.2.2.2.2.2 reg ?_ ?_ ?_ ?_, f0.2.2]
    all_goals (rintro rfl; simp [MainRegister] at h)
  refine ⟨finish, _, _, (run0.thenDo runN).thenDo run, by omega, ?_, ?_, ?_⟩
  · rw [reduceRowSlot_work]; exact stored
  · rw [fpc, fN.2.2.2.1]; decide
  · exact ((MemFrame.of_eq memN).trans frame).workEffect (main0.trans main)
      (by intro w hw; simp at hw; omega)

/-- Final column update `ν[k][j] -= q·d_(index)`, entered at index 267. -/
theorem run_axpyPivot (state : State) (k j index : Nat) (quotient divisor target : ℤ) (bits : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 267))
    (rk : state.getReg .x19 = BitVec.ofNat 64 k)
    (rj : state.getReg .x20 = BitVec.ofNat 64 j)
    (rnext : state.getReg .x24 = BitVec.ofNat 64 index)
    (hk : k < 8) (hj : j < 8) (hi : index ≤ 8)
    (qStored : StoresInt state (workSlot 272) quotient)
    (dStored : StoresInt state (workSlot (192 + index)) divisor)
    (targetStored : StoresInt state (coefficientSlot k j) target)
    (qBound : quotient.natAbs ≤ 2 ^ 29) (dBound : divisor.natAbs ≤ 2 ^ bits)
    (targetBound : target.natAbs ≤ 2 ^ bits) (bitsCap : bits ≤ 8000) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ 75 + 34 * (bits / 32 + 1) ∧
      StoresInt finish (coefficientSlot k j) (target - quotient * divisor) ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 288) ∧
      WorkEffect state finish [reduceRowWork true k j] := by
  set s0 := execInstrBr state (.JAL .x0 5048) with hs0
  have run0 : Runs Program.image state s0 1 1 :=
    Runs.ordinary (fetch_of_code Program.image state 267 _ (by decide) pc (by rfl)) (by rfl)
  have f0 := jal_fields state 5048
  have pc0 : s0.pc = BitVec.ofNat 64 (4096 + 4 * 1529) := by rw [f0.1, pc]; decide
  have fN := pivotEnd_fields s0 k j index pc0 (by rw [f0.2.2, rk]) (by rw [f0.2.2, rj])
    (by rw [f0.2.2, rnext]) hi
  have runN := run_pivotPrefix s0 pc0
  have memN : ∀ x, (pivotEnd s0).getMem x = state.getMem x := fun x => by rw [fN.2.2.2.2.1, f0.2.1]
  have T8 := reduceRowWork_lt true k j hk hj
  have cw : coefficientSlot k j = workSlot (reduceRowWork true k j) := by
    rw [← reduceRowSlot_work]; rfl
  obtain ⟨finish, steps, cycles, run, cost, stored, fpc, main, frame⟩ :=
    run_axpyQ (pivotEnd s0) (reduceRowWork true k j) (192 + index) quotient divisor target bits
      (by omega) (by omega) (by simp [reduceRowWork]; omega) fN.1
      (by rw [fN.2.1, reduceRowSlot_work]) fN.2.2.1
      (qStored.frame (fun _ _ => memN _))
      (dStored.frame (fun _ _ => memN _))
      ((by rw [← cw]; exact targetStored.frame (fun _ _ => memN _)))
      qBound dBound targetBound bitsCap
  have main0 : MainPreserved state (pivotEnd s0) := by
    intro reg h
    rw [fN.2.2.2.2.2 reg ?_ ?_ ?_ ?_, f0.2.2]
    all_goals (rintro rfl; simp [MainRegister] at h)
  refine ⟨finish, _, _, (run0.thenDo runN).thenDo run, by omega, ?_, ?_, ?_⟩
  · rw [cw]; exact stored
  · rw [fpc, fN.2.2.2.1]; decide
  · exact ((MemFrame.of_eq memN).trans frame).workEffect (main0.trans main)
      (by intro w hw; simp at hw; omega)

end HermiteSVP.RiscvCandidate.Axpy
