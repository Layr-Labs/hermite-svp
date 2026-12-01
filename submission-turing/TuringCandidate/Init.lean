import TuringCandidate.InitLoad
import TuringCandidate.MachineSpecs

/-!
# Start-up establishes the representation invariant (`InitSpec`)
-/

namespace HermiteSVP.Candidate

open HermiteSVP

theorem tapeOf_ge (l : List Symbol) {p : ℤ} (hp : (l.length : ℤ) ≤ p) : tapeOf l p = .blank := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, by omega⟩
  rw [tapeOf_nat, List.getElem?_eq_none (by omega)]; rfl

theorem tapeOf_get (l : List Symbol) {i : ℕ} (hi : i < l.length) : tapeOf l i = l[i] := by
  rw [tapeOf_nat]; simp [hi]

theorem boolSym_symBool {x : Symbol} (hx : x ≠ .blank) : boolSym (symBool x) = x := by
  cases x <;> simp_all [boolSym, symBool]

theorem logCells_nil_eq : logCells [] =
    [.zero, .blank, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .blank] := by
  simp only [logCells_nil, encodeEntry, dummyEntry, canon_zero, regionBits_zero]; rfl

/-- Tape 2 after the dummy log entry has been written over blank cells. -/
def dummyUpd (f : ℤ → Symbol) : ℤ → Symbol :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update f
      1 .zero) 3 .zero) 4 .zero) 5 .zero) 6 .zero) 7 .zero) 8 .zero) 9 .zero) 10 .zero) 11 .zero

theorem dummyUpd_apply (f : ℤ → Symbol) (p : ℤ) :
    dummyUpd f p = if p = 1 ∨ (3 ≤ p ∧ p ≤ 11) then .zero else f p := by
  unfold dummyUpd
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

namespace Mc

/-- `initTapes`: the input moves to tape 2, the log gets its dummy entry, the accumulator
is zero, and tape 0 is blank with its head one cell past the old end of the input. -/
theorem exec_initTapes (inp : List Symbol) (hnb : ∀ x ∈ inp, x ≠ Symbol.blank) :
    ∃ τ₁, MExec initTapes (inputTapes inp) τ₁ (4 * inp.length + 23) ∧
      τ₁.heads 0 = inp.length + 1 ∧ (∀ p, τ₁.tapes 0 p = .blank) ∧
      Rep1 0 [] τ₁ ∧ Rep2 [] (inp.map symBool) 0 τ₁ := by
  -- tape 2 to cell -2
  obtain ⟨τa, hτa⟩ : ∃ τa, τa = ((inputTapes inp).moveBy 2 (-1)).moveBy 2 (-1) := ⟨_, rfl⟩
  have e1 := exec_mv_left (inputTapes inp) 2
  have e2 := exec_mv_left ((inputTapes inp).moveBy 2 (-1)) 2
  rw [← hτa] at e2
  have ha0h : τa.heads 0 = 0 := by rw [hτa]; simp [inputTapes]
  have ha1h : τa.heads 1 = 0 := by rw [hτa]; simp [inputTapes]
  have ha2h : τa.heads 2 = -2 := by rw [hτa]; simp [inputTapes]
  have ha0 : τa.tapes 0 = tapeOf inp := by rw [hτa]; simp [inputTapes]
  have ha1 : τa.tapes 1 = fun _ => .blank := by rw [hτa]; simp [inputTapes]
  have ha2 : τa.tapes 2 = fun _ => .blank := by rw [hτa]; simp [inputTapes]
  -- the input moves to tape 2
  have e3 : MExec (.while (isnt 0 bl) (cpErase 0 2 Rt L)) τa (xferL τa 0 2 inp.length)
      (2 * inp.length + 1) := by
    have := exec_moveRev (s := 0) (d := 2) (by decide) τa inp.length 0
      (fun i hi => by
        rw [ha0, ha0h]
        simp only [zero_add]
        rw [tapeOf_get inp hi]
        exact hnb _ (List.getElem_mem hi))
      (by rw [ha0, ha0h]; exact tapeOf_ge inp (by push_cast; omega))
    rwa [xferL_zero, Nat.zero_add] at this
  obtain ⟨τb, hτb⟩ : ∃ τb, τb = xferL τa 0 2 inp.length := ⟨_, rfl⟩
  rw [← hτb] at e3
  obtain ⟨F2, hF2⟩ : ∃ F2 : ℤ → Symbol, F2 = fun p =>
      if -2 - (inp.length : ℤ) < p ∧ p ≤ -2 then tapeOf inp (-2 - p) else .blank := ⟨_, rfl⟩
  have hb0h : τb.heads 0 = inp.length := by
    rw [hτb, xferL_heads_src _ (by decide), ha0h]; simp
  have hb2h : τb.heads 2 = -2 - inp.length := by rw [hτb, xferL_heads_dst, ha2h]
  have hb1h : τb.heads 1 = 0 := by
    rw [hτb, xferL_heads_other _ _ (by decide) (by decide), ha1h]
  have hb0 : ∀ p, τb.tapes 0 p = .blank := by
    intro p
    rw [hτb, xferL_tapes_src _ (by decide), ha0h, ha0]
    simp only
    split_ifs with hr
    · rfl
    · by_cases hp : p < 0
      · exact tapeOf_neg inp hp
      · exact tapeOf_ge inp (by omega)
  have hb2 : τb.tapes 2 = F2 := by
    rw [hτb, xferL_tapes_dst, ha2h, ha0h, ha0, ha2, hF2]; funext p; simp
  have hb1 : τb.tapes 1 = fun _ => .blank := by
    rw [hτb, xferL_tapes_other _ _ (by decide) (by decide), ha1]
  have hF2nb : ∀ i : ℕ, i < inp.length → F2 (-1 - (inp.length : ℤ) + i) ≠ .blank := by
    intro i hi
    rw [hF2]
    simp only
    rw [if_pos (by omega), show -2 - (-1 - (inp.length : ℤ) + i) =
      ((inp.length - 1 - i : ℕ) : ℤ) by omega, tapeOf_get inp (by omega)]
    exact hnb _ (List.getElem_mem _)
  have hF2b : ∀ p : ℤ, -2 < p → F2 p = .blank := by
    intro p hp; rw [hF2]; simp only; rw [if_neg (by omega)]
  -- tape 2: back over the input, then the dummy entry
  have e4 : MExec (mv 2 Rt) τb (τb.set 2 (-1 - (inp.length : ℤ)) F2) 1 :=
    (exec_mv' hb2h hb2 Rt).congr (by congr 1; simp; ring) rfl
  have e5 : MExec (scanTo 2 Rt) (τb.set 2 (-1 - (inp.length : ℤ)) F2) (τb.set 2 (-1) F2)
      (2 * inp.length + 1) :=
    (exec_scanTo_right_at τb 2 (h := -1 - (inp.length : ℤ)) (f := F2) (j := inp.length) hF2nb
      (hF2b _ (by omega))).congr (by congr 1; ring) rfl
  have e6 : MExec (mv 2 Rt) (τb.set 2 (-1) F2) (τb.set 2 0 F2) 1 :=
    (exec_mvR_at τb 2 (-1) F2).congr (by norm_num) rfl
  have e7 : MExec (mv 2 Rt) (τb.set 2 0 F2) (τb.set 2 1 F2) 1 :=
    (exec_mvR_at τb 2 0 F2).congr (by norm_num) rfl
  have e8 : MExec (wrmv 2 z Rt) (τb.set 2 1 F2) (τb.set 2 2 (Function.update F2 1 z)) 1 :=
    (exec_wrmvR_at τb 2 1 F2 z).congr (by norm_num) rfl
  have e9 : MExec (mv 2 Rt) (τb.set 2 2 (Function.update F2 1 z))
      (τb.set 2 3 (Function.update F2 1 z)) 1 :=
    (exec_mvR_at τb 2 2 _).congr (by norm_num) rfl
  have e10 : MExec (seqN 9 (wrmv 2 z Rt)) (τb.set 2 3 (Function.update F2 1 z))
      (τb.set 2 12 (dummyUpd F2)) 9 :=
    (exec_seqN_iter (g := fun τ => (τ.write 2 z).moveBy 2 1) (fun τ => exec_wrmv τ 2 z Rt) 8
      _).congr (by simp [Function.iterate_succ_apply, dummyUpd]) (by norm_num)
  have e11 : MExec (mv 2 Rt) (τb.set 2 12 (dummyUpd F2)) (τb.set 2 13 (dummyUpd F2)) 1 :=
    (exec_mvR_at τb 2 12 _).congr (by norm_num) rfl
  -- tape 1: the accumulator
  obtain ⟨τc, hτc⟩ : ∃ τc, τc = τb.set 2 13 (dummyUpd F2) := ⟨_, rfl⟩
  rw [← hτc] at e11
  have hc1h : τc.heads 1 = 0 := by rw [hτc]; simp [hb1h]
  have hc1 : τc.tapes 1 = fun _ => .blank := by rw [hτc]; simp [hb1]
  have e12 : MExec (mv 1 L) τc (τc.set 1 (-1) (fun _ => .blank)) 1 :=
    (exec_mv' hc1h hc1 L).congr (by norm_num) rfl
  have e13 : MExec (mv 1 L) (τc.set 1 (-1) (fun _ => .blank))
      (τc.set 1 (-2) (fun _ => .blank)) 1 :=
    (exec_mvL_at τc 1 (-1) _).congr (by norm_num) rfl
  have e14 := exec_wr_at τc 1 (-2) (fun _ => Symbol.blank) z
  obtain ⟨τd, hτd⟩ : ∃ τd,
      τd = τc.set 1 (-2) (Function.update (fun _ => Symbol.blank) (-2) z) := ⟨_, rfl⟩
  rw [← hτd] at e14
  have e15 := exec_mv_right τd 0
  have h1t : (τd.moveBy 0 1).tapes 1 = Function.update (fun _ => Symbol.blank) (-2) .zero := by
    rw [hτd]; simp
  have h2t : (τd.moveBy 0 1).tapes 2 = dummyUpd F2 := by rw [hτd, hτc]; simp
  refine ⟨τd.moveBy 0 1,
    (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq
      (e12.seq (e13.seq (e14.seq e15)))))))))))))).congr rfl (by omega), ?_, ?_, ?_, ?_⟩
  · rw [hτd, hτc]; simp [hb0h]
  · intro p; rw [hτd, hτc]; simpa using hb0 p
  · refine ⟨by rw [hτd]; simp, ?_, ?_⟩
    · rw [h1t, canon_zero]
      refine ⟨fun i hi => ?_, fun p hp => ?_, by simp⟩
      · have : i = 0 := by simpa using hi
        subst this; simp
      · rw [Function.update_of_ne (by simp at hp; omega)]
    · rw [h1t]
      refine ⟨Seg.nil _ _, fun p hp => ?_, ?_⟩
      · rw [Function.update_of_ne (by simp at hp; omega)]
      · rw [Function.update_of_ne (by norm_num)]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2t, dummyUpd_apply, if_neg (by norm_num)]; exact hF2b 0 (by norm_num)
    · rw [h2t, dummyUpd_apply, if_neg (by norm_num)]; exact hF2b (-1) (by norm_num)
    · intro p h1 h2; exfalso; push_cast at h1; omega
    · intro i hi
      have hi' : i < inp.length := by simpa using hi
      rw [h2t, dummyUpd_apply, if_neg (by omega), hF2]
      simp only
      rw [if_pos (by omega), show -2 - (-2 - ((0 : ℕ) : ℤ) - (i : ℤ)) = (i : ℤ) by omega,
        tapeOf_get inp hi']
      simp [boolSym_symBool (hnb _ (List.getElem_mem hi'))]
    · intro p hp
      rw [List.length_map] at hp
      rw [h2t, dummyUpd_apply, if_neg (by omega), hF2]
      simp only
      rw [if_neg (by omega)]
    · rw [h2t, logCells_nil_eq]
      have hF2_2 : F2 2 = .blank := hF2b 2 (by norm_num)
      have hF2_12 : F2 12 = .blank := hF2b 12 (by norm_num)
      intro i hi
      have hi' : i < 12 := by simpa using hi
      interval_cases i <;> simp [dummyUpd_apply, hF2_2, hF2_12]
    · intro p hp
      rw [logCells_length_nil] at hp
      rw [h2t, dummyUpd_apply, if_neg (by omega)]
      exact hF2b p (by omega)
    · rw [logCells_length_nil, hτd, hτc]; simp

end Mc

/-- Start-up establishes the representation of the initial register-machine state. -/
theorem initSpec (prog : List Instr) (h3 : 3 ≤ prog.length) : InitSpec prog := by
  intro inp _ hnb
  obtain ⟨τ₁, e₁, h10, h1b, r1, r2⟩ := Mc.exec_initTapes inp hnb
  have hlen := logCells_length_nil
  obtain ⟨τ, t₂, e₂, ht₂, hh, ht1, ht2, hseg⟩ :=
    Mc.exec_loadText prog h3 τ₁ (inp.length + 1) h10 r1.head1
      (by rw [r2.head2, hlen]; norm_num) (h1b _)
      (fun p hp => by
        by_cases hp0 : p = -1
        · rw [hp0]; exact r1.outL.gap
        · exact r1.outL.outEnd p (by simp; omega))
      (by simpa using r1.accL.cell_ne_blank (i := 0) (by simp))
      (r1.accL.accEnd (-7) (by simp))
      (fun p hp => by
        by_cases hp12 : p = 12
        · have := r2.logSeg 11 (by rw [hlen]; norm_num)
          rw [hp12]
          simpa [logCells_nil_eq] using this
        · exact r2.logEnd p (by rw [hlen]; push_cast; omega))
      (by
        have := r2.logSeg 10 (by rw [hlen]; norm_num)
        have h11 : τ₁.tapes 2 11 = .zero := by simpa [logCells_nil_eq] using this
        rw [h11]; simp)
  refine ⟨τ₁, τ, _, t₂, inp.length + 1, e₁, e₂,
    RepAt.of_parts ⟨?_, ?_⟩ (r1.congr (by rw [hh]) ht1) (r2.congr (by rw [hh]) ht2), by omega⟩
  · simpa [vinit] using hseg
  · simp [vinit, hh, h10]

-- #print axioms initSpec

end HermiteSVP.Candidate
