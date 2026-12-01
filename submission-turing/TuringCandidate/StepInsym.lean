import TuringCandidate.StepTape1
import TuringCandidate.OpSpecs

/-!
# Opcode 13 (`insym`)

Tape 2 walks from its rest position (the first blank after the log) leftwards
over the whole log to cell -1, over the consumed-input blanks to the next input
symbol, blanks it, sets the accumulator, and walks back.

Reusable parts:

* `exists_first_blank_left/right`: the nearest blank in one direction.
* `logSeg_head_ne_blank`, `logSeg_last_blank`, `logSeg_noBB`, `logSeg_pred_last_ne_blank`:
  what a tape holding `logCells log` from cell 1 looks like, cell by cell.
* `Mc.exec_hopLeft`: the field-hopping loop `while (isnt k bl) (scanTo k L ;; mv k L)`
  ends on cell -1.
* `Mc.exec_seekLoop`, `Mc.exec_seekEnd_at`, `Mc.exec_seekEnd_log`: `seekEnd` stops on
  the second cell of the first double blank; for a log, on its rest position.
* `Mc.exec_logToStart`: from the rest position to cell -1.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## The nearest blank -/

/-- If some cell `p - m` is blank there is a first blank going left from `p`. -/
theorem exists_first_blank_left (f : ℤ → Symbol) (p : ℤ) (m : ℕ) (hb : f (p - m) = .blank) :
    ∃ j : ℕ, j ≤ m ∧ (∀ i : ℕ, i < j → f (p - i) ≠ .blank) ∧ f (p - j) = .blank := by
  classical
  have hex : ∃ j : ℕ, f (p - j) = .blank := ⟨m, hb⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hb, fun i hi => Nat.find_min hex hi, Nat.find_spec hex⟩

/-- If some cell `p + m` is blank there is a first blank going right from `p`. -/
theorem exists_first_blank_right (f : ℤ → Symbol) (p : ℤ) (m : ℕ) (hb : f (p + m) = .blank) :
    ∃ j : ℕ, j ≤ m ∧ (∀ i : ℕ, i < j → f (p + i) ≠ .blank) ∧ f (p + j) = .blank := by
  classical
  have hex : ∃ j : ℕ, f (p + j) = .blank := ⟨m, hb⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hb, fun i hi => Nat.find_min hex hi, Nat.find_spec hex⟩

/-! ## The log, cell by cell -/

/-- The first log cell (cell 1) is nonblank. -/
theorem logSeg_head_ne_blank {f : ℤ → Symbol} {log : List Entry} (h : Seg f 1 (logCells log)) :
    f 1 ≠ .blank := by
  have hp := logCells_length_pos log
  have := h 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at this
  rw [this]; exact logCells_head_ne_blank log

/-- The last log cell is blank. -/
theorem logSeg_last_blank {f : ℤ → Symbol} {log : List Entry} (h : Seg f 1 (logCells log)) :
    f (logCells log).length = .blank := by
  have hp := logCells_length_pos log
  have := h ((logCells log).length - 1) (by omega)
  rw [show (1 : ℤ) + (((logCells log).length - 1 : ℕ) : ℤ) = (logCells log).length by omega] at this
  rw [this, ← logCells_getLast log, List.getLast_eq_getElem]

/-- No two adjacent blanks inside the log. -/
theorem logSeg_noBB {f : ℤ → Symbol} {log : List Entry} (h : Seg f 1 (logCells log)) (q : ℤ)
    (h1 : 1 ≤ q) (h2 : q < (logCells log).length) : ¬ (f q = .blank ∧ f (q + 1) = .blank) := by
  have e1 := h (q - 1).toNat (by omega)
  have e2 := h ((q - 1).toNat + 1) (by omega)
  rw [show (1 : ℤ) + ((q - 1).toNat : ℤ) = q by omega] at e1
  rw [show (1 : ℤ) + (((q - 1).toNat + 1 : ℕ) : ℤ) = q + 1 by omega] at e2
  rw [e1, e2]
  exact logCells_noBB log _ (by omega)

/-- The cell before the last log cell (the last cell of the newest key) is nonblank. -/
theorem logSeg_pred_last_ne_blank {f : ℤ → Symbol} {log : List Entry}
    (h : Seg f 1 (logCells log)) : f ((logCells log).length - 1) ≠ .blank := by
  have hp := logCells_length_pos log
  intro hb
  exact logSeg_noBB h _ (by omega) (by omega) ⟨hb, by rw [sub_add_cancel]; exact logSeg_last_blank h⟩

namespace Mc

/-! ## Re-association -/

theorem exec_seq_assoc3 {a b c r : MStmt} {τ τ₁ τ₂ : Tapes} {t₁ t₂ : ℕ}
    (h : MExec (a ;; b ;; c) τ τ₁ t₁) (hr : MExec r τ₁ τ₂ t₂) :
    MExec (a ;; b ;; c ;; r) τ τ₂ (t₁ + t₂) := by
  cases h with
  | seq ha hbc =>
    cases hbc with
    | seq hb hc => exact (MExec.seq ha (MExec.seq hb (MExec.seq hc hr))).congr rfl (by omega)

/-! ## Hopping left over blank-separated fields -/

/-- The field-hopping loop. Cells 0 and -1 are blank, cell 1 is not, and there are no
two adjacent blanks in `1 … p`. From a nonblank cell `p ≥ 1` (or from cell -1) the loop
`while (isnt k bl) (scanTo k L ;; mv k L)` ends on cell -1, in at most `3 * (p + 1) + 1`
steps. `n` is only the induction measure. -/
theorem exec_hopLeft (k : Fin 3) {f : ℤ → Symbol} (h0 : f 0 = .blank) (hm1 : f (-1) = .blank)
    (h1 : f 1 ≠ .blank) :
    ∀ (n : ℕ) (τ : Tapes) (p : ℤ), p + 1 ≤ n →
      (∀ q : ℤ, 1 ≤ q → q < p → ¬ (f q = .blank ∧ f (q + 1) = .blank)) →
      (p = -1 ∨ (1 ≤ p ∧ f p ≠ .blank)) →
      ∃ t : ℕ, MExec (.while (isnt k bl) (scanTo k L ;; mv k L)) (τ.set k p f)
          (τ.set k (-1) f) t ∧ (t : ℤ) ≤ 3 * (p + 1) + 1 := by
  intro n
  induction n with
  | zero =>
    intro τ p hn _ hp
    rcases hp with rfl | ⟨hp, _⟩
    · exact ⟨1, exec_while_isnt_done (by simpa using hm1), by norm_num⟩
    · omega
  | succ n ih =>
    intro τ p hn hnbb hp
    rcases hp with rfl | ⟨hp1, hpnb⟩
    · exact ⟨1, exec_while_isnt_done (by simpa using hm1), by norm_num⟩
    · obtain ⟨j, hjm, hjnb, hjb⟩ := exists_first_blank_left f p p.toNat
        (by rw [show p - (p.toNat : ℤ) = 0 by omega]; exact h0)
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · simp only [Nat.cast_zero, sub_zero] at hjb; exact absurd hjb hpnb
        · exact h
      have hq1 : p - j ≠ 1 := fun e => by rw [e] at hjb; exact h1 hjb
      have hnext : p - j - 1 = -1 ∨ (1 ≤ p - j - 1 ∧ f (p - j - 1) ≠ .blank) := by
        by_cases hq : p - j = 0
        · left; omega
        · right
          refine ⟨by omega, fun hbl => ?_⟩
          exact hnbb (p - j - 1) (by omega) (by omega)
            ⟨hbl, by rw [sub_add_cancel]; exact hjb⟩
      have hbody : MExec (scanTo k L ;; mv k L) (τ.set k p f) (τ.set k (p - j - 1) f)
          (2 * j + 1 + 1) :=
        MExec.seq (exec_scanTo_left_at τ k hjnb hjb) (exec_mvL_at τ k (p - j) f)
      obtain ⟨t, ht, htle⟩ := ih τ (p - j - 1) (by omega)
        (fun q hq1 hq2 => hnbb q hq1 (by omega)) hnext
      exact ⟨_, exec_while_isnt_step (by simpa using hpnb) hbody ht, by push_cast; omega⟩

/-! ## `seekEnd` -/

/-- The loop of `seekEnd`. Cells `N` and `N + 1` are the first two adjacent blanks at or
after cell `a`. From a cell `p` in `a + 1 … N + 1` whose left neighbour is blank the loop
ends on cell `N + 1`, in at most `3 * (N + 1 - p) + 1` steps. -/
theorem exec_seekLoop_x {f : ℤ → Symbol} {a N : ℤ} (hN : f N = .blank) (hN1 : f (N + 1) = .blank)
    (hnbb : ∀ q : ℤ, a ≤ q → q < N → ¬ (f q = .blank ∧ f (q + 1) = .blank)) :
    ∀ (n : ℕ) (τ : Tapes) (p : ℤ), N + 1 - p ≤ n → a + 1 ≤ p → p ≤ N + 1 →
      f (p - 1) = .blank →
      ∃ t : ℕ, MExec (.while (isnt 2 bl) (scanTo 2 Rt ;; mv 2 Rt)) (τ.set 2 p f)
          (τ.set 2 (N + 1) f) t ∧ (t : ℤ) ≤ 3 * (N + 1 - p) + 1 := by
  have hdone : ∀ (τ : Tapes) (p : ℤ), a + 1 ≤ p → p ≤ N + 1 → f (p - 1) = .blank →
      f p = .blank →
      ∃ t : ℕ, MExec (.while (isnt 2 bl) (scanTo 2 Rt ;; mv 2 Rt)) (τ.set 2 p f)
          (τ.set 2 (N + 1) f) t ∧ (t : ℤ) ≤ 3 * (N + 1 - p) + 1 := by
    intro τ p hap hpN hpb hb
    have hp : p = N + 1 := by
      by_contra hne
      exact hnbb (p - 1) (by omega) (by omega) ⟨hpb, by rw [sub_add_cancel]; exact hb⟩
    subst hp
    exact ⟨1, exec_while_isnt_done (by simpa using hb), by push_cast; omega⟩
  intro n
  induction n with
  | zero =>
    intro τ p hn hap hpN hpb
    have hp : p = N + 1 := by omega
    exact hdone τ p hap hpN hpb (by rw [hp]; exact hN1)
  | succ n ih =>
    intro τ p hn hap hpN hpb
    by_cases hb : f p = .blank
    · exact hdone τ p hap hpN hpb hb
    · have hpN' : p ≤ N := by
        rcases eq_or_lt_of_le hpN with e | h
        · rw [e] at hb; exact absurd hN1 hb
        · omega
      obtain ⟨j, hjm, hjnb, hjb⟩ := exists_first_blank_right f p (N - p).toNat
        (by rw [show p + ((N - p).toNat : ℤ) = N by omega]; exact hN)
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · simp only [Nat.cast_zero, add_zero] at hjb; exact absurd hjb hb
        · exact h
      have hbody : MExec (scanTo 2 Rt ;; mv 2 Rt) (τ.set 2 p f) (τ.set 2 (p + j + 1) f)
          (2 * j + 1 + 1) :=
        MExec.seq (exec_scanTo_right_at τ 2 hjnb hjb) (exec_mvR_at τ 2 (p + j) f)
      obtain ⟨t, ht, htle⟩ := ih τ (p + j + 1) (by omega) (by omega) (by omega)
        (by rw [add_sub_cancel_right]; exact hjb)
      exact ⟨_, exec_while_isnt_step (by simpa using hb) hbody ht, by push_cast; omega⟩

/-- `seekEnd` from any cell `p` in `a … N`, where `N`, `N + 1` are the first two adjacent
blanks at or after `a`: tape 2 ends on cell `N + 1`, in at most `3 * (N + 1 - p)` steps. -/
theorem exec_seekEnd_at {f : ℤ → Symbol} {a N : ℤ} (hN : f N = .blank) (hN1 : f (N + 1) = .blank)
    (hnbb : ∀ q : ℤ, a ≤ q → q < N → ¬ (f q = .blank ∧ f (q + 1) = .blank))
    (τ : Tapes) (p : ℤ) (hap : a ≤ p) (hpN : p ≤ N) :
    ∃ t : ℕ, MExec seekEnd (τ.set 2 p f) (τ.set 2 (N + 1) f) t ∧
      (t : ℤ) ≤ 3 * (N + 1 - p) := by
  obtain ⟨j, hjm, hjnb, hjb⟩ := exists_first_blank_right f p (N - p).toNat
    (by rw [show p + ((N - p).toNat : ℤ) = N by omega]; exact hN)
  obtain ⟨t, ht, htle⟩ := exec_seekLoop_x hN hN1 hnbb (N - p - j).toNat τ (p + j + 1) (by omega)
    (by omega) (by omega) (by rw [add_sub_cancel_right]; exact hjb)
  refine ⟨2 * j + 1 + (1 + t), ?_, by push_cast; omega⟩
  exact MExec.seq (exec_scanTo_right_at τ 2 hjnb hjb) (MExec.seq (exec_mvR_at τ 2 (p + j) f) ht)

/-- `seekEnd` from any log cell: tape 2 ends on the first blank after the log. -/
theorem exec_seekEnd_log_x (τ : Tapes) {log : List Entry} {f : ℤ → Symbol}
    (hlog : Seg f 1 (logCells log)) (hend : f (1 + ((logCells log).length : ℤ)) = .blank)
    (p : ℤ) (hp1 : 1 ≤ p) (hpN : p ≤ (logCells log).length) :
    ∃ t : ℕ, MExec seekEnd (τ.set 2 p f) (τ.set 2 (1 + ((logCells log).length : ℤ)) f) t ∧
      (t : ℤ) ≤ 3 * (1 + ((logCells log).length : ℤ) - p) := by
  obtain ⟨t, ht, htle⟩ := exec_seekEnd_at (f := f) (a := 1) (N := ((logCells log).length : ℤ))
    (logSeg_last_blank hlog) (by rw [add_comm]; exact hend) (logSeg_noBB hlog) τ p hp1 hpN
  exact ⟨t, ht.congr (by rw [add_comm]) rfl, by omega⟩

/-- From the rest position after the log to cell -1, hopping field by field. -/
theorem exec_logToStart {τ : Tapes} {log : List Entry} {f : ℤ → Symbol} (hf : τ.tapes 2 = f)
    (hh : τ.heads 2 = 1 + ((logCells log).length : ℤ)) (hlog : Seg f 1 (logCells log))
    (h0 : f 0 = .blank) (hm1 : f (-1) = .blank) :
    ∃ t : ℕ, MExec (mv 2 L ;; mv 2 L ;; .while (isnt 2 bl) (scanTo 2 L ;; mv 2 L)) τ
        (τ.set 2 (-1) f) t ∧ t ≤ 3 * (logCells log).length + 3 := by
  have hp := logCells_length_pos log
  obtain ⟨t, ht, htle⟩ := exec_hopLeft 2 h0 hm1 (logSeg_head_ne_blank hlog) (logCells log).length τ
    (((logCells log).length : ℤ) - 1) (by omega) (fun q hq1 hq2 => logSeg_noBB hlog q hq1 (by omega))
    (Or.inr ⟨by omega, logSeg_pred_last_ne_blank hlog⟩)
  have e1 : MExec (mv 2 L) τ (τ.set 2 ((logCells log).length : ℤ) f) 1 :=
    (exec_mv' hh hf L).congr (by rw [Move.offset_left]; congr 1; ring) rfl
  have e2 := exec_mvL_at τ 2 ((logCells log).length : ℤ) f
  exact ⟨1 + (1 + t), MExec.seq e1 (MExec.seq e2 ht), by omega⟩

end Mc

/-! ## The instruction -/

open Mc

theorem stepSpec_insym (prog : List Instr) : StepSpec prog .insym := by
  intro s s' τ P c a hr hi hs
  cases hinp : s.inp with
  | nil =>
    exfalso
    unfold vstep at hs; rw [hi] at hs; simp [hinp] at hs
  | cons b rest =>
    have hs' : s' = { s with pc := s.pc + 1, acc := if b then 1 else 0, inp := rest } := by
      unfold vstep at hs; rw [hi] at hs; simp only [hinp] at hs
      exact (Option.some.inj hs).symm
    subst hs'
    have h2 := hr.rep2
    have h1 := hr.rep1
    rw [hinp] at h2
    have hp := logCells_length_pos s.log
    have hseg := h2.inpSeg
    rw [List.map_cons] at hseg
    obtain ⟨hcell, hrestSeg⟩ := segL_cons.1 hseg
    have hie := h2.inpEnd
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hie
    -- the tape after blanking the symbol
    obtain ⟨f', hf'⟩ : ∃ f' : ℤ → Symbol,
        f' = Function.update (τ.tapes 2) (-2 - (c : ℤ)) .blank := ⟨_, rfl⟩
    have hf'_ge : ∀ p : ℤ, -1 - (c : ℤ) ≤ p → f' p = τ.tapes 2 p := fun p hp => by
      rw [hf']; exact Function.update_of_ne (by omega) _ _
    have hf'_lt : ∀ p : ℤ, p < -2 - (c : ℤ) → f' p = τ.tapes 2 p := fun p hp => by
      rw [hf']; exact Function.update_of_ne (by omega) _ _
    have hf'_at : f' (-2 - (c : ℤ)) = .blank := by rw [hf']; simp
    have hblank : ∀ p : ℤ, -1 - (c : ℤ) ≤ p → p ≤ 0 → τ.tapes 2 p = .blank := by
      intro p hp1 hp2
      by_cases h : p ≤ -2
      · exact h2.consumed p hp1 h
      · by_cases h' : p = -1
        · rw [h']; exact h2.neg2
        · rw [show p = 0 by omega]; exact h2.zero2
    have hlog' : Seg f' 1 (logCells s.log) := h2.logSeg.congr fun p hp _ => hf'_ge p (by omega)
    -- left: over the log, over the consumed blanks, onto the input symbol
    obtain ⟨tA, eA, htA⟩ := exec_logToStart (τ := τ) rfl h2.head2 h2.logSeg h2.zero2 h2.neg2
    have eA2 : MExec (mv 2 L) (τ.set 2 (-1) (τ.tapes 2)) (τ.set 2 (-2) (τ.tapes 2)) 1 :=
      (exec_mvL_at τ 2 (-1) (τ.tapes 2)).congr (by congr 1) rfl
    have eA3 : MExec (skipBl 2 L) (τ.set 2 (-2) (τ.tapes 2)) (τ.set 2 (-2 - (c : ℤ)) (τ.tapes 2))
        (2 * c + 1) :=
      exec_skipBl_left_at τ 2 (fun i hi => h2.consumed _ (by omega) (by omega))
        (by rw [hcell]; exact boolSym_ne_blank b)
    -- blank it and set the accumulator
    have hB : ∃ (f1 : ℤ → Symbol) (tS : ℕ),
        MExec (.ite (is 2 z) (wr 2 bl ;; setAZero) (wr 2 bl ;; setAOne))
          (τ.set 2 (-2 - (c : ℤ)) (τ.tapes 2)) ((τ.set 2 (-2 - (c : ℤ)) f').set 1 (-2) f1) tS ∧
        tS ≤ 4 * (canon s.acc).length + 13 ∧
        Rep1 (if b then 1 else 0) s.out ((τ.set 2 (-2 - (c : ℤ)) f').set 1 (-2) f1) := by
      have h1W : Rep1 s.acc s.out (τ.set 2 (-2 - (c : ℤ)) f') := h1.congr (by simp) (by simp)
      have eW : MExec (wr 2 bl) (τ.set 2 (-2 - (c : ℤ)) (τ.tapes 2)) (τ.set 2 (-2 - (c : ℤ)) f') 1 :=
        (exec_wr_at τ 2 (-2 - (c : ℤ)) (τ.tapes 2) .blank).congr (by rw [hf']) rfl
      cases b with
      | false =>
        obtain ⟨f1, e, r⟩ := h1W.exec_setAZero
        exact ⟨f1, _, exec_ite_is_pos_at (by simpa [boolSym] using hcell) (MExec.seq eW e),
          by omega, by simpa using r⟩
      | true =>
        obtain ⟨f1, e, r⟩ := h1W.exec_setAOne
        exact ⟨f1, _, exec_ite_is_neg_at (by rw [hcell]; simp [boolSym]) (MExec.seq eW e),
          by omega, by simpa using r⟩
    obtain ⟨f1, tS, eS, htS, r1⟩ := hB
    rw [Tapes.set_comm (k := 2) (j := 1) τ _ _ _ _ (by decide)] at eS r1
    -- right: back over the consumed blanks to cell 1, then to the end of the log
    have eC1 : MExec (mv 2 Rt) ((τ.set 1 (-2) f1).set 2 (-2 - (c : ℤ)) f')
        ((τ.set 1 (-2) f1).set 2 (-1 - (c : ℤ)) f') 1 :=
      (exec_mvR_at (τ.set 1 (-2) f1) 2 (-2 - (c : ℤ)) f').congr (by congr 1; ring) rfl
    have eC2 : MExec (skipBl 2 Rt) ((τ.set 1 (-2) f1).set 2 (-1 - (c : ℤ)) f')
        ((τ.set 1 (-2) f1).set 2 1 f') (2 * (c + 2) + 1) :=
      (exec_skipBl_right_at (τ.set 1 (-2) f1) 2 (h := -1 - (c : ℤ)) (f := f') (j := c + 2)
        (fun i hi => by rw [hf'_ge _ (by omega)]; exact hblank _ (by omega) (by omega))
        (by
          rw [show -1 - (c : ℤ) + ((c + 2 : ℕ) : ℤ) = 1 by push_cast; ring]
          exact logSeg_head_ne_blank hlog')).congr (by congr 1; push_cast; ring) rfl
    obtain ⟨tC, eC3, htC⟩ := exec_seekEnd_log_x (τ.set 1 (-2) f1) hlog'
      (by rw [hf'_ge _ (by omega)]; exact h2.logEnd _ le_rfl) 1 le_rfl (by omega)
    have eK := exec_skipArg ((τ.set 1 (-2) f1).set 2 (1 + ((logCells s.log).length : ℤ)) f')
    have eAll := exec_seq_assoc3 eA
      (MExec.seq eA2 (MExec.seq eA3 (MExec.seq eS (MExec.seq eC1 (MExec.seq eC2
        (MExec.seq eC3 eK))))))
    refine ⟨_, _, c + 1, eAll, ?_, ?_, ?_⟩
    · -- the representation of the new state
      refine RepAt.of_parts ?_ ?_ ?_
      · exact hr.rep0.skip4.congr (by simp) (by simp)
      · exact r1.congr (by simp) (by simp)
      · have ht2 : (((τ.set 1 (-2) f1).set 2 (1 + ((logCells s.log).length : ℤ)) f').moveBy 0
            4).tapes 2 = f' := by simp
        have hh2 : (((τ.set 1 (-2) f1).set 2 (1 + ((logCells s.log).length : ℤ)) f').moveBy 0
            4).heads 2 = 1 + ((logCells s.log).length : ℤ) := by simp
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ht2, hf'_ge _ (by omega)]; exact h2.zero2
        · rw [ht2, hf'_ge _ (by omega)]; exact h2.neg2
        · intro p hp1 hp2
          rw [ht2]
          by_cases hpc : p = -2 - (c : ℤ)
          · rw [hpc]; exact hf'_at
          · rw [hf'_ge _ (by push_cast at hp1; omega)]
            exact h2.consumed p (by push_cast at hp1; omega) hp2
        · rw [ht2, show (-2 : ℤ) - ((c + 1 : ℕ) : ℤ) = -2 - c - 1 by push_cast; ring]
          exact hrestSeg.congr fun p hp _ => hf'_lt p (by omega)
        · intro p hp
          rw [ht2, hf'_lt _ (by push_cast at hp; omega)]
          exact hie p (by push_cast at hp; omega)
        · rw [ht2]; exact hlog'
        · intro p hp
          rw [ht2, hf'_ge _ (by omega)]; exact h2.logEnd p hp
        · exact hh2
    · simp; omega
    · have ha := acc_le_extent prog s c
      have hl := log_le_extent prog s c
      have hc := inp_le_extent prog s c
      omega

-- Depends only on `propext`, `Classical.choice`, `Quot.sound`:
-- #print axioms stepSpec_insym

end HermiteSVP.Candidate
