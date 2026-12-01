import TuringCandidate.InitLemmas

/-!
# `mergeFrom` and `loadText`
-/

namespace HermiteSVP.Candidate

open HermiteSVP

theorem encodeText_append (l₁ l₂ : List Instr) :
    encodeText (l₁ ++ l₂) = encodeText l₁ ++ encodeText l₂ := by
  simp [encodeText]

/-- The first symbol of every instruction of a text is nonblank. -/
theorem encodeText_first (l : List Instr) {i : ℕ} (hi : i < l.length) :
    (encodeText l)[7 * i]'(by simp; omega) ≠ Symbol.blank := by
  have := encodeText_getElem l hi (j := 0) (by norm_num)
  simp only [Nat.add_zero] at this
  rw [this]; exact encodeInstr_head_ne_blank _

theorem putList_text_first (f : ℤ → Symbol) (a : ℤ) (n : ℕ) (l : List Instr) {i : ℕ}
    (hi : i < l.length) (hn : 7 * i < n) :
    putList f a n (encodeText l) (a + 7 * (i : ℤ)) ≠ .blank := by
  have h := putList_get (f := f) (a := a) (n := n) (l := encodeText l) (i := 7 * i)
    (by simp; omega) hn
  rw [show a + 7 * (i : ℤ) = a + ((7 * i : ℕ) : ℤ) by push_cast; ring, h]
  exact encodeText_first l hi

namespace Mc

/-- `mergeFrom k`: the head of tape `k` is `d` instruction slots past the end of a block
of `m ≥ 1` instructions starting at cell `a`; the block is moved to tape 0 and head `k`
returns to the first nonblank cell `e` left of the block. -/
theorem exec_mergeFrom {k : Fin 3} (hk : k ≠ 0) (τ : Tapes) (a e : ℤ) (m d : ℕ) (hm : 1 ≤ m)
    (hh : τ.heads k = a + 7 * ((m + d : ℕ) : ℤ))
    (hpad : ∀ i : ℕ, i < d → τ.tapes k (a + 7 * ((m + i : ℕ) : ℤ)) = .blank)
    (hblk : ∀ i : ℕ, i < m → τ.tapes k (a + 7 * (i : ℤ)) ≠ .blank)
    (hpre : τ.tapes k (a - 7) = .blank)
    (hend : τ.tapes k (a + 7 * (m : ℤ)) = .blank)
    (hea : e < a)
    (hgap : ∀ p : ℤ, e < p → p < a → τ.tapes k p = .blank)
    (he : τ.tapes k e ≠ .blank) :
    ∃ τ' t, MExec (mergeFrom k) τ τ' t ∧ t ≤ 30 * m + 8 * d + 2 * (a - e).toNat + 17 ∧
      τ'.heads k = e ∧ τ'.heads 0 = τ.heads 0 + 7 * (m : ℤ) ∧
      (∀ p, τ'.tapes k p = if a ≤ p ∧ p < a + 7 * (m : ℤ) then .blank else τ.tapes k p) ∧
      (∀ p, τ'.tapes 0 p = if τ.heads 0 ≤ p ∧ p < τ.heads 0 + 7 * (m : ℤ) then
        τ.tapes k (a + (p - τ.heads 0)) else τ.tapes 0 p) ∧
      (∀ i, i ≠ k → i ≠ 0 → τ'.heads i = τ.heads i ∧ τ'.tapes i = τ.tapes i) := by
  have hk' : (0 : Fin 3) ≠ k := Ne.symm hk
  -- back seven cells
  have e1 : MExec (seqN 7 (mv k L)) τ (τ.set k (a + 7 * ((m + d : ℕ) : ℤ) - 7) (τ.tapes k)) 7 :=
    (exec_seqN_mv_left k 7 τ (by norm_num)).congr
      (by rw [Tapes.moveBy_eq_set, hh]; congr 1) rfl
  -- over the padding slots
  have e2 : MExec (.while (is k bl) (seqN 7 (mv k L)))
      (τ.set k (a + 7 * ((m + d : ℕ) : ℤ) - 7) (τ.tapes k))
      (τ.set k (a + 7 * (m : ℤ) - 7) (τ.tapes k)) (8 * d + 1) :=
    (exec_step7_is k d (τ.set k (a + 7 * ((m + d : ℕ) : ℤ) - 7) (τ.tapes k))
      (a + 7 * ((m + d : ℕ) : ℤ) - 7) (by simp)
      (fun i hi => by
        rw [Tapes.set_tapes_same]
        have := hpad (d - 1 - i) (by omega)
        rwa [show a + 7 * ((m + (d - 1 - i) : ℕ) : ℤ) =
          a + 7 * ((m + d : ℕ) : ℤ) - 7 - 7 * i by omega] at this)
      (by
        rw [Tapes.set_tapes_same]
        have := hblk (m - 1) (by omega)
        rwa [show a + 7 * ((m - 1 : ℕ) : ℤ) =
          a + 7 * ((m + d : ℕ) : ℤ) - 7 - 7 * d by omega] at this)).congr
      (by rw [Tapes.set_set, Tapes.set_tapes_same]; congr 1; push_cast; ring) rfl
  -- over the block
  have e3 : MExec (.while (isnt k bl) (seqN 7 (mv k L)))
      (τ.set k (a + 7 * (m : ℤ) - 7) (τ.tapes k)) (τ.set k (a - 7) (τ.tapes k)) (8 * m + 1) :=
    (exec_step7_isnt k m (τ.set k (a + 7 * (m : ℤ) - 7) (τ.tapes k))
      (a + 7 * (m : ℤ) - 7) (by simp)
      (fun i hi => by
        rw [Tapes.set_tapes_same]
        have := hblk (m - 1 - i) (by omega)
        rwa [show a + 7 * ((m - 1 - i : ℕ) : ℤ) = a + 7 * (m : ℤ) - 7 - 7 * i by omega] at this)
      (by
        rw [Tapes.set_tapes_same]
        rwa [show a + 7 * (m : ℤ) - 7 - 7 * m = a - 7 by ring])).congr
      (by rw [Tapes.set_set, Tapes.set_tapes_same]; congr 1; ring) rfl
  -- forward to the start of the block
  have e4 : MExec (seqN 7 (mv k Rt)) (τ.set k (a - 7) (τ.tapes k)) (τ.set k a (τ.tapes k)) 7 :=
    (exec_seqN_mv_right k 7 _ (by norm_num)).congr
      (by rw [Tapes.set_moveBy]; congr 1; push_cast; ring) rfl
  -- move the block
  obtain ⟨S4, hS4⟩ : ∃ S4, S4 = τ.set k a (τ.tapes k) := ⟨_, rfl⟩
  have h4k : S4.heads k = a := by rw [hS4]; simp
  have h4t : S4.tapes k = τ.tapes k := by rw [hS4]; simp
  have h40 : S4.heads 0 = τ.heads 0 := by rw [hS4]; simp [hk']
  have h4t0 : S4.tapes 0 = τ.tapes 0 := by rw [hS4]; simp [hk']
  rw [← hS4] at e4
  have e5 : MExec (.while (isnt k bl) (seqN 7 (cpErase k 0 Rt Rt))) S4 (xferR S4 k 0 (7 * m))
      (8 * m + 1) := by
    have := exec_moveBlock hk S4 m 0
      (fun i hi => by
        rw [h4k, h4t]
        simpa using hblk i hi)
      (by
        rw [h4k, h4t]
        simpa using hend)
    rwa [Nat.mul_zero, xferR_zero, Nat.zero_add] at this
  obtain ⟨S5, hS5⟩ : ∃ S5, S5 = xferR S4 k 0 (7 * m) := ⟨_, rfl⟩
  obtain ⟨F5, hF5⟩ : ∃ F5 : ℤ → Symbol,
      F5 = fun p => if a ≤ p ∧ p < a + 7 * (m : ℤ) then .blank else τ.tapes k p := ⟨_, rfl⟩
  have h5k : S5.heads k = a + 7 * (m : ℤ) := by
    rw [hS5, xferR_heads_src _ hk, h4k]; push_cast; ring
  have h5t : S5.tapes k = F5 := by
    rw [hS5, xferR_tapes_src _ hk, h4k, h4t, hF5]; funext p; push_cast; rfl
  have h50 : S5.heads 0 = τ.heads 0 + 7 * (m : ℤ) := by
    rw [hS5, xferR_heads_dst, h40]; push_cast; ring
  have h5t0 : S5.tapes 0 = fun p => if τ.heads 0 ≤ p ∧ p < τ.heads 0 + 7 * (m : ℤ) then
      τ.tapes k (a + (p - τ.heads 0)) else τ.tapes 0 p := by
    rw [hS5, xferR_tapes_dst, h40, h4k, h4t, h4t0]; funext p; push_cast; rfl
  rw [← hS5] at e5
  -- back to the rest position
  have e6 : MExec (mv k L) S5 (S5.set k (a + 7 * (m : ℤ) - 1) F5) 1 :=
    (exec_mv' h5k h5t L).congr (by simp [sub_eq_add_neg]) rfl
  have e7 : MExec (skipBl k L) (S5.set k (a + 7 * (m : ℤ) - 1) F5) (S5.set k e F5)
      (2 * (a + 7 * (m : ℤ) - 1 - e).toNat + 1) :=
    (exec_skipBl_left_at S5 k (h := a + 7 * (m : ℤ) - 1) (f := F5)
      (j := (a + 7 * (m : ℤ) - 1 - e).toNat)
      (fun i hi => by
        rw [hF5]
        simp only
        split_ifs with hr
        · rfl
        · exact hgap _ (by omega) (by omega))
      (by
        rw [show a + 7 * (m : ℤ) - 1 - ((a + 7 * (m : ℤ) - 1 - e).toNat : ℤ) = e by omega, hF5]
        simp only
        rw [if_neg (by omega)]
        exact he)).congr (by congr 1; omega) rfl
  refine ⟨S5.set k e F5, _, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))), by omega,
    by simp, by simp [hk', h50], ?_, ?_, ?_⟩
  · intro p; simp [hF5]
  · intro p; simp [hk', h5t0]
  · intro i hik hi0
    constructor
    · rw [Tapes.set_heads_of_ne _ _ _ hik, hS5, xferR_heads_other _ _ hik hi0, hS4,
        Tapes.set_heads_of_ne _ _ _ hik]
    · rw [Tapes.set_tapes_of_ne _ _ _ hik, hS5, xferR_tapes_other _ _ hik hi0, hS4,
        Tapes.set_tapes_of_ne _ _ _ hik]

/-- `loadText`: from the tapes left by `initTapes`, write the text at `P` on tape 0 and
return every head to where it was; tapes 1 and 2 end unchanged. -/
theorem exec_loadText (prog : List Instr) (h3 : 3 ≤ prog.length) (τ : Tapes) (P : ℤ)
    (h0 : τ.heads 0 = P) (h1 : τ.heads 1 = -2) (h2 : τ.heads 2 = 13)
    (b0 : τ.tapes 0 (P - 7) = .blank)
    (b1 : ∀ p : ℤ, -1 ≤ p → τ.tapes 1 p = .blank) (n1 : τ.tapes 1 (-2) ≠ .blank)
    (b1' : τ.tapes 1 (-7) = .blank)
    (b2 : ∀ p : ℤ, 12 ≤ p → τ.tapes 2 p = .blank) (n2 : τ.tapes 2 11 ≠ .blank) :
    ∃ τ' t, MExec (loadText prog) τ τ' t ∧ t ≤ 35 * prog.length + 120 ∧
      τ'.heads = τ.heads ∧ τ'.tapes 1 = τ.tapes 1 ∧ τ'.tapes 2 = τ.tapes 2 ∧
      Seg (τ'.tapes 0) P (encodeText prog) := by
  obtain ⟨m, hm⟩ : ∃ m, m = prog.length / 3 := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = prog.length - 2 * m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hmm : m ≤ m' := by omega
  have hmm2 : m' ≤ m + 2 := by omega
  have hN : prog.length = m' + 2 * m := by omega
  obtain ⟨A, hA⟩ : ∃ A, A = encodeText (prog.take m') := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = encodeText ((prog.drop m').take m) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = encodeText (prog.drop (m' + m)) := ⟨_, rfl⟩
  have hAl : A.length = 7 * m' := by rw [hA]; simp; omega
  have hBl : B.length = 7 * m := by rw [hB]; simp; omega
  have hCl : C.length = 7 * m := by rw [hC]; simp; omega
  have hprog : encodeText prog = A ++ (B ++ C) := by
    rw [hA, hB, hC, ← encodeText_append, ← encodeText_append]
    congr 1
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hstmt : loadText prog =
      (mv 1 Rt ;; mv 1 Rt ;; seqN 7 (mv 2 Rt) ;; writeAll A B C ;; mergeFrom 1 ;;
        mergeFrom 2 ;; mv 2 Rt ;; mv 2 Rt ;;
        seqN 7 (mv 0 L) ;; .while (isnt 0 bl) (seqN 7 (mv 0 L)) ;; seqN 7 (mv 0 Rt)) := by
    rw [hA, hB, hC, hm', hm]; rfl
  rw [hstmt]
  -- heads to their writing positions
  obtain ⟨τs, hτs⟩ : ∃ τs, τs = ((τ.moveBy 1 1).moveBy 1 1).moveBy 2 ((7 : ℕ) : ℤ) := ⟨_, rfl⟩
  have e1a := exec_mv_right τ 1
  have e1b := exec_mv_right (τ.moveBy 1 1) 1
  have e1c := exec_seqN_mv_right 2 7 ((τ.moveBy 1 1).moveBy 1 1) (by norm_num)
  rw [← hτs] at e1c
  have hs0 : τs.heads 0 = P := by rw [hτs]; simp [h0]
  have hs1 : τs.heads 1 = 0 := by rw [hτs]; simp [h1]
  have hs2 : τs.heads 2 = 20 := by rw [hτs]; simp [h2]
  have hst : τs.tapes = τ.tapes := by rw [hτs]; simp
  -- the three blocks
  obtain ⟨τw, hτw⟩ : ∃ τw, τw = writeRes τs (7 * m') A B C := ⟨_, rfl⟩
  have e2 : MExec (writeAll A B C) τs τw (7 * m') := by
    have := exec_writeAll A B C τs (by intro h; rw [h] at hAl; simp at hAl; omega)
    rwa [hAl, ← hτw] at this
  have hw0h : τw.heads 0 = P + 7 * (m' : ℤ) := by rw [hτw]; simp [writeRes, hs0]
  have hw1h : τw.heads 1 = 7 * (m' : ℤ) := by rw [hτw]; simp [writeRes, hs1]
  have hw2h : τw.heads 2 = 20 + 7 * (m' : ℤ) := by rw [hτw]; simp [writeRes, hs2]
  have hw0 : τw.tapes 0 = putList (τ.tapes 0) P (7 * m') A := by
    rw [hτw]; simp [writeRes, hs0, hst]
  have hw1 : τw.tapes 1 = putList (τ.tapes 1) 0 (7 * m') B := by
    rw [hτw]; simp [writeRes, hs1, hst]
  have hw2 : τw.tapes 2 = putList (τ.tapes 2) 20 (7 * m') C := by
    rw [hτw]; simp [writeRes, hs2, hst]
  -- merge the block of tape 1
  obtain ⟨τa, ta, ea, hta, ha1h, ha0h, ha1, ha0, haO⟩ :=
    exec_mergeFrom (k := 1) (by decide) τw 0 (-2) m (m' - m) hm1
      (by rw [hw1h]; omega)
      (fun i hi => by
        rw [hw1]
        exact putList_blank (by rw [hBl]; omega) (b1 _ (by omega)))
      (fun i hi => by
        rw [hw1, hB]
        exact putList_text_first _ _ _ _ (by simp; omega) (by omega))
      (by rw [hw1, putList_of_lt (by omega)]; simpa using b1')
      (by
        rw [hw1]
        exact putList_blank (by rw [hBl]; omega) (b1 _ (by omega)))
      (by norm_num)
      (fun p hp hp' => by rw [hw1, putList_of_lt hp']; exact b1 p (by omega))
      (by rw [hw1, putList_of_lt (by norm_num)]; exact n1)
  obtain ⟨ha2h, ha2⟩ := haO 2 (by decide) (by decide)
  rw [hw0h] at ha0h ha0
  -- merge the block of tape 2
  obtain ⟨τb, tb, eb, htb, hb2h, hb0h, hb2, hb0, hbO⟩ :=
    exec_mergeFrom (k := 2) (by decide) τa 20 11 m (m' - m) hm1
      (by rw [ha2h, hw2h]; omega)
      (fun i hi => by
        rw [ha2, hw2]
        exact putList_blank (by rw [hCl]; omega) (b2 _ (by omega)))
      (fun i hi => by
        rw [ha2, hw2, hC]
        exact putList_text_first _ _ _ _ (by simp; omega) (by omega))
      (by rw [ha2, hw2, putList_of_lt (by omega)]; exact b2 _ (by norm_num))
      (by
        rw [ha2, hw2]
        exact putList_blank (by rw [hCl]; omega) (b2 _ (by omega)))
      (by norm_num)
      (fun p hp hp' => by rw [ha2, hw2, putList_of_lt hp']; exact b2 p (by omega))
      (by rw [ha2, hw2, putList_of_lt (by norm_num)]; exact n2)
  obtain ⟨hb1h, hb1⟩ := hbO 1 (by decide) (by decide)
  rw [ha0h] at hb0h hb0
  -- the text is in place
  have hSeg : Seg (τb.tapes 0) P (encodeText prog) := by
    rw [hprog, seg_append, seg_append]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hb0, if_neg (by omega), ha0, if_neg (by omega), hw0]
      exact putList_get hi (by omega)
    · rw [hb0, if_neg (by omega), ha0, if_pos (by omega), hw1]
      have key := putList_get (f := τ.tapes 1) (a := 0) (n := 7 * m') hi (by omega)
      rw [← key]; congr 1; omega
    · rw [hb0, if_pos (by omega), ha2, hw2]
      have key := putList_get (f := τ.tapes 2) (a := 20) (n := 7 * m') hi (by omega)
      rw [← key]; congr 1; omega
  -- tape 2 back to the end of the log, tape 0 back to the start of the text
  obtain ⟨τc, hτc⟩ : ∃ τc, τc = ((τb.moveBy 2 1).moveBy 2 1).moveBy 0 (-((7 : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  have e3a := exec_mv_right τb 2
  have e3b := exec_mv_right (τb.moveBy 2 1) 2
  have e3c := exec_seqN_mv_left 0 7 ((τb.moveBy 2 1).moveBy 2 1) (by norm_num)
  rw [← hτc] at e3c
  have hc0h : τc.heads 0 = P + 7 * (prog.length : ℤ) - 7 := by
    rw [hτc]; simp [hb0h]; omega
  have hc1h : τc.heads 1 = -2 := by rw [hτc]; simp [hb1h, ha1h]
  have hc2h : τc.heads 2 = 13 := by rw [hτc]; simp [hb2h]
  have hct : τc.tapes = τb.tapes := by rw [hτc]; simp
  have e4 := exec_step7_isnt 0 prog.length τc (P + 7 * (prog.length : ℤ) - 7) hc0h
    (fun i hi => by
      rw [hct]
      have := hSeg (7 * (prog.length - 1 - i)) (by simp; omega)
      rw [show P + 7 * (prog.length : ℤ) - 7 - 7 * (i : ℤ) =
        P + ((7 * (prog.length - 1 - i) : ℕ) : ℤ) by omega, this]
      exact encodeText_first prog (by omega))
    (by
      rw [hct, show P + 7 * (prog.length : ℤ) - 7 - 7 * (prog.length : ℤ) = P - 7 by ring, hb0,
        if_neg (by omega), ha0, if_neg (by omega), hw0, putList_of_lt (by omega)]
      exact b0)
  have e5 := exec_seqN_mv_right 0 7
    (τc.set 0 (P + 7 * (prog.length : ℤ) - 7 - 7 * (prog.length : ℤ)) (τc.tapes 0)) (by norm_num)
  refine ⟨_, _, e1a.seq (e1b.seq (e1c.seq (e2.seq (ea.seq (eb.seq (e3a.seq (e3b.seq (e3c.seq (e4.seq e5))))))))), by omega, ?_, ?_, ?_, ?_⟩
  · funext k
    fin_cases k
    · simp [h0]; ring
    · simp [hc1h, h1]
    · simp [hc2h, h2]
  · simp only [Tapes.moveBy_tapes, Tapes.set_tapes]
    rw [Function.update_of_ne (by decide), hct, hb1]
    funext p
    rw [ha1, hw1]
    split_ifs with hr
    · exact (b1 p (by omega)).symm
    · by_cases hp : p < 0
      · exact putList_of_lt hp
      · rw [putList_blank (by rw [hBl]; omega) (b1 p (by omega))]
        exact (b1 p (by omega)).symm
  · simp only [Tapes.moveBy_tapes, Tapes.set_tapes]
    rw [Function.update_of_ne (by decide), hct]
    funext p
    rw [hb2, ha2, hw2]
    split_ifs with hr
    · exact (b2 p (by omega)).symm
    · by_cases hp : p < 20
      · exact putList_of_lt hp
      · rw [putList_blank (by rw [hCl]; omega) (b2 p (by omega))]
        exact (b2 p (by omega)).symm
  · simp only [Tapes.moveBy_tapes, Tapes.set_tapes, Function.update_self]
    rw [hct]; exact hSeg

end Mc

end HermiteSVP.Candidate
