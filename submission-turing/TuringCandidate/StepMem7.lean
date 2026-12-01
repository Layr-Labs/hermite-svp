import TuringCandidate.StepMem6

/-!
# Memory opcodes, part 7: `put`
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- Give the final tapes of an execution a name. -/
theorem MExec.name_end {s : MStmt} {τ τ' : Tapes} {t : ℕ} (h : MExec s τ τ' t) :
    ∃ τ₁, τ₁ = τ' ∧ MExec s τ τ₁ t := ⟨τ', rfl, h⟩

open Mc

theorem step_put {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c a : ℕ}
    (hlog : LogOK s) (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨.put, a⟩)
    (hs : vstep prog s = some s') :
    ∃ τ' t, MExec (Mc.opCode 5) τ τ' t ∧ RepAt prog s' τ' P c 0 ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c) := by
  have hs' : s' =
      { s with
        pc := s.pc + 1, acc := lookup s.log idxReg 0,
        log := ⟨s.acc, a, lookup s.log idxReg 0⟩ :: s.log } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  have h0 := hr.rep0
  have h1 := hr.rep1
  have h2 := hr.rep2
  -- names: the old accumulator digits `V`, the new ones `I`, the log end `E`
  obtain ⟨V, hV⟩ : ∃ V, canon s.acc = V := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, canon (lookup s.log idxReg 0) = I := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℤ, 1 + ((logCells s.log).length : ℤ) = E := ⟨_, rfl⟩
  have hacc : AccLay (τ.tapes 1) V := hV ▸ h1.accL
  have hVnb : ∀ x ∈ V, x ≠ Symbol.blank := by rw [← hV]; exact canon_no_blank _
  have hV0 : V ≠ [] := by rw [← hV]; exact canon_ne_nil _
  have hVl : 1 ≤ V.length := List.length_pos_iff.2 hV0
  have hInb : ∀ x ∈ I, x ≠ Symbol.blank := by rw [← hI]; exact canon_no_blank _
  have hI0 : I ≠ [] := by rw [← hI]; exact canon_ne_nil _
  have hIl : 1 ≤ I.length := List.length_pos_iff.2 hI0
  have hlen := logCells_length_pos s.log
  have hhead2 : τ.heads 2 = E := by rw [← hE]; exact h2.head2
  have hlogSeg : Seg (τ.tapes 2) 1 (cellsOf (s.log ++ [dummyEntry])) := by
    rw [← logCells_eq]; exact h2.logSeg
  have hlastbl : τ.tapes 2 (E - 1) = .blank := by
    have := cellsOf_blank_end hlogSeg h2.zero2
    rw [← logCells_eq] at this
    rw [← this]; congr 1; omega
  -- 1. append the value
  have e1 := exec_appendAcc h1.head1 hacc hV0 h1.outL.gap hhead2
  obtain ⟨F, hF⟩ : ∃ F, F = putSeg (τ.tapes 2) E V := ⟨_, rfl⟩
  rw [← hF] at e1
  have hFlow : ∀ p : ℤ, p < E → F p = τ.tapes 2 p := fun p hp => by rw [hF, putSeg_of_lt hp]
  have hFseg : Seg F E V := by rw [hF]; exact putSeg_seg _ _ _
  have hFhigh : ∀ p : ℤ, E + V.length ≤ p → F p = .blank := fun p hp => by
    rw [hF, putSeg_of_ge hp]; exact h2.logEnd p (by omega)
  have hFlog : Seg F 1 (cellsOf (s.log ++ [dummyEntry])) :=
    hlogSeg.congr fun p hp1 hp2 => hFlow p (by rw [← logCells_eq] at hp2; omega)
  -- 2. back over the value to the last key cell
  have e2 := exec_mvL_at τ 2 (E + V.length) F
  have e3 := exec_scanTo_left_at τ 2 (h := E + V.length - 1) (f := F) (j := V.length)
    (fun q hq => by
      have := hFseg.ne_blank hVnb (i := V.length - 1 - q) (by omega)
      rwa [show E + ((V.length - 1 - q : ℕ) : ℤ) = E + V.length - 1 - q by omega] at this)
    (by rw [hFlow _ (by omega), ← hlastbl]; congr 1; ring)
  obtain ⟨τ4, hτ4, e4⟩ := (exec_mvL_at τ 2 (E + V.length - 1 - V.length) F).name_end
  have hH4_0 : τ4.heads 0 = τ.heads 0 := by rw [hτ4]; simp
  have hT4_0 : τ4.tapes 0 = τ.tapes 0 := by rw [hτ4]; simp
  have hH4_1 : τ4.heads 1 = -2 := by rw [hτ4]; simp [h1.head1]
  have hT4_1 : τ4.tapes 1 = τ.tapes 1 := by rw [hτ4]; simp
  have hH4_2 : τ4.heads 2 = E - 2 := by rw [hτ4]; simp; ring
  have hT4_2 : τ4.tapes 2 = F := by rw [hτ4]; simp
  -- 3. look up the index register
  obtain ⟨τ5, hτ5, e5⟩ := (exec_zeroRegion (τ := τ4) (l := V) hH4_1 (by rw [hT4_1]; exact hacc)).name_end
  have hH5_0 : τ5.heads 0 = τ.heads 0 := by rw [hτ5]; simpa using hH4_0
  have hT5_0 : τ5.tapes 0 = τ.tapes 0 := by rw [hτ5]; simpa using hT4_0
  have hH5_1 : τ5.heads 1 = -10 - V.length := by rw [hτ5]; simp
  have hT5_1 : τ5.tapes 1 = putSeg (τ.tapes 1) (-10 - V.length) (regionBits 0) := by
    rw [hτ5]; simp [hT4_1]
  have hH5_2 : τ5.heads 2 = E - 2 := by rw [hτ5]; simpa using hH4_2
  have hT5_2 : τ5.tapes 2 = F := by rw [hτ5]; simpa using hT4_2
  obtain ⟨h, t67, hfound, e67, ht67⟩ := exec_findStatic_erase (τ := τ5) (f1 := τ.tapes 1) (l := V)
    (sc := regionBits 0) (rl := s.log ++ [dummyEntry]) hH5_1 hT5_1 hacc hV0 h1.outL.gap
    (regionBits_length 0) (regionBits_no_blank 0) (by rw [hT5_2]; exact hFlog)
    (by rw [hT5_2, hFlow 0 (by omega)]; exact h2.zero2)
    (by rw [hT5_2, hFlow (-1) (by omega)]; exact h2.neg2)
    (by rw [hH5_2, ← logCells_eq]; omega)
  obtain ⟨τ7, hτ7, e67⟩ := e67.name_end
  have hH7_0 : τ7.heads 0 = τ.heads 0 := by rw [hτ7]; simpa using hH5_0
  have hT7_0 : τ7.tapes 0 = τ.tapes 0 := by rw [hτ7]; simpa using hT5_0
  have hH7_2 : τ7.heads 2 = h := by rw [hτ7]; simp
  have hT7_2 : τ7.tapes 2 = F := by rw [hτ7]; simpa using hT5_2
  have hR7 : Rep1 s.acc s.out τ7 := h1.congr (by rw [hτ7]; simp [h1.head1]) (by rw [hτ7]; simp)
  have hv : findVal (regionBits 0 ++ [Symbol.zero]) (s.log ++ [dummyEntry]) =
      lookup s.log idxReg 0 := by
    rw [← canon_zero]; exact findVal_eq_lookup (r := 0) hlog (by norm_num)
  obtain ⟨f1', t89, e89, hR, ht89⟩ := exec_afterFind_seekEnd (τ := τ7) (acc := s.acc)
    (acc' := lookup s.log idxReg 0) (out := s.out) (key := regionBits 0 ++ [Symbol.zero])
    (rl := s.log ++ [dummyEntry]) (h := h) (L := logCells s.log ++ (V ++ [Symbol.blank]))
    (found := copyValue) (missing := setAZero) (B := 4 * I.length + 4 * V.length + 6) hR7
    (by rw [hT7_2]; exact hFlog) (by rw [hT7_2, hFlow 0 (by omega)]; exact h2.zero2)
    (by
      rw [hT7_2, seg_append, seg_append]
      refine ⟨by rw [logCells_eq]; exact hFlog, by rw [hE]; exact hFseg,
        seg_cons.2 ⟨?_, Seg.nil _ _⟩⟩
      rw [hE]; exact hFhigh _ le_rfl)
    ((logCells_noBB _).append (noBB_append_blank hVnb) (fun hpos => by
      rw [List.getElem_append_left hVl]; exact hVnb _ (List.getElem_mem _)))
    (fun _ => by simp)
    (by
      rw [hT7_2]; apply hFhigh
      simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; omega)
    (fun _ => by
      rw [List.getElem_append_left (by omega)]; exact logCells_head_ne_blank _)
    (by rw [← logCells_eq]; simp)
    hfound hH7_2
    (by
      rw [hv, hI]
      intro τ₁ vp h1' h2' hV' hVe'
      obtain ⟨f1', t, e, hR', ht⟩ := copyValue_found (v := lookup s.log idxReg 0) τ₁ vp h1' h2'
        (by rw [hI]; exact hV') (by rw [hI]; exact hVe')
      rw [hI] at e ht
      exact ⟨f1', t, e, hR', by rw [← hV]; omega⟩)
    (by
      rw [hv]
      intro hv0 τ₁ h1'
      obtain ⟨f1', t, e, hR', ht⟩ := setAZero_missing τ₁ h1'
      exact ⟨f1', t, e, by rw [hv0]; exact hR', by rw [← hV]; omega⟩)
  rw [hv, hI] at ht89
  obtain ⟨τ9, hτ9, e89⟩ := e89.name_end
  have hacc' : AccLay f1' I := by
    have := hR.accL
    rw [hI] at this
    simpa using this
  have hgap' : f1' (-1) = .blank := by simpa using hR.outL.gap
  have hH9_0 : τ9.heads 0 = τ.heads 0 := by rw [hτ9]; simpa using hH7_0
  have hT9_0 : τ9.tapes 0 = τ.tapes 0 := by rw [hτ9]; simpa using hT7_0
  have hH9_1 : τ9.heads 1 = -2 := by rw [hτ9]; simp
  have hT9_1 : τ9.tapes 1 = f1' := by rw [hτ9]; simp
  have hH9_2 : τ9.heads 2 = E + V.length + 1 := by
    rw [hτ9]; simp only [Tapes.set_heads, Function.update_self, List.length_append,
      List.length_cons, List.length_nil]
    push_cast; omega
  have hT9_2 : τ9.tapes 2 = F := by rw [hτ9]; simpa using hT7_2
  -- 4. the region code of the new entry
  obtain ⟨d1, d2, d3, d4, d5⟩ := scratch_facts hacc' (regionBits_length a)
  obtain ⟨τ10, hτ10, e10⟩ := (exec_loadRegion_arg (τ := τ9) (l := I) (h0.congr hH9_0 hT9_0) hi
    hH9_1 (by rw [hT9_1]; exact hacc')).name_end
  have hH10_0 : τ10.heads 0 = τ.heads 0 + 4 := by rw [hτ10]; simp [hH9_0]
  have hT10_0 : τ10.tapes 0 = τ.tapes 0 := by rw [hτ10]; simpa using hT9_0
  have hH10_1 : τ10.heads 1 = -10 - I.length := by rw [hτ10]; simp
  have hT10_1 : τ10.tapes 1 = putSeg f1' (-10 - I.length) (regionBits a) := by
    rw [hτ10]; simp [hT9_1]
  have hH10_2 : τ10.heads 2 = E + V.length + 1 := by rw [hτ10]; simpa using hH9_2
  have hT10_2 : τ10.tapes 2 = F := by rw [hτ10]; simpa using hT9_2
  obtain ⟨τ11, hτ11, e11⟩ := (exec_copy12_RR (τ := τ10) (l := regionBits a) hH10_1 hH10_2
    (by rw [hT10_1]; exact putSeg_seg _ _ _) (regionBits_no_blank a)
    (by rw [hT10_1, ← d2]; congr 1; rw [regionBits_length]; push_cast; ring)).name_end
  have hH11_0 : τ11.heads 0 = τ.heads 0 + 4 := by rw [hτ11]; simpa using hH10_0
  have hT11_0 : τ11.tapes 0 = τ.tapes 0 := by rw [hτ11]; simpa using hT10_0
  have hH11_1 : τ11.heads 1 = -2 - I.length := by rw [hτ11]; simp; ring
  have hT11_1 : τ11.tapes 1 = putSeg f1' (-10 - I.length) (regionBits a) := by
    rw [hτ11]; simpa using hT10_1
  have hH11_2 : τ11.heads 2 = E + V.length + 9 := by rw [hτ11]; simp; ring
  have hT11_2 : τ11.tapes 2 = putSeg F (E + V.length + 1) (regionBits a) := by
    rw [hτ11]; simp [hT10_2]
  -- 5. the index digits
  have e12 := exec_mv' hH11_1 hT11_1 Rt
  obtain ⟨τ13, hτ13, e13⟩ := (exec_homeA_at τ11 (h := -2 - (I.length : ℤ) + Rt.offset)
    (f := putSeg f1' (-10 - I.length) (regionBits a)) (j := I.length)
    (fun q hq => by
      have := d4.ne_blank hInb (i := I.length - 1 - q) (by omega)
      rwa [show (-2 : ℤ) - ((I.length - 1 - q : ℕ) : ℤ) = -2 - I.length + Rt.offset + q by
        simp; omega] at this)
    (by
      rw [show (-2 : ℤ) - I.length + Rt.offset + I.length = -1 by simp; ring, d5]
      exact hgap')).name_end
  have hH13_0 : τ13.heads 0 = τ.heads 0 + 4 := by rw [hτ13]; simpa using hH11_0
  have hT13_0 : τ13.tapes 0 = τ.tapes 0 := by rw [hτ13]; simpa using hT11_0
  have hH13_1 : τ13.heads 1 = -2 := by rw [hτ13]; simp; ring
  have hT13_1 : τ13.tapes 1 = putSeg f1' (-10 - I.length) (regionBits a) := by rw [hτ13]; simp
  have hH13_2 : τ13.heads 2 = E + V.length + 9 := by rw [hτ13]; simpa using hH11_2
  have hT13_2 : τ13.tapes 2 = putSeg F (E + V.length + 1) (regionBits a) := by
    rw [hτ13]; simpa using hT11_2
  obtain ⟨τ14, hτ14, e14⟩ := (exec_copy12_LR (τ := τ13) (l := I) hH13_1 hH13_2
    (by rw [hT13_1]; exact d4) hInb (by rw [hT13_1]; exact d2)).name_end
  have hH14_0 : τ14.heads 0 = τ.heads 0 + 4 := by rw [hτ14]; simpa using hH13_0
  have hT14_0 : τ14.tapes 0 = τ.tapes 0 := by rw [hτ14]; simpa using hT13_0
  have hH14_1 : τ14.heads 1 = -2 - I.length := by rw [hτ14]; simp
  have hT14_1 : τ14.tapes 1 = putSeg f1' (-10 - I.length) (regionBits a) := by
    rw [hτ14]; simpa using hT13_1
  have hH14_2 : τ14.heads 2 = E + V.length + 9 + I.length := by rw [hτ14]; simp
  have hT14_2 : τ14.tapes 2 =
      putSeg (putSeg F (E + V.length + 1) (regionBits a)) (E + V.length + 9) I := by
    rw [hτ14]; simp [hT13_2]
  obtain ⟨τ15, hτ15, e15⟩ := (exec_mv' hH14_2 hT14_2 Rt).name_end
  have e16 := exec_eraseScratch (τ := τ15) (f := f1') (l := I) (sc := regionBits a)
    (by rw [hτ15]; simpa using hH14_1) (by rw [hτ15]; simpa using hT14_1) hacc' hI0 hgap'
    (regionBits_length a) (regionBits_no_blank a)
  refine ⟨_, _, MExec.seq e1 (MExec.seq e2 (MExec.seq e3 (MExec.seq e4 (MExec.seq e5
    (MExec.seq_assoc (MExec.seq e67 (MExec.seq_assoc (MExec.seq e89 (MExec.seq e10
      (MExec.seq e11 (MExec.seq e12 (MExec.seq e13 (MExec.seq e14
        (MExec.seq e15 e16)))))))))))))), ?_, ?_⟩
  · refine hr.push (e := ⟨s.acc, a, lookup s.log idxReg 0⟩) (acc' := lookup s.log idxReg 0)
      ?_ ?_ ?_ ?_ ?_
    · rw [hτ15]; simpa using hH14_0
    · rw [hτ15]; simpa using hT14_0
    · refine hR.congr ?_ ?_ <;> simp
    · rw [hτ15, encodeEntry_length]
      simp only [Tapes.set_heads, hV, hI]
      simp [hE]
      ring
    · rw [hτ15]
      simp only [entryTape, hV, hI, hE, hF]
      simp
  · have x1 := extent_eq prog s c
    have x2 := extent_eq prog
      { s with
        pc := s.pc + 1, acc := lookup s.log idxReg 0,
        log := ⟨s.acc, a, lookup s.log idxReg 0⟩ :: s.log } c
    dsimp only at x2
    rw [hI] at x2
    rw [hV] at x1
    rw [← logCells_eq] at ht67
    have x3 : (logCells s.log ++ (V ++ [Symbol.blank])).length = (logCells s.log).length +
        V.length + 1 := by simp; omega
    have x5 := regionBits_length a
    clear * - ht67 ht89 x1 x2 x3 x5 hlen
    omega

end HermiteSVP.Candidate
