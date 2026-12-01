import TuringCandidate.StepMem4

/-!
# Memory opcodes, part 5: `load` and `get`, and the read skeleton for `add`/`sub`
-/

namespace HermiteSVP.Candidate

open HermiteSVP

namespace Mc

/-- **Reusable 1.** The prefix `loadRegion ;; toLastKey ;; findStatic ;; eraseScratch`
from a decoded instruction with argument `a`: tape 0 advances to the next instruction,
tape 1 is exactly as before, tape 2 keeps its contents and its head goes where
`Found (regionBits a ++ [zero]) (s.log ++ [dummyEntry])` says (see `Found`,
`Found.layout`, `findVal_eq_lookup`). -/
theorem exec_readPrefix {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {op : Op}
    {a : ℕ} (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨op, a⟩) :
    ∃ h t, Found (regionBits a ++ [Symbol.zero]) (s.log ++ [dummyEntry]) h ∧
      MExec (loadRegion ;; toLastKey ;; findStatic ;; eraseScratch) τ
        ((τ.moveBy 0 4).set 2 h (τ.tapes 2)) t ∧
      t ≤ 42 * (logCells s.log).length + 4 * (canon s.acc).length + 90 := by
  have h0 := hr.rep0
  have h1 := hr.rep1
  have h2 := hr.rep2
  have e1 := exec_loadRegion_arg h0 hi h1.head1 h1.accL
  have e2 := exec_toLastKey (τ := (τ.moveBy 0 4).set 1 (-10 - ((canon s.acc).length : ℤ))
    (putSeg (τ.tapes 1) (-10 - ((canon s.acc).length : ℤ)) (regionBits a)))
    (h := 1 + ((logCells s.log).length : ℤ)) (by simp [h2.head2])
  obtain ⟨h, t, hfound, e3, ht⟩ := exec_findStatic_erase
    (τ := ((τ.moveBy 0 4).set 1 (-10 - ((canon s.acc).length : ℤ))
      (putSeg (τ.tapes 1) (-10 - ((canon s.acc).length : ℤ)) (regionBits a))).set 2
      (1 + ((logCells s.log).length : ℤ) - 2)
      (((τ.moveBy 0 4).set 1 (-10 - ((canon s.acc).length : ℤ))
        (putSeg (τ.tapes 1) (-10 - ((canon s.acc).length : ℤ)) (regionBits a))).tapes 2))
    (f1 := τ.tapes 1) (l := canon s.acc) (sc := regionBits a) (rl := s.log ++ [dummyEntry])
    (by simp) (by simp) h1.accL (canon_ne_nil _) h1.outL.gap (regionBits_length a)
    (regionBits_no_blank a)
    (by rw [← logCells_eq]; simpa using h2.logSeg) (by simpa using h2.zero2)
    (by simpa using h2.neg2) (by rw [← logCells_eq]; simp; ring)
  rw [← logCells_eq] at ht
  refine ⟨h, _, hfound, (MExec.seq e1 (MExec.seq e2 e3)).congr ?_ rfl, by omega⟩
  apply Tapes.ext
  · funext k; fin_cases k <;> simp [h1.head1]
  · funext k; fin_cases k <;> simp

/-- **Reusable 1, explicit form.** As `exec_readPrefix`, with the head position of tape 2
spelled out by `Found.spec`: on the blank left of the key of the newest entry for
`(a, 0)` (whose value is `lookup s.log a 0`), or on cell -1 if there is none (then
`lookup s.log a 0 = 0`). The dummy entry `⟨0, 0, 0⟩` at the bottom of the tape log counts
as an entry. -/
theorem exec_readPrefix_spec {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {op : Op} {a : ℕ} (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨op, a⟩)
    (ha : a < 81) (hlog : LogOK s) :
    ∃ h t, MExec (loadRegion ;; toLastKey ;; findStatic ;; eraseScratch) τ
        ((τ.moveBy 0 4).set 2 h (τ.tapes 2)) t ∧
      t ≤ 42 * (logCells s.log).length + 4 * (canon s.acc).length + 90 ∧
      ((∃ newer e older, s.log ++ [dummyEntry] = newer ++ e :: older ∧ e.reg = a ∧ e.idx = 0 ∧
          (∀ x ∈ newer, ¬ (x.reg = a ∧ x.idx = 0)) ∧ e.val = lookup s.log a 0 ∧
          h = (cellsOf older).length + (canon e.val).length + 1) ∨
        ((∀ x ∈ s.log ++ [dummyEntry], ¬ (x.reg = a ∧ x.idx = 0)) ∧ lookup s.log a 0 = 0 ∧
          h = -1)) := by
  obtain ⟨h, t, hfound, e, ht⟩ := exec_readPrefix hr hi
  rw [← canon_zero] at hfound
  exact ⟨h, t, e, ht, hfound.spec hlog ha⟩

/-- The prefix of `get`: as `exec_readPrefix`, searching for index `s.acc`. -/
theorem exec_readPrefixDyn {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {op : Op} {a : ℕ} (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨op, a⟩) :
    ∃ h t, Found (regionBits a ++ canon s.acc) (s.log ++ [dummyEntry]) h ∧
      MExec (loadRegion ;; toLastKey ;; findDyn ;; eraseScratch) τ
        ((τ.moveBy 0 4).set 2 h (τ.tapes 2)) t ∧
      t ≤ 42 * (logCells s.log).length + 4 * (canon s.acc).length + 90 := by
  have h0 := hr.rep0
  have h1 := hr.rep1
  have h2 := hr.rep2
  have e1 := exec_loadRegion_arg h0 hi h1.head1 h1.accL
  have e2 := exec_toLastKey (τ := (τ.moveBy 0 4).set 1 (-10 - ((canon s.acc).length : ℤ))
    (putSeg (τ.tapes 1) (-10 - ((canon s.acc).length : ℤ)) (regionBits a)))
    (h := 1 + ((logCells s.log).length : ℤ)) (by simp [h2.head2])
  obtain ⟨h, t, hfound, e3, ht⟩ := exec_findDyn_erase
    (τ := ((τ.moveBy 0 4).set 1 (-10 - ((canon s.acc).length : ℤ))
      (putSeg (τ.tapes 1) (-10 - ((canon s.acc).length : ℤ)) (regionBits a))).set 2
      (1 + ((logCells s.log).length : ℤ) - 2)
      (((τ.moveBy 0 4).set 1 (-10 - ((canon s.acc).length : ℤ))
        (putSeg (τ.tapes 1) (-10 - ((canon s.acc).length : ℤ)) (regionBits a))).tapes 2))
    (f1 := τ.tapes 1) (l := canon s.acc) (sc := regionBits a) (rl := s.log ++ [dummyEntry])
    (by simp) (by simp) h1.accL (canon_ne_nil _) h1.outL.gap (regionBits_length a)
    (regionBits_no_blank a)
    (by rw [← logCells_eq]; simpa using h2.logSeg) (by simpa using h2.zero2)
    (by simpa using h2.neg2) (by rw [← logCells_eq]; simp; ring)
  rw [← logCells_eq] at ht
  refine ⟨h, _, hfound, (MExec.seq e1 (MExec.seq e2 e3)).congr ?_ rfl, by omega⟩
  apply Tapes.ext
  · funext k; fin_cases k <;> simp [h1.head1]
  · funext k; fin_cases k <;> simp

/-- **Reusable 2 + 3 combined.** The suffix `afterFind found missing ;; seekEnd` after
either prefix. `found` gets tape 1 representing `s.acc` and tape 2 on the first cell of
a field `canon v` followed by a blank (`v` the value found), and must leave tape 2 on
that blank with tape 1 representing `acc'`; `missing` (only when `v = 0`) gets tape 2 on
cell 0 and must not move it. The result represents the state after the instruction. -/
theorem exec_readTail {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    {key : List Symbol} {h : ℤ} {found missing : MStmt} {acc' : ℤ} {B : ℕ}
    (hr : RepAt prog s τ P c 3) (hfound : Found key (s.log ++ [dummyEntry]) h)
    (hF : ∀ (τ₁ : Tapes) (vp : ℤ), Rep1 s.acc s.out τ₁ → τ₁.heads 2 = vp →
      Seg (τ₁.tapes 2) vp (canon (findVal key (s.log ++ [dummyEntry]))) →
      τ₁.tapes 2 (vp + (canon (findVal key (s.log ++ [dummyEntry]))).length) = .blank →
      ∃ f1' t, MExec found τ₁ ((τ₁.set 1 (-2) f1').set 2
          (vp + (canon (findVal key (s.log ++ [dummyEntry]))).length) (τ₁.tapes 2)) t ∧
        Rep1 acc' s.out (τ₁.set 1 (-2) f1') ∧ t ≤ B)
    (hM : findVal key (s.log ++ [dummyEntry]) = 0 → ∀ τ₁ : Tapes, Rep1 s.acc s.out τ₁ →
      ∃ f1' t, MExec missing τ₁ (τ₁.set 1 (-2) f1') t ∧ Rep1 acc' s.out (τ₁.set 1 (-2) f1') ∧
        t ≤ B) :
    ∃ τ' t, MExec (afterFind found missing ;; seekEnd) ((τ.moveBy 0 4).set 2 h (τ.tapes 2)) τ' t ∧
      RepAt prog { s with pc := s.pc + 1, acc := acc' } τ' P c 0 ∧
      t ≤ B + 2 * (canon (findVal key (s.log ++ [dummyEntry]))).length +
        3 * (logCells s.log).length + 20 := by
  have h0 := hr.rep0
  have h1 := hr.rep1
  have h2 := hr.rep2
  obtain ⟨f1', t, e, hR, ht⟩ := exec_afterFind_seekEnd
    (τ := (τ.moveBy 0 4).set 2 h (τ.tapes 2)) (L := logCells s.log)
    (h1.congr (by simp) (by simp))
    (by rw [← logCells_eq]; simpa using h2.logSeg) (by simpa using h2.zero2)
    (by simpa using h2.logSeg) (logCells_noBB _) (fun _ => logCells_getLast _)
    (by simpa using h2.logEnd _ le_rfl) (fun _ => logCells_head_ne_blank _)
    (by rw [← logCells_eq]) hfound (by simp) hF hM
  refine ⟨_, t, e, RepAt.of_parts ?_ ?_ ?_, ht⟩
  · exact h0.skip4.congr (by simp) (by simp)
  · exact hR.congr (by simp) (by simp)
  · exact h2.congr (by simp [h2.head2]) (by simp)

/-- **Skeleton of `load`, `add`, `sub`.** For any `found`/`missing` as in
`exec_readTail`, with the value found being `lookup s.log a 0`. -/
theorem exec_readOp {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {op : Op}
    {a : ℕ} {found missing : MStmt} {acc' : ℤ} {B : ℕ}
    (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨op, a⟩) (ha : a < 81)
    (hlog : LogOK s)
    (hF : ∀ (τ₁ : Tapes) (vp : ℤ), Rep1 s.acc s.out τ₁ → τ₁.heads 2 = vp →
      Seg (τ₁.tapes 2) vp (canon (lookup s.log a 0)) →
      τ₁.tapes 2 (vp + (canon (lookup s.log a 0)).length) = .blank →
      ∃ f1' t, MExec found τ₁ ((τ₁.set 1 (-2) f1').set 2
          (vp + (canon (lookup s.log a 0)).length) (τ₁.tapes 2)) t ∧
        Rep1 acc' s.out (τ₁.set 1 (-2) f1') ∧ t ≤ B)
    (hM : lookup s.log a 0 = 0 → ∀ τ₁ : Tapes, Rep1 s.acc s.out τ₁ →
      ∃ f1' t, MExec missing τ₁ (τ₁.set 1 (-2) f1') t ∧ Rep1 acc' s.out (τ₁.set 1 (-2) f1') ∧
        t ≤ B) :
    ∃ τ' t, MExec (loadRegion ;; toLastKey ;; findStatic ;; eraseScratch ;;
        afterFind found missing ;; seekEnd) τ τ' t ∧
      RepAt prog { s with pc := s.pc + 1, acc := acc' } τ' P c 0 ∧
      t ≤ B + 47 * (logCells s.log).length + 4 * (canon s.acc).length + 110 := by
  obtain ⟨h, t₁, hfound, e1, ht₁⟩ := exec_readPrefix hr hi
  have hv : findVal (regionBits a ++ [Symbol.zero]) (s.log ++ [dummyEntry]) = lookup s.log a 0 := by
    rw [← canon_zero]; exact findVal_eq_lookup hlog ha
  obtain ⟨τ', t₂, e2, hR, ht₂⟩ := exec_readTail (found := found) (missing := missing)
    (acc' := acc') (B := B) hr hfound (by rw [hv]; exact hF) (by rw [hv]; exact hM)
  rw [hv] at ht₂
  have hb := canon_lookup_length_le s.log a 0
  exact ⟨τ', _, MExec.seq4_then e1 e2, hR, by omega⟩

end Mc

open Mc

/-! ## `load` and `get` -/

theorem step_load {prog : List Instr} (hargs : ArgsOK prog) {s s' : VState} {τ : Tapes} {P : ℤ}
    {c a : ℕ} (hlog : LogOK s) (hr : RepAt prog s τ P c 3)
    (hi : prog[s.pc]? = some ⟨.load, a⟩) (hs : vstep prog s = some s') :
    ∃ τ' t, MExec (Mc.opCode 0) τ τ' t ∧ RepAt prog s' τ' P c 0 ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c) := by
  have hs' : s' = { s with pc := s.pc + 1, acc := lookup s.log a 0 } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  have ha : a < 81 := hargs ⟨.load, a⟩ (List.mem_of_getElem? hi)
  obtain ⟨τ', t, e, hR, ht⟩ := exec_readOp (found := copyValue) (missing := setAZero)
    (acc' := lookup s.log a 0)
    (B := 4 * (canon (lookup s.log a 0)).length + 4 * (canon s.acc).length + 6) hr hi ha hlog
    (fun τ₁ vp h1 h2 hV hVe => copyValue_found τ₁ vp h1 h2 hV hVe)
    (fun hv τ₁ h1 => by
      obtain ⟨f1', t, e, hR, ht⟩ := setAZero_missing τ₁ h1
      exact ⟨f1', t, e, by rw [hv]; exact hR, by omega⟩)
  refine ⟨τ', t, e, hR, ?_⟩
  have e1 := extent_eq prog s c
  have e2 := extent_eq prog { s with pc := s.pc + 1, acc := lookup s.log a 0 } c
  dsimp only at e2
  omega

theorem step_get {prog : List Instr} (hargs : ArgsOK prog) {s s' : VState} {τ : Tapes} {P : ℤ}
    {c a : ℕ} (hlog : LogOK s) (hr : RepAt prog s τ P c 3)
    (hi : prog[s.pc]? = some ⟨.get, a⟩) (hs : vstep prog s = some s') :
    ∃ τ' t, MExec (Mc.opCode 4) τ τ' t ∧ RepAt prog s' τ' P c 0 ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c) := by
  have hs' : s' = { s with pc := s.pc + 1, acc := lookup s.log a s.acc } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  have ha : a < 81 := hargs ⟨.get, a⟩ (List.mem_of_getElem? hi)
  obtain ⟨h, t₁, hfound, e1, ht₁⟩ := exec_readPrefixDyn hr hi
  have hv : findVal (regionBits a ++ canon s.acc) (s.log ++ [dummyEntry]) =
      lookup s.log a s.acc := findVal_eq_lookup hlog ha
  obtain ⟨τ', t₂, e2, hR, ht₂⟩ := exec_readTail (found := copyValue) (missing := setAZero)
    (acc' := lookup s.log a s.acc)
    (B := 4 * (canon (lookup s.log a s.acc)).length + 4 * (canon s.acc).length + 6) hr hfound
    (by
      rw [hv]
      exact fun τ₁ vp h1 h2 hV hVe => copyValue_found τ₁ vp h1 h2 hV hVe)
    (by
      rw [hv]
      intro hv0 τ₁ h1
      obtain ⟨f1', t, e, hR, ht⟩ := setAZero_missing τ₁ h1
      exact ⟨f1', t, e, by rw [hv0]; exact hR, by omega⟩)
  rw [hv] at ht₂
  refine ⟨τ', _, MExec.seq4_then e1 e2, hR, ?_⟩
  have e1 := extent_eq prog s c
  have e2 := extent_eq prog { s with pc := s.pc + 1, acc := lookup s.log a s.acc } c
  dsimp only at e2
  omega

end HermiteSVP.Candidate
