import TuringCandidate.StepMem3

/-!
# Memory opcodes, part 4: the log invariant, `lookup`, and the read skeleton

* `LogOK`: every region number in the log is `< 81` (so region codes are injective).
* `findVal`: the value a tape search returns; equal to `lookup` under `LogOK`.
* The common prefix `loadRegion ;; toLastKey ;; find… ;; eraseScratch` and the common
  suffix `afterFind found missing ;; seekEnd` of the reading opcodes.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## The log invariant -/

/-- Every region number stored in the log fits in four ternary digits. -/
def LogOK (s : VState) : Prop := ∀ e ∈ s.log, e.reg < 81

theorem logOK_vinit (inp : List Bool) : LogOK (vinit inp) := by
  intro e he; simp [vinit] at he

/-- One instruction leaves the log alone or prepends an entry for its own argument. -/
theorem vstep_log {prog : List Instr} {s s' : VState} (hs : vstep prog s = some s') :
    s'.log = s.log ∨ ∃ op a v i, prog[s.pc]? = some ⟨op, a⟩ ∧ s'.log = ⟨v, a, i⟩ :: s.log := by
  unfold vstep at hs
  cases hi : prog[s.pc]? with
  | none => rw [hi] at hs; simp at hs
  | some ins =>
    obtain ⟨op, a⟩ := ins
    rw [hi] at hs
    cases op <;> simp only [] at hs <;> (repeat' split at hs) <;>
      first
      | (cases hs; exact Or.inl rfl)
      | (cases hs; exact Or.inr ⟨_, _, _, _, rfl, rfl⟩)
      | (exact absurd hs.symm (Option.some_ne_none _))
      | (obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hs; exact Or.inl rfl)

/-- `LogOK` is preserved by every instruction of a program with small arguments. -/
theorem LogOK.step {prog : List Instr} (hargs : ArgsOK prog) {s s' : VState} (h : LogOK s)
    (hs : vstep prog s = some s') : LogOK s' := by
  rcases vstep_log hs with hl | ⟨op, a, v, i, hi, hl⟩
  · intro e he; rw [hl] at he; exact h e he
  · intro e he
    rw [hl] at he
    rcases List.mem_cons.1 he with rfl | he
    · exact hargs ⟨op, a⟩ (List.mem_of_getElem? hi)
    · exact h e he

/-- `LogOK` holds along every run from the initial state. -/
theorem LogOK.runs {prog : List Instr} (hargs : ArgsOK prog) :
    ∀ (t : ℕ) {s s' : VState}, LogOK s → VRuns prog t s s' → LogOK s'
  | 0, s, s', h, hr => by
    have : s = s' := hr
    rw [← this]; exact h
  | t + 1, s, s', h, hr => by
    obtain ⟨m, hm, hr'⟩ := hr
    exact LogOK.runs hargs t (h.step hargs hm) hr'

/-! ## The value found by a tape search -/

/-- The value of the newest entry (first in the list) whose key is `key`, or zero. -/
def findVal (key : List Symbol) : List Entry → ℤ
  | [] => 0
  | e :: rl => if keyOf e = key then e.val else findVal key rl

theorem findVal_of_hit {key : List Symbol} {newer older : List Entry} {e : Entry}
    (hnew : ∀ x ∈ newer, keyOf x ≠ key) (hk : keyOf e = key) :
    findVal key (newer ++ e :: older) = e.val := by
  induction newer with
  | nil => simp [findVal, hk]
  | cons x newer ih =>
    simp only [List.cons_append, findVal]
    rw [if_neg (hnew x (by simp))]
    exact ih fun y hy => hnew y (List.mem_cons_of_mem _ hy)

theorem findVal_of_miss {key : List Symbol} {rl : List Entry} (hall : ∀ x ∈ rl, keyOf x ≠ key) :
    findVal key rl = 0 := by
  induction rl with
  | nil => rfl
  | cons x rl ih =>
    simp only [findVal]
    rw [if_neg (hall x (by simp))]
    exact ih fun y hy => hall y (List.mem_cons_of_mem _ hy)

/-- Keys are equal exactly when region and index are (for small region numbers). -/
theorem keyOf_eq_iff {e : Entry} {r : ℕ} {i : ℤ} (he : e.reg < 81) (hr : r < 81) :
    keyOf e = regionBits r ++ canon i ↔ e.reg = r ∧ e.idx = i := by
  unfold keyOf
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    exact ⟨regionBits_inj he hr h1, canon_injective h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- A tape search (dummy entry included) computes `lookup`. -/
theorem findVal_eq_lookup {log : List Entry} {r : ℕ} {i : ℤ} (hlog : ∀ e ∈ log, e.reg < 81)
    (hr : r < 81) : findVal (regionBits r ++ canon i) (log ++ [dummyEntry]) = lookup log r i := by
  induction log with
  | nil => simp [findVal, lookup, dummyEntry]
  | cons e log ih =>
    have he := hlog e (by simp)
    simp only [List.cons_append, findVal, lookup, keyOf_eq_iff he hr]
    rw [ih fun x hx => hlog x (List.mem_cons_of_mem _ hx)]

/-- A value read from the log is no longer than the log is on tape. -/
theorem canon_lookup_length_le (log : List Entry) (r : ℕ) (i : ℤ) :
    (canon (lookup log r i)).length ≤ (logCells log).length := by
  induction log with
  | nil => simp [lookup, logCells_length_nil]
  | cons e log ih =>
    rw [logCells_length_cons]
    simp only [lookup]
    split_ifs <;> omega

/-- `Found` for the key of cell `(r, i)`, spelled out: either the tape log (the log
followed by the dummy entry, newest first) splits as `newer ++ e :: older` with `e` the
newest entry for `(r, i)`, `e.val = lookup log r i`, and the head of tape 2 is on the
blank between the value and the key of `e`, i.e. on cell
`(cellsOf older).length + (canon e.val).length + 1` (the entries `older` occupy the cells
`1 … (cellsOf older).length`, the value of `e` the next `(canon e.val).length` cells);
or no entry matches, `lookup log r i = 0`, and the head is on cell -1. -/
theorem Found.spec {log : List Entry} {r : ℕ} {i h : ℤ} (hlog : ∀ e ∈ log, e.reg < 81)
    (hr : r < 81) (hf : Found (regionBits r ++ canon i) (log ++ [dummyEntry]) h) :
    (∃ newer e older, log ++ [dummyEntry] = newer ++ e :: older ∧ e.reg = r ∧ e.idx = i ∧
        (∀ x ∈ newer, ¬ (x.reg = r ∧ x.idx = i)) ∧ e.val = lookup log r i ∧
        h = (cellsOf older).length + (canon e.val).length + 1) ∨
      ((∀ x ∈ log ++ [dummyEntry], ¬ (x.reg = r ∧ x.idx = i)) ∧ lookup log r i = 0 ∧ h = -1) := by
  have hall : ∀ e ∈ log ++ [dummyEntry], e.reg < 81 := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact hlog e he
    · rw [List.mem_singleton.1 he]; simp [dummyEntry]
  have hv := findVal_eq_lookup (i := i) hlog hr
  rcases hf with ⟨newer, e, older, hrl, hk, hnew, hh⟩ | ⟨hno, hh⟩
  · left
    have he : e ∈ log ++ [dummyEntry] := by rw [hrl]; simp
    obtain ⟨h1, h2⟩ := (keyOf_eq_iff (hall e he) hr).1 hk
    refine ⟨newer, e, older, hrl, h1, h2, ?_, ?_, hh⟩
    · intro x hx hxk
      exact hnew x hx ((keyOf_eq_iff (hall x (by rw [hrl]; simp [hx])) hr).2 hxk)
    · rw [← hv, hrl, findVal_of_hit hnew hk]
  · right
    refine ⟨fun x hx hxk => hno x hx ((keyOf_eq_iff (hall x hx) hr).2 hxk), ?_, hh⟩
    rw [← hv, findVal_of_miss hno]

/-- What `Found` means for the cells of tape 2: either the head is on the blank just
after a field holding `canon (findVal key rl)` (and before a key), or it is on cell -1
and the value is zero. -/
theorem Found.layout {f : ℤ → Symbol} {key : List Symbol} {rl : List Entry} {h : ℤ}
    (hfound : Found key rl h) (hs : Seg f 1 (cellsOf rl)) (h0 : f 0 = .blank) :
    (∃ vp : ℤ, Seg f vp (canon (findVal key rl)) ∧ f (vp - 1) = .blank ∧
        f (vp + (canon (findVal key rl)).length) = .blank ∧
        f (vp + (canon (findVal key rl)).length + 1) ≠ .blank ∧
        h = vp + (canon (findVal key rl)).length ∧ 1 ≤ vp ∧
        vp + (canon (findVal key rl)).length + 1 < 1 + (cellsOf rl).length) ∨
      (h = -1 ∧ findVal key rl = 0) := by
  rcases hfound with ⟨newer, e, older, hrl, hk, hnew, hh⟩ | ⟨hall, hh⟩
  · left
    have hv : findVal key rl = e.val := by rw [hrl]; exact findVal_of_hit hnew hk
    have hlen : (cellsOf rl).length = (cellsOf older).length +
        ((canon e.val).length + (canon e.idx).length + 10) + (cellsOf newer).length := by
      rw [hrl, cellsOf_append, cellsOf_cons]
      simp only [List.length_append, encodeEntry_length]
    rw [hv]
    rw [hrl, cellsOf_append, cellsOf_cons, seg_append, seg_append] at hs
    obtain ⟨⟨hso, hse⟩, -⟩ := hs
    obtain ⟨hv', hb1, hk', hb2⟩ := hse.entry
    refine ⟨1 + (cellsOf older).length, hv', ?_, hb1, ?_, ?_, by omega, ?_⟩
    · have := cellsOf_blank_end hso h0
      rw [← this]; congr 1; ring
    · have := hk'.ne_blank (keyOf_no_blank e) (i := 0) (by simp)
      simpa using this
    · rw [hh]; ring
    · have := canon_length_pos e.idx
      rw [hlen]; push_cast; omega
  · right; exact ⟨hh, findVal_of_miss hall⟩

/-- Re-association of sequential composition. -/
theorem MExec.seq_assoc {a b c : MStmt} {τ τ' : Tapes} {t : ℕ}
    (h : MExec ((a ;; b) ;; c) τ τ' t) : MExec (a ;; (b ;; c)) τ τ' t := by
  cases h with
  | seq hab hc =>
    cases hab with
    | seq ha hb => exact (MExec.seq ha (MExec.seq hb hc)).congr rfl (by omega)

/-- A four-statement prefix followed by the rest of the code. -/
theorem MExec.seq4_then {a b c d r : MStmt} {τ τ₁ τ₂ : Tapes} {t₁ t₂ : ℕ}
    (h : MExec (a ;; b ;; c ;; d) τ τ₁ t₁) (hr : MExec r τ₁ τ₂ t₂) :
    MExec (a ;; b ;; c ;; d ;; r) τ τ₂ (t₁ + t₂) := by
  cases h with
  | seq ha h =>
    cases h with
    | seq hb h =>
      cases h with
      | seq hc hd =>
        exact (MExec.seq ha (MExec.seq hb (MExec.seq hc (MExec.seq hd hr)))).congr rfl (by omega)

namespace Mc

/-! ## Scratch layout -/

/-- The cells of tape 1 once a scratch block `sc` sits left of the accumulator `l`. -/
theorem scratch_facts {f : ℤ → Symbol} {l sc : List Symbol} (ha : AccLay f l)
    (hscl : sc.length = 8) :
    Seg (putSeg f (-10 - l.length) sc) (-2 - l.length - 8) sc ∧
      putSeg f (-10 - l.length) sc (-2 - l.length) = .blank ∧
      putSeg f (-10 - l.length) sc (-2 - l.length - 9) = .blank ∧
      SegL (putSeg f (-10 - l.length) sc) (-2) l ∧
      putSeg f (-10 - l.length) sc (-1) = f (-1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (-2 - (l.length : ℤ) - 8) = -10 - l.length by ring]; exact putSeg_seg _ _ _
  · rw [putSeg_of_ge (by rw [hscl]; push_cast; omega)]; exact ha.left_blank
  · rw [putSeg_of_lt (by omega)]; exact ha.accEnd _ (by omega)
  · exact ha.acc.congr fun p hp1 hp2 => putSeg_of_ge (by rw [hscl]; push_cast; omega)
  · rw [putSeg_of_ge (by rw [hscl]; push_cast; omega)]

/-- The argument symbols under tape 0 after decoding the opcode. -/
theorem _root_.HermiteSVP.Candidate.Rep0.args {prog : List Instr} {ret : Option ℕ} {pc : ℕ}
    {τ : Tapes} {P : ℤ} {op : Op} {a : ℕ} (h : Rep0 prog ret pc τ P 3)
    (hi : prog[pc]? = some ⟨op, a⟩) :
    τ.tapes 0 (τ.heads 0) = codeSym (a / 27 % 3) ∧
      τ.tapes 0 (τ.heads 0 + 1) = codeSym (a / 9 % 3) ∧
      τ.tapes 0 (τ.heads 0 + 2) = codeSym (a / 3 % 3) ∧
      τ.tapes 0 (τ.heads 0 + 3) = codeSym (a % 3) := by
  obtain ⟨hpc, hget⟩ := List.getElem?_eq_some_iff.1 hi
  have key : ∀ j : ℕ, (hj0 : 0 < j) → (hj : j < 7) →
      τ.tapes 0 (P + ((7 * pc + j : ℕ) : ℤ)) = (encodeInstr ⟨op, a⟩)[j]'(by simpa using hj) := by
    intro j hj0 hj
    have := h.text (7 * pc + j) (by simp; omega)
    rw [textCells_getElem prog ret hpc hj0 hj] at this
    rw [this]; simp only [hget]
  have hh := h.head0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hh, show P + 7 * (pc : ℤ) + 3 = P + ((7 * pc + 3 : ℕ) : ℤ) by push_cast; ring]
    exact key 3 (by omega) (by omega)
  · rw [hh, show P + 7 * (pc : ℤ) + 3 + 1 = P + ((7 * pc + 4 : ℕ) : ℤ) by push_cast; ring]
    exact key 4 (by omega) (by omega)
  · rw [hh, show P + 7 * (pc : ℤ) + 3 + 2 = P + ((7 * pc + 5 : ℕ) : ℤ) by push_cast; ring]
    exact key 5 (by omega) (by omega)
  · rw [hh, show P + 7 * (pc : ℤ) + 3 + 3 = P + ((7 * pc + 6 : ℕ) : ℤ) by push_cast; ring]
    exact key 6 (by omega) (by omega)

/-- `loadRegion` at an instruction with argument `a`: the scratch is `regionBits a`. -/
theorem exec_loadRegion_arg {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ : Tapes} {P : ℤ}
    {op : Op} {a : ℕ} {l : List Symbol} (h0 : Rep0 prog ret pc τ P 3)
    (hi : prog[pc]? = some ⟨op, a⟩) (hh : τ.heads 1 = -2) (ha : AccLay (τ.tapes 1) l) :
    MExec loadRegion τ ((τ.moveBy 0 4).set 1 (-10 - l.length)
      (putSeg (τ.tapes 1) (-10 - l.length) (regionBits a))) (2 * l.length + 13) := by
  obtain ⟨a3, a2, a1, a0⟩ := h0.args hi
  have e := exec_loadRegion hh ha a3 a2 a1 a0
  rwa [← regionBits_eq a] at e

/-- `toLastKey`. -/
theorem exec_toLastKey {τ : Tapes} {h : ℤ} (hh : τ.heads 2 = h) :
    MExec toLastKey τ (τ.set 2 (h - 2) (τ.tapes 2)) 2 := by
  have e1 := exec_mv' hh rfl L
  have e2 := exec_mvL_at τ 2 (h + L.offset) (τ.tapes 2)
  refine (MExec.seq e1 e2).congr ?_ rfl
  congr 1; simp; ring

/-! ## Search, then erase the scratch -/

/-- `findStatic ;; eraseScratch` with the scratch `sc` in place: tape 1 is restored to
its content `f1` before the scratch was written, tape 2 is where `Found` says. -/
theorem exec_findStatic_erase {τ : Tapes} {f1 : ℤ → Symbol} {l sc : List Symbol}
    {rl : List Entry} (h1 : τ.heads 1 = -10 - l.length)
    (hf1 : τ.tapes 1 = putSeg f1 (-10 - l.length) sc) (ha : AccLay f1 l) (hl : l ≠ [])
    (hgap : f1 (-1) = .blank) (hscl : sc.length = 8) (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank)
    (hs : Seg (τ.tapes 2) 1 (cellsOf rl)) (h0 : τ.tapes 2 0 = .blank)
    (hneg : τ.tapes 2 (-1) = .blank) (h2 : τ.heads 2 = (cellsOf rl).length - 1) :
    ∃ h t, Found (sc ++ [Symbol.zero]) rl h ∧
      MExec (findStatic ;; eraseScratch) τ ((τ.set 1 (-2) f1).set 2 h (τ.tapes 2)) t ∧
      t ≤ 42 * (cellsOf rl).length + 2 * l.length + 70 := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := scratch_facts ha hscl
  obtain ⟨h, t, hfound, e1, ht⟩ := exec_findStatic (τ := τ) (g := -2 - (l.length : ℤ)) (sc := sc)
    (rl := rl) (by rw [h1]; ring) (by rw [hf1]; exact c1) hscl hscnb (by rw [hf1]; exact c2)
    (by rw [hf1]; exact c3) hs h0 hneg h2
  have e2 := exec_eraseScratch (τ := (τ.set 1 (-2 - (l.length : ℤ)) (τ.tapes 1)).set 2 h
    (τ.tapes 2)) (f := f1) (l := l) (sc := sc) (by simp) (by simpa using hf1) ha hl hgap hscl hscnb
  refine ⟨h, _, hfound, (MExec.seq e1 e2).congr ?_ rfl, by omega⟩
  rw [Tapes.set_2_1, Tapes.set_set]

/-- `findDyn ;; eraseScratch`: as above, the index sought being the accumulator `l`. -/
theorem exec_findDyn_erase {τ : Tapes} {f1 : ℤ → Symbol} {l sc : List Symbol}
    {rl : List Entry} (h1 : τ.heads 1 = -10 - l.length)
    (hf1 : τ.tapes 1 = putSeg f1 (-10 - l.length) sc) (ha : AccLay f1 l) (hl : l ≠ [])
    (hgap : f1 (-1) = .blank) (hscl : sc.length = 8) (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank)
    (hs : Seg (τ.tapes 2) 1 (cellsOf rl)) (h0 : τ.tapes 2 0 = .blank)
    (hneg : τ.tapes 2 (-1) = .blank) (h2 : τ.heads 2 = (cellsOf rl).length - 1) :
    ∃ h t, Found (sc ++ l) rl h ∧
      MExec (findDyn ;; eraseScratch) τ ((τ.set 1 (-2) f1).set 2 h (τ.tapes 2)) t ∧
      t ≤ 42 * (cellsOf rl).length + 2 * l.length + 70 := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := scratch_facts ha hscl
  obtain ⟨h, t, hfound, e1, ht⟩ := exec_findDyn (τ := τ) (g := -2 - (l.length : ℤ)) (sc := sc)
    (l := l) (rl := rl) rfl (by rw [h1]; ring) (by rw [hf1]; exact c4) ha.nb hl
    (by rw [hf1, c5]; exact hgap) (by rw [hf1]; exact c1) hscl hscnb (by rw [hf1]; exact c2)
    (by rw [hf1]; exact c3) hs h0 hneg h2
  have e2 := exec_eraseScratch (τ := (τ.set 1 (-2 - (l.length : ℤ)) (τ.tapes 1)).set 2 h
    (τ.tapes 2)) (f := f1) (l := l) (sc := sc) (by simp) (by simpa using hf1) ha hl hgap hscl hscnb
  refine ⟨h, _, hfound, (MExec.seq e1 e2).congr ?_ rfl, by omega⟩
  rw [Tapes.set_2_1, Tapes.set_set]

/-! ## After the search -/

/-- `seekEnd` on a tape holding the log: from any blank cell between cell 0 and the
last log cell, back to the rest position. -/
theorem exec_seekEnd_log {τ : Tapes} {log : List Entry} {h : ℤ}
    (hs : Seg (τ.tapes 2) 1 (logCells log))
    (hend : τ.tapes 2 (1 + (logCells log).length) = .blank) (hh : τ.heads 2 = h)
    (hb : τ.tapes 2 h = .blank) (h1 : 0 ≤ h) (h2 : h ≤ (logCells log).length) :
    ∃ t, MExec seekEnd τ (τ.set 2 (1 + (logCells log).length) (τ.tapes 2)) t ∧
      t ≤ 3 * (logCells log).length + 6 := by
  obtain ⟨t, e, ht⟩ := exec_seekEnd (τ := τ) (a := 1) (h := h) (l := logCells log) hs
    (logCells_noBB log) (fun _ => logCells_getLast log) hend
    (fun _ => logCells_head_ne_blank log) hh hb (by omega) (by omega)
  exact ⟨t, e, by omega⟩

/-- `afterFind found missing` at a search result, in both cases. In a hit, `found` runs
with tape 2 on the first cell `vp` of the field holding `canon (findVal key rl)`, which
is followed by a blank; in a miss (then the value is 0), `missing` runs on cell 0. -/
theorem exec_afterFind_of_found {τ : Tapes} {key : List Symbol} {rl : List Entry} {h : ℤ}
    (hs : Seg (τ.tapes 2) 1 (cellsOf rl)) (h0 : τ.tapes 2 0 = .blank) (hfound : Found key rl h)
    (h2 : τ.heads 2 = h) (found missing : MStmt) :
    (∃ vp : ℤ, Seg (τ.tapes 2) vp (canon (findVal key rl)) ∧
        τ.tapes 2 (vp + (canon (findVal key rl)).length) = .blank ∧ 1 ≤ vp ∧
        vp + (canon (findVal key rl)).length < (cellsOf rl).length ∧
        ∀ (τ' : Tapes) (t : ℕ), MExec found (τ.set 2 vp (τ.tapes 2)) τ' t →
          MExec (afterFind found missing) τ τ' (t + 2 * (canon (findVal key rl)).length + 6)) ∨
      (findVal key rl = 0 ∧
        ∀ (τ' : Tapes) (t : ℕ), MExec missing (τ.set 2 0 (τ.tapes 2)) τ' t →
          MExec (afterFind found missing) τ τ' (t + 2)) := by
  rcases hfound.layout hs h0 with ⟨vp, hV, hVb, hVe, hk, hh, hvp, hlt⟩ | ⟨hh, hv⟩
  · exact Or.inl ⟨vp, hV, hVe, hvp, by omega, fun τ' t hf =>
      exec_afterFind_hit hV (canon_no_blank _) (canon_ne_nil _) hVb hk (by rw [h2, hh]) hf⟩
  · exact Or.inr ⟨hv, fun τ' t hm => exec_afterFind_miss h0 (by rw [h2, hh]) hm⟩

/-- The common suffix `afterFind found missing ;; seekEnd` of the reading opcodes, on
general tapes: tape 1 represents `acc`, tape 2 holds the entries `rl` inside a run `L`
(the log, possibly followed by a half-written entry). `found` and `missing` turn the
accumulator into `acc'`; tape 2 ends on the first blank after `L`. -/
theorem exec_afterFind_seekEnd {τ : Tapes} {acc acc' : ℤ} {out : List Bool} {key : List Symbol}
    {rl : List Entry} {h : ℤ} {L : List Symbol} {found missing : MStmt} {B : ℕ}
    (h1 : Rep1 acc out τ) (hs : Seg (τ.tapes 2) 1 (cellsOf rl)) (h0 : τ.tapes 2 0 = .blank)
    (hL : Seg (τ.tapes 2) 1 L) (hLnbb : NoBB L) (hLlast : ∀ h : L ≠ [], L.getLast h = .blank)
    (hLend : τ.tapes 2 (1 + L.length) = .blank) (hL0 : ∀ h : 0 < L.length, L[0] ≠ Symbol.blank)
    (hLlen : (cellsOf rl).length ≤ L.length) (hfound : Found key rl h) (h2 : τ.heads 2 = h)
    (hF : ∀ (τ₁ : Tapes) (vp : ℤ), Rep1 acc out τ₁ → τ₁.heads 2 = vp →
      Seg (τ₁.tapes 2) vp (canon (findVal key rl)) →
      τ₁.tapes 2 (vp + (canon (findVal key rl)).length) = .blank →
      ∃ f1' t, MExec found τ₁
          ((τ₁.set 1 (-2) f1').set 2 (vp + (canon (findVal key rl)).length) (τ₁.tapes 2)) t ∧
        Rep1 acc' out (τ₁.set 1 (-2) f1') ∧ t ≤ B)
    (hM : findVal key rl = 0 → ∀ τ₁ : Tapes, Rep1 acc out τ₁ →
      ∃ f1' t, MExec missing τ₁ (τ₁.set 1 (-2) f1') t ∧ Rep1 acc' out (τ₁.set 1 (-2) f1') ∧
        t ≤ B) :
    ∃ f1' t, MExec (afterFind found missing ;; seekEnd) τ
        ((τ.set 1 (-2) f1').set 2 (1 + L.length) (τ.tapes 2)) t ∧
      Rep1 acc' out (τ.set 1 (-2) f1') ∧
      t ≤ B + 2 * (canon (findVal key rl)).length + 3 * L.length + 20 := by
  rcases exec_afterFind_of_found hs h0 hfound h2 found missing with
    ⟨vp, hV, hVe, hvp, hlt, hrun⟩ | ⟨hv, hrun⟩
  · obtain ⟨f1', t, eF, hR, ht⟩ := hF (τ.set 2 vp (τ.tapes 2)) vp (h1.congr (by simp) (by simp))
      (by simp) (by simpa using hV) (by simpa using hVe)
    have e1 := hrun _ _ eF
    obtain ⟨t', e2, ht'⟩ := exec_seekEnd
      (τ := ((τ.set 2 vp (τ.tapes 2)).set 1 (-2) f1').set 2
        (vp + (canon (findVal key rl)).length) ((τ.set 2 vp (τ.tapes 2)).tapes 2))
      (a := 1) (h := vp + (canon (findVal key rl)).length) (l := L) (by simpa using hL) hLnbb
      hLlast (by simpa using hLend) hL0 (by simp) (by simpa using hVe) (by omega) (by omega)
    refine ⟨f1', _, (MExec.seq e1 e2).congr ?_ rfl, hR.congr (by simp) (by simp), by omega⟩
    apply Tapes.ext
    · funext k; fin_cases k <;> simp
    · funext k; fin_cases k <;> simp
  · obtain ⟨f1', t, eM, hR, ht⟩ := hM hv (τ.set 2 0 (τ.tapes 2)) (h1.congr (by simp) (by simp))
    have e1 := hrun _ _ eM
    obtain ⟨t', e2, ht'⟩ := exec_seekEnd
      (τ := (τ.set 2 0 (τ.tapes 2)).set 1 (-2) f1') (a := 1) (h := 0) (l := L)
      (by simpa using hL) hLnbb hLlast (by simpa using hLend) hL0 (by simp) (by simpa using h0)
      (by omega) (by omega)
    refine ⟨f1', _, (MExec.seq e1 e2).congr ?_ rfl, hR.congr (by simp) (by simp), by omega⟩
    apply Tapes.ext
    · funext k; fin_cases k <;> simp
    · funext k; fin_cases k <;> simp

/-- The `found` branch of `load`/`get`/`put`: `copyValue`. -/
theorem copyValue_found {acc v : ℤ} {out : List Bool} (τ₁ : Tapes) (vp : ℤ)
    (h1 : Rep1 acc out τ₁) (h2 : τ₁.heads 2 = vp) (hV : Seg (τ₁.tapes 2) vp (canon v))
    (hVe : τ₁.tapes 2 (vp + (canon v).length) = .blank) :
    ∃ f1' t, MExec copyValue τ₁ ((τ₁.set 1 (-2) f1').set 2 (vp + (canon v).length) (τ₁.tapes 2)) t ∧
      Rep1 v out (τ₁.set 1 (-2) f1') ∧ t ≤ 4 * (canon v).length + 4 * (canon acc).length + 6 := by
  obtain ⟨f', e, ha, hfr⟩ := exec_copyValue h1.head1 h1.accL h1.outL.gap h2 hV (canon_no_blank v)
    (canon_ne_nil v) hVe
  exact ⟨f', _, e, h1.set_acc ha hfr, by omega⟩

/-- The `missing` branch of `load`/`get`/`put`: `setAZero`. -/
theorem setAZero_missing {acc : ℤ} {out : List Bool} (τ₁ : Tapes) (h1 : Rep1 acc out τ₁) :
    ∃ f1' t, MExec setAZero τ₁ (τ₁.set 1 (-2) f1') t ∧ Rep1 0 out (τ₁.set 1 (-2) f1') ∧
      t ≤ 4 * (canon acc).length + 6 := by
  obtain ⟨f', e, hR⟩ := h1.exec_setAZero
  exact ⟨f', _, e, hR, by omega⟩

end Mc

end HermiteSVP.Candidate
