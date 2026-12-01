import TuringCandidate.StepMem2

/-!
# Memory opcodes, part 3: searching the log

The log on tape 2 is described by the list of its entries *newest first*, with the
dummy entry at the bottom (`cellsOf`); `Found key rl h` says where a search for `key`
leaves the head of tape 2.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-- The key of an entry as written on tape: region code, then index digits. -/
def keyOf (e : Entry) : List Symbol := regionBits e.reg ++ canon e.idx

theorem keyOf_no_blank (e : Entry) : ∀ x ∈ keyOf e, x ≠ Symbol.blank := key_no_blank e

@[simp] theorem keyOf_length (e : Entry) : (keyOf e).length = 8 + (canon e.idx).length := by
  simp [keyOf]

theorem keyOf_ne_nil (e : Entry) : keyOf e ≠ [] := by
  intro h; have := keyOf_length e; rw [h, List.length_nil] at this; omega

/-- Tape cells of a list of entries given newest first. -/
def cellsOf (rl : List Entry) : List Symbol := rl.reverse.flatMap encodeEntry

@[simp] theorem cellsOf_nil : cellsOf [] = [] := rfl

theorem cellsOf_cons (e : Entry) (rl : List Entry) :
    cellsOf (e :: rl) = cellsOf rl ++ encodeEntry e := by
  simp [cellsOf, List.flatMap_append]

theorem cellsOf_append (a b : List Entry) : cellsOf (a ++ b) = cellsOf b ++ cellsOf a := by
  simp [cellsOf, List.flatMap_append]

theorem logCells_eq (log : List Entry) : logCells log = cellsOf (log ++ [dummyEntry]) := by
  simp [logCells, cellsOf]

/-- The parts of one entry stored from cell `p`. -/
theorem Seg.entry {f : ℤ → Symbol} {p : ℤ} {e : Entry} (h : Seg f p (encodeEntry e)) :
    Seg f p (canon e.val) ∧ f (p + (canon e.val).length) = .blank ∧
      Seg f (p + (canon e.val).length + 1) (keyOf e) ∧
      f (p + (canon e.val).length + 1 + (keyOf e).length) = .blank := by
  rw [encodeEntry_eq, seg_append, seg_append, seg_append] at h
  obtain ⟨⟨hv, hb1⟩, hk, hb2⟩ := h
  have e1 : p + ((canon e.val ++ [Symbol.blank]).length : ℤ) = p + (canon e.val).length + 1 := by
    simp; ring
  rw [e1] at hk hb2
  refine ⟨hv, ?_, hk, ?_⟩
  · simpa using hb1 0 (by simp)
  · simpa [keyOf] using hb2 0 (by simp)

/-- The cell just before the next entry is blank: cell 0, or the previous terminator. -/
theorem cellsOf_blank_end {f : ℤ → Symbol} {rl : List Entry} (hs : Seg f 1 (cellsOf rl))
    (h0 : f 0 = .blank) : f (cellsOf rl).length = .blank := by
  cases rl with
  | nil => simpa using h0
  | cons e rl =>
    have hne : cellsOf (e :: rl) ≠ [] := by
      rw [cellsOf_cons]; simp [encodeEntry_ne_nil]
    have hpos := List.length_pos_iff.2 hne
    have hl : (cellsOf (e :: rl)).getLast hne = .blank := by
      simp [cellsOf_cons, encodeEntry]
    have := hs ((cellsOf (e :: rl)).length - 1) (by omega)
    rw [List.getLast_eq_getElem] at hl
    rw [← hl, ← this]; congr 1; omega

/-- Where a search of the tape log `rl` (newest first) for `key` leaves tape 2: on the
blank between value and key of the newest matching entry, or on cell -1. -/
def Found (key : List Symbol) (rl : List Entry) (h : ℤ) : Prop :=
  (∃ newer e older, rl = newer ++ e :: older ∧ keyOf e = key ∧ (∀ x ∈ newer, keyOf x ≠ key) ∧
      h = (cellsOf older).length + (canon e.val).length + 1) ∨
    ((∀ x ∈ rl, keyOf x ≠ key) ∧ h = -1)

namespace Mc

/-! ## Returning tape 1 to its rest cell during a search -/

theorem exec_scrBack (m : Move) {τ : Tapes} {g : ℤ} {sc : List Symbol} (h1 : τ.heads 1 = g - 9)
    (hsc : Seg (τ.tapes 1) (g - 8) sc) (hscl : sc.length = 8)
    (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank) (hg : τ.tapes 1 g = .blank) :
    MExec (mv 1 Rt ;; scanTo 1 Rt ;; mv 1 m) τ (τ.set 1 (g + m.offset) (τ.tapes 1)) 19 := by
  have e1 := exec_mv' h1 rfl Rt
  have e2 := exec_scanTo_right_at τ 1 (h := g - 9 + Rt.offset) (f := τ.tapes 1) (j := 8)
    (fun i hi => by
      have := hsc.ne_blank hscnb (i := i) (by omega)
      rwa [show g - 8 + (i : ℤ) = g - 9 + Rt.offset + i by simp; ring] at this)
    (by rw [← hg]; congr 1; simp; ring)
  have e3 := exec_mv' (τ := τ.set 1 (g - 9 + Rt.offset + ((8 : ℕ) : ℤ)) (τ.tapes 1)) (k := 1)
    (h := g - 9 + Rt.offset + ((8 : ℕ) : ℤ)) (f := τ.tapes 1) (by simp) (by simp) m
  refine (MExec.seq e1 (MExec.seq e2 e3)).congr ?_ rfl
  rw [Tapes.set_set]; congr 1; simp; ring

theorem exec_scrBackIn (m : Move) {τ : Tapes} {g : ℤ} {sc : List Symbol} {j : ℕ} (hj : j < 8)
    (h1 : τ.heads 1 = g - 1 - j) (hsc : Seg (τ.tapes 1) (g - 8) sc) (hscl : sc.length = 8)
    (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank) (hg : τ.tapes 1 g = .blank) :
    MExec (scanTo 1 Rt ;; mv 1 m) τ (τ.set 1 (g + m.offset) (τ.tapes 1)) (2 * j + 4) := by
  have e2 := exec_scanTo_right' (j := j + 1) h1 rfl
    (fun i hi => by
      have := hsc.ne_blank hscnb (i := 7 - j + i) (by omega)
      rwa [show g - 8 + ((7 - j + i : ℕ) : ℤ) = g - 1 - j + i by omega] at this)
    (by rw [← hg]; congr 1; push_cast; ring)
  have e3 := exec_mv' (τ := τ.set 1 (g - 1 - j + ((j + 1 : ℕ) : ℤ)) (τ.tapes 1)) (k := 1)
    (h := g - 1 - j + ((j + 1 : ℕ) : ℤ)) (f := τ.tapes 1) (by simp) (by simp) m
  refine (MExec.seq e2 e3).congr ?_ (by omega)
  rw [Tapes.set_set]; congr 1; push_cast; ring

/-! ## `regionCmp` -/

/-- `regionCmp`: tape 1 on the last scratch cell, tape 2 on cell `n` of the key `K`
(counted from the blank on its left; the value `V` precedes that blank). The match
succeeds iff exactly eight key cells remain and they equal the scratch. On a match
tape 2 stops on the blank left of the key; otherwise it goes to the previous entry.
Tape 1 returns to the cell `g + m.offset` next to the gap. -/
theorem exec_regionCmp (m : Move) {τ : Tapes} {g vp : ℤ} {sc V K : List Symbol} {n : ℕ}
    (h1 : τ.heads 1 = g - 1) (hsc : Seg (τ.tapes 1) (g - 8) sc) (hscl : sc.length = 8)
    (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank) (hg : τ.tapes 1 g = .blank)
    (hg9 : τ.tapes 1 (g - 9) = .blank)
    (hV : Seg (τ.tapes 2) vp V) (hVnb : ∀ x ∈ V, x ≠ Symbol.blank)
    (hVb : τ.tapes 2 (vp - 1) = .blank) (hVe : τ.tapes 2 (vp + V.length) = .blank)
    (hK : Seg (τ.tapes 2) (vp + V.length + 1) K) (hKnb : ∀ x ∈ K, x ≠ Symbol.blank)
    (hn : n ≤ K.length) (h2 : τ.heads 2 = vp + V.length + n) :
    ∃ t, t ≤ 2 * K.length + 2 * V.length + 60 ∧
      ((n = 8 ∧ K.take 8 = sc ∧
        MExec (regionCmp (mv 1 Rt ;; scanTo 1 Rt ;; mv 1 m) (scanTo 1 Rt ;; mv 1 m)) τ
          ((τ.set 1 (g + m.offset) (τ.tapes 1)).set 2 (vp + V.length) (τ.tapes 2)) t) ∨
       (¬ (n = 8 ∧ K.take 8 = sc) ∧
        MExec (regionCmp (mv 1 Rt ;; scanTo 1 Rt ;; mv 1 m) (scanTo 1 Rt ;; mv 1 m)) τ
          ((τ.set 1 (g + m.offset) (τ.tapes 1)).set 2 (vp - 2) (τ.tapes 2)) t)) := by
  have Anb : ∀ i : ℕ, i < 8 → τ.tapes 1 (g - 1 - i) ≠ .blank := fun i hi => by
    have := hsc.ne_blank hscnb (i := 7 - i) (by omega)
    rwa [show g - 8 + ((7 - i : ℕ) : ℤ) = g - 1 - i by omega] at this
  have Bnb : ∀ i : ℕ, i < n → τ.tapes 2 (vp + V.length + n - i) ≠ .blank := fun i hi => by
    have := hK.ne_blank hKnb (i := n - 1 - i) (by omega)
    rwa [show vp + (V.length : ℤ) + 1 + ((n - 1 - i : ℕ) : ℤ) = vp + V.length + n - i by omega]
      at this
  obtain ⟨j, hj8, ecmp, hmatch, hstop⟩ := exec_cmpLoop_exists L 8 τ (by
    rw [h1, Move.offset_left, ← hg9]; congr 1; push_cast; ring)
  have hm : ∀ i : ℕ, i < j → τ.tapes 1 (g - 1 - i) = τ.tapes 2 (vp + V.length + n - i) := by
    intro i hi
    have := (hmatch i hi).2
    rw [h1, h2, Move.offset_left] at this
    rwa [show g - 1 + (i : ℤ) * -1 = g - 1 - i by ring] at this
  rw [h1, h2, Move.offset_left, show g - 1 + (j : ℤ) * -1 = g - 1 - j by ring] at hstop
  have hjn : j ≤ n := by
    by_contra hc
    have h := hm n (by omega)
    rw [show vp + (V.length : ℤ) + n - n = vp + V.length by ring, hVe] at h
    exact Anb n (by omega) h
  obtain ⟨τc, hτc⟩ : ∃ τc : Tapes, τc =
      (τ.set 1 (g - 1 - j) (τ.tapes 1)).set 2 (vp + V.length + n - j) (τ.tapes 2) := ⟨_, rfl⟩
  have ecmp' : MExec (.while (fun s => decide (s.b ≠ bl) && decide (s.b = s.c)) (mv2 1 L 2 L)) τ
      τc (2 * j + 1) := by
    refine ecmp.congr ?_ rfl
    rw [hτc]
    apply Tapes.ext
    · funext k; fin_cases k <;> simp [h1, h2] <;> ring
    · funext k; fin_cases k <;> simp
  have hc1 : τc.heads 1 = g - 1 - j := by rw [hτc]; simp
  have hc1f : τc.tapes 1 = τ.tapes 1 := by rw [hτc]; simp
  have hc2 : τc.heads 2 = vp + V.length + n - j := by rw [hτc]; simp
  have hc2f : τc.tapes 2 = τ.tapes 2 := by rw [hτc]; simp
  have hT2 : (τc.set 1 (g + m.offset) (τc.tapes 1)).tapes 2 = τ.tapes 2 := by simp [hc2f]
  -- the walk to the previous entry, from the state after tape 1 has returned
  have hskip : MExec skipEntry (τc.set 1 (g + m.offset) (τc.tapes 1))
      ((τ.set 1 (g + m.offset) (τ.tapes 1)).set 2 (vp - 2) (τ.tapes 2))
      (2 * (n - j) + 2 * V.length + 4) := by
    refine (exec_skipEntry (τ := τc.set 1 (g + m.offset) (τc.tapes 1))
      (h := vp + V.length + n - j) (i := n - j) (v := V.length) (by simp [hc2])
      (fun q hq => by
        have := Bnb (j + q) (by omega)
        rw [hT2]
        rwa [show vp + (V.length : ℤ) + n - ((j + q : ℕ) : ℤ) = vp + V.length + n - j - q by
          push_cast; ring] at this)
      (by rw [hT2, ← hVe]; congr 1; omega)
      (fun q hq => by
        have := hV.ne_blank hVnb (i := V.length - 1 - q) (by omega)
        rw [hT2]
        rwa [show vp + ((V.length - 1 - q : ℕ) : ℤ) =
          vp + V.length + n - j - ((n - j : ℕ) : ℤ) - 1 - q by omega] at this)
      (by rw [hT2, ← hVb]; congr 1; omega)).congr ?_ rfl
    rw [hτc]
    apply Tapes.ext
    · funext k; fin_cases k <;> simp; omega
    · funext k; fin_cases k <;> simp
  by_cases hb1 : τ.tapes 1 (g - 1 - j) = .blank
  · -- tape 1 reached the blank left of the scratch: all eight cells agree
    have hj : j = 8 := by
      by_contra hc
      exact Anb j (by omega) hb1
    subst hj
    have hback := exec_scrBack m (τ := τc) (g := g) (sc := sc) (by rw [hc1]; push_cast; ring)
      (by rw [hc1f]; exact hsc) hscl hscnb (by rw [hc1f]; exact hg)
    have hs1 : τc.tapes 1 (τc.heads 1) = bl := by rw [hc1, hc1f]; exact hb1
    by_cases hb2 : τ.tapes 2 (vp + V.length + n - ((8 : ℕ) : ℤ)) = .blank
    · -- match
      have hn8 : n = 8 := by
        by_contra hc
        exact Bnb 8 (by omega) hb2
      subst hn8
      have htake : K.take 8 = sc := by
        apply List.ext_getElem
        · rw [List.length_take]; omega
        · intro k hk1 hk2
          rw [List.getElem_take]
          have hk : k < 8 := by omega
          have e1 := hm (7 - k) (by omega)
          rw [show g - 1 - ((7 - k : ℕ) : ℤ) = g - 8 + k by omega, hsc k (by omega),
            show vp + (V.length : ℤ) + ((8 : ℕ) : ℤ) - ((7 - k : ℕ) : ℤ) = vp + V.length + 1 + k by
              omega, hK k (by omega)] at e1
          exact e1.symm
      have hs2 : τc.tapes 2 (τc.heads 2) = bl := by rw [hc2, hc2f]; exact hb2
      refine ⟨_, ?_, Or.inl ⟨rfl, htake, (MExec.seq ecmp' (exec_ite_is_pos hs1
        (exec_ite_is_pos hs2 hback))).congr ?_ rfl⟩⟩
      · omega
      · rw [hτc]
        apply Tapes.ext
        · funext k; fin_cases k <;> simp
        · funext k; fin_cases k <;> simp
    · -- the key is longer than the scratch
      have hs2 : τc.tapes 2 (τc.heads 2) ≠ bl := by rw [hc2, hc2f]; exact hb2
      refine ⟨_, ?_, Or.inr ⟨?_, MExec.seq ecmp' (exec_ite_is_pos hs1
        (exec_ite_is_neg hs2 (MExec.seq hback hskip)))⟩⟩
      · omega
      · rintro ⟨hn8, -⟩
        subst hn8
        apply hb2
        rw [← hVe]; congr 1; push_cast; ring
  · -- mismatch inside the scratch
    have hne : τ.tapes 1 (g - 1 - j) ≠ τ.tapes 2 (vp + V.length + n - j) := by
      rcases hstop with h | h
      · exact absurd h hb1
      · exact h
    have hj : j < 8 := by
      by_contra hc
      have : j = 8 := by omega
      subst this
      apply hb1; rw [← hg9]; congr 1; push_cast; ring
    have hbackIn := exec_scrBackIn m (τ := τc) (g := g) (sc := sc) hj hc1
      (by rw [hc1f]; exact hsc) hscl hscnb (by rw [hc1f]; exact hg)
    have hs1 : τc.tapes 1 (τc.heads 1) ≠ bl := by rw [hc1, hc1f]; exact hb1
    refine ⟨_, ?_, Or.inr ⟨?_, MExec.seq ecmp' (exec_ite_is_neg hs1 (MExec.seq hbackIn hskip))⟩⟩
    · omega
    · rintro ⟨hn8, htake⟩
      subst hn8; subst htake
      apply hne
      have e1 := hsc (7 - j) (by omega)
      have e2 := hK (7 - j) (by omega)
      rw [List.getElem_take] at e1
      rw [show g - 1 - (j : ℤ) = g - 8 + ((7 - j : ℕ) : ℤ) by omega, e1, ← e2]
      congr 1; omega

/-! ## One iteration of `findStatic` -/

/-- The loop body of `findStatic`. -/
def findStaticBody : MStmt :=
  .ite (is 2 z)
    (mv 2 L ;; regionCmp (mv 1 Rt ;; scanTo 1 Rt ;; mv 1 L) (scanTo 1 Rt ;; mv 1 L))
    skipEntry

theorem findStatic_eq :
    findStatic = (scanTo 1 Rt ;; mv 1 L ;; .while (isnt 2 bl) findStaticBody ;; mv 1 Rt) := rfl

/-- One iteration of `findStatic`: tape 2 on the last cell of the key `K` (value `V`
before it). If `K = sc ++ [zero]` tape 2 stops on the blank left of the key, otherwise
it moves to the last key cell of the previous entry. Tapes 0 and 1 are unchanged. -/
theorem exec_findStaticBody {τ : Tapes} {g vp : ℤ} {sc V K : List Symbol}
    (h1 : τ.heads 1 = g - 1) (hsc : Seg (τ.tapes 1) (g - 8) sc) (hscl : sc.length = 8)
    (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank) (hg : τ.tapes 1 g = .blank)
    (hg9 : τ.tapes 1 (g - 9) = .blank)
    (hV : Seg (τ.tapes 2) vp V) (hVnb : ∀ x ∈ V, x ≠ Symbol.blank)
    (hVb : τ.tapes 2 (vp - 1) = .blank) (hVe : τ.tapes 2 (vp + V.length) = .blank)
    (hK : Seg (τ.tapes 2) (vp + V.length + 1) K) (hKnb : ∀ x ∈ K, x ≠ Symbol.blank)
    (hK0 : K ≠ []) (h2 : τ.heads 2 = vp + V.length + K.length) :
    ∃ t, t ≤ 6 * K.length + 2 * V.length + 70 ∧
      ((K = sc ++ [Symbol.zero] ∧ MExec findStaticBody τ (τ.set 2 (vp + V.length) (τ.tapes 2)) t) ∨
       (K ≠ sc ++ [Symbol.zero] ∧ MExec findStaticBody τ (τ.set 2 (vp - 2) (τ.tapes 2)) t)) := by
  have hKl : 1 ≤ K.length := List.length_pos_iff.2 hK0
  have hlast : τ.tapes 2 (vp + V.length + K.length) = K[K.length - 1]'(by omega) := by
    have := hK (K.length - 1) (by omega)
    rw [← this]; congr 1; omega
  by_cases hz : τ.tapes 2 (vp + V.length + K.length) = .zero
  · -- candidate: compare the region
    have e1 := exec_mv' h2 rfl L
    obtain ⟨t, ht, hres⟩ := exec_regionCmp L (τ := τ.set 2 (vp + V.length + K.length + L.offset)
        (τ.tapes 2)) (g := g) (vp := vp) (sc := sc) (V := V) (K := K) (n := K.length - 1)
      (by simpa using h1) (by simpa using hsc) hscl hscnb (by simpa using hg) (by simpa using hg9)
      (by simpa using hV) hVnb (by simpa using hVb) (by simpa using hVe) (by simpa using hK) hKnb
      (by omega) (by simp; omega)
    have hst : ∀ p : ℤ, ((τ.set 2 (vp + V.length + K.length + L.offset) (τ.tapes 2)).set 1
        (g + L.offset) ((τ.set 2 (vp + V.length + K.length + L.offset) (τ.tapes 2)).tapes 1)).set 2
        p ((τ.set 2 (vp + V.length + K.length + L.offset) (τ.tapes 2)).tapes 2) =
        τ.set 2 p (τ.tapes 2) := by
      intro p
      apply Tapes.ext
      · funext k; fin_cases k <;> simp [h1]; ring
      · funext k; fin_cases k <;> simp
    rcases hres with ⟨hn8, htake, he⟩ | ⟨hno, he⟩
    · refine ⟨_, ?_, Or.inl ⟨?_, (exec_ite_is_pos (by rw [h2]; exact hz) (MExec.seq e1 he)).congr
        (hst _) rfl⟩⟩
      · omega
      · have hK9 : K.length = 9 := by omega
        have h8 : K[8]'(by omega) = Symbol.zero := by
          rw [← hz, hlast]; congr 1; omega
        have hd : K.drop 8 = [Symbol.zero] := by
          rw [List.drop_eq_getElem_cons (by omega), h8, List.drop_of_length_le (by omega)]
        rw [← List.take_append_drop 8 K, htake, hd]
    · refine ⟨_, ?_, Or.inr ⟨?_, (exec_ite_is_pos (by rw [h2]; exact hz) (MExec.seq e1 he)).congr
        (hst _) rfl⟩⟩
      · omega
      · intro hKeq
        apply hno
        have hK9 : K.length = 9 := by rw [hKeq]; simp [hscl]
        refine ⟨by omega, ?_⟩
        rw [hKeq, List.take_left' hscl]
  · -- the last key cell is not `zero`: the index is not 0
    have e := exec_skipEntry (τ := τ) (h := vp + V.length + K.length) (i := K.length)
      (v := V.length) h2
      (fun q hq => by
        have := hK.ne_blank hKnb (i := K.length - 1 - q) (by omega)
        rwa [show vp + (V.length : ℤ) + 1 + ((K.length - 1 - q : ℕ) : ℤ) =
          vp + V.length + K.length - q by omega] at this)
      (by rw [← hVe]; congr 1; ring)
      (fun q hq => by
        have := hV.ne_blank hVnb (i := V.length - 1 - q) (by omega)
        rwa [show vp + ((V.length - 1 - q : ℕ) : ℤ) =
          vp + V.length + K.length - K.length - 1 - q by omega] at this)
      (by rw [← hVb]; congr 1; ring)
    refine ⟨_, ?_, Or.inr ⟨?_, (exec_ite_is_neg (by rw [h2]; exact hz) e).congr ?_ rfl⟩⟩
    · omega
    · intro hKeq
      apply hz
      rw [hlast]
      simp [hKeq, hscl]
    · congr 1; ring

/-! ## One iteration of `findDyn` -/

/-- The loop body of `findDyn`. -/
def findDynBody : MStmt :=
  .while (fun s => decide (s.b ≠ bl) && decide (s.b = s.c)) (mv2 1 Rt 2 L) ;;
  .ite (is 1 bl)
    (mv 1 L ;; scanTo 1 L ;; mv 1 L ;;
      regionCmp (mv 1 Rt ;; scanTo 1 Rt ;; mv 1 Rt) (scanTo 1 Rt ;; mv 1 Rt))
    (scanTo 1 L ;; mv 1 Rt ;; skipEntry)

theorem findDyn_eq :
    findDyn = (scanTo 1 Rt ;; mv 1 Rt ;; .while (isnt 2 bl) findDynBody ;; mv 1 L) := rfl

/-- One iteration of `findDyn`: tape 1 on the sign cell of the accumulator digits `l`,
tape 2 on the last cell of the key `K`. If `K = sc ++ l` tape 2 stops on the blank left
of the key, otherwise it moves to the previous entry. Tapes 0 and 1 are unchanged. -/
theorem exec_findDynBody {τ : Tapes} {g vp : ℤ} {sc V K l : List Symbol}
    (hgl : g = -2 - l.length) (h1 : τ.heads 1 = g + 1) (hl : SegL (τ.tapes 1) (-2) l)
    (hlnb : ∀ x ∈ l, x ≠ Symbol.blank) (hl0 : l ≠ []) (hgap : τ.tapes 1 (-1) = .blank)
    (hsc : Seg (τ.tapes 1) (g - 8) sc) (hscl : sc.length = 8)
    (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank) (hg : τ.tapes 1 g = .blank)
    (hg9 : τ.tapes 1 (g - 9) = .blank)
    (hV : Seg (τ.tapes 2) vp V) (hVnb : ∀ x ∈ V, x ≠ Symbol.blank)
    (hVb : τ.tapes 2 (vp - 1) = .blank) (hVe : τ.tapes 2 (vp + V.length) = .blank)
    (hK : Seg (τ.tapes 2) (vp + V.length + 1) K) (hKnb : ∀ x ∈ K, x ≠ Symbol.blank)
    (h2 : τ.heads 2 = vp + V.length + K.length) :
    ∃ t, t ≤ 6 * K.length + 2 * V.length + 70 ∧
      ((K = sc ++ l ∧ MExec findDynBody τ (τ.set 2 (vp + V.length) (τ.tapes 2)) t) ∨
       (K ≠ sc ++ l ∧ MExec findDynBody τ (τ.set 2 (vp - 2) (τ.tapes 2)) t)) := by
  have hll : 1 ≤ l.length := List.length_pos_iff.2 hl0
  have Anb : ∀ i : ℕ, i < l.length → τ.tapes 1 (g + 1 + i) ≠ .blank := fun i hi => by
    have := hl.ne_blank hlnb (i := l.length - 1 - i) (by omega)
    rwa [show (-2 : ℤ) - ((l.length - 1 - i : ℕ) : ℤ) = g + 1 + i by omega] at this
  have Bnb : ∀ i : ℕ, i < K.length → τ.tapes 2 (vp + V.length + K.length - i) ≠ .blank :=
    fun i hi => by
      have := hK.ne_blank hKnb (i := K.length - 1 - i) (by omega)
      rwa [show vp + (V.length : ℤ) + 1 + ((K.length - 1 - i : ℕ) : ℤ) =
        vp + V.length + K.length - i by omega] at this
  obtain ⟨j, hjm, ecmp, hmatch, hstop⟩ := exec_cmpLoop_exists Rt l.length τ (by
    rw [h1, Move.offset_right, ← hgap]; congr 1; rw [hgl]; ring)
  have hm : ∀ i : ℕ, i < j →
      τ.tapes 1 (g + 1 + i) = τ.tapes 2 (vp + V.length + K.length - i) := by
    intro i hi
    have := (hmatch i hi).2
    rw [h1, h2, Move.offset_right] at this
    rwa [show g + 1 + (i : ℤ) * 1 = g + 1 + i by ring] at this
  rw [h1, h2, Move.offset_right, show g + 1 + (j : ℤ) * 1 = g + 1 + j by ring] at hstop
  have hjK : j ≤ K.length := by
    by_contra hc
    have h := hm K.length (by omega)
    rw [show vp + (V.length : ℤ) + K.length - K.length = vp + V.length by ring, hVe] at h
    exact Anb K.length (by omega) h
  obtain ⟨τc, hτc⟩ : ∃ τc : Tapes, τc =
      (τ.set 1 (g + 1 + j) (τ.tapes 1)).set 2 (vp + V.length + K.length - j) (τ.tapes 2) :=
    ⟨_, rfl⟩
  have ecmp' : MExec (.while (fun s => decide (s.b ≠ bl) && decide (s.b = s.c)) (mv2 1 Rt 2 L)) τ
      τc (2 * j + 1) := by
    refine ecmp.congr ?_ rfl
    rw [hτc]
    apply Tapes.ext
    · funext k; fin_cases k <;> simp [h1, h2]; ring
    · funext k; fin_cases k <;> simp
  have hc1 : τc.heads 1 = g + 1 + j := by rw [hτc]; simp
  have hc1f : τc.tapes 1 = τ.tapes 1 := by rw [hτc]; simp
  have hc2 : τc.heads 2 = vp + V.length + K.length - j := by rw [hτc]; simp
  have hc2f : τc.tapes 2 = τ.tapes 2 := by rw [hτc]; simp
  by_cases hb1 : τ.tapes 1 (g + 1 + j) = .blank
  · -- all accumulator digits agree with the end of the key
    have hj : j = l.length := by
      by_contra hc
      exact Anb j (by omega) hb1
    subst hj
    have hs1 : τc.tapes 1 (τc.heads 1) = bl := by rw [hc1, hc1f]; exact hb1
    have e1 := exec_mv' hc1 hc1f L
    have e2 := exec_scanTo_left_at τc 1 (h := g + 1 + l.length + L.offset) (f := τ.tapes 1)
      (j := l.length)
      (fun i hi => by
        have := hl.ne_blank hlnb (i := i) hi
        rwa [show (-2 : ℤ) - i = g + 1 + l.length + L.offset - i by rw [hgl]; simp; ring] at this)
      (by rw [← hg]; congr 1; simp; ring)
    have e3 := exec_mvL_at τc 1 (g + 1 + l.length + L.offset - l.length) (τ.tapes 1)
    obtain ⟨t, ht, hres⟩ := exec_regionCmp Rt
      (τ := τc.set 1 (g + 1 + l.length + L.offset - l.length - 1) (τ.tapes 1)) (g := g) (vp := vp)
      (sc := sc) (V := V) (K := K) (n := K.length - l.length)
      (by simp; ring) (by simpa using hsc) hscl hscnb (by simpa using hg) (by simpa using hg9)
      (by simpa [hc2f] using hV) hVnb (by simpa [hc2f] using hVb) (by simpa [hc2f] using hVe)
      (by simpa [hc2f] using hK) hKnb (by omega) (by simp [hc2]; omega)
    have hst : ∀ p : ℤ, ((τc.set 1 (g + 1 + l.length + L.offset - l.length - 1) (τ.tapes 1)).set 1
        (g + Rt.offset) ((τc.set 1 (g + 1 + l.length + L.offset - l.length - 1)
          (τ.tapes 1)).tapes 1)).set 2 p
        ((τc.set 1 (g + 1 + l.length + L.offset - l.length - 1) (τ.tapes 1)).tapes 2) =
        τ.set 2 p (τ.tapes 2) := by
      intro p
      rw [hτc]
      apply Tapes.ext
      · funext k; fin_cases k <;> simp [h1]
      · funext k; fin_cases k <;> simp
    rcases hres with ⟨hn8, htake, he⟩ | ⟨hno, he⟩
    · refine ⟨_, ?_, Or.inl ⟨?_, (MExec.seq ecmp' (exec_ite_is_pos hs1 (MExec.seq e1
        (MExec.seq e2 (MExec.seq e3 he))))).congr (hst _) rfl⟩⟩
      · omega
      · have hd : K.drop 8 = l := by
          apply List.ext_getElem
          · rw [List.length_drop]; omega
          · intro k hk1 hk2
            rw [List.getElem_drop]
            have e1 := hm (l.length - 1 - k) (by omega)
            rw [show g + 1 + ((l.length - 1 - k : ℕ) : ℤ) = -2 - k by omega, hl k hk2,
              show vp + (V.length : ℤ) + K.length - ((l.length - 1 - k : ℕ) : ℤ) =
                vp + V.length + 1 + ((8 + k : ℕ) : ℤ) by omega, hK (8 + k) (by omega)] at e1
            exact e1.symm
        rw [← List.take_append_drop 8 K, htake, hd]
    · refine ⟨_, ?_, Or.inr ⟨?_, (MExec.seq ecmp' (exec_ite_is_pos hs1 (MExec.seq e1
        (MExec.seq e2 (MExec.seq e3 he))))).congr (hst _) rfl⟩⟩
      · omega
      · intro hKeq
        apply hno
        have hKl : K.length = 8 + l.length := by rw [hKeq]; simp [hscl]
        refine ⟨by omega, ?_⟩
        rw [hKeq, List.take_left' hscl]
  · -- mismatch inside the accumulator digits
    have hne : τ.tapes 1 (g + 1 + j) ≠ τ.tapes 2 (vp + V.length + K.length - j) := by
      rcases hstop with h | h
      · exact absurd h hb1
      · exact h
    have hj : j < l.length := by
      by_contra hc
      have : j = l.length := by omega
      subst this
      apply hb1; rw [← hgap]; congr 1; rw [hgl]; ring
    have hs1 : τc.tapes 1 (τc.heads 1) ≠ bl := by rw [hc1, hc1f]; exact hb1
    have e1 := exec_scanTo_left' (j := j + 1) hc1 hc1f
      (fun i hi => by
        have := Anb (j - i) (by omega)
        rwa [show g + 1 + ((j - i : ℕ) : ℤ) = g + 1 + j - i by omega] at this)
      (by rw [← hg]; congr 1; push_cast; ring)
    have e2 := exec_mvR_at τc 1 (g + 1 + j - ((j + 1 : ℕ) : ℤ)) (τ.tapes 1)
    have hT2 : ∀ (h : ℤ) (f : ℤ → Symbol), (τc.set 1 h f).tapes 2 = τ.tapes 2 :=
      fun h f => by simp [hc2f]
    have e3 := exec_skipEntry (τ := τc.set 1 (g + 1 + j - ((j + 1 : ℕ) : ℤ) + 1) (τ.tapes 1))
      (h := vp + V.length + K.length - j) (i := K.length - j) (v := V.length) (by simp [hc2])
      (fun q hq => by
        have := Bnb (j + q) (by omega)
        rw [hT2]
        rwa [show vp + (V.length : ℤ) + K.length - ((j + q : ℕ) : ℤ) =
          vp + V.length + K.length - j - q by push_cast; ring] at this)
      (by rw [hT2, ← hVe]; congr 1; omega)
      (fun q hq => by
        have := hV.ne_blank hVnb (i := V.length - 1 - q) (by omega)
        rw [hT2]
        rwa [show vp + ((V.length - 1 - q : ℕ) : ℤ) =
          vp + V.length + K.length - j - ((K.length - j : ℕ) : ℤ) - 1 - q by omega] at this)
      (by rw [hT2, ← hVb]; congr 1; omega)
    refine ⟨_, ?_, Or.inr ⟨?_, (MExec.seq ecmp' (exec_ite_is_neg hs1 (MExec.seq e1
      (MExec.seq e2 e3)))).congr ?_ rfl⟩⟩
    · omega
    · intro hKeq
      apply hne
      have hKl : K.length = 8 + l.length := by rw [hKeq]; simp [hscl]
      have e1 := hl (l.length - 1 - j) (by omega)
      have e2 := hK (8 + (l.length - 1 - j)) (by omega)
      have e3 : K[8 + (l.length - 1 - j)]'(by omega) = l[l.length - 1 - j]'(by omega) := by
        simp only [hKeq]
        rw [List.getElem_append_right (by omega)]
        simp [hscl]
      rw [show g + 1 + (j : ℤ) = -2 - ((l.length - 1 - j : ℕ) : ℤ) by omega, e1, ← e3, ← e2]
      congr 1; omega
    · rw [hτc]
      apply Tapes.ext
      · funext k; fin_cases k <;> simp [h1] <;> omega
      · funext k; fin_cases k <;> simp

/-! ## The search loop -/

/-- The search loop over the entries `rl` (newest first). `body` handles one entry: it
stops on the blank left of a key equal to `key`, and otherwise moves tape 2 to the
previous entry, leaving the other tapes (invariant `I`) alone. -/
theorem exec_searchLoop {body : MStmt} {key : List Symbol} (I : Tapes → Prop)
    (hI : ∀ τ h, I τ → I (τ.set 2 h (τ.tapes 2)))
    (hbody : ∀ (τ : Tapes) (vp : ℤ) (V K : List Symbol), I τ → Seg (τ.tapes 2) vp V →
      (∀ x ∈ V, x ≠ Symbol.blank) → τ.tapes 2 (vp - 1) = .blank →
      τ.tapes 2 (vp + V.length) = .blank → Seg (τ.tapes 2) (vp + V.length + 1) K →
      (∀ x ∈ K, x ≠ Symbol.blank) → K ≠ [] → τ.heads 2 = vp + V.length + K.length →
      ∃ t, t ≤ 6 * K.length + 2 * V.length + 70 ∧
        ((K = key ∧ MExec body τ (τ.set 2 (vp + V.length) (τ.tapes 2)) t) ∨
         (K ≠ key ∧ MExec body τ (τ.set 2 (vp - 2) (τ.tapes 2)) t))) :
    ∀ (rl : List Entry) (τ : Tapes), I τ → Seg (τ.tapes 2) 1 (cellsOf rl) →
      τ.tapes 2 0 = .blank → τ.tapes 2 (-1) = .blank →
      τ.heads 2 = (cellsOf rl).length - 1 →
      ∃ h t, Found key rl h ∧ MExec (.while (isnt 2 bl) body) τ (τ.set 2 h (τ.tapes 2)) t ∧
        t ≤ 42 * (cellsOf rl).length + 1 := by
  intro rl
  induction rl with
  | nil =>
    intro τ _ _ _ hneg h2
    have h2' : τ.heads 2 = -1 := by simpa using h2
    refine ⟨-1, 1, Or.inr ⟨by simp, rfl⟩, ?_, by omega⟩
    refine (exec_while_isnt_done (by rw [h2']; exact hneg)).congr ?_ rfl
    exact (Tapes.set_eq_self h2' rfl).symm
  | cons e rl ih =>
    intro τ hIτ hs h0 hneg h2
    rw [cellsOf_cons, seg_append] at hs
    obtain ⟨hsr, hse⟩ := hs
    obtain ⟨hv, hb1, hk, hb2⟩ := hse.entry
    have hbefore := cellsOf_blank_end hsr h0
    have hlen : (cellsOf (e :: rl)).length =
        (cellsOf rl).length + ((canon e.val).length + (canon e.idx).length + 10) := by
      rw [cellsOf_cons, List.length_append, encodeEntry_length]
    have hKl := keyOf_length e
    have h2' : τ.heads 2 = 1 + (cellsOf rl).length + (canon e.val).length + (keyOf e).length := by
      rw [h2, hlen, hKl]; push_cast; ring
    have hcur : τ.tapes 2 (τ.heads 2) ≠ .blank := by
      have := hk.ne_blank (keyOf_no_blank e) (i := (keyOf e).length - 1) (by rw [hKl]; omega)
      rwa [show (1 : ℤ) + (cellsOf rl).length + (canon e.val).length + 1 +
        (((keyOf e).length - 1 : ℕ) : ℤ) = τ.heads 2 by rw [h2']; omega] at this
    obtain ⟨t, ht, hres⟩ := hbody τ (1 + (cellsOf rl).length) (canon e.val) (keyOf e) hIτ hv
      (canon_no_blank _) (by rw [← hbefore]; congr 1; ring) hb1 hk (keyOf_no_blank e)
      (keyOf_ne_nil e) h2'
    rcases hres with ⟨hkey, he⟩ | ⟨hkey, he⟩
    · refine ⟨_, _, Or.inl ⟨[], e, rl, rfl, hkey, by simp, rfl⟩,
        (exec_while_isnt_step hcur he (exec_while_isnt_done (by simpa using hb1))).congr ?_ rfl, ?_⟩
      · congr 1; ring
      · rw [hlen]; omega
    · obtain ⟨h', t', hfound, he', ht'⟩ := ih (τ.set 2 (1 + (cellsOf rl).length - 2) (τ.tapes 2))
        (hI _ _ hIτ) (by simpa using hsr) (by simpa using h0) (by simpa using hneg)
        (by simp; ring)
      refine ⟨h', _, ?_, (exec_while_isnt_step hcur he he').congr (by simp) rfl, ?_⟩
      · rcases hfound with ⟨newer, e', older, hrl, hk', hnew, hh⟩ | ⟨hall, hh⟩
        · refine Or.inl ⟨e :: newer, e', older, by rw [hrl]; rfl, hk', ?_, hh⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hkey
          · exact hnew x hx
        · refine Or.inr ⟨?_, hh⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hkey
          · exact hall x hx
      · rw [hlen]; omega

/-- `findStatic`: tape 1 on the leftmost scratch cell (scratch `sc`, gap cell `g`),
tape 2 on the last key cell of the newest entry of `rl`. Tape 1 ends on the gap,
tape 2 where `Found (sc ++ [zero]) rl` says. -/
theorem exec_findStatic {τ : Tapes} {g : ℤ} {sc : List Symbol} {rl : List Entry}
    (h1 : τ.heads 1 = g - 8) (hsc : Seg (τ.tapes 1) (g - 8) sc) (hscl : sc.length = 8)
    (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank) (hg : τ.tapes 1 g = .blank)
    (hg9 : τ.tapes 1 (g - 9) = .blank) (hs : Seg (τ.tapes 2) 1 (cellsOf rl))
    (h0 : τ.tapes 2 0 = .blank) (hneg : τ.tapes 2 (-1) = .blank)
    (h2 : τ.heads 2 = (cellsOf rl).length - 1) :
    ∃ h t, Found (sc ++ [Symbol.zero]) rl h ∧
      MExec findStatic τ ((τ.set 1 g (τ.tapes 1)).set 2 h (τ.tapes 2)) t ∧
      t ≤ 42 * (cellsOf rl).length + 30 := by
  have e1 := exec_scanTo_right' (j := 8) h1 rfl
    (fun i hi => hsc.ne_blank hscnb (i := i) (by omega))
    (by rw [← hg]; congr 1; push_cast; ring)
  have e2 := exec_mvL_at τ 1 (g - 8 + ((8 : ℕ) : ℤ)) (τ.tapes 1)
  obtain ⟨h, t, hfound, e3, ht⟩ := exec_searchLoop (body := findStaticBody)
    (key := sc ++ [Symbol.zero]) (fun τ' => τ'.heads 1 = g - 1 ∧ τ'.tapes 1 = τ.tapes 1)
    (fun τ' h hI => by simpa using hI)
    (fun τ' vp V K hI hV hVnb hVb hVe hK hKnb hK0 h2' =>
      exec_findStaticBody hI.1 (by rw [hI.2]; exact hsc) hscl hscnb (by rw [hI.2]; exact hg)
        (by rw [hI.2]; exact hg9) hV hVnb hVb hVe hK hKnb hK0 h2')
    rl (τ.set 1 (g - 8 + ((8 : ℕ) : ℤ) - 1) (τ.tapes 1)) (by simp)
    (by simpa using hs) (by simpa using h0) (by simpa using hneg) (by simpa using h2)
  have e4 := exec_mv ((τ.set 1 (g - 8 + ((8 : ℕ) : ℤ) - 1) (τ.tapes 1)).set 2 h
    ((τ.set 1 (g - 8 + ((8 : ℕ) : ℤ) - 1) (τ.tapes 1)).tapes 2)) 1 Rt
  refine ⟨h, _, hfound, (MExec.seq e1 (MExec.seq e2 (MExec.seq e3 e4))).congr ?_ rfl, by omega⟩
  apply Tapes.ext
  · funext k; fin_cases k <;> simp
  · funext k; fin_cases k <;> simp

/-- `findDyn`: as `findStatic`, but the index sought is the accumulator's digit list `l`. -/
theorem exec_findDyn {τ : Tapes} {g : ℤ} {sc l : List Symbol} {rl : List Entry}
    (hgl : g = -2 - l.length) (h1 : τ.heads 1 = g - 8) (hl : SegL (τ.tapes 1) (-2) l)
    (hlnb : ∀ x ∈ l, x ≠ Symbol.blank) (hl0 : l ≠ []) (hgap : τ.tapes 1 (-1) = .blank)
    (hsc : Seg (τ.tapes 1) (g - 8) sc) (hscl : sc.length = 8)
    (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank) (hg : τ.tapes 1 g = .blank)
    (hg9 : τ.tapes 1 (g - 9) = .blank) (hs : Seg (τ.tapes 2) 1 (cellsOf rl))
    (h0 : τ.tapes 2 0 = .blank) (hneg : τ.tapes 2 (-1) = .blank)
    (h2 : τ.heads 2 = (cellsOf rl).length - 1) :
    ∃ h t, Found (sc ++ l) rl h ∧
      MExec findDyn τ ((τ.set 1 g (τ.tapes 1)).set 2 h (τ.tapes 2)) t ∧
      t ≤ 42 * (cellsOf rl).length + 30 := by
  have e1 := exec_scanTo_right' (j := 8) h1 rfl
    (fun i hi => hsc.ne_blank hscnb (i := i) (by omega))
    (by rw [← hg]; congr 1; push_cast; ring)
  have e2 := exec_mvR_at τ 1 (g - 8 + ((8 : ℕ) : ℤ)) (τ.tapes 1)
  obtain ⟨h, t, hfound, e3, ht⟩ := exec_searchLoop (body := findDynBody)
    (key := sc ++ l) (fun τ' => τ'.heads 1 = g + 1 ∧ τ'.tapes 1 = τ.tapes 1)
    (fun τ' h hI => by simpa using hI)
    (fun τ' vp V K hI hV hVnb hVb hVe hK hKnb hK0 h2' =>
      exec_findDynBody hgl hI.1 (by rw [hI.2]; exact hl) hlnb hl0 (by rw [hI.2]; exact hgap)
        (by rw [hI.2]; exact hsc) hscl hscnb (by rw [hI.2]; exact hg)
        (by rw [hI.2]; exact hg9) hV hVnb hVb hVe hK hKnb h2')
    rl (τ.set 1 (g - 8 + ((8 : ℕ) : ℤ) + 1) (τ.tapes 1)) (by simp)
    (by simpa using hs) (by simpa using h0) (by simpa using hneg) (by simpa using h2)
  have e4 := exec_mv ((τ.set 1 (g - 8 + ((8 : ℕ) : ℤ) + 1) (τ.tapes 1)).set 2 h
    ((τ.set 1 (g - 8 + ((8 : ℕ) : ℤ) + 1) (τ.tapes 1)).tapes 2)) 1 L
  refine ⟨h, _, hfound, (MExec.seq e1 (MExec.seq e2 (MExec.seq e3 e4))).congr ?_ rfl, by omega⟩
  apply Tapes.ext
  · funext k; fin_cases k <;> simp
  · funext k; fin_cases k <;> simp

end Mc

end HermiteSVP.Candidate
