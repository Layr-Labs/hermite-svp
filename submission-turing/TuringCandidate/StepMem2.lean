import TuringCandidate.StepMem1

/-!
# Memory opcodes, part 2: the routines

Tape 1: `loadRegion`, `zeroRegion`, `eraseScratch`, `copyValue`, `appendAcc`.
Tape 2: `skipEntry`, `seekEnd`, `afterFind`.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

namespace Mc

/-! ## Tape 1: the scratch copy of a region code -/

/-- The two cells written by one step of `loadRegion`. -/
def scr2 (f : ℤ → Symbol) (h : ℤ) (x : Symbol) : ℤ → Symbol :=
  Function.update (Function.update f (h - 1) (pairLo x)) (h - 2) (pairHi x)

/-- One step of `loadRegion`: consume one argument symbol, write its two-bit code. -/
def loadStep : MStmt :=
  mv 1 L ;; (.act fun s => ((Act.noop s).setW 1 (pairLo s.a)).setM 1 L) ;;
    (.act fun s => ((Act.noop s).setW 1 (pairHi s.a)).setM 0 Rt)

theorem loadRegion_eq : loadRegion = (scanTo 1 L ;; seqN 4 loadStep) := rfl

theorem scr2_eq (f : ℤ → Symbol) (h : ℤ) (x : Symbol) :
    scr2 f h x = putSeg f (h - 2) [pairHi x, pairLo x] := by
  unfold scr2
  rw [putSeg_cons, putSeg_cons, putSeg_nil, show h - 2 + 1 = h - 1 by ring]
  exact Function.update_comm (by omega) _ _ _

/-- Two adjacent blocks written right block first. -/
theorem putSeg_prepend {f : ℤ → Symbol} {a b : ℤ} {l₁ l₂ : List Symbol} (hb : b = a + l₁.length) :
    putSeg (putSeg f b l₂) a l₁ = putSeg f a (l₁ ++ l₂) := by
  subst hb
  rw [putSeg_append]
  funext p
  unfold putSeg
  split_ifs <;> first | rfl | omega

theorem scr2_four (f : ℤ → Symbol) {a g g1 g2 g3 : ℤ} (x3 x2 x1 x0 : Symbol) (h1 : g1 = g - 2)
    (h2 : g2 = g - 4) (h3 : g3 = g - 6) (ha : a = g - 8) :
    scr2 (scr2 (scr2 (scr2 f g x3) g1 x2) g2 x1) g3 x0 =
      putSeg f a
        [pairHi x0, pairLo x0, pairHi x1, pairLo x1, pairHi x2, pairLo x2, pairHi x3, pairLo x3] := by
  subst h1; subst h2; subst h3; subst ha
  rw [scr2_eq, scr2_eq, scr2_eq, scr2_eq]
  have e1 : putSeg (putSeg f (g - 2) [pairHi x3, pairLo x3]) (g - 2 - 2) [pairHi x2, pairLo x2] =
      putSeg f (g - 2 - 2) [pairHi x2, pairLo x2, pairHi x3, pairLo x3] :=
    putSeg_prepend (by simp)
  have e2 : putSeg (putSeg f (g - 2 - 2) [pairHi x2, pairLo x2, pairHi x3, pairLo x3]) (g - 4 - 2)
      [pairHi x1, pairLo x1] =
      putSeg f (g - 4 - 2) [pairHi x1, pairLo x1, pairHi x2, pairLo x2, pairHi x3, pairLo x3] :=
    putSeg_prepend (by simp; ring)
  have e3 : putSeg (putSeg f (g - 4 - 2)
      [pairHi x1, pairLo x1, pairHi x2, pairLo x2, pairHi x3, pairLo x3]) (g - 6 - 2)
      [pairHi x0, pairLo x0] =
      putSeg f (g - 6 - 2)
        [pairHi x0, pairLo x0, pairHi x1, pairLo x1, pairHi x2, pairLo x2, pairHi x3, pairLo x3] :=
    putSeg_prepend (by simp; ring)
  rw [e1, e2, e3]
  congr 1; ring

theorem exec_loadStep {τ : Tapes} {h : ℤ} {f : ℤ → Symbol} {x : Symbol} (hh : τ.heads 1 = h)
    (hf : τ.tapes 1 = f) (hx : τ.tapes 0 (τ.heads 0) = x) :
    MExec loadStep τ ((τ.moveBy 0 1).set 1 (h - 2) (scr2 f h x)) 3 := by
  subst hh; subst hf; subst hx
  have e1 := exec_mv τ 1 L
  have e2 := (MExec.act (fun s => ((Act.noop s).setW 1 (pairLo s.a)).setM 1 L)
    (τ.moveBy 1 L.offset)).congr (Tapes.apply_wrmv _ 1 _ L) rfl
  have e3 := (MExec.act (fun s => ((Act.noop s).setW 1 (pairHi s.a)).setM 0 Rt)
    (((τ.moveBy 1 L.offset).write 1 (pairLo (τ.moveBy 1 L.offset).scan.a)).moveBy 1
      L.offset)).congr (Tapes.apply_wr1_mv0 _ _) rfl
  refine (MExec.seq e1 (MExec.seq e2 e3)).congr ?_ rfl
  apply Tapes.ext
  · funext k; fin_cases k <;> simp; ring
  · funext k; fin_cases k <;> simp [scr2, sub_eq_add_neg, add_assoc]

theorem exec_loadStep_at (τ : Tapes) (h : ℤ) (f : ℤ → Symbol) {x : Symbol}
    (hx : τ.tapes 0 (τ.heads 0) = x) :
    MExec loadStep (τ.set 1 h f) ((τ.moveBy 0 1).set 1 (h - 2) (scr2 f h x)) 3 := by
  refine (exec_loadStep (τ := τ.set 1 h f) (h := h) (f := f) (x := x) (by simp) (by simp)
    (by simpa using hx)).congr ?_ rfl
  apply Tapes.ext
  · funext k; fin_cases k <;> simp
  · funext k; fin_cases k <;> simp

/-- `loadRegion`: tape 0 passes the four argument symbols `x3 x2 x1 x0`; their two-bit
codes are written as an eight-cell scratch block left of the accumulator, separated
from it by one blank. Tape 1 ends on the leftmost scratch cell. -/
theorem exec_loadRegion {τ : Tapes} {l : List Symbol} {x3 x2 x1 x0 : Symbol}
    (hh : τ.heads 1 = -2) (ha : AccLay (τ.tapes 1) l)
    (h3 : τ.tapes 0 (τ.heads 0) = x3) (h2 : τ.tapes 0 (τ.heads 0 + 1) = x2)
    (h1 : τ.tapes 0 (τ.heads 0 + 2) = x1) (h0 : τ.tapes 0 (τ.heads 0 + 3) = x0) :
    MExec loadRegion τ ((τ.moveBy 0 4).set 1 (-10 - l.length)
      (putSeg (τ.tapes 1) (-10 - l.length)
        [pairHi x0, pairLo x0, pairHi x1, pairLo x1, pairHi x2, pairLo x2, pairHi x3, pairLo x3]))
      (2 * l.length + 13) := by
  have e0 := exec_scanTo_left' (j := l.length) hh rfl (fun i hi => ha.cell_ne_blank hi)
    ha.left_blank
  rw [loadRegion_eq]
  refine (MExec.seq e0 (MExec.seq (exec_loadStep_at τ _ _ h3)
    (MExec.seq (exec_loadStep_at _ _ _ (x := x2) ?_)
      (MExec.seq (exec_loadStep_at _ _ _ (x := x1) ?_)
        (exec_loadStep_at _ _ _ (x := x0) ?_))))).congr ?_ (by omega)
  · simpa using h2
  · simpa using h1
  · simpa using h0
  · simp only [Tapes.moveBy_moveBy]
    congr 1
    · ring
    · exact scr2_four _ _ _ _ _ (by ring) (by ring) (by ring) (by ring)

/-- `n + 1` copies of `x` written leftwards. -/
theorem exec_fillLeft (x : Symbol) (τ : Tapes) :
    ∀ (n : ℕ) (h : ℤ) (f : ℤ → Symbol),
      MExec (seqN (n + 1) (wrmv 1 x L)) (τ.set 1 h f)
        (τ.set 1 (h - (n + 1)) (putSeg f (h - n) (List.replicate (n + 1) x))) (n + 1)
  | 0, h, f => by
    refine (exec_wrmvL_at τ 1 h f x).congr ?_ rfl
    congr 1; simp [putSeg_cons]
  | n + 1, h, f => by
    have e1 := exec_wrmvL_at τ 1 h f x
    have ih := exec_fillLeft x τ n (h - 1) (Function.update f h x)
    refine (MExec.seq e1 ih).congr ?_ (by omega)
    congr 1
    · push_cast; ring
    · have hu : Function.update f h x = putSeg f h [x] := by simp [putSeg_cons]
      rw [hu, putSeg_prepend (by simp; ring), ← List.replicate_succ']
      congr 1; push_cast; ring

/-- Eight `zero`s written leftwards. -/
theorem exec_zeroFill (τ : Tapes) (h : ℤ) (f : ℤ → Symbol) :
    MExec (seqN 8 (wrmv 1 z L)) (τ.set 1 h f)
      (τ.set 1 (h - 8) (putSeg f (h - 7) (regionBits 0))) 8 := by
  refine (exec_fillLeft z τ 7 h f).congr ?_ rfl
  rw [regionBits_zero]
  congr 1

/-- `zeroRegion`: the scratch code of region 0, without touching tape 0. -/
theorem exec_zeroRegion {τ : Tapes} {l : List Symbol} (hh : τ.heads 1 = -2)
    (ha : AccLay (τ.tapes 1) l) :
    MExec zeroRegion τ (τ.set 1 (-10 - l.length)
      (putSeg (τ.tapes 1) (-10 - l.length) (regionBits 0))) (2 * l.length + 11) := by
  have e0 := exec_scanTo_left' (j := l.length) hh rfl (fun i hi => ha.cell_ne_blank hi)
    ha.left_blank
  have e1 := exec_mvL_at τ 1 (-2 - (l.length : ℤ)) (τ.tapes 1)
  have e2 := exec_zeroFill τ (-2 - (l.length : ℤ) - 1) (τ.tapes 1)
  have e3 := exec_mvR_at τ 1 (-2 - (l.length : ℤ) - 1 - 8)
    (putSeg (τ.tapes 1) (-2 - (l.length : ℤ) - 1 - 7) (regionBits 0))
  refine (MExec.seq e0 (MExec.seq e1 (MExec.seq e2 e3))).congr ?_ (by omega)
  rw [show (-2 - (l.length : ℤ) - 1 - 7) = -10 - (l.length : ℤ) by ring]
  congr 1; ring

/-- `eraseScratch`: from the blank between scratch and accumulator; tape 1 is restored
to its content `f` before the scratch was written, with the head on cell -2. -/
theorem exec_eraseScratch {τ : Tapes} {f : ℤ → Symbol} {l sc : List Symbol}
    (hh : τ.heads 1 = -2 - l.length) (hf : τ.tapes 1 = putSeg f (-10 - l.length) sc)
    (ha : AccLay f l) (hl : l ≠ []) (hgap : f (-1) = .blank) (hsc : sc.length = 8)
    (hscnb : ∀ x ∈ sc, x ≠ Symbol.blank) :
    MExec eraseScratch τ (τ.set 1 (-2) f) (2 * l.length + 40) := by
  have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
  have hseg := putSeg_seg f (-10 - (l.length : ℤ)) sc
  have e1 := exec_mv' hh hf L
  have e2 := exec_trimHome (τ := τ.set 1 (-2 - (l.length : ℤ) + L.offset)
      (putSeg f (-10 - (l.length : ℤ)) sc))
    (h := -3 - (l.length : ℤ)) (f := putSeg f (-10 - (l.length : ℤ)) sc) (j := 8) (g := 1)
    (r := l.length) (by simp; ring) (by simp)
    (fun i hi => by
      have := hseg.ne_blank hscnb (i := 7 - i) (by omega)
      rwa [show (-10 - (l.length : ℤ)) + ((7 - i : ℕ) : ℤ) = -3 - (l.length : ℤ) - i by omega]
        at this)
    (by
      rw [putSeg_of_lt (by push_cast; omega)]
      exact ha.accEnd _ (by push_cast; omega))
    (fun i hi => by
      have : i = 0 := by omega
      subst this
      rw [putSeg_of_ge (by rw [hsc]; push_cast; omega)]
      have := ha.left_blank
      rwa [show (-3 - (l.length : ℤ) + 1 + ((0 : ℕ) : ℤ)) = -2 - (l.length : ℤ) by
        push_cast; ring])
    (fun i hi => by
      rw [putSeg_of_ge (by rw [hsc]; push_cast; omega)]
      have := ha.cell_ne_blank (i := l.length - 1 - i) (by omega)
      rwa [show (-3 - (l.length : ℤ) + 1 + ((1 : ℕ) : ℤ) + (i : ℤ)) =
        -2 - ((l.length - 1 - i : ℕ) : ℤ) by omega])
    (by omega)
    (by
      rw [putSeg_of_ge (by rw [hsc]; push_cast; omega)]
      rw [show (-3 - (l.length : ℤ) + 1 + ((1 : ℕ) : ℤ) + (l.length : ℤ)) = -1 by
        push_cast; ring]
      exact hgap)
  refine (MExec.seq e1 e2).congr ?_ (by omega)
  rw [Tapes.set_set]
  congr 1
  · push_cast; ring
  · funext p
    by_cases hp : -3 - (l.length : ℤ) - ((8 : ℕ) : ℤ) < p ∧ p ≤ -3 - (l.length : ℤ)
    · rw [blankIoc_of_mem hp.1 hp.2]
      exact (ha.accEnd p (by omega)).symm
    · by_cases hp' : p ≤ -3 - (l.length : ℤ) - ((8 : ℕ) : ℤ)
      · rw [blankIoc_of_le hp', putSeg_of_lt (by push_cast at hp'; omega)]
      · rw [blankIoc_of_gt (by omega), putSeg_of_ge (by rw [hsc]; push_cast; omega)]

/-! ## Tape 1 ↔ tape 2 transfers -/

/-- `copyValue`: the accumulator is replaced by the digit list `V` under tape 2. -/
theorem exec_copyValue {τ : Tapes} {l V : List Symbol} {vp : ℤ} (hh1 : τ.heads 1 = -2)
    (ha : AccLay (τ.tapes 1) l) (hgap : τ.tapes 1 (-1) = .blank) (hh2 : τ.heads 2 = vp)
    (hV : Seg (τ.tapes 2) vp V) (hVnb : ∀ x ∈ V, x ≠ Symbol.blank) (hV0 : V ≠ [])
    (hVe : τ.tapes 2 (vp + V.length) = .blank) :
    ∃ f', MExec copyValue τ ((τ.set 1 (-2) f').set 2 (vp + V.length) (τ.tapes 2))
        (4 * V.length + 4 * (l.length - V.length) + 6) ∧
      AccLay f' V ∧ ∀ p, -1 ≤ p → f' p = τ.tapes 1 p := by
  have hlen : 1 ≤ V.length := List.length_pos_iff.2 hV0
  have hsl := putSegL_segL (τ.tapes 1) (-2) V
  have e1 := exec_copy21_RL hh1 hh2 hV hVnb hVe
  have e2 := exec_trimHome
    (τ := (τ.set 1 (-2 - (V.length : ℤ)) (putSegL (τ.tapes 1) (-2) V)).set 2 (vp + V.length)
      (τ.tapes 2))
    (h := -2 - (V.length : ℤ)) (f := putSegL (τ.tapes 1) (-2) V) (j := l.length - V.length)
    (g := 0) (r := V.length) (by simp) (by simp)
    (fun i hi => by
      rw [putSegL_of_le (by omega)]
      have := ha.cell_ne_blank (i := V.length + i) (by omega)
      rwa [show (-2 : ℤ) - ((V.length + i : ℕ) : ℤ) = -2 - (V.length : ℤ) - i by
        push_cast; ring] at this)
    (by
      rw [putSegL_of_le (by omega)]
      exact ha.accEnd _ (by omega))
    (fun i hi => absurd hi (by omega))
    (fun i hi => by
      have := hsl.ne_blank hVnb (i := V.length - 1 - i) (by omega)
      rwa [show (-2 : ℤ) - ((V.length - 1 - i : ℕ) : ℤ) =
        -2 - (V.length : ℤ) + 1 + ((0 : ℕ) : ℤ) + i by omega] at this)
    (by omega)
    (by
      rw [putSegL_of_gt (by push_cast; omega)]
      rw [show (-2 - (V.length : ℤ) + 1 + ((0 : ℕ) : ℤ) + (V.length : ℤ)) = -1 by
        push_cast; ring]
      exact hgap)
  refine ⟨blankIoc (putSegL (τ.tapes 1) (-2) V)
    (-2 - (V.length : ℤ) - ((l.length - V.length : ℕ) : ℤ)) (-2 - (V.length : ℤ)),
    (MExec.seq e1 e2).congr ?_ (by omega), ?_, ?_⟩
  · rw [Tapes.set_2_1, Tapes.set_set]
    congr 2; push_cast; ring
  · refine ⟨fun i hi => ?_, fun p hp => ?_, hVnb⟩
    · rw [blankIoc_of_gt (by omega)]; exact hsl i hi
    · by_cases hp' : -2 - (V.length : ℤ) - ((l.length - V.length : ℕ) : ℤ) < p
      · exact blankIoc_of_mem hp' (by omega)
      · rw [blankIoc_of_le (by omega), putSegL_of_le (by omega)]
        exact ha.accEnd p (by omega)
  · intro p hp
    rw [blankIoc_of_gt (by omega), putSegL_of_gt (by omega)]

/-- `appendAcc`: the accumulator digits are written on tape 2 from its head on;
tape 1 is unchanged. -/
theorem exec_appendAcc {τ : Tapes} {l : List Symbol} {h2 : ℤ} (hh1 : τ.heads 1 = -2)
    (ha : AccLay (τ.tapes 1) l) (hl : l ≠ []) (hgap : τ.tapes 1 (-1) = .blank)
    (hh2 : τ.heads 2 = h2) :
    MExec appendAcc τ (τ.set 2 (h2 + l.length) (putSeg (τ.tapes 2) h2 l)) (4 * l.length + 4) := by
  have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
  have e1 := exec_copy12_LR hh1 hh2 ha.acc ha.nb ha.left_blank
  have e2 := exec_mv ((τ.set 1 (-2 - (l.length : ℤ)) (τ.tapes 1)).set 2 (h2 + l.length)
    (putSeg (τ.tapes 2) h2 l)) 1 Rt
  have e3 := exec_homeA_acc (τ := (((τ.set 1 (-2 - (l.length : ℤ)) (τ.tapes 1)).set 2
      (h2 + l.length) (putSeg (τ.tapes 2) h2 l)).moveBy 1 Rt.offset)) (l := l) (i := l.length - 1)
    (by simp; omega) (by simpa using ha) (by simpa using hgap) (by omega)
  refine (MExec.seq e1 (MExec.seq e2 e3)).congr ?_ (by omega)
  apply Tapes.ext
  · funext k; fin_cases k <;> simp [hh1]
  · funext k; fin_cases k <;> simp

/-! ## Tape 2: walking over entries -/

/-- `skipEntry`: from `i` cells into a key (counted from the blank on its left) over
that key and the `v`-cell value before it, to the cell left of the blank before the value. -/
theorem exec_skipEntry {τ : Tapes} {h : ℤ} {i v : ℕ} (hh : τ.heads 2 = h)
    (h1 : ∀ n : ℕ, n < i → τ.tapes 2 (h - n) ≠ .blank) (h2 : τ.tapes 2 (h - i) = .blank)
    (h3 : ∀ n : ℕ, n < v → τ.tapes 2 (h - i - 1 - n) ≠ .blank)
    (h4 : τ.tapes 2 (h - i - 1 - v) = .blank) :
    MExec skipEntry τ (τ.set 2 (h - i - v - 2) (τ.tapes 2)) (2 * i + 2 * v + 4) := by
  have e1 := exec_scanTo_left' (j := i) hh rfl h1 h2
  have e2 := exec_mvL_at τ 2 (h - i) (τ.tapes 2)
  have e3 := exec_scanTo_left_at τ 2 (h := h - i - 1) (f := τ.tapes 2) (j := v) h3 h4
  have e4 := exec_mvL_at τ 2 (h - i - 1 - v) (τ.tapes 2)
  refine (MExec.seq e1 (MExec.seq e2 (MExec.seq e3 e4))).congr ?_ (by omega)
  congr 1; ring

/-- The loop of `seekEnd`: from the first cell of a field to the first blank after `l`. -/
theorem exec_seekLoop {f : ℤ → Symbol} {a : ℤ} {l : List Symbol} (hs : Seg f a l) (hnbb : NoBB l)
    (hlast : ∀ h : l ≠ [], l.getLast h = .blank) (hend : f (a + l.length) = .blank) :
    ∀ (n i : ℕ) (τ : Tapes), l.length - i ≤ n → i ≤ l.length →
      (∀ h : i < l.length, l[i] ≠ Symbol.blank) → τ.tapes 2 = f → τ.heads 2 = a + i →
      ∃ t, MExec (.while (isnt 2 bl) (scanTo 2 Rt ;; mv 2 Rt)) τ (τ.set 2 (a + l.length) f) t ∧
        t ≤ 3 * (l.length - i) + 1 := by
  classical
  intro n
  induction n with
  | zero =>
    intro i τ hn hi _ hf hh
    have hil : i = l.length := by omega
    subst hil
    refine ⟨1, (exec_while_isnt_done (by rw [hh, hf]; exact hend)).congr ?_ rfl, by omega⟩
    exact (Tapes.set_eq_self hh hf).symm
  | succ n ih =>
    intro i τ hn hi hnb hf hh
    by_cases hil : i = l.length
    · subst hil
      refine ⟨1, (exec_while_isnt_done (by rw [hh, hf]; exact hend)).congr ?_ rfl, by omega⟩
      exact (Tapes.set_eq_self hh hf).symm
    · have hil' : i < l.length := by omega
      have hne : l ≠ [] := by rintro rfl; simp at hil'
      have hex : ∃ d : ℕ, f (a + i + d) = .blank := by
        refine ⟨l.length - 1 - i, ?_⟩
        have h1 := hs (l.length - 1) (by omega)
        have h2 := hlast hne
        rw [List.getLast_eq_getElem] at h2
        rw [← h2, ← h1]; congr 1; omega
      have hd := Nat.find_spec hex
      have hdmin : ∀ q : ℕ, q < Nat.find hex → f (a + i + q) ≠ .blank :=
        fun q hq => Nat.find_min hex hq
      have hdle : Nat.find hex ≤ l.length - 1 - i := Nat.find_min' hex (by
        have h1 := hs (l.length - 1) (by omega)
        have h2 := hlast hne
        rw [List.getLast_eq_getElem] at h2
        rw [← h2, ← h1]; congr 1; omega)
      generalize Nat.find hex = d at hd hdmin hdle
      have e1 := exec_scanTo_right' (j := d) hh hf hdmin hd
      have e2 := exec_mvR_at τ 2 (a + i + d) f
      have hbd : l[i + d]'(by omega) = Symbol.blank := by
        have := hs (i + d) (by omega)
        rw [← this, ← hd]; congr 1; push_cast; ring
      obtain ⟨t, e3, ht⟩ := ih (i + d + 1) (τ.set 2 (a + i + d + 1) f) (by omega) (by omega)
        (fun h hb => hnbb (i + d) (by omega) ⟨hbd, hb⟩) (by simp) (by simp; ring)
      rw [Tapes.set_set] at e3
      have h0 : τ.tapes 2 (τ.heads 2) ≠ .blank := by
        rw [hh, hf, hs i hil']; exact hnb hil'
      exact ⟨_, exec_while_isnt_step h0 (MExec.seq e1 e2) e3, by omega⟩

/-- `seekEnd`, from a blank cell inside the run `l` (or just before it): the head goes
to the first blank after `l`. `l` has no two adjacent blanks, ends with a blank and is
followed by a blank. -/
theorem exec_seekEnd {τ : Tapes} {a h : ℤ} {l : List Symbol} (hs : Seg (τ.tapes 2) a l)
    (hnbb : NoBB l) (hlast : ∀ h : l ≠ [], l.getLast h = .blank)
    (hend : τ.tapes 2 (a + l.length) = .blank)
    (hl0 : ∀ h : 0 < l.length, l[0] ≠ Symbol.blank) (hh : τ.heads 2 = h)
    (hb : τ.tapes 2 h = .blank) (h1 : a - 1 ≤ h) (h2 : h < a + l.length) :
    ∃ t, MExec seekEnd τ (τ.set 2 (a + l.length) (τ.tapes 2)) t ∧
      t ≤ 3 * (a + l.length - h).toNat + 3 := by
  have e1 := exec_scanTo_right' (j := 0) hh rfl (fun i hi => absurd hi (by omega))
    (by simpa using hb)
  have e2 := exec_mvR_at τ 2 (h + ((0 : ℕ) : ℤ)) (τ.tapes 2)
  obtain ⟨t, e3, ht⟩ := exec_seekLoop hs hnbb hlast hend (l.length - (h + 1 - a).toNat)
    (h + 1 - a).toNat (τ.set 2 (h + ((0 : ℕ) : ℤ) + 1) (τ.tapes 2)) le_rfl (by omega)
    (fun hi => by
      by_cases h0 : h = a - 1
      · have : (h + 1 - a).toNat = 0 := by omega
        simp only [this]
        exact hl0 (by omega)
      · intro hbl
        have hi1 : (h + 1 - a).toNat - 1 + 1 < l.length := by omega
        refine hnbb ((h + 1 - a).toNat - 1) hi1 ⟨?_, ?_⟩
        · have := hs ((h + 1 - a).toNat - 1) (by omega)
          rw [← this, ← hb]; congr 1; omega
        · rw [← hbl]; congr 1; omega)
    (by simp) (by simp; omega)
  rw [Tapes.set_set] at e3
  exact ⟨_, MExec.seq e1 (MExec.seq e2 e3), by omega⟩

/-- `afterFind` after a hit: tape 2 is on the blank between the value `V` (stored from
`vp`) and its key; `found` runs with tape 2 on the first value cell. -/
theorem exec_afterFind_hit {found missing : MStmt} {τ τ' : Tapes} {t : ℕ} {vp : ℤ}
    {V : List Symbol} (hV : Seg (τ.tapes 2) vp V) (hVnb : ∀ x ∈ V, x ≠ Symbol.blank)
    (hV0 : V ≠ []) (hVb : τ.tapes 2 (vp - 1) = .blank)
    (hk : τ.tapes 2 (vp + V.length + 1) ≠ .blank) (h2 : τ.heads 2 = vp + V.length)
    (hf : MExec found (τ.set 2 vp (τ.tapes 2)) τ' t) :
    MExec (afterFind found missing) τ τ' (t + 2 * V.length + 6) := by
  have hlen : 1 ≤ V.length := List.length_pos_iff.2 hV0
  have e1 := exec_mv' h2 rfl Rt
  have e2 := exec_mvL_at τ 2 (vp + V.length + Rt.offset) (τ.tapes 2)
  have e3 := exec_mvL_at τ 2 (vp + V.length + Rt.offset - 1) (τ.tapes 2)
  have e4 := exec_scanTo_left_at τ 2 (h := vp + V.length + Rt.offset - 1 - 1) (f := τ.tapes 2)
    (j := V.length)
    (fun i hi => by
      have := hV.ne_blank hVnb (i := V.length - 1 - i) (by omega)
      rwa [show vp + ((V.length - 1 - i : ℕ) : ℤ) = vp + V.length + Rt.offset - 1 - 1 - i by
        simp; omega] at this)
    (by rw [← hVb]; congr 1; simp; ring)
  have e5 := exec_mvR_at τ 2 (vp + V.length + Rt.offset - 1 - 1 - V.length) (τ.tapes 2)
  rw [show vp + (V.length : ℤ) + Rt.offset - 1 - 1 - V.length + 1 = vp by simp; ring] at e5
  have e := MExec.seq e1 (exec_ite_is_neg_at (a := missing) (x := bl) (by simpa using hk)
    (MExec.seq e2 (MExec.seq e3 (MExec.seq e4 (MExec.seq e5 hf)))))
  exact e.congr rfl (by omega)

/-- `afterFind` after a miss: tape 2 is on cell -1; `missing` runs with tape 2 on cell 0. -/
theorem exec_afterFind_miss {found missing : MStmt} {τ τ' : Tapes} {t : ℕ}
    (hz : τ.tapes 2 0 = .blank) (h2 : τ.heads 2 = -1)
    (hm : MExec missing (τ.set 2 0 (τ.tapes 2)) τ' t) :
    MExec (afterFind found missing) τ τ' (t + 2) := by
  have e1 := exec_mv' h2 rfl Rt
  have hm' : MExec missing (τ.set 2 (-1 + Rt.offset) (τ.tapes 2)) τ' t := by simpa using hm
  have e := MExec.seq e1 (exec_ite_is_pos_at (b := mv 2 L ;; mv 2 L ;; scanTo 2 L ;; mv 2 Rt ;; found)
    (x := bl) (by simpa using hz) hm')
  exact e.congr rfl (by omega)

end Mc

end HermiteSVP.Candidate
