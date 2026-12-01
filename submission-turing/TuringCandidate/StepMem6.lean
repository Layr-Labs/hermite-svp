import TuringCandidate.StepMem5

/-!
# Memory opcodes, part 6: `store` and `put`
-/

namespace HermiteSVP.Candidate

open HermiteSVP

/-! ## Appending an entry to the log -/

/-- An entry from its four pieces. -/
theorem seg_entry_of {f : ℤ → Symbol} {p : ℤ} {e : Entry} (hv : Seg f p (canon e.val))
    (hb1 : f (p + (canon e.val).length) = .blank)
    (hr : Seg f (p + (canon e.val).length + 1) (regionBits e.reg))
    (hi : Seg f (p + (canon e.val).length + 9) (canon e.idx))
    (hb2 : f (p + (canon e.val).length + 9 + (canon e.idx).length) = .blank) :
    Seg f p (encodeEntry e) := by
  have mv : ∀ {a b : ℤ} {l : List Symbol}, a = b → Seg f a l → Seg f b l := fun h hs => h ▸ hs
  rw [encodeEntry_eq, seg_append, seg_append, seg_append, seg_append]
  refine ⟨⟨hv, seg_cons.2 ⟨hb1, Seg.nil _ _⟩⟩, ⟨mv ?_ hr, mv ?_ hi⟩, seg_cons.2 ⟨?_, Seg.nil _ _⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring
  · simp only [List.length_append, List.length_cons, List.length_nil, regionBits_length]
    push_cast; ring
  · rw [← hb2]; congr 1
    simp only [List.length_append, List.length_cons, List.length_nil, regionBits_length]
    push_cast; ring

/-- Tape 2 after the entry `e` has been written from cell `E` on (value, then region
code, then index digits; the two separating blanks were already there). -/
def entryTape (f2 : ℤ → Symbol) (E : ℤ) (e : Entry) : ℤ → Symbol :=
  putSeg (putSeg (putSeg f2 E (canon e.val)) (E + (canon e.val).length + 1) (regionBits e.reg))
    (E + (canon e.val).length + 9) (canon e.idx)

theorem entryTape_seg {f2 : ℤ → Symbol} {E : ℤ} (e : Entry) (hb : ∀ p, E ≤ p → f2 p = .blank) :
    Seg (entryTape f2 E e) E (encodeEntry e) := by
  unfold entryTape
  refine seg_entry_of ?_ ?_ ?_ ?_ ?_
  · exact (putSeg_seg f2 E (canon e.val)).congr fun p h1 h2 => by
      rw [putSeg_of_lt (by omega), putSeg_of_lt (by omega)]
  · rw [putSeg_of_lt (by omega), putSeg_of_lt (by omega), putSeg_of_ge (by omega)]
    exact hb _ (by omega)
  · exact (putSeg_seg _ (E + (canon e.val).length + 1) (regionBits e.reg)).congr fun p h1 h2 => by
      rw [putSeg_of_lt (by rw [regionBits_length] at h2; push_cast at h2; omega)]
  · exact putSeg_seg _ _ _
  · rw [putSeg_of_ge (by omega), putSeg_of_ge (by rw [regionBits_length]; push_cast; omega),
      putSeg_of_ge (by omega)]
    exact hb _ (by omega)

theorem entryTape_of_lt {f2 : ℤ → Symbol} {E : ℤ} (e : Entry) {p : ℤ} (hp : p < E) :
    entryTape f2 E e p = f2 p := by
  unfold entryTape
  rw [putSeg_of_lt (by omega), putSeg_of_lt (by omega), putSeg_of_lt (by omega)]

theorem entryTape_of_ge {f2 : ℤ → Symbol} {E : ℤ} (e : Entry) {p : ℤ}
    (hp : E + (encodeEntry e).length ≤ p) : entryTape f2 E e p = f2 p := by
  unfold entryTape
  rw [encodeEntry_length] at hp
  push_cast at hp
  rw [putSeg_of_ge (by omega), putSeg_of_ge (by rw [regionBits_length]; push_cast; omega),
    putSeg_of_ge (by omega)]

/-- Tape 2 with one more entry. -/
theorem Rep2.push {log : List Entry} {inp : List Bool} {c : ℕ} {τ τ' : Tapes} {e : Entry}
    (h : Rep2 log inp c τ)
    (hh2 : τ'.heads 2 = 1 + (logCells log).length + (encodeEntry e).length)
    (ht2 : τ'.tapes 2 = entryTape (τ.tapes 2) (1 + (logCells log).length) e) :
    Rep2 (e :: log) inp c τ' := by
  have hlow : ∀ p : ℤ, p < 1 + (logCells log).length → τ'.tapes 2 p = τ.tapes 2 p := fun p hp => by
    rw [ht2, entryTape_of_lt e hp]
  have hlen := logCells_length_pos log
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlow 0 (by omega)]; exact h.zero2
  · rw [hlow (-1) (by omega)]; exact h.neg2
  · intro p hp1 hp2; rw [hlow p (by omega)]; exact h.consumed p hp1 hp2
  · exact h.inpSeg.congr fun p hp1 hp2 => hlow p (by omega)
  · intro p hp; rw [hlow p (by omega)]; exact h.inpEnd p hp
  · rw [logCells_cons, seg_append]
    refine ⟨h.logSeg.congr fun p hp1 hp2 => hlow p (by omega), ?_⟩
    rw [ht2]
    exact entryTape_seg e fun p hp => h.logEnd p hp
  · intro p hp
    rw [logCells_cons, List.length_append] at hp
    push_cast at hp
    rw [ht2, entryTape_of_ge e (by omega)]
    exact h.logEnd p (by omega)
  · rw [hh2, logCells_cons, List.length_append]; push_cast; ring

/-- The state after an instruction that appended `e` and left `acc'` in the accumulator. -/
theorem RepAt.push {prog : List Instr} {s : VState} {τ τ' : Tapes} {P : ℤ} {c : ℕ} {e : Entry}
    {acc' : ℤ} (hr : RepAt prog s τ P c 3) (hh0 : τ'.heads 0 = τ.heads 0 + 4)
    (ht0 : τ'.tapes 0 = τ.tapes 0) (h1 : Rep1 acc' s.out τ')
    (hh2 : τ'.heads 2 = 1 + (logCells s.log).length + (encodeEntry e).length)
    (ht2 : τ'.tapes 2 = entryTape (τ.tapes 2) (1 + (logCells s.log).length) e) :
    RepAt prog { s with pc := s.pc + 1, acc := acc', log := e :: s.log } τ' P c 0 :=
  RepAt.of_parts (hr.rep0.reoff ht0 (by rw [hh0]; push_cast; ring)) h1 (hr.rep2.push hh2 ht2)

open Mc

/-! ## `store` -/

theorem step_store {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c a : ℕ}
    (hr : RepAt prog s τ P c 3) (hi : prog[s.pc]? = some ⟨.store, a⟩)
    (hs : vstep prog s = some s') :
    ∃ τ' t, MExec (Mc.opCode 1) τ τ' t ∧ RepAt prog s' τ' P c 0 ∧
      t ≤ 1000 * (extent prog s c + extent prog s' c) := by
  have hs' : s' = { s with pc := s.pc + 1, log := ⟨s.acc, a, 0⟩ :: s.log } := by
    unfold vstep at hs; rw [hi] at hs; exact (Option.some.inj hs).symm
  subst hs'
  have h0 := hr.rep0
  have h1 := hr.rep1
  have h2 := hr.rep2
  obtain ⟨c1, c2, c3, c4, c5⟩ := scratch_facts h1.accL (regionBits_length a)
  -- append the value
  have e1 := exec_appendAcc h1.head1 h1.accL (canon_ne_nil _) h1.outL.gap h2.head2
  have e2 := exec_mvR_at τ 2 (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length)
    (putSeg (τ.tapes 2) (1 + ((logCells s.log).length : ℤ)) (canon s.acc))
  obtain ⟨τ2, hτ2⟩ : ∃ τ2 : Tapes, τ2 =
      τ.set 2 (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1)
        (putSeg (τ.tapes 2) (1 + ((logCells s.log).length : ℤ)) (canon s.acc)) := ⟨_, rfl⟩
  rw [← hτ2] at e2
  -- the region code
  have e3 := exec_loadRegion_arg (τ := τ2) (l := canon s.acc)
    (h0.congr (by rw [hτ2]; simp) (by rw [hτ2]; simp)) hi (by rw [hτ2]; simp [h1.head1])
    (by rw [hτ2]; simpa using h1.accL)
  obtain ⟨τ3, hτ3⟩ : ∃ τ3 : Tapes, τ3 = (τ2.moveBy 0 4).set 1 (-10 - ((canon s.acc).length : ℤ))
      (putSeg (τ2.tapes 1) (-10 - ((canon s.acc).length : ℤ)) (regionBits a)) := ⟨_, rfl⟩
  rw [← hτ3] at e3
  have hT31 : τ3.tapes 1 = putSeg (τ.tapes 1) (-10 - ((canon s.acc).length : ℤ)) (regionBits a) := by
    rw [hτ3, hτ2]; simp
  have e4 := exec_copy12_RR (τ := τ3) (h1 := -10 - ((canon s.acc).length : ℤ))
    (h2 := 1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1) (l := regionBits a)
    (by rw [hτ3]; simp) (by rw [hτ3, hτ2]; simp) (by rw [hT31]; exact putSeg_seg _ _ _)
    (regionBits_no_blank a)
    (by rw [hT31, ← c2]; congr 1; rw [regionBits_length]; push_cast; ring)
  obtain ⟨τ4, hτ4⟩ : ∃ τ4 : Tapes, τ4 =
      (τ3.set 1 (-10 - ((canon s.acc).length : ℤ) + (regionBits a).length) (τ3.tapes 1)).set 2
        (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1 + (regionBits a).length)
        (putSeg (τ3.tapes 2) (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1)
          (regionBits a)) := ⟨_, rfl⟩
  rw [← hτ4] at e4
  -- index 0 and the terminator
  have e5 := exec_wrmv' (τ := τ4) (k := 2)
    (h := 1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1 + (regionBits a).length)
    (f := putSeg (τ3.tapes 2) (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1)
      (regionBits a)) (by rw [hτ4]; simp) (by rw [hτ4]; simp) z Rt
  have e6 := exec_mvR_at τ4 2
    (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1 + (regionBits a).length +
      Rt.offset)
    (Function.update (putSeg (τ3.tapes 2)
      (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1) (regionBits a))
      (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1 + (regionBits a).length) z)
  obtain ⟨τ6, hτ6⟩ : ∃ τ6 : Tapes, τ6 = τ4.set 2
      (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1 + (regionBits a).length +
        Rt.offset + 1)
      (Function.update (putSeg (τ3.tapes 2)
        (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1) (regionBits a))
        (1 + ((logCells s.log).length : ℤ) + (canon s.acc).length + 1 + (regionBits a).length) z) :=
    ⟨_, rfl⟩
  rw [← hτ6] at e6
  have e7 := exec_eraseScratch (τ := τ6) (f := τ.tapes 1) (l := canon s.acc) (sc := regionBits a)
    (by rw [hτ6, hτ4]; simp; ring) (by rw [hτ6, hτ4]; simpa using hT31) h1.accL (canon_ne_nil _)
    h1.outL.gap (regionBits_length a) (regionBits_no_blank a)
  refine ⟨_, _, MExec.seq e1 (MExec.seq e2 (MExec.seq e3 (MExec.seq e4 (MExec.seq e5
    (MExec.seq e6 e7))))), ?_, ?_⟩
  · refine hr.push (e := ⟨s.acc, a, 0⟩) (acc' := s.acc) ?_ ?_ ?_ ?_ ?_
    · rw [hτ6, hτ4, hτ3, hτ2]; simp
    · rw [hτ6, hτ4, hτ3, hτ2]; simp
    · exact h1.congr (by simp [h1.head1]) (by simp)
    · rw [hτ6, hτ4]; simp; ring
    · rw [hτ6, hτ4, hτ3, hτ2]
      simp [entryTape, putSeg_cons]
      congr 1
  · have x1 := extent_eq prog s c
    have x2 := extent_eq prog { s with pc := s.pc + 1, log := ⟨s.acc, a, 0⟩ :: s.log } c
    dsimp only at x2
    have := regionBits_length a
    omega

end HermiteSVP.Candidate
