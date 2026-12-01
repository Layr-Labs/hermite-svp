import TuringCandidate.JumpText

/-!
# The jump opcodes: `jmpf`, `jmpb`, `jz`, `jneg`, `call`, `ret`

`StepSpec` is not provable as stated for the opcodes that search for a label
or return: `RepAt` says nothing about the instruction a return address points
behind, and the microcode skips (and later restores as a `call`) whatever
instruction carries the call mark. The theorems are therefore stated as
`StepSpecRet`, i.e. `StepSpec` for states satisfying the invariant `JRetOK`
(`JumpText.lean`), which holds initially and is preserved by `vstep`.
`call` itself needs no invariant and is also proved as a plain `StepSpec`.
-/

namespace HermiteSVP.Candidate

open HermiteSVP Mc

/-! ## Jumps at the level of the text -/

/-- The stash area: everything from the head of tape 2 rightwards is blank. -/
theorem RepAt.blank2 {prog : List Instr} {s : VState} {τ : Tapes} {P : ℤ} {c : ℕ} {off : ℤ}
    (hr : RepAt prog s τ P c off) : ∀ p, τ.heads 2 ≤ p → τ.tapes 2 p = .blank :=
  fun p hp => hr.logEnd p (by rw [← hr.head2]; exact hp)

/-- `jumpFwd` moves tape 0 to the forward target and changes nothing else. -/
theorem Rep0.exec_jumpFwd {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ : Tapes} {P : ℤ}
    (h0 : Rep0 prog ret pc τ P 3) (hargs : ArgsOK prog)
    (hret : ∀ r, ret = some r → ∃ a, prog[r - 1]? = some ⟨.call, a⟩)
    (hbl : ∀ p, τ.heads 2 ≤ p → τ.tapes 2 p = .blank)
    {op : Op} {a t : ℕ} (hi : prog[pc]? = some ⟨op, a⟩) (ht : fwdTarget prog pc a = some t) :
    MExecLe jumpFwd τ (τ.moveBy 0 (7 * (t : ℤ) - (7 * pc + 3))) (28 * prog.length + 39) := by
  obtain ⟨j, rfl, hpj, hjl, hjlab, hmin⟩ := fwdTarget_eq_some ht
  have key : ∀ k : ℕ, pc + 1 + k < prog.length →
      (LabelAt (τ.tapes 0) (τ.heads 0 + 4 + 7 * k) (τ.heads 0) ↔
        prog[pc + 1 + k]? = some ⟨.label, a⟩) := by
    intro k hk
    have := labelAt_iff h0.text hargs hret hk hi
    rwa [show P + 7 * ((pc + 1 + k : ℕ) : ℤ) = τ.heads 0 + 4 + 7 * k by
      rw [h0.head0]; push_cast; ring, ← h0.head0] at this
  have e := Mc.exec_jumpFwd τ (j - pc - 1) (fun p hp _ => hbl p hp)
    (fun k hk => by rw [key k (by omega)]; exact hmin _ (by omega) (by omega))
    (by rw [key _ (by omega), show pc + 1 + (j - pc - 1) = j by omega]; exact hjlab)
  refine (e.congr ?_).mono (by omega)
  congr 1; omega

/-- `jumpBwd` moves tape 0 to the backward target and changes nothing else. -/
theorem Rep0.exec_jumpBwd {prog : List Instr} {ret : Option ℕ} {pc : ℕ} {τ : Tapes} {P : ℤ}
    (h0 : Rep0 prog ret pc τ P 3) (hargs : ArgsOK prog)
    (hret : ∀ r, ret = some r → ∃ a, prog[r - 1]? = some ⟨.call, a⟩)
    (hbl : ∀ p, τ.heads 2 ≤ p → τ.tapes 2 p = .blank)
    {op : Op} {a t : ℕ} (hi : prog[pc]? = some ⟨op, a⟩) (ht : bwdTarget prog pc a = some t) :
    MExecLe jumpBwd τ (τ.moveBy 0 (7 * (t : ℤ) - (7 * pc + 3))) (34 * prog.length + 59) := by
  obtain ⟨j, rfl, hjp, hjlab, hmin⟩ := bwdTarget_eq_some ht
  have hpc : pc < prog.length := (List.getElem?_eq_some_iff.1 hi).1
  have key : ∀ k : ℕ, k ≤ pc - 1 →
      (LabelAt (τ.tapes 0) (τ.heads 0 - 10 + -7 * k) (τ.heads 0) ↔
        prog[pc - 1 - k]? = some ⟨.label, a⟩) := by
    intro k hk
    have := labelAt_iff h0.text hargs hret (i := pc - 1 - k) (by omega) hi
    rwa [show P + 7 * ((pc - 1 - k : ℕ) : ℤ) = τ.heads 0 - 10 + -7 * k by
      rw [h0.head0]; omega, ← h0.head0] at this
  have e := Mc.exec_jumpBwd τ (pc - 1 - j) (fun p hp _ => hbl p hp)
    (fun k hk => by rw [key k (by omega)]; exact hmin _ (by omega) (by omega))
    (by rw [key _ (by omega), show pc - 1 - (pc - 1 - j) = j by omega]; exact hjlab)
  refine (e.congr ?_).mono (by omega)
  congr 1; omega

/-- After a jump: only `pc` and the head of tape 0 differ. -/
theorem RepAt.jumped {prog : List Instr} {s s' : VState} {τ : Tapes} {P : ℤ} {c : ℕ}
    (hr : RepAt prog s τ P c 3) (hacc : s'.acc = s.acc) (hout : s'.out = s.out)
    (hret : s'.ret = s.ret) (hlog : s'.log = s.log) (hinp : s'.inp = s.inp) :
    RepAt prog s' (τ.moveBy 0 (7 * (s'.pc : ℤ) - (7 * s.pc + 3))) P c 0 := by
  refine RepAt.of_parts ?_ ?_ ?_
  · rw [hret]; exact hr.rep0.reoff rfl (by simp)
  · rw [hacc, hout]; exact hr.rep1.congr (by simp) rfl
  · rw [hlog, hinp]; exact hr.rep2.congr (by simp) rfl

namespace Mc

/-- The leftward scan of `ret`: seven cells at a time until a blank first symbol. -/
theorem exec_retLoop (τ : Tapes) (f : ℤ → Symbol) :
    ∀ (n : ℕ) (q : ℤ), (∀ k : ℕ, k < n → f (q - 7 * k) ≠ .blank) → f (q - 7 * n) = .blank →
      MExec (.while (isnt 0 bl) (seqN 7 (mv 0 L))) (τ.set 0 q f) (τ.set 0 (q - 7 * n) f)
        (8 * n + 1)
  | 0, q, _, hb =>
    (exec_while_isnt_done (by simpa using hb)).congr (by simp) rfl
  | n + 1, q, hnb, hb => by
    have h0 : f q ≠ .blank := by simpa using hnb 0 (by omega)
    have hbody : MExec (seqN 7 (mv 0 L)) (τ.set 0 q f) (τ.set 0 (q - 7) f) 7 :=
      (exec_seqN_mv_left 0 7 _ (by omega)).congr (by simp [sub_eq_add_neg]) rfl
    have ih := exec_retLoop τ f n (q - 7)
      (fun k hk => by
        have := hnb (k + 1) (by omega)
        rwa [show q - 7 * ((k + 1 : ℕ) : ℤ) = q - 7 - 7 * k by push_cast; ring] at this)
      (by rwa [show q - 7 * ((n + 1 : ℕ) : ℤ) = q - 7 - 7 * n by push_cast; ring] at hb)
    exact (exec_while_isnt_step (by simpa using h0) hbody ih).congr
      (by congr 1; push_cast; ring) (by omega)

end Mc

/-! ## The six opcodes -/

theorem stepSpec_jmpf (prog : List Instr) (hargs : ArgsOK prog) : StepSpecRet prog .jmpf := by
  intro s s' τ P c a hok hr hi hs
  unfold vstep at hs; rw [hi] at hs
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨n, he, hn⟩ := hr.rep0.exec_jumpFwd hargs (fun r h => (hok r h).2) hr.blank2 hi ht
  refine ⟨_, n, c, he, hr.jumped rfl rfl rfl rfl rfl, rfl, ?_⟩
  have := text_le_extent prog s c
  omega

theorem stepSpec_jmpb (prog : List Instr) (hargs : ArgsOK prog) : StepSpecRet prog .jmpb := by
  intro s s' τ P c a hok hr hi hs
  unfold vstep at hs; rw [hi] at hs
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
  obtain ⟨n, he, hn⟩ := hr.rep0.exec_jumpBwd hargs (fun r h => (hok r h).2) hr.blank2 hi ht
  refine ⟨_, n, c, he, hr.jumped rfl rfl rfl rfl rfl, rfl, ?_⟩
  have := text_le_extent prog s c
  omega

theorem stepSpec_jz (prog : List Instr) (hargs : ArgsOK prog) : StepSpecRet prog .jz := by
  intro s s' τ P c a hok hr hi hs
  have hop : Mc.opCode Op.jz.index = zeroTest jumpFwd skipArg skipArg := opCode_jz
  rw [hop]
  unfold vstep at hs; rw [hi] at hs
  simp only [] at hs
  by_cases h0 : s.acc = 0
  · rw [if_pos h0] at hs
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨n, he, hn⟩ := hr.rep0.exec_jumpFwd hargs (fun r h => (hok r h).2) hr.blank2 hi ht
    obtain ⟨t', hz, ht'⟩ := hr.rep1.exec_zeroTest (A := jumpFwd) (B := skipArg) (C := skipArg)
      (fun _ => he) (fun h => absurd h0 h) (fun h => absurd (by simp [h0]) h)
    refine ⟨_, t', c, hz, hr.jumped rfl rfl rfl rfl rfl, rfl, ?_⟩
    have := text_le_extent prog s c
    omega
  · rw [if_neg h0] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨hk, hr₂⟩ := hr.skipArg (s' := { s with pc := s.pc + 1 }) rfl rfl rfl rfl rfl rfl
    obtain ⟨t', hz, ht'⟩ := hr.rep1.exec_zeroTest (A := jumpFwd) (B := skipArg) (C := skipArg)
      (fun h => absurd h h0) (fun _ _ => hk) (fun _ => hk)
    refine ⟨_, t', c, hz, hr₂, rfl, ?_⟩
    have := extent_pos prog s c
    omega

theorem stepSpec_jneg (prog : List Instr) (hargs : ArgsOK prog) : StepSpecRet prog .jneg := by
  intro s s' τ P c a hok hr hi hs
  have hop : Mc.opCode Op.jneg.index = signTest jumpFwd skipArg := opCode_jneg
  rw [hop]
  unfold vstep at hs; rw [hi] at hs
  simp only [] at hs
  by_cases h0 : s.acc < 0
  · rw [if_pos h0] at hs
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨n, he, hn⟩ := hr.rep0.exec_jumpFwd hargs (fun r h => (hok r h).2) hr.blank2 hi ht
    refine ⟨_, _, c, hr.rep1.exec_signTest_neg h0 he, hr.jumped rfl rfl rfl rfl rfl, rfl, ?_⟩
    have := text_le_extent prog s c
    have := acc_le_extent prog s c
    omega
  · rw [if_neg h0] at hs
    obtain rfl := Option.some.inj hs
    obtain ⟨hk, hr₂⟩ := hr.skipArg (s' := { s with pc := s.pc + 1 }) rfl rfl rfl rfl rfl rfl
    refine ⟨_, _, c, hr.rep1.exec_signTest_nonneg (not_lt.1 h0) hk, hr₂, rfl, ?_⟩
    have := acc_le_extent prog s c
    omega

/-- `call` needs no invariant: `vstep` only runs it when no call is active. -/
theorem stepSpec_call_plain (prog : List Instr) (hargs : ArgsOK prog) : StepSpec prog .call := by
  intro s s' τ P c a hr hi hs
  have hs' : s.ret = none ∧ ∃ t, fwdTarget prog s.pc a = some t ∧
      s' = { s with pc := t, ret := some (s.pc + 1) } := by
    unfold vstep at hs; rw [hi] at hs
    cases hret : s.ret with
    | some r => rw [hret] at hs; simp at hs
    | none =>
      rw [hret] at hs
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hs
      exact ⟨rfl, t, ht, rfl⟩
  obtain ⟨hnone, t, ht, rfl⟩ := hs'
  -- mark the call
  have hseg : Seg (τ.tapes 0) P (encodeText prog) := by
    have := hr.text; rwa [hnone] at this
  have hm := seg_mark hseg (s.pc + 1)
  rw [Nat.add_sub_cancel] at hm
  have e1 : MExec (seqN 3 (mv 0 L)) τ (τ.set 0 (P + 7 * s.pc) (τ.tapes 0)) 3 :=
    (exec_seqN_mv_left 0 3 τ (by omega)).congr
      (by rw [Tapes.moveBy_eq_set, hr.head0]; congr 1; push_cast; ring) rfl
  have e2 := exec_wr_at τ 0 (P + 7 * s.pc) (τ.tapes 0) .blank
  have e3 : MExec (seqN 3 (mv 0 Rt))
      (τ.set 0 (P + 7 * s.pc) (Function.update (τ.tapes 0) (P + 7 * s.pc) .blank))
      (τ.set 0 (P + 7 * s.pc + 3) (Function.update (τ.tapes 0) (P + 7 * s.pc) .blank)) 3 :=
    (exec_seqN_mv_right 0 3 _ (by omega)).congr (by simp) rfl
  have hr₁ : RepAt prog { s with ret := some (s.pc + 1) }
      (τ.set 0 (P + 7 * s.pc + 3) (Function.update (τ.tapes 0) (P + 7 * s.pc) .blank)) P c 3 :=
    RepAt.of_parts ⟨by simpa using hm, by simp⟩ (hr.rep1.congr (by simp) (by simp))
      (hr.rep2.congr (by simp) (by simp))
  obtain ⟨n, he, hn⟩ := hr₁.rep0.exec_jumpFwd hargs
    (fun r h => ⟨a, by obtain rfl := Option.some.inj h; simpa using hi⟩) hr₁.blank2 hi ht
  refine ⟨_, _, c, MExec.seq e1 (MExec.seq e2 (MExec.seq e3 he)),
    hr₁.jumped (s' := { s with pc := t, ret := some (s.pc + 1) }) rfl rfl rfl rfl rfl, rfl, ?_⟩
  have := text_le_extent prog s c
  omega

theorem stepSpec_call (prog : List Instr) (hargs : ArgsOK prog) : StepSpecRet prog .call :=
  (stepSpec_call_plain prog hargs).toRet

theorem stepSpec_ret (prog : List Instr) (_hargs : ArgsOK prog) : StepSpecRet prog .ret := by
  intro s s' τ P c a hok hr hi hs
  have hs' : ∃ r, s.ret = some r ∧ r ≤ s.pc ∧ s' = { s with pc := r, ret := none } := by
    unfold vstep at hs; rw [hi] at hs
    cases hret : s.ret with
    | none => rw [hret] at hs; simp at hs
    | some r =>
      rw [hret] at hs
      simp only [] at hs
      split_ifs at hs with hle
      obtain rfl := Option.some.inj hs
      exact ⟨r, rfl, hle, rfl⟩
  obtain ⟨r, hret, hle, rfl⟩ := hs'
  obtain ⟨hr1, a', hcall⟩ := hok r hret
  have hpc : s.pc < prog.length := (List.getElem?_eq_some_iff.1 hi).1
  have hseg : Seg (τ.tapes 0) P (textCells prog (some r)) := by
    have := hr.text; rwa [hret] at this
  -- to the previous instruction
  have e1 : MExec (seqN 10 (mv 0 L)) τ (τ.set 0 (P + 7 * ((s.pc - 1 : ℕ) : ℤ)) (τ.tapes 0)) 10 :=
    (exec_seqN_mv_left 0 10 τ (by omega)).congr
      (by rw [Tapes.moveBy_eq_set, hr.head0]; congr 1; push_cast; omega) rfl
  -- leftwards to the marked call
  have e2 := exec_retLoop τ (τ.tapes 0) (s.pc - r) (P + 7 * ((s.pc - 1 : ℕ) : ℤ))
    (fun k hk => by
      have := text_head_ne_blank hseg (i := s.pc - 1 - k) (by omega)
        (fun q hq e => by obtain rfl := Option.some.inj hq; omega)
      rwa [show P + 7 * ((s.pc - 1 - k : ℕ) : ℤ) = P + 7 * ((s.pc - 1 : ℕ) : ℤ) - 7 * k by
        omega] at this)
    (by
      have := text_mark hseg (by omega)
      rwa [show P + 7 * ((r - 1 : ℕ) : ℤ) =
        P + 7 * ((s.pc - 1 : ℕ) : ℤ) - 7 * ((s.pc - r : ℕ) : ℤ) by omega] at this)
  rw [show P + 7 * ((s.pc - 1 : ℕ) : ℤ) - 7 * ((s.pc - r : ℕ) : ℤ) = P + 7 * ((r - 1 : ℕ) : ℤ) by
    omega] at e2
  -- restore the call and step past it
  have e3 := exec_wr_at τ 0 (P + 7 * ((r - 1 : ℕ) : ℤ)) (τ.tapes 0) .one
  have e4 : MExec (seqN 7 (mv 0 Rt))
      (τ.set 0 (P + 7 * ((r - 1 : ℕ) : ℤ))
        (Function.update (τ.tapes 0) (P + 7 * ((r - 1 : ℕ) : ℤ)) .one))
      (τ.set 0 (P + 7 * r)
        (Function.update (τ.tapes 0) (P + 7 * ((r - 1 : ℕ) : ℤ)) .one)) 7 :=
    (exec_seqN_mv_right 0 7 _ (by omega)).congr (by simp only [Tapes.set_moveBy]; congr 1; omega) rfl
  have hr' : RepAt prog { s with pc := r, ret := none }
      (τ.set 0 (P + 7 * r) (Function.update (τ.tapes 0) (P + 7 * ((r - 1 : ℕ) : ℤ)) .one)) P c 0 :=
    RepAt.of_parts ⟨by simpa using seg_unmark hseg hcall, by simp⟩
      (hr.rep1.congr (by simp) (by simp)) (hr.rep2.congr (by simp) (by simp))
  refine ⟨_, _, c, MExec.seq e1 (MExec.seq e2 (MExec.seq e3 e4)), hr', rfl, ?_⟩
  have := text_le_extent prog s c
  omega

-- All six depend only on `propext`, `Classical.choice`, `Quot.sound`:
-- #print axioms stepSpec_jmpf
-- #print axioms stepSpec_jmpb
-- #print axioms stepSpec_jz
-- #print axioms stepSpec_jneg
-- #print axioms stepSpec_call
-- #print axioms stepSpec_call_plain
-- #print axioms stepSpec_ret
-- #print axioms JRetOK.vstep
-- #print axioms jretOK_vinit

end HermiteSVP.Candidate
