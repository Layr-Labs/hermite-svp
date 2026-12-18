import Submission.FiveWide

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

private theorem sumStep {s : State} {r p q : Reg} {v : Word}
    (value : s.getReg p + s.getReg q = v) :
    ordinaryStep s (.base (.ADD r p q)) =
      some ((s.setReg r v).setPC (s.pc + 4)) := by
  rw [← value]
  rfl

private theorem storeAllowed {s : State} {r : Reg} {off : BitVec 12}
    (base : s.getReg .x11 = 2097360#64)
    (ok : (regions 5).permits program (2097360#64 + signExtend12 off).toNat 8 true = true) :
    instructionMemoryAllowed (some (regions 5)) program s (.base (.SD .x11 r off)) = true := by
  change (regions 5).permits program (s.getReg .x11 + signExtend12 off).toNat 8 true = true
  rw [base, ok]

private theorem storeStep {s : State} {r : Reg} {off : BitVec 12} {a v : Word}
    (base : s.getReg .x11 = 2097360#64)
    (addr : 2097360#64 + signExtend12 off = a)
    (valid : accessValid a 8 = true) (value : s.getReg r = v) :
    ordinaryStep s (.base (.SD .x11 r off)) = some ((s.setMem a v).setPC (s.pc + 4)) :=
  writeStep (by rw [base, addr]) valid value


theorem run5 (B : Basis 5) (h : EntriesFit 18 B) :
    (Small B.det 524288 → Solved B (fun i => if i = 0 then B.det else 0)) ∧
    (¬ Small B.det 524288 → Solved B (fun i => B i 0)) := by
  obtain ⟨s367, first, pc, mem, base, a0, b, c, d, e, lo, hi⟩ := determinant5 B h
  let s368 := (s367.setReg .x22 (low 524288)).setPC 0x15c0
  have r367 : GuardedRuns (regions 5) program s367 s368 1 1 :=
    step 367 (.LUI .x22 128) (by decide) pc rfl rfl
      (by
        change some ((s367.setReg .x22 (low 524288)).setPC (s367.pc + 4)) = _
        rw [pc]
        rfl) rfl
  let s369 := (s368.setReg .x22 (low (B.det + 524288))).setPC 0x15c4
  have r368 : GuardedRuns (regions 5) program s368 s369 1 1 :=
    step 368 (.ADD .x22 .x20 .x22) (by decide) rfl rfl rfl
      (addStep lo rfl) rfl
  let s370 := (s369.setReg .x31 (carry (low (B.det + 524288)) (low B.det))).setPC 0x15c8
  have r369 : GuardedRuns (regions 5) program s369 s370 1 1 :=
    step 369 (.SLTU .x31 .x22 .x20) (by decide) rfl rfl rfl
      (by
        change some ((s369.setReg .x31 (carry (low (B.det + 524288)) (s367.getReg .x20))).setPC (s369.pc + 4)) = _
        rw [lo]
        rfl) rfl
  let s371 := (s370.setReg .x26 (high (B.det + 524288))).setPC 0x15cc
  have r370 : GuardedRuns (regions 5) program s370 s371 1 1 :=
    step 370 (.ADD .x26 .x26 .x31) (by decide) rfl rfl rfl
      (sumStep (by
        change s367.getReg .x26 + carry (low (B.det + 524288)) (low B.det) = _
        rw [hi, biasHigh])) rfl
  let s372 := (s371.setReg .x22 (low (B.det + 524288) >>> 20)).setPC 0x15d0
  have r371 : GuardedRuns (regions 5) program s371 s372 1 1 :=
    step 371 (.SRLI .x22 .x22 20) (by decide) rfl rfl rfl rfl rfl
  let s373 := (s372.setReg .x22 ((low (B.det + 524288) >>> 20) ||| high (B.det + 524288))).setPC 0x15d4
  have r372 : GuardedRuns (regions 5) program s372 s373 1 1 :=
    step 372 (.OR .x22 .x22 .x26) (by decide) rfl rfl rfl rfl rfl
  have block := first
      |>.thenDo r367 |>.thenDo r368 |>.thenDo r369 |>.thenDo r370 |>.thenDo r371
      |>.thenDo r372
  have test : s373.getReg .x22 = 0#64 ↔ Small B.det 524288 := test5 (bound5 h)
  constructor
  · intro branch
    have encoded : s373.getReg .x20 = low B.det := lo
    let s37 := s373.setPC 0x109c
    have r373 : GuardedRuns (regions 5) program s373 s37 1 1 :=
      step 373 (.BEQ .x22 .x0 (-1336)) (by decide) rfl rfl rfl
        (taken (test.mpr branch) (by change 0x15d4#64 + signExtend13 (-1336) = 0x109c#64; decide +kernel)) rfl
    let s38 := (s37.setMem 2097360#64 (low B.det)).setPC 0x10a0
    have r37 : GuardedRuns (regions 5) program s37 s38 1 1 :=
      step 39 (.SD .x11 .x20 0) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) encoded) rfl
    let s34 := s38.setPC 0x1090
    have r38 : GuardedRuns (regions 5) program s38 s34 1 1 :=
      step 40 (.BEQ .x0 .x0 (-16)) (by decide) rfl rfl rfl
        (jump (by change 0x10a0#64 + signExtend13 (-16) = 0x1090#64; decide +kernel)) rfl
    let s35 := (s34.setReg .x5 (1#64)).setPC 0x1094
    have r34 : GuardedRuns (regions 5) program s34 s35 1 1 :=
      step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
    let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
    have r35 : GuardedRuns (regions 5) program s35 s36 1 1 :=
      step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
    refine finish (block |>.thenDo r373 |>.thenDo r37 |>.thenDo r38 |>.thenDo r34 |>.thenDo r35)
      rfl rfl rfl (by decide) (by decide) ?_
    have out : s36.getMem = (s37.setMem 2097360#64 (low B.det)).getMem := rfl
    have before : s37.getMem = (start B).getMem := mem
    funext i
    fin_cases i
    · change (s36.getMem 2097360#64).toInt = B.det
      rw [out, written]
      unfold Small at branch
      apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
    · change (s36.getMem 2097368#64).toInt = 0
      rw [out, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
    · change (s36.getMem 2097376#64).toInt = 0
      rw [out, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
    · change (s36.getMem 2097384#64).toInt = 0
      rw [out, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
    · change (s36.getMem 2097392#64).toInt = 0
      rw [out, untouched _ _ (by decide), before, vacant B _ (by decide) (by decide)]
      rfl
  · intro branch
    let s374 := s373.setPC 0x15d8
    have r373 : GuardedRuns (regions 5) program s373 s374 1 1 :=
      step 373 (.BEQ .x22 .x0 (-1336)) (by decide) rfl rfl rfl
        (fallthrough (mt test.mp branch) rfl) rfl
    let after4 := (s374.setMem 2097392#64 (low (B 4 0))).setPC 0x15dc
    have store4 : GuardedRuns (regions 5) program s374 after4 1 1 :=
      step 374 (.SD .x11 .x19 32) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) e) rfl
    let s376 := (after4.setMem 2097384#64 (low (B 3 0))).setPC 0x15e0
    have r374 : GuardedRuns (regions 5) program after4 s376 1 1 :=
      step 375 (.SD .x11 .x24 24) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) d) rfl
    let s377 := (s376.setMem 2097376#64 (low (B 2 0))).setPC 0x15e4
    have r376 : GuardedRuns (regions 5) program s376 s377 1 1 :=
      step 376 (.SD .x11 .x18 16) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) c) rfl
    let s378 := (s377.setMem 2097368#64 (low (B 1 0))).setPC 0x15e8
    have r377 : GuardedRuns (regions 5) program s377 s378 1 1 :=
      step 377 (.SD .x11 .x1 8) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) b) rfl
    let s33 := s378.setPC 0x108c
    have r378 : GuardedRuns (regions 5) program s378 s33 1 1 :=
      step 378 (.BEQ .x0 .x0 (-1372)) (by decide) rfl rfl rfl
        (jump (by change 0x15e8#64 + signExtend13 (-1372) = 0x108c#64; decide +kernel)) rfl
    let s34 := (s33.setMem 2097360#64 (low (B 0 0))).setPC 0x1090
    have r33 : GuardedRuns (regions 5) program s33 s34 1 1 :=
      step 35 (.SD .x11 .x6 0) (by decide) rfl rfl (storeAllowed base rfl)
        (storeStep base rfl (by decide) a0) rfl
    let s35 := (s34.setReg .x5 (1#64)).setPC 0x1094
    have r34 : GuardedRuns (regions 5) program s34 s35 1 1 :=
      step 36 (.ADDI .x5 .x0 1) (by decide) rfl rfl rfl rfl rfl
    let s36 := (s35.setReg .x10 (0#64)).setPC 0x1098
    have r35 : GuardedRuns (regions 5) program s35 s36 1 1 :=
      step 37 (.ADDI .x10 .x0 0) (by decide) rfl rfl rfl rfl rfl
    refine finish (block |>.thenDo r373 |>.thenDo store4 |>.thenDo r374 |>.thenDo r376 |>.thenDo r377 |>.thenDo r378
        |>.thenDo r33 |>.thenDo r34 |>.thenDo r35)
      rfl rfl rfl (by decide) (by decide) ?_
    have out : s36.getMem =
        (((((s374.setMem 2097392#64 (low (B 4 0))).setMem 2097384#64 (low (B 3 0))).setMem 2097376#64 (low (B 2 0))).setMem
          2097368#64 (low (B 1 0))).setMem 2097360#64 (low (B 0 0))).getMem := rfl
    funext i
    fin_cases i
    · change (s36.getMem 2097360#64).toInt = B 0 0
      rw [out, written, decodeEntry h]
    · change (s36.getMem 2097368#64).toInt = B 1 0
      rw [out, untouched _ _ (by decide), written, decodeEntry h]
    · change (s36.getMem 2097376#64).toInt = B 2 0
      rw [out, untouched _ _ (by decide), untouched _ _ (by decide), written, decodeEntry h]
    · change (s36.getMem 2097384#64).toInt = B 3 0
      rw [out, untouched _ _ (by decide), untouched _ _ (by decide), untouched _ _ (by decide), written, decodeEntry h]

    · change (s36.getMem 2097392#64).toInt = B 4 0
      rw [out, untouched _ _ (by decide), untouched _ _ (by decide),
        untouched _ _ (by decide), untouched _ _ (by decide), written, decodeEntry h]

end HermiteSVP.Cramer
