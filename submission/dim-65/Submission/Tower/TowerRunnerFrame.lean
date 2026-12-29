import Submission.Tower.TowerRunnerModel

/-!
# Parameterized Multi-Cycle DGS Tower — Memory Framing & Arena Update Lemmas (`TowerRunnerFrame`)

Provides O(1) framing, `BufOk` sub-buffer slicing, and arena mutation lemmas for `TowerStaticValid`
and `TowerMemValid`:
1. **`towerStaticValid_of_memExcept`:** `TowerStaticValid` is preserved under ANY write inside
   `TowerWritten cfg sb outPtr`.
2. **`towerMemValid_of_stackVecWrite`:** `TowerMemValid` (with identical `(arena, q)`) is preserved
   under any write to `[OFF_TOWER_STACK, OFF_TOWER_STACK + 0x1000)` or `[OFF_VEC_SCRATCH, OFF_VEC_SCRATCH_END)`.
3. **`towerMemValid_of_kleinWrite`:** `TowerMemValid` is preserved under `KleinNDWritten sb (sb + wCurOff l) m`
   with updated tick counter `q'`.
4. **`towerMemValid_oneSlot_insert` & `towerMemValid_oneSlot_erase`:** Exact 1-slot metadata + Babai slot
   updates preserving all other levels `l' ≠ l` and sibling cosets `c' ≠ c` verbatim!
5. **`towerMemValid_fifo_push` & `towerMemValid_fifo_pop`:** Exact FIFO ring-buffer push (Supply) and
   pop (Demand) updates preserving all other levels and sibling cosets verbatim!
6. **`towerMemValid_fresh_epoch`:** Zero-`memset` fresh-epoch initialization for `TowerArenaState.empty`.
7. **`bufOk_sub` & `tower_disj_*`:** Reusable `BufOk` slicing and Region-B/C disjointness helpers.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai Submission.Klein Submission.Rand

private theorem unpack_packFifoMeta {epoch head count : Nat}
    (he : epoch < 65536) (hh : head < 256) (hc : count < 256) :
    fifoEpoch (packFifoMeta epoch head count) = epoch ∧
    fifoHead (packFifoMeta epoch head count) = head ∧
    fifoCount (packFifoMeta epoch head count) = count := by
  unfold fifoEpoch fifoHead fifoCount packFifoMeta
  rw [bv64_toNat_eq (by omega)]; exact ⟨by omega, by omega, by omega⟩

-- =====================================================================
-- Section 1: Generic `BufOk` Sub-Buffer & `TowerWritten` Helpers
-- =====================================================================

/-- Slice any 8-byte-aligned sub-buffer `[base + 8 * offW, base + 8 * (offW + len))` out of `BufOk`. -/
theorem bufOk_sub {regions : MemoryRegions} {image : Image}
    {base nWords offW len : Nat} {w : Bool}
    (h : BufOk regions image base nWords w) (hfit : offW + len ≤ nWords) :
    BufOk regions image (base + 8 * offW) len w := by
  refine ⟨by have := h.1; omega, by have := h.2.1; omega, fun i hi => ?_⟩
  have hmem := h.2.2 (offW + i) (by omega)
  rwa [show base + 8 * (offW + i) = base + 8 * offW + 8 * i by omega] at hmem

/-- `TowerWritten` includes `KleinNDWritten` for any `wCurOff l` (`l ≤ 13`). -/
theorem towerWritten_of_klein {cfg : TowerConfig} {sb outPtr l a : Nat}
    (hl : l ≤ 13) (hm65 : cfg.m ≤ 65)
    (h : KleinNDWritten sb (sb + wCurOff l) cfg.m a) :
    TowerWritten cfg sb outPtr a := by
  unfold KleinNDWritten InRange at h
  unfold TowerWritten InRange
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; right; right; left
    unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE OFF_VEC_SCRATCH_END at *
    omega
  · left; exact ⟨h1, h2⟩
  · right; left
    unfold KLEIN_OFF_QCNT OFF_QCNT256 at *
    exact ⟨h1, h2⟩

theorem towerWritten_of_stack {cfg : TowerConfig} {sb outPtr a : Nat}
    (h : InRange a (sb + OFF_TOWER_STACK) (sb + OFF_TOWER_STACK + 0x1000)) :
    TowerWritten cfg sb outPtr a :=
  Or.inr (Or.inr (Or.inl h))

theorem towerWritten_of_vec {cfg : TowerConfig} {sb outPtr a : Nat}
    (h : InRange a (sb + OFF_VEC_SCRATCH) (sb + OFF_VEC_SCRATCH_END)) :
    TowerWritten cfg sb outPtr a :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem towerWritten_of_out {cfg : TowerConfig} {sb outPtr a : Nat}
    (h : InRange a outPtr (outPtr + 8 * cfg.k)) :
    TowerWritten cfg sb outPtr a :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem towerWritten_of_meta {cfg : TowerConfig} {sb outPtr l a : Nat}
    (hCfg : cfg.Valid sb) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (h : InRange a (cfg.desc l).metaPtr ((cfg.desc l).metaPtr + levelMetaBytes l (cfg.desc l).a)) :
    TowerWritten cfg sb outPtr a := by
  have hd := hCfg.hDescOk l hl1 hlL
  have h1 := h.1; have h2 := h.2
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, l, hl1, hlL, Or.inl h⟩))))

theorem towerWritten_of_data {cfg : TowerConfig} {sb outPtr l a : Nat}
    (hCfg : cfg.Valid sb) (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f)
    (h : InRange a (cfg.desc l).dataPtr ((cfg.desc l).dataPtr + levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords)) :
    TowerWritten cfg sb outPtr a := by
  have hd := hCfg.hDescOk l hl1 hlL
  have h1 := h.1; have h2 := h.2
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, l, hl1, hlL, Or.inr h⟩))))

/-- Helper: any address inside a static Region-A/B read-only table is outside `TowerWritten`! -/
private theorem not_towerWritten_of_le_off {cfg : TowerConfig} {sb outPtr a : Nat}
    (_hCfg : cfg.Valid sb)
    (hOut : outPtr + 8 * cfg.k ≤ sb ∨ sb + REGION_C_OFF + arenaTotalBytes cfg.m ≤ outPtr)
    (hlo : sb ≤ a) (hhi : a < sb + REGION_C_OFF)
    (hNotSave : a < sb + KLEIN_OFF_SAVE ∨ sb + KLEIN_OFF_SAVE + 120 ≤ a)
    (hNotQcnt : a < sb + OFF_QCNT256 ∨ sb + OFF_QCNT256 + 32 ≤ a)
    (hNotStk  : a < sb + OFF_TOWER_STACK ∨ sb + OFF_TOWER_STACK + 0x1000 ≤ a)
    (hNotVec  : a < sb + OFF_VEC_SCRATCH ∨ sb + OFF_VEC_SCRATCH_END ≤ a) :
    ¬TowerWritten cfg sb outPtr a := by
  unfold TowerWritten ArenaWritten InRange
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, _⟩) <;> omega

-- =====================================================================
-- Section 2: `TowerStaticValid` Framing under `TowerWritten`
-- =====================================================================

/-- `TowerStaticValid` is preserved verbatim by ANY write inside `TowerWritten cfg sb outPtr`! -/
theorem towerStaticValid_of_memExcept {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {sb outPtr : Nat} {s s' : State}
    (hS : TowerStaticValid regions image cfg sb outPtr s)
    (hmem : MemExcept s s' (TowerWritten cfg sb outPtr)) :
    TowerStaticValid regions image cfg sb outPtr s' := by
  have hCfg := hS.hCfg
  have hOut := hS.hOutDisj
  have hEnd := hCfg.hArenaEnd
  have hrd : ∀ a, sb ≤ a → a < sb + REGION_C_OFF →
      (a < sb + KLEIN_OFF_SAVE ∨ sb + KLEIN_OFF_SAVE + 120 ≤ a) →
      (a < sb + OFF_QCNT256 ∨ sb + OFF_QCNT256 + 32 ≤ a) →
      (a < sb + OFF_TOWER_STACK ∨ sb + OFF_TOWER_STACK + 0x1000 ≤ a) →
      (a < sb + OFF_VEC_SCRATCH ∨ sb + OFF_VEC_SCRATCH_END ≤ a) →
      rdW s' a = rdW s a := fun a hlo hhi h1 h2 h3 h4 =>
    hmem.rdW_eq (by omega) (not_towerWritten_of_le_off hCfg hOut hlo hhi h1 h2 h3 h4)
  have hDescEq : ∀ l, l ≤ cfg.L_f → ∀ off, off < 64 →
      rdW s' (sb + OFF_LEVEL_DESC + 64 * l + off) = rdW s (sb + OFF_LEVEL_DESC + 64 * l + off) :=
    fun l hl off hoff => by
      have := hCfg.hLf13
      exact hrd _ (by unfold OFF_LEVEL_DESC; omega) (by unfold OFF_LEVEL_DESC REGION_C_OFF; omega)
        (by unfold OFF_LEVEL_DESC KLEIN_OFF_SAVE; omega) (by unfold OFF_LEVEL_DESC OFF_QCNT256; omega)
        (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK; omega) (by unfold OFF_LEVEL_DESC OFF_VEC_SCRATCH; omega)
  refine ⟨hCfg, hS.hDescBuf, ?_, ?_, hS.hFlagBuf, ?_, hS.hBabaiBuf, ?_,
    hS.hMetaBuf, hS.hDataBuf, hS.hStackBuf, hS.hWCurBuf, hS.hWShiftBuf, hS.hWDecBuf,
    hS.hKleinM, hS.hKleinP, hS.hKleinSave, hS.hQcntBuf, ?_,
    hS.hS3Vout, hS.hS3Acc, hS.hS3Q, hS.hS3Rem, hS.hS3Save, hS.hpBuf, hS.hPsiBuf, hS.hTsqBuf,
    hS.hPB0Buf, hS.houtBuf, hOut, ?_⟩
  · -- RunHeaderMem
    have h0 := fun off (ho : off < 64) => by
      simpa only [Nat.mul_zero, Nat.add_zero] using hDescEq 0 (Nat.zero_le _) off ho
    rcases hS.hHeader with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
    exact ⟨(h0 0 (by decide)).trans r0, (h0 8 (by decide)).trans r1,
           (h0 16 (by decide)).trans r2, (h0 24 (by decide)).trans r3,
           (h0 32 (by decide)).trans r4, (h0 40 (by decide)).trans r5,
           (h0 48 (by decide)).trans r6, (h0 56 (by decide)).trans r7⟩
  · -- LevelDescMem
    intro l hl1 hlL
    rcases hS.hDescMem l hl1 hlL with ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩
    exact ⟨(hDescEq l hlL 0 (by decide)).trans r0, (hDescEq l hlL 8 (by decide)).trans r1,
           (hDescEq l hlL 16 (by decide)).trans r2, (hDescEq l hlL 24 (by decide)).trans r3,
           (hDescEq l hlL 32 (by decide)).trans r4, (hDescEq l hlL 40 (by decide)).trans r5,
           (hDescEq l hlL 48 (by decide)).trans r6, (hDescEq l hlL 56 (by decide)).trans r7⟩
  · -- FlagTbl
    intro l hl1 hlL i hi
    have hd := hCfg.hDescOk l hl1 hlL
    have he1 : rdW s' ((cfg.desc l).flagTblPtr + 16 * i) = rdW s ((cfg.desc l).flagTblPtr + 16 * i) :=
      hrd _ (by unfold OFF_FLAGS at *; omega) (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
        (by unfold OFF_FLAGS KLEIN_OFF_SAVE at *; omega) (by unfold OFF_LEVEL_DESC OFF_QCNT256 at *; omega)
        (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega) (by unfold OFF_LEVEL_DESC OFF_VEC_SCRATCH at *; omega)
    have he2 : rdW s' ((cfg.desc l).flagTblPtr + 16 * i + 8) = rdW s ((cfg.desc l).flagTblPtr + 16 * i + 8) :=
      hrd _ (by unfold OFF_FLAGS at *; omega) (by unfold OFF_LEVEL_DESC REGION_C_OFF at *; omega)
        (by unfold OFF_FLAGS KLEIN_OFF_SAVE at *; omega) (by unfold OFF_LEVEL_DESC OFF_QCNT256 at *; omega)
        (by unfold OFF_LEVEL_DESC OFF_TOWER_STACK at *; omega) (by unfold OFF_LEVEL_DESC OFF_VEC_SCRATCH at *; omega)
    rw [he1, he2]; exact hS.hFlagMem l hl1 hlL i hi
  · -- Babai StateValid
    intro l hl1 hlL
    have hd := hCfg.hDescOk l hl1 hlL
    apply stateValid_of_mem_eq (hS.hBabaiMem l hl1 hlL)
    intro i hi
    have hsb : 8 * stateWords cfg.m = stateBytes cfg.m := rfl
    exact hrd _ (by unfold OFF_BABAI_STATES at *; omega) (by unfold OFF_M_KLEIN REGION_C_OFF at *; omega)
      (by unfold OFF_M_KLEIN KLEIN_OFF_SAVE at *; omega) (by unfold OFF_M_KLEIN OFF_QCNT256 at *; omega)
      (by unfold OFF_M_KLEIN OFF_TOWER_STACK at *; omega) (by unfold OFF_M_KLEIN OFF_VEC_SCRATCH at *; omega)
  · -- KleinNDMemValid
    intro l hl
    obtain ⟨hm1, hm65, hMbuf, hPbuf, hSbuf, hQbuf, hObuf, hdisj, hMval, hPval⟩ := hS.hKleinMem l hl
    have htri : kleinTriWords cfg.m ≤ 2080 := by
      unfold kleinTriWords
      have : cfg.m * (cfg.m - 1) ≤ 65 * 64 := Nat.mul_le_mul hm65 (by omega)
      omega
    refine ⟨hm1, hm65, hMbuf, hPbuf, hSbuf, hQbuf, hObuf, hdisj, ?_, ?_⟩
    · intro j i hji him
      have hidx := kleinMIndex_lt_tri hji him
      have he1 : rdW s' (sb + KLEIN_OFF_M + 16 * kleinMIndex cfg.m j i) =
          rdW s (sb + KLEIN_OFF_M + 16 * kleinMIndex cfg.m j i) :=
        hrd _ (by unfold KLEIN_OFF_M; omega) (by unfold KLEIN_OFF_M REGION_C_OFF; omega)
          (by unfold KLEIN_OFF_M KLEIN_OFF_SAVE; omega) (by unfold KLEIN_OFF_M OFF_QCNT256; omega)
          (by unfold KLEIN_OFF_M OFF_TOWER_STACK; omega) (by unfold KLEIN_OFF_M OFF_VEC_SCRATCH; omega)
      have he2 : rdW s' (sb + KLEIN_OFF_M + 16 * kleinMIndex cfg.m j i + 8) =
          rdW s (sb + KLEIN_OFF_M + 16 * kleinMIndex cfg.m j i + 8) :=
        hrd _ (by unfold KLEIN_OFF_M; omega) (by unfold KLEIN_OFF_M REGION_C_OFF; omega)
          (by unfold KLEIN_OFF_M KLEIN_OFF_SAVE; omega) (by unfold KLEIN_OFF_M OFF_QCNT256; omega)
          (by unfold KLEIN_OFF_M OFF_TOWER_STACK; omega) (by unfold KLEIN_OFF_M OFF_VEC_SCRATCH; omega)
      rw [he1, he2]; exact hMval j i hji him
    · intro j hj
      have hpe : ∀ off, off < 32 →
          rdW s' (sb + KLEIN_OFF_PARAMS + 32 * j + off) = rdW s (sb + KLEIN_OFF_PARAMS + 32 * j + off) :=
        fun off hoff =>
          hrd _ (by unfold KLEIN_OFF_PARAMS; omega) (by unfold KLEIN_OFF_PARAMS REGION_C_OFF; omega)
            (by unfold KLEIN_OFF_PARAMS KLEIN_OFF_SAVE; omega) (by unfold KLEIN_OFF_PARAMS OFF_QCNT256; omega)
            (by unfold KLEIN_OFF_PARAMS OFF_TOWER_STACK; omega) (by unfold KLEIN_OFF_PARAMS OFF_VEC_SCRATCH; omega)
      rcases hPval j hj with ⟨p0, p1, p2, p3⟩
      exact ⟨(hpe 0 (by decide)).trans p0, (hpe 8 (by decide)).trans p1,
             (hpe 16 (by decide)).trans p2, (hpe 24 (by decide)).trans p3⟩
  · -- hpPos
    have hpeq : getU s' (sb + OFF_P_LIMBS) 4 = getU s (sb + OFF_P_LIMBS) 4 := by
      apply getU_congr; intro j hj
      exact hrd _ (by unfold OFF_P_LIMBS; omega) (by unfold OFF_P_LIMBS REGION_C_OFF; omega)
        (by unfold OFF_P_LIMBS KLEIN_OFF_SAVE; omega) (by unfold OFF_P_LIMBS OFF_QCNT256; omega)
        (by unfold OFF_P_LIMBS OFF_TOWER_STACK; omega) (by unfold OFF_P_LIMBS OFF_VEC_SCRATCH; omega)
    rw [hpeq]; exact hS.hpPos

-- =====================================================================
-- Section 3: `TowerMemValid` Preservation & Arena Mutation Lemmas
-- =====================================================================

/-- Helper: `OneSlotMemValid` preserved when neither `metaPtr` nor `dataPtr` is written. -/
theorem oneSlotMemValid_of_mem_eq {d : Nat} {s s' : State}
    {metaBase dataBase a slotWords shift epoch : Nat} {st : Babai2MParams d}
    {table : Nat → Option (Fin d → Int)}
    (h : OneSlotMemValid s metaBase dataBase a slotWords shift epoch st table)
    (hMeta : ∀ c, c < 2 ^ a → rdMeta16 s' metaBase c = rdMeta16 s metaBase c)
    (hData : ∀ c, c < 2 ^ a → ∀ i, i < wordsPerVec st.B →
      rdW s' (oneSlotDataAddr dataBase slotWords c + 8 * i) =
      rdW s (oneSlotDataAddr dataBase slotWords c + 8 * i)) :
    OneSlotMemValid s' metaBase dataBase a slotWords shift epoch st table := by
  refine ⟨h.1, fun c hc => ?_⟩
  have hmc := h.2 c hc
  cases ht : table c with
  | none => rw [ht] at hmc; rw [hMeta c hc]; exact hmc
  | some w =>
    rw [ht] at hmc
    rcases hmc with ⟨hm, hdvd, hsafe, p, henc, hpack⟩
    exact ⟨(hMeta c hc).trans hm, hdvd, hsafe, p, henc, packedMemEq_of_mem_eq hpack (hData c hc)⟩

/-- Helper: `FifoMemValid` preserved when neither `metaPtr` nor `dataPtr` is written. -/
theorem fifoMemValid_of_mem_eq {d : Nat} {s s' : State}
    {metaBase dataBase a cap slotWords shift epoch : Nat} {st : Babai2MParams d}
    {queues : Nat → List (Fin d → Int)}
    (h : FifoMemValid s metaBase dataBase a cap slotWords shift epoch st queues)
    (hMeta : ∀ c, c < 2 ^ a → rdMeta32 s' metaBase c = rdMeta32 s metaBase c)
    (hData : ∀ c, c < 2 ^ a → ∀ slotIdx, slotIdx < cap → ∀ i, i < wordsPerVec st.B →
      rdW s' (fifoSlotAddr dataBase cap slotWords c slotIdx + 8 * i) =
      rdW s (fifoSlotAddr dataBase cap slotWords c slotIdx + 8 * i)) :
    FifoMemValid s' metaBase dataBase a cap slotWords shift epoch st queues := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun c hc => ?_⟩
  have hmc := h.2.2.2 c hc
  rw [hMeta c hc]
  refine ⟨hmc.1, hmc.2.1, hmc.2.2.1, fun i hi => ?_⟩
  rcases hmc.2.2.2 i hi with ⟨hdvd, hsafe, p, henc, hpack⟩
  have hslotLt : ((fifoState (rdMeta32 s metaBase c) epoch).1 + i) % cap < cap :=
    Nat.mod_lt _ (by omega)
  exact ⟨hdvd, hsafe, p, henc, packedMemEq_of_mem_eq hpack (hData c hc _ hslotLt)⟩

/-- `TowerMemValid` (with same `arena`, updated `q'`) is preserved by ANY write disjoint from Region C
(e.g. `KleinNDWritten`, stack, vector scratch, Step 3 scratch, or `outPtr`)! -/
theorem towerMemValid_of_nonArenaWrite {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {sb outPtr curEpoch q q' : Nat} {s s' : State}
    {arena : TowerArenaState cfg.m}
    (hM : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hW : MemExcept s s' (TowerWritten cfg sb outPtr))
    (hNoArena : ∀ a, a < 2 ^ 64 →
      sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes cfg.m →
      rdW s' a = rdW s a)
    (hQ' : qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                      (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q') :
    TowerMemValid regions image cfg sb outPtr curEpoch s' arena q' := by
  have hCfg := hM.hStatic.hCfg
  have hEnd := hCfg.hArenaEnd
  refine ⟨hM.hEpoch1, hM.hEpochLt, towerStaticValid_of_memExcept hM.hStatic hW, hQ', ?_, ?_, ?_⟩
  · intro l hl1 hlL hne2
    have hd := hCfg.hDescOk l hl1 hlL
    have hmb : levelMetaBytes l (cfg.desc l).a = 2 * 2 ^ (cfg.desc l).a := by
      unfold levelMetaBytes
      have hf : (l == 2) = false := beq_eq_false_iff_ne.mpr hne2
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdb : levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords =
        8 * cfg.slotWords * 2 ^ (cfg.desc l).a := by
      unfold levelDataBytes
      have hf : (l == 2) = false := beq_eq_false_iff_ne.mpr hne2
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
    have hOS := hM.hOneSlot l hl1 hlL hne2
    refine ⟨oneSlotMemValid_of_mem_eq hOS.1 (fun c hc => ?_) (fun c hc i hi => ?_), hOS.2⟩
    · unfold rdMeta16
      have hdiv : 8 * (c / 4) < levelMetaBytes l (cfg.desc l).a := by omega
      rw [hNoArena _ (by omega) (by omega) (by omega)]
    · unfold oneSlotDataAddr
      have hleW : wordsPerVec (cfg.babai l).B ≤ cfg.slotWords := hd.2.2.2.2.2.2.2.2.2.1
      have hmul : (c * cfg.slotWords + i) < cfg.slotWords * 2 ^ (cfg.desc l).a := by
        have h1 : (c + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc l).a * cfg.slotWords :=
          Nat.mul_le_mul_right _ hc
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc l).a)] at h1; omega
      have hltD : 8 * (c * cfg.slotWords) + 8 * i < levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords := by
        rw [hdb, Nat.mul_assoc]; omega
      exact hNoArena _ (by omega) (by omega) (by omega)
  · intro l hl23
    have hl1 : 1 ≤ l := by omega
    have hlL : l ≤ cfg.L_f := by have := hCfg.hLf4; omega
    have hd := hCfg.hDescOk l hl1 hlL
    have hmb : levelMetaBytes l (cfg.desc l).a = 4 * 2 ^ (cfg.desc l).a := by
      unfold levelMetaBytes
      have ht : (l == 2) = true := by subst hl23; decide
      rw [ht]; simp only [↓reduceIte]
    have hdb : levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords =
        cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l).a := by
      unfold levelDataBytes
      have ht : (l == 2) = true := by subst hl23; decide
      rw [ht]; simp only [↓reduceIte]
    have hFF := hM.hFifo l hl23
    refine ⟨fifoMemValid_of_mem_eq hFF.1 (fun c hc => ?_) (fun c hc slotIdx hsl i hi => ?_), hFF.2⟩
    · unfold rdMeta32
      have hdiv : 8 * (c / 2) < levelMetaBytes l (cfg.desc l).a := by omega
      rw [hNoArena _ (by omega) (by omega) (by omega)]
    · unfold fifoSlotAddr
      have hleW : wordsPerVec (cfg.babai l).B ≤ cfg.slotWords := hd.2.2.2.2.2.2.2.2.2.1
      have h1 : c * cfg.fifoCap + slotIdx + 1 ≤ 2 ^ (cfg.desc l).a * cfg.fifoCap := by
        have h' : (c + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc l).a * cfg.fifoCap := Nat.mul_le_mul_right _ hc
        rw [Nat.add_mul, Nat.one_mul] at h'; omega
      have h2 : (c * cfg.fifoCap + slotIdx) * cfg.slotWords + i <
          (2 ^ (cfg.desc l).a * cfg.fifoCap) * cfg.slotWords := by
        have h' : (c * cfg.fifoCap + slotIdx + 1) * cfg.slotWords ≤
            (2 ^ (cfg.desc l).a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1
        rw [Nat.add_mul, Nat.one_mul] at h'; omega
      have h3 : 8 * ((c * cfg.fifoCap + slotIdx) * cfg.slotWords) + 8 * i <
          levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords := by
        rw [hdb]
        have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l).a =
            8 * ((2 ^ (cfg.desc l).a * cfg.fifoCap) * cfg.slotWords) := by ring
        rw [hre]; omega
      exact hNoArena _ (by omega) (by omega) (by omega)
  · intro l hl1 hlL
    have hd := hCfg.hDescOk l hl1 hlL
    have hT := hM.hTags l hl1 hlL
    split_ifs with h23
    · rw [ite_eq_left h23] at hT
      have hmb : levelMetaBytes l (cfg.desc l).a = 4 * 2 ^ (cfg.desc l).a := by
        unfold levelMetaBytes; have ht : (l == 2) = true := by subst h23; decide
        rw [ht]; simp only [↓reduceIte]
      intro c hc; unfold rdMeta32
      have hdiv : 8 * (c / 2) < levelMetaBytes l (cfg.desc l).a := by omega
      rw [hNoArena _ (by omega) (by omega) (by omega)]; exact hT c hc
    · simp only [h23, ↓reduceIte] at hT
      have hmb : levelMetaBytes l (cfg.desc l).a = 2 * 2 ^ (cfg.desc l).a := by
        unfold levelMetaBytes
        have hf : (l == 2) = false := beq_eq_false_iff_ne.mpr h23
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      intro c hc; unfold rdMeta16
      have hdiv : 8 * (c / 4) < levelMetaBytes l (cfg.desc l).a := by omega
      rw [hNoArena _ (by omega) (by omega) (by omega)]; exact hT c hc

/-- Exact 1-slot metadata + Babai slot update (`l ∈ {1} ∪ [4..L_f]`, `c < 2^{a_l}`):
updates `(l, c)` from `none` to `some w` (on MISS) or `some _` to `none` (on HIT)! -/
theorem towerMemValid_oneSlot_update {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {sb outPtr curEpoch q l c : Nat} {s s' : State}
    {arena : TowerArenaState cfg.m} {vNew : Option (Fin cfg.m → Int)}
    (hM : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (hne2 : l ≠ 2)
    (hc : c < 2 ^ (cfg.desc l).a)
    (hW : MemExcept s s' (TowerWritten cfg sb outPtr))
    (hOnlyL : ∀ a, a < 2 ^ 64 →
      sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes cfg.m →
      (a < (cfg.desc l).metaPtr ∨ (cfg.desc l).metaPtr + levelMetaBytes l (cfg.desc l).a ≤ a) →
      (a < oneSlotDataAddr (cfg.desc l).dataPtr cfg.slotWords c ∨
       oneSlotDataAddr (cfg.desc l).dataPtr cfg.slotWords c + 8 * cfg.slotWords ≤ a) →
      rdW s' a = rdW s a)
    (hMetaOther : ∀ c', c' < 2 ^ (cfg.desc l).a → c' ≠ c →
      rdMeta16 s' (cfg.desc l).metaPtr c' = rdMeta16 s (cfg.desc l).metaPtr c')
    (hNewC : match vNew with
      | none => rdMeta16 s' (cfg.desc l).metaPtr c ≠ occTag16 curEpoch ∧
          (rdMeta16 s' (cfg.desc l).metaPtr c).toNat / 2 ≤ curEpoch
      | some w =>
        rdMeta16 s' (cfg.desc l).metaPtr c = occTag16 curEpoch ∧
        cfg.lvlMem (l + 1) w ∧ VecRange59 w ∧
        towerCoset cfg l w = c ∧
        Tier1Safe (cfg.babai l) (fun j => w j / (2 ^ (cfg.desc l).shift : Int)) ∧
        ∃ p : (cfg.babai l).PackedVec,
          (cfg.babai l).encode (fun j => w j / (2 ^ (cfg.desc l).shift : Int)) = some p ∧
          PackedMemEq s' (oneSlotDataAddr (cfg.desc l).dataPtr cfg.slotWords c) (cfg.babai l).B p)
    (hQsame : qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                         (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q) :
    TowerMemValid regions image cfg sb outPtr curEpoch s' (arena.setOneSlot l c vNew) q := by
  have hCfg := hM.hStatic.hCfg
  have hEnd := hCfg.hArenaEnd
  have hdl := hCfg.hDescOk l hl1 hlL
  have hSlotInData : (cfg.desc l).dataPtr ≤ oneSlotDataAddr (cfg.desc l).dataPtr cfg.slotWords c ∧
      oneSlotDataAddr (cfg.desc l).dataPtr cfg.slotWords c + 8 * cfg.slotWords ≤
        (cfg.desc l).dataPtr + levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords := by
    have hdb : levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords =
        8 * cfg.slotWords * 2 ^ (cfg.desc l).a := by
      unfold levelDataBytes
      have hf : (l == 2) = false := beq_eq_false_iff_ne.mpr hne2
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
    have h1 : (c + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc l).a * cfg.slotWords := Nat.mul_le_mul_right _ hc
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc l).a)] at h1
    unfold oneSlotDataAddr; rw [hdb, Nat.mul_assoc]; omega
  refine ⟨hM.hEpoch1, hM.hEpochLt, towerStaticValid_of_memExcept hM.hStatic hW, hQsame, ?_, ?_, ?_⟩
  · intro l' hl1' hlL' hne2'
    by_cases hll : l' = l
    · subst hll
      have hOS := hM.hOneSlot l' hl1' hlL' hne2'
      refine ⟨⟨hOS.1.1, fun c' hc' => ?_⟩, fun c' hc' w hw => ?_⟩
      · unfold TowerArenaState.setOneSlot
        by_cases hcc : c' = c
        · subst hcc; simp only [and_self, ↓reduceIte]
          cases vNew with
          | none => exact hNewC.1
          | some w =>
            rcases hNewC with ⟨hm, hmem, _, _, hsafe, p, henc, hpack⟩
            exact ⟨hm, hCfg.hLvlDiv l' hl1' hlL' w hmem, hsafe, p, henc, hpack⟩
        · simp only [hcc, and_false, ↓reduceIte]
          have hmc := hOS.1.2 c' hc'
          cases ht : arena.oneSlot l' c' with
          | none => rw [ht] at hmc; rw [hMetaOther c' hc' hcc]; exact hmc
          | some wOld =>
            rw [ht] at hmc
            rcases hmc with ⟨hm, hdvd, hsafe, p, henc, hpack⟩
            refine ⟨(hMetaOther c' hc' hcc).trans hm, hdvd, hsafe, p, henc, packedMemEq_of_mem_eq hpack fun i hi => ?_⟩
            have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hdl.2.2.2.2.2.2.2.2.2.1
            have hDisjSlot : oneSlotDataAddr (cfg.desc l').dataPtr cfg.slotWords c' + 8 * i <
                oneSlotDataAddr (cfg.desc l').dataPtr cfg.slotWords c ∨
                oneSlotDataAddr (cfg.desc l').dataPtr cfg.slotWords c + 8 * cfg.slotWords ≤
                oneSlotDataAddr (cfg.desc l').dataPtr cfg.slotWords c' + 8 * i := by
              unfold oneSlotDataAddr
              rcases lt_or_gt_of_ne hcc with hlt | hgt
              · left
                have h1 : (c' + 1) * cfg.slotWords ≤ c * cfg.slotWords := Nat.mul_le_mul_right _ hlt
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              · right
                have h1 : (c + 1) * cfg.slotWords ≤ c' * cfg.slotWords := Nat.mul_le_mul_right _ hgt
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
            have hInData' : (cfg.desc l').dataPtr ≤ oneSlotDataAddr (cfg.desc l').dataPtr cfg.slotWords c' + 8 * i ∧
                oneSlotDataAddr (cfg.desc l').dataPtr cfg.slotWords c' + 8 * i <
                  (cfg.desc l').dataPtr + levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
              have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
                  8 * cfg.slotWords * 2 ^ (cfg.desc l').a := by
                unfold levelDataBytes
                have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr hne2'
                rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
              have h1 : (c' + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc l').a * cfg.slotWords := Nat.mul_le_mul_right _ hc'
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc l').a)] at h1
              unfold oneSlotDataAddr; rw [hdb, Nat.mul_assoc]; omega
            have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            exact hOnlyL _ (by omega) (by omega) (by omega) (by omega) hDisjSlot
      · unfold TowerArenaState.setOneSlot at hw
        by_cases hcc : c' = c
        · subst hcc; simp only [and_self, ↓reduceIte] at hw
          cases vNew with
          | none => cases hw
          | some w0 =>
            injection hw with hwEq; subst hwEq
            exact ⟨hNewC.2.1, hNewC.2.2.1, hNewC.2.2.2.1⟩
        · simp only [hcc, and_false, ↓reduceIte] at hw
          exact hOS.2 c' hc' w hw
    · -- l' ≠ l: completely disjoint in Region C!
      have hd' := hCfg.hDescOk l' hl1' hlL'
      have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
      have hDD := hCfg.hDisjData l' l hl1' hlL' hl1 hlL hll
      have hMD1 := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
      have hMD2 := hCfg.hDisjMD l l' hl1 hlL hl1' hlL'
      have hOS := hM.hOneSlot l' hl1' hlL' hne2'
      have hmb : levelMetaBytes l' (cfg.desc l').a = 2 * 2 ^ (cfg.desc l').a := by
        unfold levelMetaBytes
        have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr hne2'
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
          8 * cfg.slotWords * 2 ^ (cfg.desc l').a := by
        unfold levelDataBytes
        have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr hne2'
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
      have heqOS : (arena.setOneSlot l c vNew).oneSlot l' = arena.oneSlot l' :=
        funext fun x => by unfold TowerArenaState.setOneSlot; simp only [hll, false_and, ↓reduceIte]
      rw [heqOS]
      refine ⟨oneSlotMemValid_of_mem_eq hOS.1 (fun c' hc' => ?_) (fun c' hc' i hi => ?_), hOS.2⟩
      · unfold rdMeta16
        have hdiv : 8 * (c' / 4) < levelMetaBytes l' (cfg.desc l').a := by omega
        rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      · unfold oneSlotDataAddr
        have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hd'.2.2.2.2.2.2.2.2.2.1
        have h1 : (c' + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc l').a * cfg.slotWords := Nat.mul_le_mul_right _ hc'
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc l').a)] at h1
        have hltD : 8 * (c' * cfg.slotWords) + 8 * i < levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
          rw [hdb, Nat.mul_assoc]; omega
        exact hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- FIFO levels `{2, 3}` are strictly distinct from `l`!
    intro l' hl23
    have hl1' : 1 ≤ l' := by omega
    have hlL' : l' ≤ cfg.L_f := by have := hCfg.hLf4; omega
    have hll : l' ≠ l := by omega
    have hd' := hCfg.hDescOk l' hl1' hlL'
    have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
    have hDD := hCfg.hDisjData l' l hl1' hlL' hl1 hlL hll
    have hMD1 := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
    have hMD2 := hCfg.hDisjMD l l' hl1 hlL hl1' hlL'
    have hFF := hM.hFifo l' hl23
    have hmb : levelMetaBytes l' (cfg.desc l').a = 4 * 2 ^ (cfg.desc l').a := by
      unfold levelMetaBytes
      have ht : (l' == 2) = true := by subst hl23; decide
      rw [ht]; simp only [↓reduceIte]
    have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
        cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a := by
      unfold levelDataBytes
      have ht : (l' == 2) = true := by subst hl23; decide
      rw [ht]; simp only [↓reduceIte]
    refine ⟨fifoMemValid_of_mem_eq hFF.1 (fun c' hc' => ?_) (fun c' hc' slotIdx hsl i hi => ?_), hFF.2⟩
    · unfold rdMeta32
      have hdiv : 8 * (c' / 2) < levelMetaBytes l' (cfg.desc l').a := by omega
      rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    · unfold fifoSlotAddr
      have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hd'.2.2.2.2.2.2.2.2.2.1
      have h1 : c' * cfg.fifoCap + slotIdx + 1 ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := by
        have h' : (c' + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := Nat.mul_le_mul_right _ hc'
        rw [Nat.add_mul, Nat.one_mul] at h'; omega
      have h2 : (c' * cfg.fifoCap + slotIdx) * cfg.slotWords + i <
          (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := by
        have h' : (c' * cfg.fifoCap + slotIdx + 1) * cfg.slotWords ≤
            (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1
        rw [Nat.add_mul, Nat.one_mul] at h'; omega
      have h3 : 8 * ((c' * cfg.fifoCap + slotIdx) * cfg.slotWords) + 8 * i <
          levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
        rw [hdb]
        have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a =
            8 * ((2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords) := by ring
        rw [hre]; omega
      exact hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro l' hl1' hlL'
    have hd' := hCfg.hDescOk l' hl1' hlL'
    have hT := hM.hTags l' hl1' hlL'
    split_ifs with h23'
    · rw [ite_eq_left h23'] at hT
      have hll : l' ≠ l := by omega
      have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
      have hMD1 := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
      have hmb : levelMetaBytes l' (cfg.desc l').a = 4 * 2 ^ (cfg.desc l').a := by
        unfold levelMetaBytes; have ht : (l' == 2) = true := by subst h23'; decide
        rw [ht]; simp only [↓reduceIte]
      intro c' hc'; unfold rdMeta32
      have hdiv : 8 * (c' / 2) < levelMetaBytes l' (cfg.desc l').a := by omega
      rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'
    · simp only [h23', ↓reduceIte] at hT
      by_cases hll : l' = l
      · subst hll
        intro c' hc'
        by_cases hcc : c' = c
        · subst hcc
          cases vNew with
          | none => exact hNewC.2
          | some _ =>
            rw [hNewC.1]; unfold occTag16; rw [bv64_toNat_eq (by have := hM.hEpochLt; omega)]; omega
        · rw [hMetaOther c' hc' hcc]; exact hT c' hc'
      · have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
        have hMD1 := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
        have hmb : levelMetaBytes l' (cfg.desc l').a = 2 * 2 ^ (cfg.desc l').a := by
          unfold levelMetaBytes
          have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr h23'
          rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
        intro c' hc'; unfold rdMeta16
        have hdiv : 8 * (c' / 4) < levelMetaBytes l' (cfg.desc l').a := by omega
        rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'

/-- Exact FIFO metadata + Babai slot push (`l ∈ {2, 3}`, `c < 2^{a_l}`, `(arena.fifo l c).length < fifoCap`):
appends `w` at logical slot `(hd + cnt) % fifoCap` and updates metadata lane `c`! -/
theorem towerMemValid_fifo_push {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {sb outPtr curEpoch q l c : Nat} {s s' : State}
    {arena : TowerArenaState cfg.m} {w : Fin cfg.m → Int} {p : (cfg.babai l).PackedVec}
    (hM : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hl23 : l = 2) (hc : c < 2 ^ (cfg.desc l).a)
    (hltCap : (arena.fifo l c).length < cfg.fifoCap)
    (hW : MemExcept s s' (TowerWritten cfg sb outPtr))
    (hOnlyL : ∀ a, a < 2 ^ 64 →
      sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes cfg.m →
      (a < (cfg.desc l).metaPtr ∨ (cfg.desc l).metaPtr + levelMetaBytes l (cfg.desc l).a ≤ a) →
      let tailIdx := ((fifoState (rdMeta32 s (cfg.desc l).metaPtr c) curEpoch).1 + (arena.fifo l c).length) % cfg.fifoCap
      (a < fifoSlotAddr (cfg.desc l).dataPtr cfg.fifoCap cfg.slotWords c tailIdx ∨
       fifoSlotAddr (cfg.desc l).dataPtr cfg.fifoCap cfg.slotWords c tailIdx + 8 * cfg.slotWords ≤ a) →
      rdW s' a = rdW s a)
    (hMetaOther : ∀ c', c' < 2 ^ (cfg.desc l).a → c' ≠ c →
      rdMeta32 s' (cfg.desc l).metaPtr c' = rdMeta32 s (cfg.desc l).metaPtr c')
    (hMetaC : rdMeta32 s' (cfg.desc l).metaPtr c =
      packFifoMeta curEpoch (fifoState (rdMeta32 s (cfg.desc l).metaPtr c) curEpoch).1
        ((arena.fifo l c).length + 1))
    (hMemW : cfg.lvlMem (l + 1) w) (hRngW : VecRange59 w) (hCosW : towerCoset cfg l w = c)
    (hSafeW : Tier1Safe (cfg.babai l) (fun j => w j / (2 ^ (cfg.desc l).shift : Int)))
    (hEncW : (cfg.babai l).encode (fun j => w j / (2 ^ (cfg.desc l).shift : Int)) = some p)
    (hPackW : PackedMemEq s'
      (fifoSlotAddr (cfg.desc l).dataPtr cfg.fifoCap cfg.slotWords c
        (((fifoState (rdMeta32 s (cfg.desc l).metaPtr c) curEpoch).1 + (arena.fifo l c).length) % cfg.fifoCap))
      (cfg.babai l).B p)
    (hQsame : qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                         (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q) :
    TowerMemValid regions image cfg sb outPtr curEpoch s' (arena.setFifo l c (arena.fifo l c ++ [w])) q := by
  have hCfg := hM.hStatic.hCfg
  have hEnd := hCfg.hArenaEnd
  have hl1 : 1 ≤ l := by omega
  have hlL : l ≤ cfg.L_f := by have := hCfg.hLf4; omega
  have hdl := hCfg.hDescOk l hl1 hlL
  have hFFl := hM.hFifo l hl23
  have hstC := hFFl.1.2.2.2 c hc
  set hd := (fifoState (rdMeta32 s (cfg.desc l).metaPtr c) curEpoch).1
  set cnt := (arena.fifo l c).length
  set tailIdx := (hd + cnt) % cfg.fifoCap
  have htailLt : tailIdx < cfg.fifoCap := Nat.mod_lt _ hCfg.hCap1
  have hSlotInData : (cfg.desc l).dataPtr ≤ fifoSlotAddr (cfg.desc l).dataPtr cfg.fifoCap cfg.slotWords c tailIdx ∧
      fifoSlotAddr (cfg.desc l).dataPtr cfg.fifoCap cfg.slotWords c tailIdx + 8 * cfg.slotWords ≤
        (cfg.desc l).dataPtr + levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords := by
    have hdb : levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords =
        cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l).a := by
      unfold levelDataBytes
      have ht : (l == 2) = true := by subst hl23; decide
      rw [ht]; simp only [↓reduceIte]
    have h1 : c * cfg.fifoCap + tailIdx + 1 ≤ 2 ^ (cfg.desc l).a * cfg.fifoCap := by
      have h' : (c + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc l).a * cfg.fifoCap := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul, Nat.one_mul] at h'; omega
    have h2 : (c * cfg.fifoCap + tailIdx) * cfg.slotWords + cfg.slotWords ≤
        (2 ^ (cfg.desc l).a * cfg.fifoCap) * cfg.slotWords := by
      have h' : (c * cfg.fifoCap + tailIdx + 1) * cfg.slotWords ≤
          (2 ^ (cfg.desc l).a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h'; exact h'
    have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l).a =
        8 * ((2 ^ (cfg.desc l).a * cfg.fifoCap) * cfg.slotWords) := by ring
    unfold fifoSlotAddr; rw [hdb, hre]; omega
  refine ⟨hM.hEpoch1, hM.hEpochLt, towerStaticValid_of_memExcept hM.hStatic hW, hQsame, ?_, ?_, ?_⟩
  · -- 1-slot levels `l' ∉ {2, 3}` are strictly distinct from `l`
    intro l' hl1' hlL' hne2'
    have hll : l' ≠ l := by omega
    have hd' := hCfg.hDescOk l' hl1' hlL'
    have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
    have hDD := hCfg.hDisjData l' l hl1' hlL' hl1 hlL hll
    have hMD1 := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
    have hMD2 := hCfg.hDisjMD l l' hl1 hlL hl1' hlL'
    have hOS := hM.hOneSlot l' hl1' hlL' hne2'
    have hmb : levelMetaBytes l' (cfg.desc l').a = 2 * 2 ^ (cfg.desc l').a := by
      unfold levelMetaBytes
      have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr hne2'
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
        8 * cfg.slotWords * 2 ^ (cfg.desc l').a := by
      unfold levelDataBytes
      have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr hne2'
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
    refine ⟨oneSlotMemValid_of_mem_eq hOS.1 (fun c' hc' => ?_) (fun c' hc' i hi => ?_), hOS.2⟩
    · unfold rdMeta16
      have hdiv : 8 * (c' / 4) < levelMetaBytes l' (cfg.desc l').a := by omega
      rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    · unfold oneSlotDataAddr
      have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hd'.2.2.2.2.2.2.2.2.2.1
      have h1 : (c' + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc l').a * cfg.slotWords := Nat.mul_le_mul_right _ hc'
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc l').a)] at h1
      have hltD : 8 * (c' * cfg.slotWords) + 8 * i < levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
        rw [hdb, Nat.mul_assoc]; omega
      exact hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- FIFO levels `{2, 3}`
    intro l' hl23'
    by_cases hll : l' = l
    · subst hll
      refine ⟨⟨hFFl.1.1, hFFl.1.2.1, hFFl.1.2.2.1, fun c' hc' => ?_⟩, fun c' hc' w' hw' => ?_⟩
      · by_cases hcc : c' = c
        · subst hcc
          have heqL : (arena.setFifo l' c' (arena.fifo l' c' ++ [w])).fifo l' c' = arena.fifo l' c' ++ [w] := by
            unfold TowerArenaState.setFifo; simp only [and_self, ↓reduceIte]
          rw [heqL]
          have hst' : fifoState (rdMeta32 s' (cfg.desc l').metaPtr c') curEpoch = (hd, cnt + 1) := by
            rw [hMetaC]; unfold fifoState
            have hu := unpack_packFifoMeta (epoch := curEpoch) (head := hd) (count := cnt + 1)
              (by have := hM.hEpochLt; omega) (by have := hstC.1; have := hCfg.hCap128; omega)
              (by have := hCfg.hCap128; omega)
            rw [hu.1, hu.2.1, hu.2.2]; simp only [↓reduceIte]
          rw [hst']; dsimp only
          refine ⟨hstC.1, by simp only [List.length_append, List.length_singleton]; rfl,
            by simp only [List.length_append, List.length_singleton]; omega, fun i hi => ?_⟩
          have hi' : i < cnt + 1 := by simpa only [List.length_append, List.length_singleton] using hi
          by_cases hil : i < cnt
          · have hget : (arena.fifo l' c' ++ [w])[i]'hi = (arena.fifo l' c')[i]'hil :=
              List.getElem_append_left hil
            rw [hget]
            rcases hstC.2.2.2 i hil with ⟨hdvd, hsafe, p0, henc0, hpack0⟩
            refine ⟨hdvd, hsafe, p0, henc0, packedMemEq_of_mem_eq hpack0 fun j hj => ?_⟩
            have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hdl.2.2.2.2.2.2.2.2.2.1
            have hslotNe : (hd + i) % cfg.fifoCap ≠ tailIdx := by
              intro heq
              dsimp only [tailIdx] at heq
              have hlt1 : hd + i < 2 * cfg.fifoCap := by have := hstC.1; omega
              have hlt2 : hd + cnt < 2 * cfg.fifoCap := by have := hstC.1; omega
              by_cases h1 : hd + i < cfg.fifoCap <;> by_cases h2 : hd + cnt < cfg.fifoCap
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
              · have hm2 : (hd + cnt) % cfg.fifoCap = hd + cnt - cfg.fifoCap := by
                  conv_lhs => rw [show hd + cnt = (hd + cnt - cfg.fifoCap) + cfg.fifoCap by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [Nat.mod_eq_of_lt h1, hm2] at heq; omega
              · omega
              · have hm1 : (hd + i) % cfg.fifoCap = hd + i - cfg.fifoCap := by
                  conv_lhs => rw [show hd + i = (hd + i - cfg.fifoCap) + cfg.fifoCap by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hm2 : (hd + cnt) % cfg.fifoCap = hd + cnt - cfg.fifoCap := by
                  conv_lhs => rw [show hd + cnt = (hd + cnt - cfg.fifoCap) + cfg.fifoCap by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hm1, hm2] at heq; omega
            have hDisjSlot : fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' ((hd + i) % cfg.fifoCap) + 8 * j <
                fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' tailIdx ∨
                fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' tailIdx + 8 * cfg.slotWords ≤
                fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' ((hd + i) % cfg.fifoCap) + 8 * j := by
              unfold fifoSlotAddr
              rcases lt_or_gt_of_ne hslotNe with hlt | hgt
              · left
                have h1 : (c' * cfg.fifoCap + (hd + i) % cfg.fifoCap + 1) * cfg.slotWords ≤
                    (c' * cfg.fifoCap + tailIdx) * cfg.slotWords := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              · right
                have h1 : (c' * cfg.fifoCap + tailIdx + 1) * cfg.slotWords ≤
                    (c' * cfg.fifoCap + (hd + i) % cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
            have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            have hInD : (cfg.desc l').dataPtr ≤ fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' ((hd + i) % cfg.fifoCap) + 8 * j ∧
                fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' ((hd + i) % cfg.fifoCap) + 8 * j <
                  (cfg.desc l').dataPtr + levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
              have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
                  cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a := by
                unfold levelDataBytes
                have ht : (l' == 2) = true := by subst hl23'; decide
                rw [ht]; simp only [↓reduceIte]
              have hsl := Nat.mod_lt (hd + i) hCfg.hCap1
              have h1 : c' * cfg.fifoCap + (hd + i) % cfg.fifoCap + 1 ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := by
                have h' : (c' + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := Nat.mul_le_mul_right _ hc'
                rw [Nat.add_mul, Nat.one_mul] at h'; omega
              have h2 : (c' * cfg.fifoCap + (hd + i) % cfg.fifoCap) * cfg.slotWords + j <
                  (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := by
                have h' : (c' * cfg.fifoCap + (hd + i) % cfg.fifoCap + 1) * cfg.slotWords ≤
                    (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1
                rw [Nat.add_mul, Nat.one_mul] at h'; omega
              have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a =
                  8 * ((2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords) := by ring
              unfold fifoSlotAddr; rw [hdb, hre]; omega
            exact hOnlyL _ (by omega) (by omega) (by omega) (by omega) hDisjSlot
          · have hic : i = cnt := by omega
            subst hic
            have hget : (arena.fifo l' c' ++ [w])[cnt]'hi = w := by
              rw [List.getElem_append_right (le_refl _)]
              simp only [Nat.sub_self, List.getElem_singleton]
            rw [hget]
            exact ⟨hCfg.hLvlDiv l' hl1 hlL w hMemW, hSafeW, p, hEncW, hPackW⟩
        · have heqL : (arena.setFifo l' c (arena.fifo l' c ++ [w])).fifo l' c' = arena.fifo l' c' := by
            unfold TowerArenaState.setFifo; simp only [hcc, and_false, ↓reduceIte]
          rw [heqL, hMetaOther c' hc' hcc]
          have hstC' := hFFl.1.2.2.2 c' hc'
          refine ⟨hstC'.1, hstC'.2.1, hstC'.2.2.1, fun i hi => ?_⟩
          rcases hstC'.2.2.2 i hi with ⟨hdvd, hsafe, p0, henc0, hpack0⟩
          refine ⟨hdvd, hsafe, p0, henc0, packedMemEq_of_mem_eq hpack0 fun j hj => ?_⟩
          have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hdl.2.2.2.2.2.2.2.2.2.1
          set si := ((fifoState (rdMeta32 s (cfg.desc l').metaPtr c') curEpoch).1 + i) % cfg.fifoCap
          have hsiLt : si < cfg.fifoCap := Nat.mod_lt _ hCfg.hCap1
          have hDisjSlot : fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' si + 8 * j <
              fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c tailIdx ∨
              fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c tailIdx + 8 * cfg.slotWords ≤
              fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' si + 8 * j := by
            unfold fifoSlotAddr
            rcases lt_or_gt_of_ne hcc with hlt | hgt
            · left
              have h1 : c' * cfg.fifoCap + si + 1 ≤ c * cfg.fifoCap + tailIdx := by
                have h' : (c' + 1) * cfg.fifoCap ≤ c * cfg.fifoCap := Nat.mul_le_mul_right _ hlt
                rw [Nat.add_mul, Nat.one_mul] at h'; omega
              have h2 : (c' * cfg.fifoCap + si + 1) * cfg.slotWords ≤ (c * cfg.fifoCap + tailIdx) * cfg.slotWords :=
                Nat.mul_le_mul_right _ h1
              rw [Nat.add_mul, Nat.one_mul] at h2; omega
            · right
              have h1 : c * cfg.fifoCap + tailIdx + 1 ≤ c' * cfg.fifoCap + si := by
                have h' : (c + 1) * cfg.fifoCap ≤ c' * cfg.fifoCap := Nat.mul_le_mul_right _ hgt
                rw [Nat.add_mul, Nat.one_mul] at h'; omega
              have h2 : (c * cfg.fifoCap + tailIdx + 1) * cfg.slotWords ≤ (c' * cfg.fifoCap + si) * cfg.slotWords :=
                Nat.mul_le_mul_right _ h1
              rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hInD : (cfg.desc l').dataPtr ≤ fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' si + 8 * j ∧
              fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' si + 8 * j <
                (cfg.desc l').dataPtr + levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
            have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
                cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a := by
              unfold levelDataBytes
              have ht : (l' == 2) = true := by subst hl23'; decide
              rw [ht]; simp only [↓reduceIte]
            have h1 : c' * cfg.fifoCap + si + 1 ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := by
              have h' : (c' + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := Nat.mul_le_mul_right _ hc'
              rw [Nat.add_mul, Nat.one_mul] at h'; omega
            have h2 : (c' * cfg.fifoCap + si) * cfg.slotWords + j <
                (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := by
              have h' : (c' * cfg.fifoCap + si + 1) * cfg.slotWords ≤
                  (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1
              rw [Nat.add_mul, Nat.one_mul] at h'; omega
            have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a =
                8 * ((2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords) := by ring
            unfold fifoSlotAddr; rw [hdb, hre]; omega
          exact hOnlyL _ (by omega) (by omega) (by omega) (by omega) hDisjSlot
      · unfold TowerArenaState.setFifo at hw'
        by_cases hcc : c' = c
        · subst hcc; simp only [and_self, ↓reduceIte, List.mem_append, List.mem_singleton] at hw'
          rcases hw' with hmem | rfl
          · exact hFFl.2 c' hc' w' hmem
          · exact ⟨hMemW, hRngW, hCosW⟩
        · simp only [hcc, and_false, ↓reduceIte] at hw'
          exact hFFl.2 c' hc' w' hw'
    · -- Other FIFO level `l' ≠ l`
      have hl1' : 1 ≤ l' := by omega
      have hlL' : l' ≤ cfg.L_f := by have := hCfg.hLf4; omega
      have hd' := hCfg.hDescOk l' hl1' hlL'
      have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
      have hDD := hCfg.hDisjData l' l hl1' hlL' hl1 hlL hll
      have hMD1 := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
      have hMD2 := hCfg.hDisjMD l l' hl1 hlL hl1' hlL'
      have hFF := hM.hFifo l' hl23'
      have hmb : levelMetaBytes l' (cfg.desc l').a = 4 * 2 ^ (cfg.desc l').a := by
        unfold levelMetaBytes
        have ht : (l' == 2) = true := by subst hl23'; decide
        rw [ht]; simp only [↓reduceIte]
      have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
          cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a := by
        unfold levelDataBytes
        have ht : (l' == 2) = true := by subst hl23'; decide
        rw [ht]; simp only [↓reduceIte]
      have heqF : (arena.setFifo l c (arena.fifo l c ++ [w])).fifo l' = arena.fifo l' :=
        funext fun x => by unfold TowerArenaState.setFifo; simp only [hll, false_and, ↓reduceIte]
      rw [heqF]
      refine ⟨fifoMemValid_of_mem_eq hFF.1 (fun c' hc' => ?_) (fun c' hc' slotIdx hsl i hi => ?_), hFF.2⟩
      · unfold rdMeta32
        have hdiv : 8 * (c' / 2) < levelMetaBytes l' (cfg.desc l').a := by omega
        rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      · unfold fifoSlotAddr
        have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hd'.2.2.2.2.2.2.2.2.2.1
        have h1 : c' * cfg.fifoCap + slotIdx + 1 ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := by
          have h' : (c' + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := Nat.mul_le_mul_right _ hc'
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have h2 : (c' * cfg.fifoCap + slotIdx) * cfg.slotWords + i <
            (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := by
          have h' : (c' * cfg.fifoCap + slotIdx + 1) * cfg.slotWords ≤
              (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have h3 : 8 * ((c' * cfg.fifoCap + slotIdx) * cfg.slotWords) + 8 * i <
            levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
          rw [hdb]
          have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a =
              8 * ((2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords) := by ring
          rw [hre]; omega
        exact hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro l' hl1' hlL'
    have hd' := hCfg.hDescOk l' hl1' hlL'
    have hT := hM.hTags l' hl1' hlL'
    split_ifs with h23'
    · rw [ite_eq_left h23'] at hT
      by_cases hll : l' = l
      · subst hll
        intro c' hc'
        by_cases hcc : c' = c
        · subst hcc
          rw [hMetaC]; unfold fifoEpoch packFifoMeta
          have := hM.hEpochLt; have := hCfg.hCap128; have := hstC.1
          rw [bv64_toNat_eq (by omega)]; omega
        · rw [hMetaOther c' hc' hcc]; exact hT c' hc'
      · have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
        have hMD1 := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
        have hmb : levelMetaBytes l' (cfg.desc l').a = 4 * 2 ^ (cfg.desc l').a := by
          unfold levelMetaBytes; have ht : (l' == 2) = true := by subst h23'; decide
          rw [ht]; simp only [↓reduceIte]
        intro c' hc'; unfold rdMeta32
        have hdiv : 8 * (c' / 2) < levelMetaBytes l' (cfg.desc l').a := by omega
        rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'
    · simp only [h23', ↓reduceIte] at hT
      have hll : l' ≠ l := by omega
      have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
      have hMD1 := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
      have hmb : levelMetaBytes l' (cfg.desc l').a = 2 * 2 ^ (cfg.desc l').a := by
        unfold levelMetaBytes
        have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr h23'
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      intro c' hc'; unfold rdMeta16
      have hdiv : 8 * (c' / 4) < levelMetaBytes l' (cfg.desc l').a := by omega
      rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'

/-- Exact FIFO metadata pop (`l ∈ {2, 3}`, `c < 2^{a_l}`, `arena.fifo l c = wOld :: rest`):
updates ONLY metadata lane `c` (zero data writes!), advancing `head := (head + 1) % cap` and `count - 1`! -/
theorem towerMemValid_fifo_pop {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {sb outPtr curEpoch q l c : Nat} {s s' : State}
    {arena : TowerArenaState cfg.m} {wOld : Fin cfg.m → Int} {rest : List (Fin cfg.m → Int)}
    (hM : TowerMemValid regions image cfg sb outPtr curEpoch s arena q)
    (hl23 : l = 2) (hc : c < 2 ^ (cfg.desc l).a)
    (hCons : arena.fifo l c = wOld :: rest)
    (hW : MemExcept s s' (TowerWritten cfg sb outPtr))
    (hOnlyMeta : ∀ a, a < 2 ^ 64 →
      sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes cfg.m →
      (a < (cfg.desc l).metaPtr ∨ (cfg.desc l).metaPtr + levelMetaBytes l (cfg.desc l).a ≤ a) →
      rdW s' a = rdW s a)
    (hMetaOther : ∀ c', c' < 2 ^ (cfg.desc l).a → c' ≠ c →
      rdMeta32 s' (cfg.desc l).metaPtr c' = rdMeta32 s (cfg.desc l).metaPtr c')
    (hMetaC : rdMeta32 s' (cfg.desc l).metaPtr c =
      packFifoMeta curEpoch
        (((fifoState (rdMeta32 s (cfg.desc l).metaPtr c) curEpoch).1 + 1) % cfg.fifoCap)
        rest.length)
    (hQsame : qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                         (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q) :
    TowerMemValid regions image cfg sb outPtr curEpoch s' (arena.setFifo l c rest) q := by
  have hCfg := hM.hStatic.hCfg
  have hEnd := hCfg.hArenaEnd
  have hl1 : 1 ≤ l := by omega
  have hlL : l ≤ cfg.L_f := by have := hCfg.hLf4; omega
  have hdl := hCfg.hDescOk l hl1 hlL
  have hFFl := hM.hFifo l hl23
  have hstC := hFFl.1.2.2.2 c hc
  set hd := (fifoState (rdMeta32 s (cfg.desc l).metaPtr c) curEpoch).1
  refine ⟨hM.hEpoch1, hM.hEpochLt, towerStaticValid_of_memExcept hM.hStatic hW, hQsame, ?_, ?_, ?_⟩
  · intro l' hl1' hlL' hne2'
    have hll : l' ≠ l := by omega
    have hd' := hCfg.hDescOk l' hl1' hlL'
    have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
    have hMD2 := hCfg.hDisjMD l l' hl1 hlL hl1' hlL'
    have hOS := hM.hOneSlot l' hl1' hlL' hne2'
    have hmb : levelMetaBytes l' (cfg.desc l').a = 2 * 2 ^ (cfg.desc l').a := by
      unfold levelMetaBytes
      have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr hne2'
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
        8 * cfg.slotWords * 2 ^ (cfg.desc l').a := by
      unfold levelDataBytes
      have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr hne2'
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_mul]
    refine ⟨oneSlotMemValid_of_mem_eq hOS.1 (fun c' hc' => ?_) (fun c' hc' i hi => ?_), hOS.2⟩
    · unfold rdMeta16
      have hdiv : 8 * (c' / 4) < levelMetaBytes l' (cfg.desc l').a := by omega
      rw [hOnlyMeta _ (by omega) (by omega) (by omega) (by omega)]
    · unfold oneSlotDataAddr
      have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hd'.2.2.2.2.2.2.2.2.2.1
      have h1 : (c' + 1) * cfg.slotWords ≤ 2 ^ (cfg.desc l').a * cfg.slotWords := Nat.mul_le_mul_right _ hc'
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ (cfg.desc l').a)] at h1
      have hltD : 8 * (c' * cfg.slotWords) + 8 * i < levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
        rw [hdb, Nat.mul_assoc]; omega
      exact hOnlyMeta _ (by omega) (by omega) (by omega) (by omega)
  · intro l' hl23'
    by_cases hll : l' = l
    · subst hll
      have hmd := hdl.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hDataEq : ∀ c', c' < 2 ^ (cfg.desc l').a → ∀ si, si < cfg.fifoCap → ∀ j, j < wordsPerVec (cfg.babai l').B →
          rdW s' (fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' si + 8 * j) =
          rdW s (fifoSlotAddr (cfg.desc l').dataPtr cfg.fifoCap cfg.slotWords c' si + 8 * j) := by
        intro c' hc' si hsi j hj
        have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hdl.2.2.2.2.2.2.2.2.2.1
        have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
            cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a := by
          unfold levelDataBytes
          have ht : (l' == 2) = true := by subst hl23'; decide
          rw [ht]; simp only [↓reduceIte]
        have h1 : c' * cfg.fifoCap + si + 1 ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := by
          have h' : (c' + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := Nat.mul_le_mul_right _ hc'
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have h2 : (c' * cfg.fifoCap + si) * cfg.slotWords + j <
            (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := by
          have h' : (c' * cfg.fifoCap + si + 1) * cfg.slotWords ≤
              (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a =
            8 * ((2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords) := by ring
        unfold fifoSlotAddr
        exact hOnlyMeta _ (by omega) (by omega) (by omega) (by omega)
      refine ⟨⟨hFFl.1.1, hFFl.1.2.1, hFFl.1.2.2.1, fun c' hc' => ?_⟩, fun c' hc' w' hw' => ?_⟩
      · by_cases hcc : c' = c
        · subst hcc
          have heqL : (arena.setFifo l' c' rest).fifo l' c' = rest := by
            unfold TowerArenaState.setFifo; simp only [and_self, ↓reduceIte]
          rw [heqL]
          have hlen : rest.length + 1 ≤ cfg.fifoCap := by
            have := hstC.2.2.1; rw [hCons, List.length_cons] at this; exact this
          have hhd'Lt : (hd + 1) % cfg.fifoCap < cfg.fifoCap := Nat.mod_lt _ hCfg.hCap1
          have hst' : fifoState (rdMeta32 s' (cfg.desc l').metaPtr c') curEpoch =
              ((hd + 1) % cfg.fifoCap, rest.length) := by
            rw [hMetaC]; unfold fifoState
            have hu := unpack_packFifoMeta (epoch := curEpoch) (head := (hd + 1) % cfg.fifoCap) (count := rest.length)
              (by have := hM.hEpochLt; omega) (by have := hCfg.hCap128; omega) (by have := hCfg.hCap128; omega)
            rw [hu.1, hu.2.1, hu.2.2]; simp only [↓reduceIte]
          rw [hst']
          refine ⟨hhd'Lt, rfl, by omega, fun i hi => ?_⟩
          have hi1 : i + 1 < (arena.fifo l' c').length := by rw [hCons, List.length_cons]; omega
          rcases hstC.2.2.2 (i + 1) hi1 with ⟨hdvd, hsafe, p0, henc0, hpack0⟩
          have hget : (arena.fifo l' c')[i + 1]'hi1 = rest[i]'hi := by
            simp only [hCons, List.getElem_cons_succ]
          dsimp only at hdvd hsafe henc0 hpack0 ⊢
          rw [hget] at hdvd hsafe henc0
          have hmodEq : ((hd + 1) % cfg.fifoCap + i) % cfg.fifoCap = (hd + (i + 1)) % cfg.fifoCap := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 i]
          rw [hmodEq]
          exact ⟨hdvd, hsafe, p0, henc0, packedMemEq_of_mem_eq hpack0 (hDataEq c' hc' _ (Nat.mod_lt _ hCfg.hCap1))⟩
        · have heqL : (arena.setFifo l' c rest).fifo l' c' = arena.fifo l' c' := by
            unfold TowerArenaState.setFifo; simp only [hcc, and_false, ↓reduceIte]
          rw [heqL, hMetaOther c' hc' hcc]
          have hstC' := hFFl.1.2.2.2 c' hc'
          refine ⟨hstC'.1, hstC'.2.1, hstC'.2.2.1, fun i hi => ?_⟩
          rcases hstC'.2.2.2 i hi with ⟨hdvd, hsafe, p0, henc0, hpack0⟩
          exact ⟨hdvd, hsafe, p0, henc0, packedMemEq_of_mem_eq hpack0 (hDataEq c' hc' _ (Nat.mod_lt _ hCfg.hCap1))⟩
      · unfold TowerArenaState.setFifo at hw'
        by_cases hcc : c' = c
        · subst hcc; simp only [and_self, ↓reduceIte] at hw'
          exact hFFl.2 c' hc' w' (by rw [hCons]; exact List.mem_cons_of_mem wOld hw')
        · simp only [hcc, and_false, ↓reduceIte] at hw'
          exact hFFl.2 c' hc' w' hw'
    · have hl1' : 1 ≤ l' := by omega
      have hlL' : l' ≤ cfg.L_f := by have := hCfg.hLf4; omega
      have hd' := hCfg.hDescOk l' hl1' hlL'
      have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
      have hMD2 := hCfg.hDisjMD l l' hl1 hlL hl1' hlL'
      have hFF := hM.hFifo l' hl23'
      have hmb : levelMetaBytes l' (cfg.desc l').a = 4 * 2 ^ (cfg.desc l').a := by
        unfold levelMetaBytes
        have ht : (l' == 2) = true := by subst hl23'; decide
        rw [ht]; simp only [↓reduceIte]
      have hdb : levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords =
          cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a := by
        unfold levelDataBytes
        have ht : (l' == 2) = true := by subst hl23'; decide
        rw [ht]; simp only [↓reduceIte]
      have heqF : (arena.setFifo l c rest).fifo l' = arena.fifo l' :=
        funext fun x => by unfold TowerArenaState.setFifo; simp only [hll, false_and, ↓reduceIte]
      rw [heqF]
      refine ⟨fifoMemValid_of_mem_eq hFF.1 (fun c' hc' => ?_) (fun c' hc' slotIdx hsl i hi => ?_), hFF.2⟩
      · unfold rdMeta32
        have hdiv : 8 * (c' / 2) < levelMetaBytes l' (cfg.desc l').a := by omega
        rw [hOnlyMeta _ (by omega) (by omega) (by omega) (by omega)]
      · unfold fifoSlotAddr
        have hleW : wordsPerVec (cfg.babai l').B ≤ cfg.slotWords := hd'.2.2.2.2.2.2.2.2.2.1
        have h1 : c' * cfg.fifoCap + slotIdx + 1 ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := by
          have h' : (c' + 1) * cfg.fifoCap ≤ 2 ^ (cfg.desc l').a * cfg.fifoCap := Nat.mul_le_mul_right _ hc'
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have h2 : (c' * cfg.fifoCap + slotIdx) * cfg.slotWords + i <
            (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := by
          have h' : (c' * cfg.fifoCap + slotIdx + 1) * cfg.slotWords ≤
              (2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords := Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul] at h'; omega
        have h3 : 8 * ((c' * cfg.fifoCap + slotIdx) * cfg.slotWords) + 8 * i <
            levelDataBytes l' (cfg.desc l').a cfg.fifoCap cfg.slotWords := by
          rw [hdb]
          have hre : cfg.fifoCap * (8 * cfg.slotWords) * 2 ^ (cfg.desc l').a =
              8 * ((2 ^ (cfg.desc l').a * cfg.fifoCap) * cfg.slotWords) := by ring
          rw [hre]; omega
        exact hOnlyMeta _ (by omega) (by omega) (by omega) (by omega)
  · intro l' hl1' hlL'
    have hd' := hCfg.hDescOk l' hl1' hlL'
    have hT := hM.hTags l' hl1' hlL'
    split_ifs with h23'
    · rw [ite_eq_left h23'] at hT
      by_cases hll : l' = l
      · subst hll
        intro c' hc'
        by_cases hcc : c' = c
        · subst hcc
          rw [hMetaC]; unfold fifoEpoch packFifoMeta
          have := hM.hEpochLt; have := hCfg.hCap128; have := hstC.2.2.1; rw [hCons, List.length_cons] at this
          have hmodLt : (hd + 1) % cfg.fifoCap < cfg.fifoCap := Nat.mod_lt _ hCfg.hCap1
          rw [bv64_toNat_eq (by omega)]; omega
        · rw [hMetaOther c' hc' hcc]; exact hT c' hc'
      · have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
        have hmb : levelMetaBytes l' (cfg.desc l').a = 4 * 2 ^ (cfg.desc l').a := by
          unfold levelMetaBytes; have ht : (l' == 2) = true := by subst h23'; decide
          rw [ht]; simp only [↓reduceIte]
        intro c' hc'; unfold rdMeta32
        have hdiv : 8 * (c' / 2) < levelMetaBytes l' (cfg.desc l').a := by omega
        rw [hOnlyMeta _ (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'
    · simp only [h23', ↓reduceIte] at hT
      have hll : l' ≠ l := by omega
      have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
      have hmb : levelMetaBytes l' (cfg.desc l').a = 2 * 2 ^ (cfg.desc l').a := by
        unfold levelMetaBytes
        have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr h23'
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      intro c' hc'; unfold rdMeta16
      have hdiv : 8 * (c' / 4) < levelMetaBytes l' (cfg.desc l').a := by omega
      rw [hOnlyMeta _ (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'

/-- Zero-`memset` fresh-epoch initialization of `TowerMemValid` with `TowerArenaState.empty cfg.m`! -/
theorem towerMemValid_fresh_epoch {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {sb outPtr curEpoch q : Nat} {s : State}
    (hEp1 : 1 ≤ curEpoch) (hEpLt : curEpoch < 2 ^ 15)
    (hStatic : TowerStaticValid regions image cfg sb outPtr s)
    (hQ : qcnt256Val (rdW s (sb + OFF_QCNT256 + 0)) (rdW s (sb + OFF_QCNT256 + 8))
                     (rdW s (sb + OFF_QCNT256 + 16)) (rdW s (sb + OFF_QCNT256 + 24)) = q)
    (hTagsLt : MetaTagsLe s cfg (curEpoch - 1)) :
    TowerMemValid regions image cfg sb outPtr curEpoch s (TowerArenaState.empty cfg.m) q := by
  have hCfg := hStatic.hCfg
  refine ⟨hEp1, hEpLt, hStatic, hQ, ?_, ?_, ?_⟩
  · intro l hl1 hlL hne2
    have hd := hCfg.hDescOk l hl1 hlL
    have hT := hTagsLt l hl1 hlL
    have hnot23 : l ≠ 2 := hne2
    simp only [hnot23, ↓reduceIte] at hT
    refine ⟨oneSlotMemValid_fresh_epoch hd.2.2.2.2.2.2.2.2.2.1 (fun c hc => ?_), fun _ _ _ h => by cases h⟩
    have hle := hT c hc
    intro heq; rw [heq] at hle; unfold occTag16 at hle
    rw [bv64_toNat_eq (by omega)] at hle; omega
  · intro l hl23
    have hl1 : 1 ≤ l := by omega
    have hlL : l ≤ cfg.L_f := by have := hCfg.hLf4; omega
    have hd := hCfg.hDescOk l hl1 hlL
    have hT := hTagsLt l hl1 hlL
    rw [ite_eq_left hl23] at hT
    refine ⟨fifoMemValid_fresh_epoch hd.2.2.2.2.2.2.2.2.2.1 hCfg.hCap1 hCfg.hCap128 (fun c hc => ?_), fun _ _ _ h => by cases h⟩
    have hle := hT c hc; omega
  · intro l hl1 hlL
    have hT := hTagsLt l hl1 hlL
    split_ifs with h23
    · rw [ite_eq_left h23] at hT; intro c hc; have := hT c hc; omega
    · simp only [h23, ↓reduceIte] at hT; intro c hc; have := hT c hc; omega

-- =====================================================================
-- Section 5: Abort-Safe Invariant (`TowerAbortSafe`) for Local Trial Continue
-- =====================================================================

/-- Minimal dynamic invariant preserved on EVERY tower abort (`qcnt256 = 0`, FIFO underflow, or
Babai/Tier-1 store failure): exact remaining tick budget `q` AND `MetaTagsLe s cfg curEpoch`,
which is everything needed to advance cleanly to the next trial with `curEpoch + 1`! -/
def TowerAbortSafe (cfg : TowerConfig) (sb curEpoch q : Nat) (s : State) : Prop :=
  qcnt256Val (rdW s (sb + OFF_QCNT256 + 0)) (rdW s (sb + OFF_QCNT256 + 8))
             (rdW s (sb + OFF_QCNT256 + 16)) (rdW s (sb + OFF_QCNT256 + 24)) = q ∧
  MetaTagsLe s cfg curEpoch

theorem towerAbortSafe_of_memValid {regions : MemoryRegions} {image : Image}
    {cfg : TowerConfig} {sb outPtr curEpoch q : Nat} {s : State} {arena : TowerArenaState cfg.m}
    (hM : TowerMemValid regions image cfg sb outPtr curEpoch s arena q) :
    TowerAbortSafe cfg sb curEpoch q s :=
  ⟨hM.hQcnt, hM.hTags⟩

theorem towerAbortSafe_of_mem_eq {cfg : TowerConfig} {sb curEpoch q : Nat} {s s' : State}
    (hA : TowerAbortSafe cfg sb curEpoch q s) (hm : s'.mem = s.mem) :
    TowerAbortSafe cfg sb curEpoch q s' := by
  refine ⟨by unfold rdW MachineState.getMem; rw [hm]; exact hA.1, fun l hl1 hlL => ?_⟩
  have hT := hA.2 l hl1 hlL
  split_ifs with h23
  · rw [ite_eq_left h23] at hT; intro c hc; unfold rdMeta32 rdW MachineState.getMem; rw [hm]; exact hT c hc
  · simp only [h23, ↓reduceIte] at hT; intro c hc; unfold rdMeta16 rdW MachineState.getMem; rw [hm]; exact hT c hc

theorem towerAbortSafe_of_nonArenaWrite {cfg : TowerConfig} {sb curEpoch q q' : Nat} {s s' : State}
    (hCfg : cfg.Valid sb) (hA : TowerAbortSafe cfg sb curEpoch q s)
    (hNoArena : ∀ a, a < 2 ^ 64 → sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes cfg.m →
      rdW s' a = rdW s a)
    (hQ' : qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                      (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q') :
    TowerAbortSafe cfg sb curEpoch q' s' := by
  have hEnd := hCfg.hArenaEnd
  refine ⟨hQ', fun l hl1 hlL => ?_⟩
  have hd := hCfg.hDescOk l hl1 hlL
  have hT := hA.2 l hl1 hlL
  split_ifs with h23
  · rw [ite_eq_left h23] at hT
    have hmb : levelMetaBytes l (cfg.desc l).a = 4 * 2 ^ (cfg.desc l).a := by
      unfold levelMetaBytes; have ht : (l == 2) = true := by subst h23; decide
      rw [ht]; simp only [↓reduceIte]
    intro c hc; unfold rdMeta32
    have hdiv : 8 * (c / 2) < levelMetaBytes l (cfg.desc l).a := by omega
    rw [hNoArena _ (by omega) (by omega) (by omega)]; exact hT c hc
  · simp only [h23, ↓reduceIte] at hT
    have hmb : levelMetaBytes l (cfg.desc l).a = 2 * 2 ^ (cfg.desc l).a := by
      unfold levelMetaBytes
      have hf : (l == 2) = false := beq_eq_false_iff_ne.mpr h23
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    intro c hc; unfold rdMeta16
    have hdiv : 8 * (c / 4) < levelMetaBytes l (cfg.desc l).a := by omega
    rw [hNoArena _ (by omega) (by omega) (by omega)]; exact hT c hc

theorem towerAbortSafe_of_oneSlotMeta {cfg : TowerConfig} {sb curEpoch q l c : Nat} {s s' : State}
    (hCfg : cfg.Valid sb) (hA : TowerAbortSafe cfg sb curEpoch q s)
    (hl1 : 1 ≤ l) (hlL : l ≤ cfg.L_f) (hne2 : l ≠ 2) (hc : c < 2 ^ (cfg.desc l).a)
    (hOnlyL : ∀ a, a < 2 ^ 64 → sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes cfg.m →
      (a < (cfg.desc l).metaPtr ∨ (cfg.desc l).metaPtr + levelMetaBytes l (cfg.desc l).a ≤ a) →
      (a < (cfg.desc l).dataPtr ∨ (cfg.desc l).dataPtr + levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords ≤ a) →
      rdW s' a = rdW s a)
    (hMetaOther : ∀ c', c' < 2 ^ (cfg.desc l).a → c' ≠ c →
      rdMeta16 s' (cfg.desc l).metaPtr c' = rdMeta16 s (cfg.desc l).metaPtr c')
    (hMetaC : (rdMeta16 s' (cfg.desc l).metaPtr c).toNat / 2 ≤ curEpoch)
    (hQsame : qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                         (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q) :
    TowerAbortSafe cfg sb curEpoch q s' := by
  have hEnd := hCfg.hArenaEnd
  refine ⟨hQsame, fun l' hl1' hlL' => ?_⟩
  have hd' := hCfg.hDescOk l' hl1' hlL'
  have hT := hA.2 l' hl1' hlL'
  split_ifs with h23'
  · rw [ite_eq_left h23'] at hT
    have hll : l' ≠ l := by omega
    have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
    have hMD := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
    have hmb : levelMetaBytes l' (cfg.desc l').a = 4 * 2 ^ (cfg.desc l').a := by
      unfold levelMetaBytes; have ht : (l' == 2) = true := by subst h23'; decide
      rw [ht]; simp only [↓reduceIte]
    intro c' hc'; unfold rdMeta32
    have hdiv : 8 * (c' / 2) < levelMetaBytes l' (cfg.desc l').a := by omega
    rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'
  · simp only [h23', ↓reduceIte] at hT
    by_cases hll : l' = l
    · subst hll; intro c' hc'
      by_cases hcc : c' = c
      · subst hcc; exact hMetaC
      · rw [hMetaOther c' hc' hcc]; exact hT c' hc'
    · have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
      have hMD := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
      have hmb : levelMetaBytes l' (cfg.desc l').a = 2 * 2 ^ (cfg.desc l').a := by
        unfold levelMetaBytes
        have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr h23'
        rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      intro c' hc'; unfold rdMeta16
      have hdiv : 8 * (c' / 4) < levelMetaBytes l' (cfg.desc l').a := by omega
      rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'

theorem towerAbortSafe_of_fifoMeta {cfg : TowerConfig} {sb curEpoch q l c : Nat} {s s' : State}
    (hCfg : cfg.Valid sb) (hA : TowerAbortSafe cfg sb curEpoch q s)
    (hl23 : l = 2) (hc : c < 2 ^ (cfg.desc l).a)
    (hOnlyL : ∀ a, a < 2 ^ 64 → sb + REGION_C_OFF ≤ a → a < sb + REGION_C_OFF + arenaTotalBytes cfg.m →
      (a < (cfg.desc l).metaPtr ∨ (cfg.desc l).metaPtr + levelMetaBytes l (cfg.desc l).a ≤ a) →
      (a < (cfg.desc l).dataPtr ∨ (cfg.desc l).dataPtr + levelDataBytes l (cfg.desc l).a cfg.fifoCap cfg.slotWords ≤ a) →
      rdW s' a = rdW s a)
    (hMetaOther : ∀ c', c' < 2 ^ (cfg.desc l).a → c' ≠ c →
      rdMeta32 s' (cfg.desc l).metaPtr c' = rdMeta32 s (cfg.desc l).metaPtr c')
    (hMetaC : fifoEpoch (rdMeta32 s' (cfg.desc l).metaPtr c) ≤ curEpoch)
    (hQsame : qcnt256Val (rdW s' (sb + OFF_QCNT256 + 0)) (rdW s' (sb + OFF_QCNT256 + 8))
                         (rdW s' (sb + OFF_QCNT256 + 16)) (rdW s' (sb + OFF_QCNT256 + 24)) = q) :
    TowerAbortSafe cfg sb curEpoch q s' := by
  have hEnd := hCfg.hArenaEnd
  have hl1 : 1 ≤ l := by omega
  have hlL : l ≤ cfg.L_f := by have := hCfg.hLf4; omega
  refine ⟨hQsame, fun l' hl1' hlL' => ?_⟩
  have hd' := hCfg.hDescOk l' hl1' hlL'
  have hT := hA.2 l' hl1' hlL'
  split_ifs with h23'
  · rw [ite_eq_left h23'] at hT
    by_cases hll : l' = l
    · subst hll; intro c' hc'
      by_cases hcc : c' = c
      · subst hcc; exact hMetaC
      · rw [hMetaOther c' hc' hcc]; exact hT c' hc'
    · have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
      have hMD := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
      have hmb : levelMetaBytes l' (cfg.desc l').a = 4 * 2 ^ (cfg.desc l').a := by
        unfold levelMetaBytes; have ht : (l' == 2) = true := by subst h23'; decide
        rw [ht]; simp only [↓reduceIte]
      intro c' hc'; unfold rdMeta32
      have hdiv : 8 * (c' / 2) < levelMetaBytes l' (cfg.desc l').a := by omega
      rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'
  · simp only [h23', ↓reduceIte] at hT
    have hll : l' ≠ l := by omega
    have hDM := hCfg.hDisjMeta l' l hl1' hlL' hl1 hlL hll
    have hMD := hCfg.hDisjMD l' l hl1' hlL' hl1 hlL
    have hmb : levelMetaBytes l' (cfg.desc l').a = 2 * 2 ^ (cfg.desc l').a := by
      unfold levelMetaBytes
      have hf : (l' == 2) = false := beq_eq_false_iff_ne.mpr h23'
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    intro c' hc'; unfold rdMeta16
    have hdiv : 8 * (c' / 4) < levelMetaBytes l' (cfg.desc l').a := by omega
    rw [hOnlyL _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hT c' hc'

end Submission.Tower
