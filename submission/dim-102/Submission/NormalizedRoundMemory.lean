import Submission.NormalizedRound
import Submission.NormalizedWindowArithmetic

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.NormalizedRoundMemory
open RiscvZkvm.Rv64 Riscv RiscvCandidate Digit32 Digit32Loop SignedMemory LimbMemory
open NormalizedRound

def highAddress (u : Word) (m : Nat) : Word := u+BitVec.ofNat 64 (8*m)

structure Layout (u v qp : Word) (m : Nat) : Prop where
  nowrap : u.toNat+8*(m+1) ≤ 2^64
  uv : ∀ i ≤ m, ∀ j < m, u+BitVec.ofNat 64 (8*i) ≠ v+BitVec.ofNat 64 (8*j)
  qu : ∀ i ≤ m, qp ≠ u+BitVec.ofNat 64 (8*i)
  qv : ∀ j < m, qp ≠ v+BitVec.ofNat 64 (8*j)

theorem Layout.separate {u v qp : Word} {m : Nat} (layout : Layout u v qp m) : Separate u v m :=
  fun i hi j hj => layout.uv i (by omega) j hj

theorem Layout.low_high {u v qp : Word} {m : Nat} (layout : Layout u v qp m) :
    ∀ i < m, u+BitVec.ofNat 64 (8*i) ≠ highAddress u m :=
  sign_address_apart u m layout.nowrap

structure View (s : State) (u v qp : Word) (m : Nat)
    (us vs : List Word) (top q : Word) : Prop where
  readU : s.readWords u m = us
  readV : s.readWords v m = vs
  readTop : s.getMem (highAddress u m) = top
  readQ : s.getMem qp = q

theorem View.of_mem {s t : State} {u v qp : Word} {m : Nat} {us vs : List Word} {top q : Word}
    (view : View s u v qp m us vs top q) (same : t.mem = s.mem) : View t u v qp m us vs top q := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [readWords_of_mem_eq t s same];exact view.readU
  · rw [readWords_of_mem_eq t s same];exact view.readV
  · exact (congrArg (fun mem => mem (highAddress u m)) same).trans view.readTop
  · exact (congrArg (fun mem => mem qp) same).trans view.readQ

theorem View.storeQ {s : State} {u v qp : Word} {m : Nat} {us vs : List Word} {top q : Word}
    (view : View s u v qp m us vs top q) (layout : Layout u v qp m) (value : Word) :
    View (s.setMem qp value) u v qp m us vs top value := by
  refine ⟨?_,?_,?_,MachineState.getMem_setMem_eq⟩
  · rw [readWords_setMem_frame _ _ _ _ _ (fun i hi => (layout.qu i (by omega)).symm)]
    exact view.readU
  · rw [readWords_setMem_frame _ _ _ _ _ (fun i hi => (layout.qv i hi).symm)]
    exact view.readV
  · simp only [highAddress]
    rw [MachineState.getMem_setMem_ne (layout.qu m (by omega)).symm]
    exact view.readTop

theorem View.storeTop {s : State} {u v qp : Word} {m : Nat} {us vs : List Word} {top q : Word}
    (view : View s u v qp m us vs top q) (layout : Layout u v qp m) (value : Word) :
    View (s.setMem (highAddress u m) value) u v qp m us vs value q := by
  refine ⟨?_,?_,MachineState.getMem_setMem_eq,?_⟩
  · rw [readWords_setMem_frame _ _ _ _ _ layout.low_high]
    exact view.readU
  · simp only [highAddress]
    rw [readWords_setMem_frame _ _ _ _ _ (fun j hj => (layout.uv m (by omega) j hj).symm)]
    exact view.readV
  · simp only [highAddress]
    rw [MachineState.getMem_setMem_ne (layout.qu m (by omega))]
    exact view.readQ

theorem View.loop {s : State} {u v qp : Word} {m : Nat} {us vs : List Word} {top q : Word}
    (view : View s u v qp m us vs top q) (layout : Layout u v qp m)
    (kind : Kind) (up : s.getReg .x20 = u) (vp : s.getReg .x18 = v) :
    View (repeatRounds kind m s) u v qp m
      (kind.array (s.getReg .x10) us vs (s.getReg .x11)).1 vs top q ∧
    (repeatRounds kind m s).getReg .x11 = (kind.array (s.getReg .x10) us vs (s.getReg .x11)).2 := by
  have nowrap : (s.getReg .x20).toNat+8*m ≤ 2^64 := by rw [up];have h := layout.nowrap;omega
  have apart : Separate (s.getReg .x20) (s.getReg .x18) m := by rw [up,vp];exact layout.separate
  have array := repeat_array kind m s nowrap apart
  have carry := (repeat_effect kind m s nowrap apart).2
  simp only [result,up,vp,view.readU,view.readV] at array carry
  refine ⟨⟨array,?_,?_,?_⟩,carry⟩
  · rw [readWords_of_frame (repeatRounds kind m s) s v m (by
      intro j hj
      exact repeat_frame kind m s nowrap apart _ (by
        intro i hi
        rw [up]
        exact (layout.uv i (by omega) j hj).symm))]
    exact view.readV
  · rw [repeat_frame kind m s nowrap apart _ (by
      intro i hi
      rw [up]
      exact (layout.low_high i hi).symm)]
    exact view.readTop
  · rw [repeat_frame kind m s nowrap apart _ (by intro i hi;rw [up];exact layout.qu i (by omega))]
    exact view.readQ

theorem mask_low (w : Word) : w &&& BitVec.ofNat 64 (base-1) = low w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,low_toNat]
  change w.toNat &&& (2^32-1) = w.toNat%2^32
  exact Nat.and_two_pow_sub_one_eq_mod _ _

def Reserved (r : Reg) : Prop := r ∉ [.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x10,.x11,.x18,.x20,.x26]

theorem setup_global (s : State) (r : Reg) (hr : Reserved r) :
    (setupState s).getReg r = s.getReg r := setup_reserved s r (by simp_all [Reserved])

theorem multiplied_global (s : State) (m : Nat) (r : Reg) (hr : Reserved r) :
    (multiplied s m).getReg r = s.getReg r := by
  rw [multiplied,repeat_register _ _ _ _ (by simp_all [Reserved]),setup_global s r hr]

theorem branch_global (s : State) (m : Nat) (r : Reg) (hr : Reserved r) :
    (topBranch (topState (multiplied s m))).getReg r = s.getReg r := by
  rw [topBranch_getReg,top_reserved _ _ (by simp_all [Reserved]),multiplied_global _ _ _ hr]

theorem added_global (s : State) (m : Nat) (r : Reg) (hr : Reserved r) :
    (addedBack (topBranch (topState (multiplied s m))) m).getReg r = s.getReg r := by
  rw [addedBack,repeat_register _ _ _ _ (by simp_all [Reserved]),
    negative_reserved _ _ (by simp_all [Reserved]),branch_global _ _ _ hr]

theorem state_global (s : State) (m : Nat) (r : Reg) (hr : Reserved r) :
    (state s m).getReg r = s.getReg r := by
  unfold state
  split
  · rw [finish_reserved _ _ (by simp_all [Reserved]),added_global _ _ _ hr]
  · exact branch_global _ _ _ hr

def inputLow (s : State) (m : Nat) : List Word := s.readWords (s.getReg .x24) m
def inputDivisor (s : State) (m : Nat) : List Word := s.readWords (s.getReg .x19) m
def inputTop (s : State) (m : Nat) : Word := s.getMem (highAddress (s.getReg .x24) m)
def subResult (s : State) (m : Nat) : List Word×Word :=
  mulSubDigits (s.getReg .x10) (inputLow s m) (inputDivisor s m) 0
def addResult (s : State) (m : Nat) : List Word×Word :=
  addBackDigits (subResult s m).1 (inputDivisor s m) 0
def maskedTop (s : State) (m : Nat) : Word := low (inputTop s m-(subResult s m).2)

theorem readWindow_value (s : State) (u : Word) (m : Nat) :
    value (s.readWords u (m+1)) =
      value (s.readWords u m)+base^m*(s.getMem (highAddress u m)).toNat := by
  induction m generalizing u with
  | zero => simp [MachineState.readWords,value,highAddress]
  | succ m ih =>
    rw [MachineState.readWords_succ,value,ih,MachineState.readWords_succ,value]
    simp only [highAddress,address_next,pow_succ]
    ring

theorem inputWindow_value (s : State) (m : Nat) :
    NormalizedWindowArithmetic.window (inputLow s m) (inputTop s m) =
      value (s.readWords (s.getReg .x24) (m+1)) := by
  rw [readWindow_value]
  simp only [NormalizedWindowArithmetic.window,inputLow,inputTop,readWords_length]

theorem setup_view (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m) :
    View (setupState s) (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m
      (inputLow s m) (inputDivisor s m) (inputTop s m) (s.getReg .x10) := by
  have initial : View s (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m
      (inputLow s m) (inputDivisor s m) (inputTop s m) (s.getMem (quotientAddress s)) :=
    ⟨rfl,rfl,rfl,rfl⟩
  exact (initial.storeQ layout (s.getReg .x10)).of_mem (setup_memory s)

theorem multiplied_view (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m) :
    View (multiplied s m) (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m
      (subResult s m).1 (inputDivisor s m) (inputTop s m) (s.getReg .x10) ∧
    (multiplied s m).getReg .x11 = (subResult s m).2 := by
  have result := (setup_view s m layout).loop layout .mulSub (setup_pointers s).2.1 (setup_pointers s).1
  simpa only [multiplied,Kind.array,(setup_pointers s).2.2.1,
    setup_reserved s .x10 (by simp),subResult] using result

theorem multiplied_pointer (s : State) (m : Nat) :
    (multiplied s m).getReg .x20 = highAddress (s.getReg .x24) m := by
  rw [multiplied,(repeat_pointers .mulSub m (setupState s)).2,(setup_pointers s).2.1]
  rfl

theorem branch_view (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m)
    (mask : s.getReg .x25 = BitVec.ofNat 64 (base-1)) :
    View (topBranch (topState (multiplied s m))) (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m
      (subResult s m).1 (inputDivisor s m) (maskedTop s m) (s.getReg .x10) := by
  have multipliedView := multiplied_view s m layout
  have effect : (topState (multiplied s m)).mem =
      ((multiplied s m).setMem (highAddress (s.getReg .x24) m) (maskedTop s m)).mem := by
    rw [top_memory,multiplied_pointer,multipliedView.1.readTop,multipliedView.2,
      multiplied_global s m .x25 (by simp [Reserved]),mask,mask_low]
    rfl
  exact ((multipliedView.1.storeTop layout (maskedTop s m)).of_mem effect).of_mem
    (topBranch_memory _)

theorem needsAddBack_eq (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m) :
    needsAddBack s m = decide ((inputTop s m).toNat < (subResult s m).2.toNat) := by
  have result := multiplied_view s m layout
  rw [needsAddBack,top_flag,multiplied_pointer,result.1.readTop,result.2,BitVec.ult_eq_decide]
  by_cases h : (inputTop s m).toNat < (subResult s m).2.toNat <;> simp [h]

theorem branch_quotientAddress (s : State) (m : Nat) :
    quotientAddress (topBranch (topState (multiplied s m))) = quotientAddress s := by
  rw [quotientAddress,branch_global s m .x23 (by simp [Reserved]),
    branch_global s m .x21 (by simp [Reserved])]
  rfl

theorem negative_view (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m)
    (mask : s.getReg .x25 = BitVec.ofNat 64 (base-1)) :
    View (negativeState (topBranch (topState (multiplied s m))))
      (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m
      (subResult s m).1 (inputDivisor s m) (maskedTop s m) (s.getReg .x10-1) := by
  have view := branch_view s m layout mask
  have effect : (negativeState (topBranch (topState (multiplied s m)))).mem =
      ((topBranch (topState (multiplied s m))).setMem (quotientAddress s) (s.getReg .x10-1)).mem := by
    rw [negative_memory,branch_quotientAddress,view.readQ]
  exact (view.storeQ layout (s.getReg .x10-1)).of_mem effect

theorem added_view (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m)
    (mask : s.getReg .x25 = BitVec.ofNat 64 (base-1)) :
    View (addedBack (topBranch (topState (multiplied s m))) m)
      (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m
      (addResult s m).1 (inputDivisor s m) (maskedTop s m) (s.getReg .x10-1) ∧
    (addedBack (topBranch (topState (multiplied s m))) m).getReg .x11 = (addResult s m).2 := by
  have view := negative_view s m layout mask
  have up : (negativeState (topBranch (topState (multiplied s m)))).getReg .x20 = s.getReg .x24 := by
    rw [(negative_pointers _).2.1,branch_global s m .x24 (by simp [Reserved])]
  have vp : (negativeState (topBranch (topState (multiplied s m)))).getReg .x18 = s.getReg .x19 := by
    rw [(negative_pointers _).1,branch_global s m .x19 (by simp [Reserved])]
  have result := view.loop layout .addBack up vp
  simpa only [Kind.array,(negative_pointers _).2.2.1,addedBack,addResult] using result

theorem added_pointer (s : State) (m : Nat) :
    (addedBack (topBranch (topState (multiplied s m))) m).getReg .x20 = highAddress (s.getReg .x24) m := by
  rw [addedBack,(repeat_pointers .addBack m _).2,(negative_pointers _).2.1,
    branch_global s m .x24 (by simp [Reserved])]
  rfl

theorem finished_view (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m)
    (mask : s.getReg .x25 = BitVec.ofNat 64 (base-1)) :
    View (finishState (addedBack (topBranch (topState (multiplied s m))) m))
      (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m
      (addResult s m).1 (inputDivisor s m) (low (maskedTop s m+(addResult s m).2)) (s.getReg .x10-1) := by
  have view := added_view s m layout mask
  have effect : (finishState (addedBack (topBranch (topState (multiplied s m))) m)).mem =
      ((addedBack (topBranch (topState (multiplied s m))) m).setMem (highAddress (s.getReg .x24) m)
        (low (maskedTop s m+(addResult s m).2))).mem := by
    rw [finish_memory,added_pointer,view.1.readTop,view.2,
      added_global s m .x25 (by simp [Reserved]),mask,mask_low]
  exact (view.1.storeTop layout _).of_mem effect

theorem state_view (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m)
    (mask : s.getReg .x25 = BitVec.ofNat 64 (base-1)) :
    let result := NormalizedWindowArithmetic.correctedWindow (s.getReg .x10) (inputTop s m)
      (inputLow s m) (inputDivisor s m)
    View (state s m) (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m
      result.2.1 (inputDivisor s m) result.2.2 result.1 := by
  dsimp only [NormalizedWindowArithmetic.correctedWindow]
  rw [state,needsAddBack_eq s m layout]
  rw [← subResult]
  by_cases borrowed : (inputTop s m).toNat < (subResult s m).2.toNat
  · simpa [borrowed,addResult,maskedTop] using finished_view s m layout mask
  · simpa [borrowed,addResult,maskedTop] using branch_view s m layout mask

def Frame (s t : State) (u qp : Word) (m : Nat) : Prop :=
  ∀ address, address ≠ qp → (∀ i ≤ m, address ≠ u+BitVec.ofNat 64 (8*i)) →
    t.getMem address = s.getMem address

theorem Frame.trans {s t z : State} {u qp : Word} {m : Nat}
    (first : Frame s t u qp m) (second : Frame t z u qp m) : Frame s z u qp m :=
  fun a hq hu => (second a hq hu).trans (first a hq hu)

theorem Frame.of_mem {s t z : State} {u qp : Word} {m : Nat}
    (frame : Frame s t u qp m) (same : z.mem = t.mem) : Frame s z u qp m := by
  intro a hq hu
  exact (congrArg (fun mem => mem a) same).trans (frame a hq hu)

theorem Frame.storeQ (s : State) (u qp : Word) (m : Nat) (w : Word) :
    Frame s (s.setMem qp w) u qp m := by
  intro a hq hu
  exact MachineState.getMem_setMem_ne hq

theorem Frame.storeTop (s : State) (u qp : Word) (m : Nat) (w : Word) :
    Frame s (s.setMem (highAddress u m) w) u qp m := by
  intro a hq hu
  exact MachineState.getMem_setMem_ne (hu m (by omega))

theorem Frame.loop (s : State) (u v qp : Word) (m : Nat) (kind : Kind)
    (layout : Layout u v qp m) (up : s.getReg .x20 = u) (vp : s.getReg .x18 = v) :
    Frame s (repeatRounds kind m s) u qp m := by
  intro a hq hu
  apply repeat_frame kind m s
  · rw [up];have bound := layout.nowrap;omega
  · rw [up,vp];exact layout.separate
  · intro i hi;rw [up];exact hu i (by omega)

theorem branch_frame (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m) :
    Frame s (topBranch (topState (multiplied s m))) (s.getReg .x24) (quotientAddress s) m := by
  have setup := (Frame.storeQ s (s.getReg .x24) (quotientAddress s) m (s.getReg .x10)).of_mem
    (setup_memory s)
  have multipliedFrame := setup.trans (Frame.loop (setupState s) _ _ _ m .mulSub layout
    (setup_pointers s).2.1 (setup_pointers s).1)
  have effect := top_memory (multiplied s m)
  rw [multiplied_pointer] at effect
  have top := (Frame.storeTop (multiplied s m) (s.getReg .x24) (quotientAddress s) m _).of_mem effect
  exact multipliedFrame.trans (top.of_mem (topBranch_memory _))

theorem added_frame (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m) :
    Frame s (addedBack (topBranch (topState (multiplied s m))) m) (s.getReg .x24) (quotientAddress s) m := by
  have previous := branch_frame s m layout
  have effect := negative_memory (topBranch (topState (multiplied s m)))
  rw [branch_quotientAddress] at effect
  have negative := (Frame.storeQ (topBranch (topState (multiplied s m)))
    (s.getReg .x24) (quotientAddress s) m _).of_mem effect
  have up : (negativeState (topBranch (topState (multiplied s m)))).getReg .x20 = s.getReg .x24 := by
    rw [(negative_pointers _).2.1,branch_global s m .x24 (by simp [Reserved])]
  have vp : (negativeState (topBranch (topState (multiplied s m)))).getReg .x18 = s.getReg .x19 := by
    rw [(negative_pointers _).1,branch_global s m .x19 (by simp [Reserved])]
  exact (previous.trans negative).trans (Frame.loop _ _ _ _ m .addBack layout up vp)

theorem state_frame (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m) :
    Frame s (state s m) (s.getReg .x24) (quotientAddress s) m := by
  unfold state
  split
  · have effect := finish_memory (addedBack (topBranch (topState (multiplied s m))) m)
    rw [added_pointer] at effect
    exact (added_frame s m layout).trans ((Frame.storeTop
      (addedBack (topBranch (topState (multiplied s m))) m) (s.getReg .x24) (quotientAddress s) m _).of_mem effect)
  · exact branch_frame s m layout

/-- Exact numeric result of the actual one-window state transformation.  The
normalization/prefix routine supplies the one-too-large estimate premise. -/
theorem state_exact (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m)
    (mask : s.getReg .x25 = BitVec.ofNat 64 (base-1))
    (hq : Digit (s.getReg .x10)) (ht : Digit (inputTop s m))
    (hu : Digits (inputLow s m)) (hv : Digits (inputDivisor s m))
    (positive : 0 < value (inputDivisor s m))
    (estimate : NormalizedWindowArithmetic.window (inputLow s m) (inputTop s m)/value (inputDivisor s m) ≤
      (s.getReg .x10).toNat ∧ (s.getReg .x10).toNat ≤
      NormalizedWindowArithmetic.window (inputLow s m) (inputTop s m)/value (inputDivisor s m)+1) :
    let numerator := NormalizedWindowArithmetic.window (inputLow s m) (inputTop s m)
    let denominator := value (inputDivisor s m)
    Digits ((state s m).readWords (s.getReg .x24) m) ∧
      value ((state s m).readWords (s.getReg .x24) m) = numerator%denominator ∧
      (state s m).getMem (highAddress (s.getReg .x24) m) = 0 ∧
      Digit ((state s m).getMem (quotientAddress s)) ∧
      ((state s m).getMem (quotientAddress s)).toNat = numerator/denominator ∧
      (state s m).readWords (s.getReg .x19) m = inputDivisor s m := by
  have view := state_view s m layout mask
  have exactResult := NormalizedWindowArithmetic.correctedWindow_exact (s.getReg .x10) (inputTop s m)
    (inputLow s m) (inputDivisor s m) (by simp [inputLow,inputDivisor,readWords_length])
    hq ht hu hv positive estimate
  dsimp only at view exactResult ⊢
  rw [view.readU,view.readTop,view.readQ,view.readV]
  exact ⟨exactResult.2.2.1,exactResult.2.2.2.2.2,exactResult.2.2.2.1,
    exactResult.1,exactResult.2.2.2.2.1,rfl⟩

theorem state_window_exact (s : State) (m : Nat)
    (layout : Layout (s.getReg .x24) (s.getReg .x19) (quotientAddress s) m)
    (mask : s.getReg .x25 = BitVec.ofNat 64 (base-1))
    (hq : Digit (s.getReg .x10)) (ht : Digit (inputTop s m))
    (hu : Digits (inputLow s m)) (hv : Digits (inputDivisor s m))
    (positive : 0 < value (inputDivisor s m))
    (estimate : value (s.readWords (s.getReg .x24) (m+1))/value (inputDivisor s m) ≤
      (s.getReg .x10).toNat ∧ (s.getReg .x10).toNat ≤
      value (s.readWords (s.getReg .x24) (m+1))/value (inputDivisor s m)+1) :
    value ((state s m).readWords (s.getReg .x24) (m+1)) =
      value (s.readWords (s.getReg .x24) (m+1))%value (inputDivisor s m) := by
  have result := state_exact s m layout mask hq ht hu hv positive
    (by simpa only [inputWindow_value] using estimate)
  dsimp only at result
  rw [readWindow_value,result.2.2.1]
  simpa only [show (0:Word).toNat = 0 from rfl,Nat.mul_zero,Nat.add_zero,inputWindow_value] using result.2.1

end HermiteSVP.Lll.NormalizedRoundMemory
