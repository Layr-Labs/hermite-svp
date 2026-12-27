import Submission.Rank4CopyRow
import Submission.Rank4InitialABI
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3 (W64 W64_add W64_mul)
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

def rowOffs (j i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (40*j+8*i)::rowOffs j (i+1) n

theorem rowOffs_mem {j i n o : Nat} :
    o∈rowOffs j i n ↔ ∃ l<n, o=40*j+8*(i+l) := by
  induction n generalizing i with
  | zero => simp [rowOffs]
  | succ n ih =>
    rw [rowOffs,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨l,hl,rfl⟩)
      · exact ⟨0,by omega,by omega⟩
      · exact ⟨l+1,by omega,by omega⟩
    · rintro ⟨l,hl,he⟩
      by_cases h : l=0
      · left; omega
      · right; exact ⟨l-1,by omega,by omega⟩

def rowSum {k : Nat} (B0 : Basis k) (j i : Nat) : Nat → Int
  | 0 => 0
  | n+1 => (padEntry B0 i j)^2+rowSum B0 j (i+1) n

def InputIntact {p k : Nat} (B0 : Basis k) (s : State) : Prop :=
  ∀ i j : Nat, i<k → j<k → s.getMem (inputAddr k i j)=W64 (padEntry B0 i j)

theorem InputIntact.frame {p k : Nat} {B0 : Basis k} {s t : State} {os : List Nat}
    (hk : 0<k) (hkp : k≤p) (hp : p≤4) (h : InputIntact (p:=p) B0 s)
    (m : MFrame s t (initBase p k) os) (max : ∀ o∈os, o<464) :
    InputIntact (p:=p) B0 t := by
  intro i j hi hj
  rw [m _ (fun o ho => initial_input_scratch_ne hk hkp hp hi hj (max o ho))]
  exact h i j hi hj

theorem stride_inputAddr (k i j : Nat) :
    inputAddr k i j + BitVec.ofNat 64 (8*k)=inputAddr k (i+1) j := by
  unfold inputAddr
  rw [← BitVec.ofNat_add]
  congr 1
  ring

/-- Entire strided input-column copy loop. The induction is on the
    remaining row count, so both backward branches and the final exit are
    counted exactly. -/
theorem copy_rows {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (B0 : Basis k) (j : Nat) (hj : j<k) (n i : Nat) (hn : 0<n) (hcount : i+n=k)
    {s : State} {acc : Int}
    (pc : s.pc=pcAt 10) (src : s.getReg .x6=inputAddr k i j)
    (dst : s.getReg .x7=workAddr (initBase p k) (40*j+8*i))
    (stride : s.getReg .x13=BitVec.ofNat 64 (8*k))
    (cnt : s.getReg .x16=BitVec.ofNat 64 n) (accum : s.getReg .x17=W64 acc)
    (input : InputIntact (p:=p) B0 s) :
    ∃ t, GuardedRuns (initRegions p k) s t (8*n) (9*n) ∧ t.pc=pcAt 18 ∧
      t.getReg .x6=inputAddr k (i+n) j ∧
      t.getReg .x7=workAddr (initBase p k) (40*j+8*(i+n)) ∧
      t.getReg .x16=0#64 ∧ t.getReg .x17=W64 (acc+rowSum B0 j i n) ∧
      (∀ l<n, workWord t (initBase p k) (40*j+8*(i+l))=W64 (padEntry B0 (i+l) j)) ∧
      RFrame s t rowClobber ∧ MFrame s t (initBase p k) (rowOffs j i n) := by
  induction n generalizing i s acc with
  | zero => omega
  | succ n ih =>
    have hcap : n+1≤4 := by omega
    have hi : i<k := by omega
    have ho : 40*j+8*i+8<464 := by omega
    have hs := initial_scratch_safe hk hkp hp
    obtain ⟨hr,hal⟩ := input_readable4 hk hkp hp hi hj
    obtain ⟨u,run,upc,usrc,udst,ucnt,uacc,word,rf,mf⟩ :=
      copy_row pc src dst stride cnt accum (input i j hi hj) (by omega) hcap hr hal hs (by omega) ho
    have esrc : u.getReg .x6=inputAddr k (i+1) j := by rw [usrc,stride_inputAddr]
    have edst : u.getReg .x7=workAddr (initBase p k) (40*j+8*(i+1)) := by
      rw [udst]; congr 1
    have eacc : u.getReg .x17=W64 (acc+(padEntry B0 i j)^2) := by
      rw [uacc,W64_mul,W64_add]; congr 1; ring
    have input' : InputIntact (p:=p) B0 u := InputIntact.frame hk hkp hp input mf (by intro o he; simp at he; omega)
    by_cases hz : n=0
    · subst n
      refine ⟨u,run,by simpa using upc,esrc,edst,ucnt,?_,?_,rf,mf⟩
      · simpa only [rowSum,add_zero] using eacc
      · intro l hl
        have h : l=0 := by omega
        subst l; simpa only [Nat.add_zero] using word
    · have hpc : u.pc=pcAt 10 := by rw [upc,if_neg (by omega)]
      obtain ⟨t,run',pc',s',d',c',a',words',rf',mf'⟩ :=
        ih (i:=i+1) (s:=u) (acc:=acc+(padEntry B0 i j)^2) (by omega) (by omega)
          hpc esrc edst ((rf .x13 (by decide)).trans stride) (by simpa using ucnt) eacc input'
      have runAll : GuardedRuns (initRegions p k) s t (8*(n+1)) (9*(n+1)) := by
        convert run.thenDo run' using 1 <;> omega
      refine ⟨t,runAll,pc',?_,?_,c',?_,?_,?_,mf.comp mf'⟩
      · convert s' using 2 <;> omega
      · convert d' using 3 <;> omega
      · rw [a',rowSum]; congr 1; ring
      · intro l hl
        by_cases h0 : l=0
        · subst l
          simp only [Nat.add_zero]
          have eq := mf'.read (off:=40*j+8*i) (by omega)
            (by intro o h; obtain ⟨a,ha,he⟩ := rowOffs_mem.mp h; omega)
            (by intro h; obtain ⟨a,ha,he⟩ := rowOffs_mem.mp h; omega)
          rw [eq,word]
        · obtain h := words' (l-1) (by omega)
          have he : i+1+(l-1)=i+l := by omega
          simpa only [he] using h
      · intro r hr
        exact (rf' r hr).trans (rf r hr)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.copy_rows
