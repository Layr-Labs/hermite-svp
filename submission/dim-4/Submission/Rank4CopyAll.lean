import Submission.Rank4CopyEnd
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Rank4Local
open HermiteSVP.Dim3 (W64)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def columnWrites (k j : Nat) : List Nat := rowOffs j 0 k ++ [40*j+32]
def copyColClobber : List Reg := colSetupClobber++rowClobber++[.x8,.x14]

theorem columnWrites_mem {k j o : Nat} :
    o∈columnWrites k j ↔ (∃ i<k, o=40*j+8*i) ∨ o=40*j+32 := by
  simp [columnWrites,rowOffs_mem]

theorem columnWrites_range {k j o : Nat} (hk : k≤4) (h : o∈columnWrites k j) :
    40*j≤o ∧ o<40*(j+1) := by
  rcases columnWrites_mem.mp h with ⟨i,hi,rfl⟩|rfl <;> omega

/-- All instructions for copying one column, including the cached norm. -/
theorem copy_column {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (B0 : Basis k) (j : Nat) (hj : j<k) {s : State}
    (pc : s.pc=pcAt 6) (h8 : s.getReg .x8=workAddr (initBase p k) (40*j))
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k))
    (h12 : s.getReg .x12=BitVec.ofNat 64 k)
    (h13 : s.getReg .x13=BitVec.ofNat 64 (8*k))
    (h14 : s.getReg .x14=inputAddr k 0 j)
    (input : InputIntact (p:=p) B0 s) :
    ∃ t, GuardedRuns (initRegions p k) s t (8+8*k) (8+9*k) ∧
      t.pc=(if j+1<k then pcAt 6 else pcAt 22) ∧
      t.getReg .x8=workAddr (initBase p k) (40*(j+1)) ∧
      t.getReg .x14=inputAddr k 0 (j+1) ∧
      (∀ i<k, workWord t (initBase p k) (40*j+8*i)=W64 (padEntry B0 i j)) ∧
      workWord t (initBase p k) (40*j+32)=W64 (norm4 (padColumn B0 j)) ∧
      RFrame s t copyColClobber ∧ MFrame s t (initBase p k) (columnWrites k j) := by
  obtain ⟨u,e0,pc0,x6,x7,x16,x17,f0,m0⟩ :=
    copy_col_setup (regions:=initRegions p k) (base:=initBase p k) pc h14 h8 h12
  have iv := InputIntact.frame hk hkp hp input m0 (by simp)
  obtain ⟨v,e1,pc1,_,_,_,acc,words,f1,m1⟩ :=
    copy_rows hk hkp hp B0 j hj k 0 hk (by omega) pc0 x6 (by simpa using x7)
      ((f0 .x13 (by decide)).trans h13) x16 (acc:=0) (by exact x17) iv
  obtain ⟨t,e2,pc2,next8,next14,norm,f2,m2⟩ := copy_col_end hk hkp hp hj pc1
    ((f1 .x8 (by decide)).trans ((f0 .x8 (by decide)).trans h8))
    ((f1 .x9 (by decide)).trans ((f0 .x9 (by decide)).trans h9))
    ((f1 .x14 (by decide)).trans ((f0 .x14 (by decide)).trans h14)) acc
  have e : GuardedRuns (initRegions p k) s t (8+8*k) (8+9*k) := by
    convert (e0.thenDo e1).thenDo e2 using 1 <;> omega
  refine ⟨t,e,pc2,next8,next14,?_,?_,(f0.comp f1).comp f2,?_⟩
  · intro i hi
    have eq := m2.read (off:=40*j+8*i) (by omega) (by intro o ho; simp at ho; omega)
      (by simp; omega)
    rw [eq]
    simpa using words i hi
  · rw [norm,zero_add,rowSum_norm hk (by omega)]
  · simpa only [columnWrites,List.nil_append] using (m0.comp m1).comp m2

def colWrites (k j : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => columnWrites k j ++ colWrites k (j+1) n

theorem colWrites_mem {k j n o : Nat} :
    o∈colWrites k j n ↔ ∃ l<n, o∈columnWrites k (j+l) := by
  induction n generalizing j with
  | zero => simp [colWrites]
  | succ n ih =>
    rw [colWrites,List.mem_append,ih]
    constructor
    · rintro (h|⟨l,hl,h⟩)
      · exact ⟨0,by omega,by simpa using h⟩
      · exact ⟨l+1,by omega,by convert h using 2 <;> omega⟩
    · rintro ⟨l,hl,h⟩
      by_cases h0 : l=0
      · left; simpa [h0] using h
      · right; exact ⟨l-1,by omega,by convert h using 2 <;> omega⟩

theorem colWrites_range {k j n o : Nat} (hk : k≤4) (h : o∈colWrites k j n) :
    40*j≤o ∧ o<40*(j+n) := by
  obtain ⟨l,hl,hm⟩ := colWrites_mem.mp h
  have h := columnWrites_range hk hm
  omega

/-- Induction over the exact column-copy loop, with disjoint writes. -/
theorem copy_columns {p k : Nat} (hk : 0<k) (hkp : k≤p) (hp : p≤4)
    (B0 : Basis k) (j n : Nat) (hn : 0<n) (count : j+n=k) {s : State}
    (pc : s.pc=pcAt 6) (h8 : s.getReg .x8=workAddr (initBase p k) (40*j))
    (h9 : s.getReg .x9=workAddr (initBase p k) (40*k))
    (h12 : s.getReg .x12=BitVec.ofNat 64 k)
    (h13 : s.getReg .x13=BitVec.ofNat 64 (8*k))
    (h14 : s.getReg .x14=inputAddr k 0 j)
    (input : InputIntact (p:=p) B0 s) :
    ∃ t, GuardedRuns (initRegions p k) s t (n*(8+8*k)) (n*(8+9*k)) ∧
      t.pc=pcAt 22 ∧
      t.getReg .x8=workAddr (initBase p k) (40*k) ∧ t.getReg .x14=inputAddr k 0 k ∧
      (∀ l<n, ∀ i<k, workWord t (initBase p k) (40*(j+l)+8*i)=W64 (padEntry B0 i (j+l))) ∧
      (∀ l<n, workWord t (initBase p k) (40*(j+l)+32)=W64 (norm4 (padColumn B0 (j+l)))) ∧
      RFrame s t copyColClobber ∧ MFrame s t (initBase p k) (colWrites k j n) := by
  induction n generalizing j s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,e,upc,u8,u14,words,norm,rf,mf⟩ :=
      copy_column hk hkp hp B0 j (by omega) pc h8 h9 h12 h13 h14 input
    by_cases hz : n=0
    · subst n
      have h : j+1=k := by omega
      refine ⟨u,by simpa using e,by simpa [h] using upc,by simpa [h] using u8,
        by simpa [h] using u14,?_,?_,rf,by simpa [colWrites] using mf⟩
      · intro l hl i hi
        have h0 : l=0 := by omega
        simpa [h0] using words i hi
      · intro l hl
        have h0 : l=0 := by omega
        simpa [h0] using norm
    · have input' := InputIntact.frame hk hkp hp input mf
        (by intro o ho; have := columnWrites_range (by omega : k≤4) ho; omega)
      obtain ⟨t,e',pc',t8,t14,words',norm',rf',mf'⟩ :=
        ih (j:=j+1) (s:=u) (by omega) (by omega) (by rw [upc,if_pos (by omega)]) u8
          ((rf .x9 (by decide)).trans h9) ((rf .x12 (by decide)).trans h12)
          ((rf .x13 (by decide)).trans h13) u14 input'
      have run : GuardedRuns (initRegions p k) s t ((n+1)*(8+8*k)) ((n+1)*(8+9*k)) := by
        convert e.thenDo e' using 1 <;> ring
      have frame (o : Nat) (ho : 40*j≤o ∧ o<40*(j+1)) :
          workWord t (initBase p k) o=workWord u (initBase p k) o := by
        apply mf'.read (by omega) (by intro a ha; have := colWrites_range (by omega : k≤4) ha; omega)
        intro ha
        have := colWrites_range (by omega : k≤4) ha
        omega
      refine ⟨t,run,pc',t8,t14,?_,?_,fun r hr => (rf' r hr).trans (rf r hr),mf.comp mf'⟩
      · intro l hl i hi
        by_cases h0 : l=0
        · subst l
          simp only [Nat.add_zero]
          rw [frame _ (by omega),words i hi]
        · have he : j+1+(l-1)=j+l := by omega
          simpa only [he] using words' (l-1) (by omega) i hi
      · intro l hl
        by_cases h0 : l=0
        · subst l
          simp only [Nat.add_zero]
          rw [frame _ (by omega),norm]
        · have he : j+1+(l-1)=j+l := by omega
          simpa only [he] using norm' (l-1) (by omega)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.copy_column
#print axioms HermiteSVP.Rank4Research.copy_columns
