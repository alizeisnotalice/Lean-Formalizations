module
public import R532.ActualCFJLZSelectionGrid
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Classical

def selectionDefault (m N:ℕ):ℕ:=m*(N+1)+N
def selectionJ (N i:ℕ):ℕ:=i/(N+1)
def selectionLevel (N i:ℕ):ℕ:=i%(N+1)
def selectionCode (N j n:ℕ):ℕ:=j*(N+1)+n

theorem selectionCode_j (N j n:ℕ)(hn:n ≤ N):
    selectionJ N (selectionCode N j n)=j := by
  unfold selectionJ selectionCode
  rw [Nat.mul_comm j, Nat.mul_add_div (by omega:0<N+1),Nat.div_eq_of_lt (by omega),add_zero]

theorem selectionCode_level (N j n:ℕ)(hn:n ≤ N):
    selectionLevel N (selectionCode N j n)=n := by
  unfold selectionLevel selectionCode
  rw [Nat.mul_comm j, Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

theorem selectionCode_roundtrip (N i:ℕ):
    selectionCode N (selectionJ N i) (selectionLevel N i)=i := by
  unfold selectionCode selectionJ selectionLevel
  simpa only [Nat.mul_comm (i/(N+1))] using Nat.div_add_mod i (N+1)

theorem selectionLevel_le (N i:ℕ):selectionLevel N i ≤ N := by
  unfold selectionLevel
  have H:=Nat.mod_lt i (show 0<N+1 by omega)
  omega

def selectionGood (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane) (i:ℕ):Prop :=
  i=selectionDefault m N ∨ (selectionJ N i<m ∧ P (selectionJ N i) (selectionLevel N i) z)

theorem selectionGood_exists (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane) :
    ∃i,selectionGood m N P z i := ⟨selectionDefault m N,Or.inl rfl⟩

/-- The actual lexicographically first successful pair; if none of the
j<m tests succeeds, the default is (m,N). The order code has the actual
level as its low digit; there is no existential choice of a later pair. -/
def lexSelection (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane):ℕ :=
  Nat.find (selectionGood_exists m N P z)

theorem lexSelection_good (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane):
    selectionGood m N P z (lexSelection m N P z) :=
  Nat.find_spec (selectionGood_exists m N P z)

theorem lexSelection_le_default (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane):
    lexSelection m N P z ≤ selectionDefault m N :=
  Nat.find_min' (selectionGood_exists m N P z) (Or.inl rfl)

theorem lexSelection_first (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane) {i:ℕ}
    (hi:i<lexSelection m N P z):¬selectionGood m N P z i :=
  Nat.find_min (selectionGood_exists m N P z) hi

theorem lexSelection_eq_iff (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane) (i:ℕ):
    lexSelection m N P z=i ↔ selectionGood m N P z i ∧ ∀j < i,¬selectionGood m N P z j := by
  constructor
  · intro h;rw [←h];exact ⟨lexSelection_good m N P z,fun _ h=>lexSelection_first m N P z h⟩
  · rintro ⟨h,hn⟩
    have H:lexSelection m N P z ≤ i:=Nat.find_min' (selectionGood_exists m N P z) h
    apply le_antisymm H
    by_contra! hlt
    exact hn _ hlt (lexSelection_good m N P z)

theorem lexSelection_pair (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane):
    let i:=lexSelection m N P z
    (selectionJ N i<m ∧ P (selectionJ N i) (selectionLevel N i) z) ∨
      (selectionJ N i=m ∧ selectionLevel N i=N) := by
  dsimp
  rcases lexSelection_good m N P z with h|h
  · rw [h]
    right
    exact ⟨selectionCode_j N m N le_rfl,selectionCode_level N m N le_rfl⟩
  · exact Or.inl h

theorem lexSelection_lower_excluded (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (z:Plane)
    (j n:ℕ)(hj:j<selectionJ N (lexSelection m N P z))(hn:n ≤ N):
    ¬P j n z := by
  intro H
  obtain hs|hs:=lexSelection_pair m N P z
  have hm:j<m:=hj.trans (hs.1)
  · have hless:selectionCode N j n<lexSelection m N P z:=by
      have hmul: (j+1)*(N+1) ≤ selectionJ N (lexSelection m N P z)*(N+1):=Nat.mul_le_mul_right _ (by omega)
      have he:=selectionCode_roundtrip N (lexSelection m N P z)
      unfold selectionCode at *
      rw [Nat.add_mul,Nat.one_mul] at hmul
      omega
    apply lexSelection_first m N P z hless
    right
    rw [selectionCode_j N j n hn,selectionCode_level N j n hn]
    exact ⟨hm,H⟩
  · have hm:j<m:=by rwa [hs.1] at hj
    have hless:selectionCode N j n<lexSelection m N P z:=by
      have hmul:(j+1)*(N+1) ≤ selectionJ N (lexSelection m N P z)*(N+1):=Nat.mul_le_mul_right _ (by omega)
      have he:=selectionCode_roundtrip N (lexSelection m N P z)
      unfold selectionCode at *
      rw [Nat.add_mul,Nat.one_mul] at hmul
      omega
    apply lexSelection_first m N P z hless
    right
    rw [selectionCode_j N j n hn,selectionCode_level N j n hn]
    exact ⟨hm,H⟩

theorem selectionGood_measurable (m N:ℕ) (P:ℕ→ℕ→Plane→Prop)
    (hP:∀j n,MeasurableSet {z|P j n z}) (i:ℕ):
    MeasurableSet {z|selectionGood m N P z i} := by
  by_cases hd:i=selectionDefault m N
  · simp [selectionGood,hd]
  · by_cases hj:selectionJ N i<m
    · simpa [selectionGood,hd,hj] using hP (selectionJ N i) (selectionLevel N i)
    · simp [selectionGood,hd,hj]

theorem lexSelection_class_measurable (m N:ℕ) (P:ℕ→ℕ→Plane→Prop)
    (hP:∀j n,MeasurableSet {z|P j n z}) (i:ℕ):
    MeasurableSet {z|lexSelection m N P z=i} := by
  have H:{z|lexSelection m N P z=i}=
     {z|selectionGood m N P z i} ∩ ⋂j:Fin i,({z|selectionGood m N P z j.val})ᶜ := by
    ext z
    simp only [mem_setOf_eq,mem_inter_iff,mem_iInter,mem_compl_iff,lexSelection_eq_iff]
    constructor
    · rintro ⟨h,hn⟩
      exact ⟨h,fun j=>hn j.val j.isLt⟩
    · rintro ⟨h,hn⟩
      exact ⟨h,fun j hj=>hn ⟨j,hj⟩⟩
  rw [H]
  exact (selectionGood_measurable m N P hP i).inter (MeasurableSet.iInter fun j=>(selectionGood_measurable m N P hP j.val).compl)

def selectedClass (E:Set Plane) (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (i:ℕ):Set Plane :=
  E∩{z|lexSelection m N P z=i}

/-- Exact positive-measure class supplied by the actual finite measurable
partition, with explicit number (m+1)(N+1) of possible codes. -/
theorem lexSelection_largest_class (μ:Measure Plane) [IsFiniteMeasure μ] (E:Set Plane)
    (hE:MeasurableSet E) (hMass:0<μ.real E)
    (m N:ℕ) (P:ℕ→ℕ→Plane→Prop) (hP:∀j n,MeasurableSet {z|P j n z}):
    ∃ i ≤ selectionDefault m N,
      MeasurableSet (selectedClass E m N P i) ∧ selectedClass E m N P i⊆E ∧
      μ.real E/((m+1:ℕ)*(N+1):ℕ) ≤  μ.real (selectedClass E m N P i) ∧
      0<μ.real (selectedClass E m N P i) := by
  let S:=Finset.range (selectionDefault m N+1)
  let F:=selectedClass E m N P
  obtain ⟨i,hi,hmax⟩:=S.exists_max_image (fun i=>μ.real (F i))
    (⟨0,Finset.mem_range.mpr (by omega)⟩)
  have H:E=⋃i∈S,F i := by
    ext z
    constructor
    · intro hz
      refine Set.mem_iUnion₂.mpr ⟨lexSelection m N P z,Finset.mem_range.mpr ?_,hz,rfl⟩
      have h:=lexSelection_le_default m N P z
      omega
    · intro h
      obtain ⟨i,hi,hz⟩:=Set.mem_iUnion₂.mp h
      exact hz.1
  have HM:μ.real E ≤ ∑j∈S,μ.real (F j):=by
    rw [H]
    exact measureReal_biUnion_finset_le S F
  have HT:(∑j∈S,μ.real (F j)) ≤ (S.card:ℝ)*μ.real (F i):=by
    calc
      _ ≤ ∑j∈S,μ.real (F i):=Finset.sum_le_sum hmax
      _=_:=by simp
  have hC:(S.card:ℝ)=((m+1:ℕ)*(N+1):ℕ):=by
    unfold S selectionDefault
    rw [Finset.card_range]
    congr 1
    ring
  rw [hC] at HT
  have hp:0<(((m+1:ℕ)*(N+1):ℕ):ℝ):=by positivity
  have hBound:μ.real E/((m+1:ℕ)*(N+1):ℕ) ≤ μ.real (F i):=by
    apply (div_le_iff₀ hp).mpr
    linarith [HM.trans HT]
  refine ⟨i,?_,hE.inter (lexSelection_class_measurable m N P hP i),inter_subset_left,hBound,?_⟩
  · have H:=Finset.mem_range.mp hi;omega
  · exact (div_pos hMass hp).trans_le hBound

end R532.CFJLZSelection
