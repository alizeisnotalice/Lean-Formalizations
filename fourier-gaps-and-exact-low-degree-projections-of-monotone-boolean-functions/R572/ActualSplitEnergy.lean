module
public import R572.ActualLowDimensionRate
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem cubeL2_triangle {n:ℕ} (f g:Cube n→ℝ) :
    cubeL2 (fun x=>f x+g x)≤cubeL2 f+cubeL2 g := by
  apply le_of_sq_le_sq _ (by positivity [cubeL2_nonneg f,cubeL2_nonneg g])
  rw [cubeL2_sq,add_sq,cubeL2_sq,cubeL2_sq]
  have h:=cube_mean_cauchy_schwarz f g
  change cubeMean (fun x=>f x*g x)≤cubeL2 f*cubeL2 g at h
  have he:(fun x=>(f x+g x)^2)=fun x=>f x^2+2*(f x*g x)+g x^2 := by funext x;ring
  rw [he,mean_add,mean_add,mean_smul]
  linarith

theorem cubeL2_neg {n:ℕ} (f:Cube n→ℝ) : cubeL2 (fun x=> -f x)=cubeL2 f := by simp [cubeL2]
theorem projection_L2_contraction {n d:ℕ} (f:Cube n→ℝ) : cubeL2 (project d f)≤cubeL2 f :=
  Real.sqrt_le_sqrt (project_contraction_sq d f)

theorem square_pair_error {n d:ℕ} (U f:Cube n→ℝ) (hf:degreeLE d f) :
    |cubeMean (fun x=>U x*f x^2)|≤cubeL2 (project (2*d) U)*(3:ℝ)^d*cubeMean (fun x=>f x^2) := by
  have hD:degreeLE (2*d) (fun x=>f x^2):=by simpa only [two_mul] using degree_square hf
  have hp:=cube_mean_cauchy_schwarz (project (2*d) U) (fun x=>f x^2)
  have hm:=cube_mean_cauchy_schwarz (fun x=> -project (2*d) U x) (fun x=>f x^2)
  simp_rw [neg_mul,neg_sq,←pow_mul] at hm
  rw [show (fun x=> -(project (2*d) U x*f x^2))=fun x=> (-1:ℝ)*(project (2*d) U x*f x^2) by funext x;ring,mean_smul] at hm
  simp only [neg_one_mul] at hm
  rw [project_pairing _ _ hD] at hp hm
  simp_rw [←pow_mul] at hp
  have hAbs:|cubeMean (fun x=>U x*f x^2)|≤cubeL2 (project (2*d) U)*cubeL4Square f :=
    abs_le.mpr ⟨neg_le.mp hm,hp⟩
  calc _ ≤ _ := hAbs
    _ ≤ cubeL2 (project (2*d) U)*((3:ℝ)^d*cubeMean (fun x=>f x^2)) :=
      mul_le_mul_of_nonneg_left (actual_bonami_beckner_fourth hf) (cubeL2_nonneg _)
    _=_ := by ring

def freeEnergy {n:ℕ} (A:Finset (Cube n)) (f:Cube n→ℝ) : ℝ :=
  cubeMean (mask (↑A) (fun x=>f x^2))
theorem freeEnergy_eq {n:ℕ} (A:Finset (Cube n)) (f:Cube n→ℝ) :
    freeEnergy A f=cubeMean (fun x=>freeIndicator A x*f x^2) := by
  unfold freeEnergy
  congr 1;funext x
  by_cases hx:x∈A <;> simp [mask,freeIndicator,hx]

theorem freeEnergy_const {n:ℕ} (A:Finset (Cube n)) :
    freeEnergy A (fun _=>1)=regionFraction A := by
  unfold freeEnergy
  simp only [one_pow]
  exact (regionFraction_eq_probability A).symm

theorem freeEnergy_remove {n d:ℕ} {A P:Finset (Cube n)} {s:ℝ} (hs:0<s)
    (hE:∀f:Cube n→ℝ,degreeLE d f→s/64*cubeMean (fun x=>f x^2)≤freeEnergy A f)
    (hSmall:Real.sqrt (regionFraction (comparableRegion P))*(3:ℝ)^d ≤ s/128) :
    ∀ f:Cube n→ℝ,degreeLE d f→s/128*cubeMean (fun x=>f x^2)≤freeEnergy (A\comparableRegion P) f := by
  intro f hf
  have hD:=mask_square_le (↑(comparableRegion P)) hf
  rw [←regionFraction_eq_probability] at hD
  have he:freeEnergy A f ≤ freeEnergy (A\comparableRegion P) f + cubeMean (mask (↑(comparableRegion P)) (fun x=>f x^2)) := by
    unfold freeEnergy
    rw [←mean_add]
    apply mean_mono
    intro x
    by_cases hx:x∈A <;> by_cases hy:x∈comparableRegion P <;> simp [mask,hx,hy,sq_nonneg]
  have hS:=mul_le_mul_of_nonneg_right hSmall (mean_sq_nonnegative f)
  linarith [hE f hf]

def splitFree {n:ℕ} (A:Finset (Cube n)) (ω:Cube n→Bool) : Finset (Cube n) :=
  A.filter (fun x=>ω x=true)

theorem split_indicator_increment {n:ℕ} (A:Finset (Cube n)) (ω:Cube n→Bool) :
    (fun x=>freeIndicator (splitFree A ω) x-(1/2:ℝ)*freeIndicator A x)=coinIncrement A (fun _=>1/2) ω := by
  funext x
  by_cases hx:x∈A <;> cases h:ω x <;> simp [splitFree,freeIndicator,coinIncrement,boolVal,hx,h] <;> norm_num

theorem split_complement_increment {n:ℕ} (A:Finset (Cube n)) (ω:Cube n→Bool) :
    (fun x=>freeIndicator (A\splitFree A ω) x-(1/2:ℝ)*freeIndicator A x)=fun x=> -coinIncrement A (fun _=>1/2) ω x := by
  funext x
  by_cases hx:x∈A <;> cases h:ω x <;> simp [splitFree,freeIndicator,coinIncrement,boolVal,hx,h] <;> norm_num

theorem project_neg {n d:ℕ} (f:Cube n→ℝ) :
    project d (fun x=> -f x)=fun x=> -project d f x := by
  have he: (fun x=> -f x)=(-1:ℝ)•f := by funext x;simp
  rw [he,project_smul]
  funext x;simp

theorem split_free_energy {n d:ℕ} (A:Finset (Cube n)) {s:ℝ} (hs:0<s)
    (hE:∀f:Cube n→ℝ,degreeLE d f→s/128*cubeMean (fun x=>f x^2)≤freeEnergy A f)
    (hSmall:Real.sqrt ((lowIndex n (2*d)).card/(2:ℝ)^n)*(3:ℝ)^d ≤ s/512) :
    ∃ A1 A2:Finset (Cube n), A1∪A2=A ∧ Disjoint A1 A2 ∧
      (∀f:Cube n→ℝ,degreeLE d f→s/512*cubeMean (fun x=>f x^2)≤freeEnergy A1 f) ∧
      (∀f:Cube n→ℝ,degreeLE d f→s/512*cubeMean (fun x=>f x^2)≤freeEnergy A2 f) := by
  obtain ⟨ω,hω⟩:=choose_coin_small_projection (k:=2*d) A (H:=fun _=>1/2) (fun _ _=>by norm_num)
  let A1:=A\splitFree A ω
  let A2:=splitFree A ω
  have hI1: cubeL2 (project (2*d) (fun x=>freeIndicator A1 x-(1/2:ℝ)*freeIndicator A x))≤
      Real.sqrt ((lowIndex n (2*d)).card/(2:ℝ)^n) := by
    unfold A1
    rw [split_complement_increment,project_neg,cubeL2_neg]
    exact hω
  have hI2: cubeL2 (project (2*d) (fun x=>freeIndicator A2 x-(1/2:ℝ)*freeIndicator A x))≤
      Real.sqrt ((lowIndex n (2*d)).card/(2:ℝ)^n) := by rw [show A2=splitFree A ω from rfl,split_indicator_increment];exact hω
  have hAll (B:Finset (Cube n)) (hB:cubeL2 (project (2*d) (fun x=>freeIndicator B x-(1/2:ℝ)*freeIndicator A x))≤Real.sqrt ((lowIndex n (2*d)).card/(2:ℝ)^n))
      (f:Cube n→ℝ) (hf:degreeLE d f):s/512*cubeMean (fun x=>f x^2)≤freeEnergy B f := by
    have hP:=square_pair_error (fun x=>freeIndicator B x-(1/2:ℝ)*freeIndicator A x) f hf
    have hErr:|cubeMean (fun x=>(freeIndicator B x-(1/2:ℝ)*freeIndicator A x)*f x^2)| ≤ s/512*cubeMean (fun x=>f x^2) :=
      hP.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hB (by positivity)).trans hSmall) (mean_sq_nonnegative f))
    have he:(fun x=>(freeIndicator B x-(1/2:ℝ)*freeIndicator A x)*f x^2)=
        fun x=>freeIndicator B x*f x^2-(1/2:ℝ)*(freeIndicator A x*f x^2) := by funext x;ring
    rw [he,mean_sub,mean_smul,←freeEnergy_eq,←freeEnergy_eq] at hErr
    linarith [(abs_le.mp hErr).1,hE f hf]
  refine ⟨A1,A2,?_,?_,hAll A1 hI1,hAll A2 hI2⟩
  · ext x
    simp only [A1,A2,splitFree,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  · exact Finset.disjoint_left.mpr (fun x hx hy=> (Finset.mem_sdiff.mp hx).2 hy)

end R572
