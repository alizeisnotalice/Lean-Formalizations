module
public import R587.PublicPaperVocabulary
public import R587.ActualGroupCore
@[expose] public section
noncomputable section
namespace R587
open scoped InnerProductSpace ComplexOrder ENNReal
open Filter Set
variable {Γ:Type*} [Group Γ] [DecidableEq Γ]
-- R587.GroupOp is defined in the literal public mathematical vocabulary.

/-- Actual right translation, on the same counting Hilbert space. -/
def rightShiftIso (g:Γ):GroupHilbert Γ →ₗᵢ[ℂ] GroupHilbert Γ where
  toFun x := ⟨fun t => x (t*g), by
    apply memℓp_gen
    have h : Summable (fun t : Γ => ‖x t‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp x).summable (by norm_num)
    exact (Equiv.mulRight g).summable_iff.mpr h⟩
  map_add' x y := by apply lp.ext; funext t; rfl
  map_smul' c x := by apply lp.ext; funext t; rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact (Equiv.mulRight g).tsum_eq (fun t : Γ => ‖x t‖ ^ (2 : ℝ≥0∞).toReal)

def rightRegular (g:Γ):GroupOp Γ := (rightShiftIso g).toContinuousLinearMap

@[simp] lemma rightRegular_apply (g:Γ)(x:GroupHilbert Γ)(t:Γ):
    (rightRegular g x) t=x (t*g):=rfl

lemma left_right_commute (g h:Γ):leftRegular g*rightRegular h=rightRegular h*leftRegular g:=by
  ext x t
  change x ((g⁻¹*t)*h)=x (g⁻¹*(t*h))
  rw [mul_assoc]

lemma rightRegular_mem_commutant (g:Γ):
    rightRegular g∈Set.centralizer (Set.range (leftRegular (Γ:=Γ))):=by
  apply Set.mem_centralizer_iff.mpr
  rintro _ ⟨h,rfl⟩
  exact left_right_commute h g

lemma groupVN_right_commute (A:GroupOp Γ)(hA:A∈groupVN Γ)(g:Γ):
    rightRegular g*A=A*rightRegular g:=by
  change A∈(groupVN Γ : Set (GroupOp Γ)) at hA
  rw [groupVN_carrier] at hA
  exact Set.mem_centralizer_iff.mp hA _ (rightRegular_mem_commutant g)

def deltaAt (g:Γ):GroupHilbert Γ:=lp.single 2 g (1:ℂ)

lemma deltaAt_one:deltaAt (1:Γ)=deltaIdentity:=rfl

lemma rightRegular_delta (g:Γ):
    rightRegular g⁻¹ (deltaIdentity:GroupHilbert Γ)=deltaAt g:=by
  apply lp.ext
  funext t
  rw [rightRegular_apply]
  by_cases ht:t=g
  · subst t
    rw [mul_inv_cancel]
    simp [deltaIdentity,deltaAt]
  · unfold deltaAt deltaIdentity
    rw [lp.single_apply_ne _ _ _ (by
      intro h
      have h':t=g:=mul_inv_eq_one.mp h
      exact ht h'),lp.single_apply_ne _ _ _ ht]

/-- Every true VN member is determined by the one canonical column.
All other columns are right translates, not an assumed convolution kernel. -/
theorem groupVN_column (A:GroupOp Γ)(hA:A∈groupVN Γ)(g t:Γ):
    (A (deltaAt g)) t=(A deltaIdentity) (t*g⁻¹):=by
  rw [← rightRegular_delta g]
  have h:=congrArg (fun B:GroupOp Γ=>B deltaIdentity) (groupVN_right_commute A hA g⁻¹)
  change rightRegular g⁻¹ (A deltaIdentity)=A (rightRegular g⁻¹ deltaIdentity) at h
  rw [←h,rightRegular_apply]

lemma groupVectorTrace_eq_coeff (A:GroupOp Γ):
    groupVectorTrace A=(A deltaIdentity) 1 :=by
  unfold groupVectorTrace deltaIdentity
  rw [lp.inner_single_left]
  simp [RCLike.inner_apply]

/-- Adjoint diagonal Fourier coefficients are reflected and conjugated. -/
theorem groupVN_adjoint_coeff (A:GroupOp Γ)(hA:A∈groupVN Γ)(g:Γ):
    (star A deltaIdentity) g=star ((A deltaIdentity) g⁻¹):=by
  have h := ContinuousLinearMap.adjoint_inner_right A (deltaAt g) deltaIdentity
  change ⟪deltaAt g,star A deltaIdentity⟫_ℂ=⟪A (deltaAt g),deltaIdentity⟫_ℂ at h
  unfold deltaAt deltaIdentity at h
  rw [lp.inner_single_left,lp.inner_single_right] at h
  simp [RCLike.inner_apply] at h
  change (star A deltaIdentity) g=star ((A (deltaAt g)) 1) at h
  rw [groupVN_column A hA,one_mul] at h
  exact h

theorem groupVectorTrace_mul_coeff (A B:GroupOp Γ)(hA:A∈groupVN Γ):
    groupVectorTrace (A*B)=∑' g:Γ,(A deltaIdentity) g⁻¹*(B deltaIdentity) g:=by
  unfold groupVectorTrace
  change ⟪deltaIdentity,A (B deltaIdentity)⟫_ℂ=_
  rw [← ContinuousLinearMap.adjoint_inner_left A (B deltaIdentity) (deltaIdentity:GroupHilbert Γ)]
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro g
  change ⟪(star A deltaIdentity) g,(B deltaIdentity) g⟫_ℂ=_
  rw [groupVN_adjoint_coeff A hA]
  simp [RCLike.inner_apply, mul_comm]

/-- Canonical trace is cyclic on the actual double commutant. -/
theorem groupVectorTrace_tracial (A B:GroupOp Γ)(hA:A∈groupVN Γ)(hB:B∈groupVN Γ):
    groupVectorTrace (A*B)=groupVectorTrace (B*A):=by
  rw [groupVectorTrace_mul_coeff A B hA,groupVectorTrace_mul_coeff B A hB]
  calc
    _ = ∑' g:Γ,(A deltaIdentity) (g⁻¹)⁻¹*(B deltaIdentity) g⁻¹:=
      ((Equiv.inv Γ).tsum_eq (fun g=> (A deltaIdentity) g⁻¹ * (B deltaIdentity) g)).symm
    _ = _ := by apply tsum_congr; intro g; simp [mul_comm]

theorem groupVectorTrace_star_mul (A:GroupOp Γ):
    groupVectorTrace (star A*A)=(‖A deltaIdentity‖^2:ℝ):=by
  unfold groupVectorTrace
  change ⟪(deltaIdentity:GroupHilbert Γ),ContinuousLinearMap.adjoint A (A deltaIdentity)⟫_ℂ=_
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  norm_cast

theorem groupVectorTrace_one:groupVectorTrace (1:GroupOp Γ)=1:=by
  rw [groupVectorTrace_eq_coeff]
  change (deltaIdentity:GroupHilbert Γ) 1=1
  simp [deltaIdentity,lp.single_apply_self]

/-- The canonical trace is faithful: the right translates of the
cyclic vector span a dense set, and every actual VN member commutes
with these translations. -/
theorem groupVN_faithful (A:GroupOp Γ)(hA:A∈groupVN Γ)
    (h:groupVectorTrace (star A*A)=0):A=0:=by
  rw [groupVectorTrace_star_mul] at h
  have hδ : A deltaIdentity=0:=by
    have hn:‖A deltaIdentity‖=0:=by
      have he:‖A deltaIdentity‖^2=0:=by exact_mod_cast h
      nlinarith [norm_nonneg (A deltaIdentity)]
    exact norm_eq_zero.mp hn
  apply ContinuousLinearMap.ext
  intro x
  change A x=0
  letI : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
  have H:HasSum (fun g:Γ=>lp.single 2 g (x g)) x:=lp.hasSum_single (by norm_num) x
  have H0 (g:Γ):A (lp.single 2 g (x g))=0:=by
    have he:lp.single 2 g (x g)=(x g) • deltaAt g:=by
      apply lp.ext; funext t; by_cases ht:t=g <;> simp [deltaAt,lp.single_apply,ht]
    rw [he,map_smul]
    have hd:A (deltaAt g)=0:=by
      apply lp.ext; funext t
      rw [groupVN_column A hA,hδ]
      rfl
    rw [hd,smul_zero]
  have z:=H.mapL A
  simp only [H0] at z
  exact z.unique (hasSum_zero)
end R587
