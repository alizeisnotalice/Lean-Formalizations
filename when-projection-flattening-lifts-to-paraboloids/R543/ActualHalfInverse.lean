module

public import R543.ActualHalfChartGeometry
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

variable {d:ℕ}{γ:ℝ→EVec d}{a b t₀:ℝ}{m:ℕ}

def halfLeft (P:HalfMotionData d γ a b t₀ m):ℝ:=halfProjection P a
def halfRight (P:HalfMotionData d γ a b t₀ m):ℝ:=halfProjection P b

theorem halfInterval_nontrivial (P:HalfMotionData d γ a b t₀ m):halfLeft P < halfRight P:=
  halfProjection_strictMono P (left_mem_Icc.mpr P.hab.le) (right_mem_Icc.mpr P.hab.le) P.hab

theorem halfInverse_exists (P:HalfMotionData d γ a b t₀ m)(s:ℝ):
    ∃t∈Icc a b,halfProjection P t=clampReal (halfLeft P) (halfRight P) s :=by
  exact intermediate_value_Icc P.hab.le (halfProjection_continuous P)
    (clampReal_mem (halfInterval_nontrivial P).le s)

def halfInverse (P:HalfMotionData d γ a b t₀ m)(s:ℝ):ℝ :=
  Classical.choose (halfInverse_exists P s)

theorem halfInverse_mem (P:HalfMotionData d γ a b t₀ m)(s:ℝ):
    halfInverse P s∈Icc a b:=(Classical.choose_spec (halfInverse_exists P s)).1

theorem halfInverse_proj (P:HalfMotionData d γ a b t₀ m)(s:ℝ):
    halfProjection P (halfInverse P s)=clampReal (halfLeft P) (halfRight P) s:=
  (Classical.choose_spec (halfInverse_exists P s)).2

theorem halfProjection_mem (P:HalfMotionData d γ a b t₀ m)(t:ℝ)(ht:t∈Icc a b):
    halfProjection P t∈Icc (halfLeft P) (halfRight P) :=
  ⟨(halfProjection_strictMono P).monotoneOn (left_mem_Icc.mpr P.hab.le) ht ht.1,
    (halfProjection_strictMono P).monotoneOn ht (right_mem_Icc.mpr P.hab.le) ht.2⟩

theorem halfInverse_left (P:HalfMotionData d γ a b t₀ m)(t:ℝ)(ht:t∈Icc a b):
    halfInverse P (halfProjection P t)=t :=by
  apply (halfProjection_strictMono P).injOn (halfInverse_mem P _) ht
  rw [halfInverse_proj,clampReal_eq (halfProjection_mem P t ht)]

def halfInverseConstant (P:HalfMotionData d γ a b t₀ m):ℝ :=
  ((m+1:ℝ)/P.c)^(1/(m+1:ℝ))

theorem halfInverseConstant_pos (P:HalfMotionData d γ a b t₀ m):0< halfInverseConstant P :=by
  unfold halfInverseConstant
  have:=P.cpos
  positivity

theorem halfProjection_abs_inverse (P:HalfMotionData d γ a b t₀ m)
    {x y:ℝ}(hx:x∈Icc a b)(hy:y∈Icc a b):
    |x-y| ≤ halfInverseConstant P*|halfProjection P x-halfProjection P y|^(1/(m+1:ℝ)) :=by
  have hPow:(P.c/(m+1:ℝ))*|x-y|^(m+1) ≤ |halfProjection P x-halfProjection P y| :=by
    rcases le_total x y with h|h
    · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h),
        abs_sub_comm (halfProjection P x),abs_of_nonneg (sub_nonneg.mpr ((halfProjection_strictMono P).monotoneOn hx hy h))]
      exact halfProjection_lower P h hx hy
    · rw [abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr ((halfProjection_strictMono P).monotoneOn hy hx h))]
      exact halfProjection_lower P h hy hx
  have hc:=P.cpos
  have hP:|x-y|^(m+1) ≤ ((m+1:ℝ)/P.c)*|halfProjection P x-halfProjection P y| :=by
    have hh:|x-y|^(m+1) ≤ |halfProjection P x-halfProjection P y|/(P.c/(m+1:ℝ)):=
      (le_div_iff₀ (show 0< P.c/(m+1:ℝ) by positivity)).mpr (by rw [mul_comm];exact hPow)
    refine hh.trans_eq ?_
    field_simp [hc.ne'] <;> ring
  have hR:=Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hP (show 0 ≤ 1/(m+1:ℝ) by positivity)
  rw [←Real.rpow_natCast (|x-y|) (m+1),←Real.rpow_mul (abs_nonneg _),
    show ((↑(m+1):ℝ))*(1/(m+1:ℝ))=1 by push_cast;field_simp,Real.rpow_one,
    Real.mul_rpow (by positivity) (abs_nonneg _)] at hR
  exact hR

theorem halfInverse_holder (P:HalfMotionData d γ a b t₀ m)(s t:ℝ):
    |halfInverse P s-halfInverse P t| ≤ halfInverseConstant P*|s-t|^(1/(m+1:ℝ)) :=by
  have hh:=halfProjection_abs_inverse P (halfInverse_mem P s) (halfInverse_mem P t)
  rw [halfInverse_proj,halfInverse_proj] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (clampReal_lipschitz _ _ _ _) (by positivity)) (halfInverseConstant_pos P).le)

theorem halfInverse_continuous (P:HalfMotionData d γ a b t₀ m):Continuous (halfInverse P) :=by
  let C:NNReal :=⟨halfInverseConstant P,(halfInverseConstant_pos P).le⟩
  let α:NNReal :=⟨1/(m+1:ℝ),by positivity⟩
  have hH:HolderWith C α (halfInverse P) :=by
    intro x y
    have h:=halfInverse_holder P x y
    rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,←ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal |halfInverse P x-halfInverse P y| ≤
      ENNReal.ofReal (halfInverseConstant P)*ENNReal.ofReal |x-y|^(1/(m+1:ℝ))
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      ←ENNReal.ofReal_mul (halfInverseConstant_pos P).le]
    exact ENNReal.ofReal_le_ofReal h
  exact hH.continuous (by change (0:ℝ)<1/(m+1:ℝ);positivity)

def halfGraph (P:HalfMotionData d γ a b t₀ m)(s:ℝ):EVec d:=γ (halfInverse P s)

def halfGraphTangent (P:HalfMotionData d γ a b t₀ m)(s:ℝ):EVec d:=halfTangent P (halfInverse P s)

theorem halfGraph_continuous (P:HalfMotionData d γ a b t₀ m):Continuous (halfGraph P):=
  P.γcont.comp_continuous (halfInverse_continuous P) (halfInverse_mem P)

theorem halfGraph_proj (P:HalfMotionData d γ a b t₀ m){s:ℝ}(hs:s∈Icc (halfLeft P) (halfRight P)):
    scalarProjection P.θ (halfGraph P s)=s:=by
  unfold halfGraph
  rw [←show halfProjection P (halfInverse P s)=scalarProjection P.θ (γ (halfInverse P s)) from rfl,halfInverse_proj,clampReal_eq hs]

theorem halfGraph_image (P:HalfMotionData d γ a b t₀ m):
    halfGraph P '' Icc (halfLeft P) (halfRight P)=γ '' Icc a b :=by
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨halfInverse P s,halfInverse_mem P s,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨halfProjection P t,halfProjection_mem P t ht,?_⟩
    unfold halfGraph
    rw [halfInverse_left P t ht]

theorem halfGraph_lipschitz (P:HalfMotionData d γ a b t₀ m)(s t:ℝ):
    dist (halfGraph P s) (halfGraph P t) ≤ 2*|s-t| :=by
  have hh:=halfArc_inverseLip P (halfInverse_mem P s) (halfInverse_mem P t)
  rw [halfInverse_proj,halfInverse_proj] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (clampReal_lipschitz _ _ _ _) (by norm_num))

end
end R543.Actual
