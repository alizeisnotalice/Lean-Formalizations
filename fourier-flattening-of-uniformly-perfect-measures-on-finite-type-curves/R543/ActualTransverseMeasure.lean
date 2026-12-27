module

public import R543.ActualGramDet

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution InnerProductSpace
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def tangentResidualSet {d:ℕ}(g:ℝ→EVec d)(i:Fin d)(s:ℝ):Set (Fin d→ℝ) :=
  {z | ‖gramSchmidt ℝ (fun j=>g (z j)) i‖ < s}

theorem tangentResidualSet_measurable {d:ℕ}(g:ℝ→EVec d)(hg:Measurable g)(i:Fin d)(s:ℝ):
    MeasurableSet (tangentResidualSet g i s) := by
  have hm:=gramSchmidt_measurable (fun (z:Fin d→ℝ) j=>g (z j)) (fun i=>hg.comp (measurable_pi_apply i)) i
  exact measurableSet_lt hm.norm measurable_const

theorem tangentResidual_slice {n:ℕ}(μ:Measure ℝ)[IsFiniteMeasure μ]
    (g:ℝ→EVec (n+1))(hg:Measurable g)(i:Fin (n+1))(s Q:ℝ)(z:Fin n→ℝ)
    (htan:∀θ:EVec (n+1),‖θ‖=1 →μ {x| |⟪θ,g x⟫| <s}≤ENNReal.ofReal Q):
    μ ((fun x=>i.insertNth x z)⁻¹' (tangentResidualSet g i s))≤ENNReal.ofReal Q := by
  obtain ⟨θ,hθ,hOr⟩:=unit_normal_to_other (fun j=>g (z j))
  refine (measure_mono ?_).trans (htan θ hθ)
  intro x hx
  let f (j:Fin (n+1)):=g (i.insertNth (α:=fun _=>ℝ) x z j)
  have hN:∀j,j < i →⟪θ,f j⟫=0:=by
    intro j hj
    obtain ⟨k,hk⟩:=Fin.exists_succAbove_eq (show j≠i from hj.ne)
    rw [←hk]
    unfold f
    rw [Fin.insertNth_apply_succAbove]
    exact hOr k
  have hP:=gram_residual_normal f i θ hθ hN
  rw [show f i=g x by unfold f;simp] at hP
  exact hP.trans_lt hx

/-- Actual product-measure bound for the residual event, conditioning
on every other sample and choosing a normal only on that fixed slice. -/
theorem tangentResidual_mass {n:ℕ}(μ:Measure ℝ)[IsFiniteMeasure μ](hm:μ univ≤1)
    (g:ℝ→EVec (n+1))(hg:Measurable g)(i:Fin (n+1))(s Q:ℝ)
    (htan:∀θ:EVec (n+1),‖θ‖=1 →μ {x| |⟪θ,g x⟫| <s}≤ENNReal.ofReal Q):
    (Measure.pi (fun _:Fin (n+1)=>μ)) (tangentResidualSet g i s)≤ENNReal.ofReal Q := by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  let τ:=Measure.pi (fun _:Fin n=>μ)
  let S:=tangentResidualSet g i s
  have hS:MeasurableSet S:=tangentResidualSet_measurable g hg i s
  have hEq:Measure.map e.symm (μ.prod τ)=Measure.pi (fun _:Fin (n+1)=>μ):=
    ((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) i).symm e).map_eq
  rw [←hEq,Measure.map_apply e.symm.measurable hS,Measure.prod_apply_symm (e.symm.measurable hS)]
  calc
    _ ≤ ∫⁻z,ENNReal.ofReal Q ∂τ :=by
      apply lintegral_mono
      intro z
      have he:((fun x:ℝ=>(x,z))⁻¹' (e.symm⁻¹' S))=(fun x=>i.insertNth x z)⁻¹' S:=by
        ext x
        simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      change μ ((fun x:ℝ=>(x,z))⁻¹' (e.symm⁻¹' S))≤ENNReal.ofReal Q
      rw [he]
      exact tangentResidual_slice μ g hg i s Q z htan
    _ ≤ ENNReal.ofReal Q :=by
      rw [lintegral_const]
      have ht:τ univ≤1:=by unfold τ;rw [Measure.pi_univ];simpa using (pow_le_one₀ (show (0:ℝ≥0∞)≤μ univ from bot_le) hm (n:=n))
      exact mul_le_of_le_one_right bot_le ht

/-- Literal determinant bad mass estimate of the physical d-fold product.
No conditional independence/normal measurable-selection premise. -/
theorem actual_transverse_determinant_bound {n:ℕ}(μ:Measure ℝ)[IsFiniteMeasure μ](hm:μ univ≤1)
    (g:ℝ→EVec (n+1))(hg:Measurable g){s:ℝ}(hs:0<s)(Q:ℝ)
    (htan:∀θ:EVec (n+1),‖θ‖=1 →μ {x| |⟪θ,g x⟫| <s}≤ENNReal.ofReal Q):
    (Measure.pi (fun _:Fin (n+1)=>μ))
      {z| |LinearMap.det (columnMap (fun j=>g (z j))).toLinearMap| <s^(n+1)}≤
      (n+1:ℝ≥0∞)*ENNReal.ofReal Q := by
  let ν:=Measure.pi (fun _:Fin (n+1)=>μ)
  have hsub:{z| |LinearMap.det (columnMap (fun j=>g (z j))).toLinearMap| <s^(n+1)} ⊆
      ⋃i:Fin (n+1),tangentResidualSet g i s :=by
    intro z hz
    by_contra h
    have hR:∀i,s≤‖gramSchmidt ℝ (fun j=>g (z j)) i‖:=by
      intro i
      apply le_of_not_gt
      intro hh
      exact h (mem_iUnion.mpr ⟨i,hh⟩)
    exact (not_lt_of_ge (columnMap_det_lower _ hs hR)) hz
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑i:Fin (n+1),ENNReal.ofReal Q :=Finset.sum_le_sum fun i _=>tangentResidual_mass μ hm g hg i s Q htan
    _ = _ :=by simp [Finset.sum_const,nsmul_eq_mul]

end
end R543.Actual
