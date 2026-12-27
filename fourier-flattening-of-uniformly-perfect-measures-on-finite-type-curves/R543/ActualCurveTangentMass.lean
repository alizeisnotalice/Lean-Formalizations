module

public import R543.ActualNormalCover
public import R543.ActualCurveInputMass
public import R543.ActualStationaryFactor

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def clampReal (a b x:ℝ):ℝ :=max a (min b x)

theorem clampReal_mem {a b:ℝ}(hab:a≤b)(x:ℝ):clampReal a b x∈Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem clampReal_eq {a b x:ℝ}(hx:x∈Icc a b):clampReal a b x=x :=by
  unfold clampReal
  rw [min_eq_right hx.2,max_eq_right hx.1]

theorem clampReal_continuous (a b:ℝ):Continuous (clampReal a b):=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampReal_ordered_diff (a b x y:ℝ)(h:x≤y):
    clampReal a b y-clampReal a b x≤y-x :=by
  unfold clampReal
  have h1:min b y-min b x≤y-x :=by
    rcases le_total b x with hx|hx
    · rw [min_eq_left hx,min_eq_left (hx.trans h)];linarith
    · rw [min_eq_right hx]
      linarith [min_le_right b y]
  have h2:min b x≤ min b y:=min_le_min le_rfl h
  rcases le_total a (min b x) with hx|hx
  · rw [max_eq_right hx,max_eq_right (hx.trans h2)]
    exact h1
  · rw [max_eq_left hx]
    rcases le_total a (min b y) with hy|hy
    · rw [max_eq_right hy];linarith
    · rw [max_eq_left hy];linarith

theorem clampReal_lipschitz (a b x y:ℝ):|clampReal a b x-clampReal a b y| ≤|x-y| :=by
  rcases le_total x y with h|h
  · have hmono:clampReal a b x≤clampReal a b y:=max_le_max le_rfl (min_le_min le_rfl h)
    rw [abs_of_nonpos (sub_nonpos.mpr hmono),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [clampReal_ordered_diff a b x y h]
  · have hmono:clampReal a b y≤clampReal a b x:=max_le_max le_rfl (min_le_min le_rfl h)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono),abs_of_nonneg (sub_nonneg.mpr h)]
    exact clampReal_ordered_diff a b y x h

def clippedCurveJet {d:ℕ}(γ:ℝ→EVec d)(a b:ℝ)(j:ℕ)(x:ℝ):EVec d:=
  curveJet γ a b j (clampReal a b x)

theorem clippedCurveJet_continuous {d k j:ℕ}(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k)(hj:j≤k):Continuous (clippedCurveJet γ a b j) :=by
  unfold clippedCurveJet
  exact (curveJet_continuousOn γ hγ.1 hγ.2.1 hj).comp_continuous (clampReal_continuous a b)
    (fun x=>clampReal_mem hγ.1.le x)

theorem curveJet_uniform_bound {d k j:ℕ}(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k)(hj:j≤k):∃C≥1,∀x∈Icc a b,‖curveJet γ a b j x‖≤C :=by
  obtain ⟨p,hp,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hγ.1.le)
    (curveJet_continuousOn γ hγ.1 hγ.2.1 hj).norm
  exact ⟨max 1 ‖curveJet γ a b j p‖,le_max_left _ _,fun x hx=>(hmax hx).trans (le_max_right _ _)⟩

theorem curveJet_lipschitz {d k j:ℕ}(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k)(hj:j<k):∃C≥1,∀x∈Icc a b,∀y∈Icc a b,
      ‖curveJet γ a b j x-curveJet γ a b j y‖≤C*|x-y| :=by
  obtain ⟨C,hC,hBound⟩:=curveJet_uniform_bound γ hγ (by omega :j+1≤k)
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht=>curveJet_hasDerivWithinAt γ hγ.1 hγ.2.1 hj ht) hBound (convex_Icc a b) hy hx

/-- The exact power small-tangent mass from the genuine finite cover
and a ball-mass estimate. This applies to the original parameter law
or the pulled-back image restriction, with no UP restriction assumption. -/
theorem actual_normal_tangent_mass {d k:ℕ}(hd:0<d)(hk:2≤k)(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k)(μ:Measure ℝ)[IsFiniteMeasure μ](hm:μ univ≤1)
    (hμ:μ (Icc a b)ᶜ=0){δ C:ℝ}(hδ:0<δ)(hC:0≤C)
    (hBall:∀x:ℝ,∀r>0,μ (ball x r)≤ENNReal.ofReal (C*r^δ)):
    ∃Q≥1,∀θ:EVec d,‖θ‖=1 →∀v:ℝ,0<v →v≤1 →
      μ {x| |⟪θ,clippedCurveJet γ a b 1 x⟫| ≤v}≤ENNReal.ofReal (Q*v^(δ/((k-1:ℕ):ℝ))) :=by
  obtain ⟨N,L,hL,v₀,hv₀,hCover⟩:=actual_normal_sublevel_cover hd hk γ hγ
  let α:=δ/((k-1:ℕ):ℝ)
  let Q:=max 1 ((N:ℝ)*C*L^δ+v₀^(-α))
  have hα:0<α:=by
    unfold α
    exact div_pos hδ (by exact_mod_cast (show 0<k-1 by omega))
  have hQ:1≤Q:=le_max_left _ _
  have hQ₀:0≤Q:=zero_le_one.trans hQ
  refine ⟨Q,hQ,?_⟩
  intro θ hθ v hv hv1
  let S:={x| |⟪θ,clippedCurveJet γ a b 1 x⟫| ≤v}
  have hEq: S∩Icc a b=Icc a b∩{x| |normalJet γ a b θ 0 x| ≤v} :=by
    ext x
    constructor
    · rintro ⟨hx,ht⟩
      refine ⟨ht,?_⟩
      change |⟪θ,clippedCurveJet γ a b 1 x⟫| ≤v at hx
      simpa [clippedCurveJet,clampReal_eq ht,normalJet] using hx
    · rintro ⟨ht,hx⟩
      refine ⟨?_,ht⟩
      change |⟪θ,clippedCurveJet γ a b 1 x⟫| ≤v
      simpa [clippedCurveJet,clampReal_eq ht,normalJet] using hx
  have hRestr:μ S=μ (S∩Icc a b):=by
    have hr:μ.restrict (Icc a b)=μ:=Measure.restrict_eq_self_of_ae_mem hμ
    have hS:MeasurableSet S:=by
      have hct:Continuous (fun x=>⟪θ,clippedCurveJet γ a b 1 x⟫):=continuous_const.inner (clippedCurveJet_continuous γ hγ (by omega))
      exact measurableSet_le hct.measurable.abs measurable_const
    exact (congrArg (fun ν:Measure ℝ=>ν S) hr.symm).trans (Measure.restrict_apply hS)
  change μ S≤_
  by_cases hvsmall:v<v₀
  · obtain ⟨F,hF,hFs,hFc⟩:=hCover θ hθ v hv hvsmall
    let r:=L*v^(1/((k-1:ℕ):ℝ))
    have hr:0<r:=by unfold r;positivity
    rw [hRestr,hEq]
    refine (measure_mono hFc).trans ((measure_biUnion_finset_le F (fun p=>ball p r)).trans ?_)
    have hBound: ∑p∈F,μ (ball p r)≤(N:ℝ≥0∞)*ENNReal.ofReal (C*r^δ):=by
      calc
        _ ≤ ∑p∈F,ENNReal.ofReal (C*r^δ):=Finset.sum_le_sum fun p _=>hBall p r hr
        _ = (F.card:ℝ≥0∞)*ENNReal.ofReal (C*r^δ):=by simp [Finset.sum_const,nsmul_eq_mul]
        _ ≤ _:=mul_le_mul_left (by exact_mod_cast hF) _
    refine hBound.trans ?_
    rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he:r^δ=L^δ*v^α:=by unfold r α;rw [Real.mul_rpow hL.le (Real.rpow_nonneg hv.le _),←Real.rpow_mul hv.le];congr 2;ring
    rw [he]
    have hq:(N:ℝ)*C*L^δ≤Q:=(le_add_of_nonneg_right (Real.rpow_nonneg hv₀.le _)).trans (le_max_right _ _)
    nlinarith [mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hv.le α)]
  · have hV:v₀≤v:=le_of_not_gt hvsmall
    have hPow:1≤v₀^(-α)*v^α:=by
      rw [Real.rpow_neg hv₀.le]
      exact (one_le_inv_mul₀ (Real.rpow_pos_of_pos hv₀ _)).mpr (Real.rpow_le_rpow hv₀.le hV hα.le)
    have hQv:v₀^(-α)≤Q:=(le_add_of_nonneg_left (by positivity)).trans (le_max_right _ _)
    exact (measure_mono (subset_univ S)).trans (hm.trans (by
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hPow.trans (mul_le_mul_of_nonneg_right hQv (Real.rpow_nonneg hv.le α)))))

end
end R543.Actual
