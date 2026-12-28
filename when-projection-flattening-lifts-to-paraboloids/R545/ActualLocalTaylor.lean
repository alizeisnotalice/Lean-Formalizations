module
public import R545.ActualLocalPerturbation
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section
namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- Exact local tangent extension. The real-valued McShane extension
preserves the actual Lipschitz constant on the convex test ball. -/
theorem actual_local_normal_tangent {d:ℕ}(h:EVec d → ℝ) (x:EVec d){r:ℝ}(hr:0 < r)
    (L:EVec d → EVec d →L[ℝ] ℝ) (hL:∀y∈ball x r,HasFDerivAt h (L y) y)
    (hpos:0 < ‖L x‖) (ell:NNReal)
    (hvar:∀y∈ball x r,‖L y-L x‖ ≤ (ell:ℝ)*‖L x‖):
    ∃e:EVec d,‖e‖=1 ∧ ∃b:ℝ,∃E:EVec d → ℝ,LipschitzWith ell E ∧
      EqOn h (fun y=>‖L x‖ * affinePerturbed e b E y) (ball x r):=by
  let v:EVec d:=(InnerProductSpace.toDual ℝ (EVec d)).symm (L x)
  have hv:‖v‖=‖L x‖:=(InnerProductSpace.toDual ℝ (EVec d)).symm.norm_map _
  let e:EVec d:=‖L x‖⁻¹ • v
  have he:‖e‖=1:=by
    dsimp[e];rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hv,inv_mul_cancel₀ hpos.ne']
  let b:ℝ:=0
  let E₀:EVec d → ℝ:=fun y=>‖L x‖⁻¹*(h y-L x y)
  have hE₀:LipschitzOnWith ell E₀ (ball x r):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have hd (w:EVec d) (hw:w∈ball x r):
      HasFDerivAt E₀ (‖L x‖⁻¹ • (L w-L x)) w:=by
      exact ((hL w hw).sub (L x).hasFDerivAt).const_smul ‖L x‖⁻¹
    have hbound (w:EVec d) (hw:w∈ball x r):
      ‖‖L x‖⁻¹ • (L w-L x)‖ ≤ (ell:ℝ):=by
      rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      calc
        _ ≤ ‖L x‖⁻¹*((ell:ℝ)*‖L x‖):=mul_le_mul_of_nonneg_left (hvar w hw) (by positivity)
        _ = _:=by field_simp[hpos.ne']
    simpa only [dist_eq_norm] using
      (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw=>(hd w hw).hasFDerivWithinAt) hbound hz hy
  obtain ⟨E,hE,hEq⟩:=hE₀.extend_real
  refine ⟨e,he,b,E,hE,?_⟩
  intro y hy
  have hEy:=hEq hy
  change h y=‖L x‖*(⟪e,y⟫+b+E y)
  rw[←hEy]
  have hI:⟪v,y⟫=L x y:=InnerProductSpace.toDual_symm_apply
  dsimp [e,b,E₀]
  rw[real_inner_smul_left,hI]
  field_simp[hpos.ne'] <;> ring

/-- Passing from globally Lipschitz perturbation to the actual local
ball restriction is an honest equality of the tested sets. -/
theorem actual_tangent_ball_estimate {d:ℕ}(μ:Measure (EVec d))
    {ell:NNReal}{ρ C r₀:ℝ}(hρ:0 < ρ) (hC:1 ≤ C)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀ (b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → ∀ (z:EVec d) (r t:ℝ), 0 < r → r ≤ r₀ → 0 < t → t < 1 → μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (h:EVec d → ℝ) (z:EVec d){r v a G:ℝ}(hr:0 < r) (hr₀:r ≤ r₀) (hv:0 < v) (hG:0 < G) (hGa:G ≤ a)
    (e:EVec d) (he:‖e‖=1) (b:ℝ) (E:EVec d → ℝ) (hE:LipschitzWith ell E)
    (hEq:EqOn h (fun y=>a*affinePerturbed e b E y) (ball z r)) (level:ℝ):
    μ (perturbTube (fun y=>h y-level) z r v) ≤ ENNReal.ofReal (C*(v/(G*r))^ρ)*μ (ball z (2*r)):=by
  have ha:0 < a:=hG.trans_le hGa
  let t:=v/(a*r)
  let b':ℝ:=b-level/a
  have ht:0 < t:=by dsimp[t];positivity
  have hcomp:t ≤ v/(G*r):=by
    dsimp[t]
    exact div_le_div_of_nonneg_left hv.le (by positivity) (mul_le_mul_of_nonneg_right hGa hr.le)
  have hSet:perturbTube (fun y=>h y-level) z r v=
    perturbTube (affinePerturbed e b' E) z r (t*r):=by
    ext y
    constructor <;> rintro ⟨hy,hyp⟩
    · refine ⟨hy,?_⟩
      have hh:=hEq hy
      change h y=a*affinePerturbed e b E y at hh
      change |affinePerturbed e b' E y| ≤ t*r
      apply (mul_le_mul_iff_right₀ ha).mp
      have heq:a*affinePerturbed e b' E y=h y-level:=by
        rw[hh];dsimp[affinePerturbed,b'];field_simp[ha.ne'] <;> ring
      have hv':a*(t*r)=v:=by dsimp[t];field_simp[hr.ne',ha.ne']
      calc
        _ = |a*affinePerturbed e b' E y|:=by rw[abs_mul,abs_of_pos ha]
        _ = |h y-level|:=by rw[heq]
        _ ≤ v:=hyp
        _ = _:=hv'.symm
    · refine ⟨hy,?_⟩
      have hh:=hEq hy
      change h y=a*affinePerturbed e b E y at hh
      have heq:a*affinePerturbed e b' E y=h y-level:=by
        rw[hh];dsimp[affinePerturbed,b'];field_simp[ha.ne'] <;> ring
      have hv':a*(t*r)=v:=by dsimp[t];field_simp[hr.ne',ha.ne']
      change |h y-level|≤v
      rw[←heq,abs_mul,abs_of_pos ha,←hv']
      exact mul_le_mul_of_nonneg_left hyp ha.le
  by_cases hsmall:t < 1
  · rw[hSet]
    exact (hpert e he b' E hE z r t hr hr₀ ht hsmall).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hcomp hρ.le) (by linarith))) _)
  · have hmono:1 ≤ v/(G*r):=(le_of_not_gt hsmall).trans hcomp
    have hcoeff:1 ≤ C*(v/(G*r))^ρ:=by
      calc
        1=1*1:=by ring
        _ ≤ _:=mul_le_mul hC (by simpa using Real.rpow_le_rpow zero_le_one hmono hρ.le) zero_le_one (by linarith)
    calc
      _ ≤ μ (ball z (2*r)):=measure_mono (inter_subset_left.trans (ball_subset_ball (by linarith)))
      _ = 1*μ (ball z (2*r)):=by simp
      _ ≤ _:=mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hcoeff) _

end
end R545.Actual
