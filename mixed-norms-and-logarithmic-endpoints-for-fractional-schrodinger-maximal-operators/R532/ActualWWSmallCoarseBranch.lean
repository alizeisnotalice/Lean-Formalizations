module
public import R532.ActualWWCoarsePairShade

@[expose] public section
namespace R532
open Set Finset Filter MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual WW sparse-row branch with real total shaded area, true
coarse relative area condition, bounded dual chart and genuine
Katz-Tao points. No uniform small-s Furstenberg theorem is needed.
Parameter alpha controls the true global row size; the coarse
condition uses kappa, chosen much smaller than the target error. -/
theorem ww_actual_small_coarse_branch {δ d V κ α ε K u C β B Γ:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hd:0 < d)(hd2:d < 2)(hV:0 ≤ V)
    (hκ:0 < κ)(hκ1:κ ≤ 1)(hα:κ ≤ α)(hε:2*α ≤ ε)
    (hK:0 < K)(hu:0 < u)(hSmall:u ≤ δ^(-2*α))
    (hC:0 ≤ C)(hβ:0 ≤ β)(hCoarseSmall:9*C*(4*δ^κ)^β ≤ 1/2)(hB:1 ≤ B)(hΓ:1 ≤ Γ)
    (P:Finset (ℝ×ℝ))(hBox:(↑P:Set (ℝ×ℝ))⊆Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ K*(r/δ)^d)
    (L:ℝ×ℝ → Finset (ℤ×ℤ))(w:ℝ×ℝ → (ℤ×ℤ) → ℂ)
    (hU:∀z∈P,u ≤ (L z).card∧((L z).card:ℝ) ≤ B*u)
    (hVb:∀z∈P,∀a∈L z,|δ*a.1| ≤ V)
    (hCell:∀z∈P,∀a∈L z,wwPlaneCell δ a (w z a))
    (hLine:∀z∈P,∀a∈L z,(w z a).im=z.1-z.2*(w z a).re)
    (E:Set ℂ)(hE:(volume:Measure ℂ) E≠⊤)
    (hDisk:∀z∈P,∀a∈L z,ball (w z a) δ⊆E)
    (hCoarse:∀z∈P,∀a∈L z,(volume:Measure ℂ).real
        (wwGridRowShade δ (L z) (w z)∩ball (w z a) (4*δ^κ)) ≤ 
      C*(4*δ^κ)^β*(volume:Measure ℂ).real (wwGridRowShade δ (L z) (w z))):
    (35/(18*K*Real.sqrt (2450*(20+8*V)^d)*B))*δ^ε*(u*δ)^(1/2:ℝ)*
      δ^((d-1)/2)*Γ^(-1/2:ℝ)*
      (∑z∈P,(volume:Measure ℂ).real (wwGridRowShade δ (L z) (w z))) ≤ 
          (volume:Measure ℂ).real E:=by
  have hPair:∀z∈P,∀a∈L z,(((L z).filter (fun b=> |δ*a.1-δ*b.1| ≤ δ^κ/2)).card:ℝ) ≤ ((L z).card:ℝ)/2:=by
    intro z hz
    exact ww_actual_grid_pairs_from_coarse_area hδ hδ1 hκ hκ1 hC hβ (hBox hz).2 (L z) (w z)
      (hCell z hz) (hLine z hz) (hCoarse z hz) hCoarseSmall
  have H:=ww_actual_sparse_shading_area hδ hδ1 hd hd2 hV hκ hα hε hK hu hSmall P hBox hCount L w
    (fun z hz=> (hU z hz).1) hVb hCell hLine E hE hDisk hPair
  let W:=Real.sqrt (2450*(20+8*V)^d)
  have hW:0 < W:=by dsimp[W];positivity
  let T:ℝ:=∑z∈P,(volume:Measure ℂ).real (wwGridRowShade δ (L z) (w z))
  have hT:0 ≤ T:=Finset.sum_nonneg (fun _ _=> ENNReal.toReal_nonneg)
  have hUp:T ≤ Real.pi*δ^2*B*u*(P.card:ℝ):=by
    calc
      _ ≤ ∑z∈P,Real.pi*δ^2*B*u:=Finset.sum_le_sum (fun z hz=> 
        (wwGridRowShade_area_upper hδ (L z) (w z)).trans
          ((mul_le_mul_of_nonneg_left (hU z hz).2 (by positivity : 0 ≤ Real.pi*δ^2)).trans_eq (by ring)))
      _=_:=by simp [nsmul_eq_mul];ring
  have hGamma:Γ^(-1/2:ℝ) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hΓ (by norm_num)
  have hΓp:0 ≤ Γ^(-1/2:ℝ):=Real.rpow_nonneg (by linarith) _
  let c:=35/(18*K*W*B)
  have hc:0 < c:=by dsimp[c];positivity
  change c*δ^ε*(u*δ)^(1/2:ℝ)*δ^((d-1)/2)*Γ^(-1/2:ℝ)*T ≤ _
  calc
    _ ≤ c*δ^ε*(u*δ)^(1/2:ℝ)*δ^((d-1)/2)*1*(Real.pi*δ^2*B*u*(P.card:ℝ)):=by
      apply mul_le_mul _ hUp hT (by positivity)
      gcongr
    _=(Real.pi*35/(18*K*W))*δ^(2+ε+d/2)*u^(3/2:ℝ)*(P.card:ℝ):=by
      dsimp only [c]
      rw [Real.mul_rpow hu.le hδ.le]
      have he1:δ^ε*δ^(1/2:ℝ)*δ^((d-1)/2)*δ^2=δ^(2+ε+d/2):=by
        rw [←Real.rpow_two δ,←Real.rpow_add hδ,←Real.rpow_add hδ,←Real.rpow_add hδ]
        congr 1;ring
      have he2:u^(1/2:ℝ)*u=u^(3/2:ℝ):=by
        calc
          _=u^(1/2:ℝ)*u^(1:ℝ):=by rw [Real.rpow_one]
          _=_:=by rw [←Real.rpow_add hu];norm_num
      rw [show 35/(18*K*W*B)*δ^ε*(u^(1/2:ℝ)*δ^(1/2:ℝ))*δ^((d-1)/2)*1*
          (Real.pi*δ^2*B*u*(P.card:ℝ))=
          (35/(18*K*W*B)*B)*Real.pi*(δ^ε*δ^(1/2:ℝ)*δ^((d-1)/2)*δ^2)*(u^(1/2:ℝ)*u)*(P.card:ℝ) by ring,he1,he2]
      field_simp [hK.ne',hW.ne',show B≠0 by linarith]
    _ ≤ _:=H

end
end R532
