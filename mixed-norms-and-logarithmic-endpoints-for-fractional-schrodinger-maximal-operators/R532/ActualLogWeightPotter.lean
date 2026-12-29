module
public import R532.ActualLogWeightSlowVariation

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualLogWeightCoordinate_uniform_deriv (γ κ τ t:ℝ):
    |deriv (actualLogWeightLogCoordinate γ κ τ) t|≤|γ|+|κ|+|τ|:=by
  refine (actualLogWeightCoordinate_deriv_bound γ κ τ t).trans ?_
  have H(j:ℕ)(v:ℝ)(hv:0≤v):v/actualLogLevel j (Real.exp t)≤v:=by
    apply (div_le_iff₀ (actualLogLevel_pos j _)).2
    nlinarith only [mul_nonneg hv (sub_nonneg.mpr (actualLogLevel_ge_one j (Real.exp t)))]
  exact add_le_add (add_le_add (H 1 _ (abs_nonneg _)) (H 2 _ (abs_nonneg _))) (H 3 _ (abs_nonneg _))

/-- True Potter estimate for all original fixed signed logarithmic powers,
with arbitrary epsilon, on the entire positive ray u,v≥1. -/
theorem actualLogWeight_potter (γ κ τ:ℝ){ε:ℝ}(hε:0<ε):
    ∃C:ℝ,0<C∧∀u v:ℝ,1≤u→1≤v→
      actualLogWeight γ κ τ u/actualLogWeight γ κ τ v≤
        C*max ((u/v)^ε) ((v/u)^ε):=by
  let g:=actualLogWeightLogCoordinate γ κ τ
  let D:=|γ|+|κ|+|τ|
  have hD:0≤D:=by dsimp[D];positivity
  obtain ⟨T0,hT0⟩:=eventually_atTop.1
    ((actualLogWeightCoordinate_deriv_tendsto γ κ τ).eventually (Iio_mem_nhds hε))
  let T:=max 0 T0
  have hT:0≤T:=le_max_left _ _
  have hSmall(t:ℝ)(ht:T≤t):|deriv g t|≤ε:=(hT0 t ((le_max_right _ _).trans ht)).le
  have hDiff(x:ℝ):DifferentiableAt ℝ g x:=
    (actualLogWeightLogCoordinate_smooth γ κ τ).differentiable (by simp) x
  have hLip(x y:ℝ):|g x-g y|≤D*|x-y|:=by
    have H:= (convex_univ : Convex ℝ (univ:Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f:=g) (C:=D) (fun x _=>hDiff x)
      (fun x _=>by rw [Real.norm_eq_abs];exact actualLogWeightCoordinate_uniform_deriv γ κ τ x)
      (show y∈(univ:Set ℝ) from mem_univ _) (show x∈(univ:Set ℝ) from mem_univ _)
    simpa only [Real.norm_eq_abs] using H
  have hTail(x y:ℝ)(hx:T≤x)(hy:T≤y):|g x-g y|≤ε*|x-y|:=by
    have H:= (convex_Ici T).norm_image_sub_le_of_norm_deriv_le
      (f:=g) (C:=ε) (fun x _=>hDiff x)
      (fun x hx=>by rw [Real.norm_eq_abs];exact hSmall x hx)
      (show y∈Ici T from hy) (show x∈Ici T from hx)
    simpa only [Real.norm_eq_abs] using H
  have hClip(x:ℝ)(hx:0≤x):|g x-g (max x T)|≤D*T:=by
    refine (hLip x (max x T)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hD
    by_cases H:x≤T
    · rw [max_eq_right H,abs_of_nonpos (sub_nonpos.mpr H)];linarith
    · rw [max_eq_left (le_of_not_ge H),sub_self,abs_zero];exact hT
  have hMax(x y:ℝ):|max x T-max y T|≤|x-y|:=by
    rcases le_total x T with hx|hx <;> rcases le_total y T with hy|hy
    · simp [max_eq_right hx,max_eq_right hy]
    · rw [max_eq_right hx,max_eq_left hy,abs_of_nonpos (sub_nonpos.mpr hy),abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
      linarith
    · rw [max_eq_left hx,max_eq_right hy,abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]
      linarith
    · simp [max_eq_left hx,max_eq_left hy]
  have hOverall(x y:ℝ)(hx:0≤x)(hy:0≤y):|g x-g y|≤2*D*T+ε*|x-y|:=by
    have H:=abs_sub_le (g x) (g (max x T)) (g y)
    have H':=abs_sub_le (g (max x T)) (g (max y T)) (g y)
    have H1:=hClip x hx
    have H2:=hClip y hy
    rw [abs_sub_comm] at H2
    have H3:|g (max x T)-g (max y T)|≤ε*|x-y|:=
      (hTail _ _ (le_max_right _ _) (le_max_right _ _)).trans (mul_le_mul_of_nonneg_left (hMax x y) hε.le)
    linarith only [H,H',H1,H2,H3]
  refine ⟨Real.exp (2*D*T),Real.exp_pos _,fun u v hu hv=>?_⟩
  have hu0:0<u:=zero_lt_one.trans_le hu
  have hv0:0<v:=zero_lt_one.trans_le hv
  have hL:=hOverall (Real.log u) (Real.log v) (Real.log_nonneg hu) (Real.log_nonneg hv)
  have hMap(x:ℝ)(hx:0<x):g (Real.log x)=Real.log (actualLogWeight γ κ τ x):=by
    unfold g
    rw [actualLogWeightLogCoordinate_eq,Real.exp_log hx]
  rw [hMap u hu0,hMap v hv0] at hL
  have hRat:0<actualLogWeight γ κ τ u/actualLogWeight γ κ τ v:=
    div_pos (actualLogWeight_pos γ κ τ _) (actualLogWeight_pos γ κ τ _)
  have H:Real.log (actualLogWeight γ κ τ u/actualLogWeight γ κ τ v)≤
      2*D*T+ε*|Real.log u-Real.log v|:=by
    rw [Real.log_div (actualLogWeight_pos γ κ τ _).ne' (actualLogWeight_pos γ κ τ _).ne']
    exact (le_abs_self _).trans hL
  have HE:=Real.exp_le_exp.mpr H
  rw [Real.exp_log hRat,Real.exp_add] at HE
  refine HE.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rcases le_total (Real.log u) (Real.log v) with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub,←Real.log_div hv0.ne' hu0.ne',mul_comm ε,
      ←Real.rpow_def_of_pos (div_pos hv0 hu0)]
    exact le_max_right _ _
  · rw [abs_of_nonneg (sub_nonneg.mpr hh),←Real.log_div hu0.ne' hv0.ne',mul_comm ε,
      ←Real.rpow_def_of_pos (div_pos hu0 hv0)]
    exact le_max_left _ _

end
end R532
