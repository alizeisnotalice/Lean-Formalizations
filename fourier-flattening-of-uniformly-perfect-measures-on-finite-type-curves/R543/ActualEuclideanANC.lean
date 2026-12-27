module

public import R543.ActualANCAmbientMoment

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R339.Actual R339.CSWZ R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def euclideanSlab {d:ℕ}(v:EVec d)(a w:ℝ):Set (EVec d) :=
  {x | |⟪v,x⟫-a| < w}

theorem euclideanSlab_measurable {d:ℕ}(v:EVec d)(a w:ℝ) :
    MeasurableSet (euclideanSlab v a w) := by
  unfold euclideanSlab
  exact measurableSet_lt (show Measurable (fun x:EVec d=>|⟪v,x⟫-a|) from by fun_prop) measurable_const

def supportedEuclideanANC {d:ℕ}(μ:Measure (EVec d))(c r₀:ℝ)(φ:ℝ → ℝ):Prop :=
  ∀x∈μ.support,∀r > 0,r ≤ r₀ → ∀t > 0,t < 1 → ∀v:EVec d,‖v‖=1 → ∀a:ℝ,
    μ (ball x r ∩ euclideanSlab v a (t*r))  ≤  ENNReal.ofReal (φ t)*μ (ball x (c*r))

def wideEuclideanANC {d:ℕ}(μ:Measure (EVec d))(c r₀:ℝ)(φ:ℝ → ℝ):Prop :=
  ∀x:EVec d,∀r > 0,r ≤ r₀ → ∀t > 0,t < 1 → ∀v:EVec d,‖v‖=1 → ∀a:ℝ,
    μ (ball x r ∩ euclideanSlab v a (t*r))  ≤  ENNReal.ofReal (φ t)*μ (ball x (c*r))

theorem wideEuclideanANC_of_supported {d:ℕ}(μ:Measure (EVec d)){c r₀:ℝ}
    (hc:1 ≤ c)(φ:ℝ → ℝ)(h:supportedEuclideanANC μ c r₀ φ):
    wideEuclideanANC μ (2*c+1) (r₀/2) (fun t=>φ (t/2)) := by
  intro x r hr hr₀ t ht ht1 v hv a
  by_cases hz:μ (ball x r)=0
  · rw [measure_mono_null inter_subset_left hz]
    exact bot_le
  obtain ⟨y,hy,hyS⟩ := Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hz)
  have hxy:dist y x < r:=hy
  have hsub:ball x r∩euclideanSlab v a (t*r) ⊆ 
      ball y (2*r)∩euclideanSlab v a ((t/2)*(2*r)) := by
    rintro z ⟨hz,hz'⟩
    refine ⟨?_,?_⟩
    · exact (dist_triangle z x y).trans_lt (by rw [dist_comm x y];linarith [show dist z x < r from hz])
    · rwa [show (t/2)*(2*r)=t*r by ring]
  refine (measure_mono hsub).trans ((h y hyS (2*r) (by positivity) (by linarith)
      (t/2) (by positivity) (by linarith) v hv a).trans ?_)
  gcongr
  intro z hz'
  exact (dist_triangle z y x).trans_lt (by
    have H:dist z y < c*(2*r):=hz'
    nlinarith)

theorem coordLift_norm_le {d:ℕ}(hd:0 < d)(x:Param d):
    ‖(WithLp.toLp 2 x:EVec d)‖ ≤ (d:ℝ)*‖x‖ := by
  have hcoord (i:Fin d):|x i| ≤ ‖x‖:=norm_le_pi_norm x i
  have hsq : ‖(WithLp.toLp 2 x:EVec d)‖^2 ≤ (d:ℝ)*‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _  ≤  ∑_i:Fin d,‖x‖^2 := Finset.sum_le_sum fun i _=>by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        simpa [sq_abs] using h
      _ = _ := by simp
  have hd1:1 ≤ (d:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.ne'
  have hh : (d:ℝ)*‖x‖^2 ≤ ((d:ℝ)*‖x‖)^2 := by
    have hd2:(d:ℝ) ≤ (d:ℝ)^2:=by nlinarith
    calc
      _  ≤  (d:ℝ)^2*‖x‖^2:=mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
      _ = _:=by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hsq.trans hh)

def coordProject {d:ℕ}:EVec d → Param d := WithLp.ofLp

theorem coordProject_measurable (d:ℕ):Measurable (coordProject (d:=d)) :=
  (PiLp.continuous_ofLp 2 (fun _:Fin d=>ℝ)).measurable

theorem coordProject_norm_le {d:ℕ}(x:EVec d):‖coordProject x‖ ≤ ‖x‖ := by
  simpa only [coordProject,WithLp.toLp_ofLp] using coordLift_norm_ge (coordProject x)

theorem coordDot_eq_inner {d:ℕ}(v x:Param d):
    scalarDot v x=⟪(WithLp.toLp 2 v:EVec d),(WithLp.toLp 2 x:EVec d)⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [scalarDot,dotProduct,mul_comm]

theorem unitL1_norm_lower {d:ℕ}(hd:0 < d)(v:Param d)(hv:unitL1 v):
    1/(d:ℝ) ≤ ‖(WithLp.toLp 2 v:EVec d)‖ := by
  have hd':0 < (d:ℝ):=by exact_mod_cast hd
  apply (div_le_iff₀ hd').mpr
  calc
    _ = ∑i:Fin d,|v i| := hv.symm
    _  ≤  ∑_i:Fin d,‖(WithLp.toLp 2 v:EVec d)‖ := Finset.sum_le_sum fun i _=>
      (norm_le_pi_norm v i).trans (coordLift_norm_ge v)
    _ = _ := by simp [mul_comm]

/-- No unproved equivalence of norms is used: the actual normal L¹
normalization, Euclidean ball and sup-grid ball are compared explicitly. -/
theorem wideANC_grid_of_euclidean {d:ℕ}(hd:0 < d)(μ:Measure (EVec d))
    (c r₀:ℝ)(φ:ℝ → ℝ)(h:wideEuclideanANC μ c r₀ φ):
    wideGridANC (μ.map coordProject) (c*d) (r₀/d) φ := by
  intro x r hr hr₀ t ht ht1 v hv a
  let X:EVec d:=WithLp.toLp 2 x
  let V:EVec d:=WithLp.toLp 2 v
  let L:=‖V‖
  have hd':0 < (d:ℝ):=by exact_mod_cast hd
  have hLpos:0 < L:=(div_pos one_pos hd').trans_le (unitL1_norm_lower hd v hv)
  let N:EVec d:=L⁻¹•V
  have hN:‖N‖=1:=by unfold N;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le),inv_mul_cancel₀ hLpos.ne']
  have hD:1 ≤ (d:ℝ)*L:=by
    have hh := (div_le_iff₀ hd').mp (unitL1_norm_lower hd v hv)
    simpa [L,V,mul_comm] using hh
  have hlarge : (coordProject (d:=d)) ⁻¹' (ball x r∩gridSlab v a (t*r))  ⊆ 
        ball X ((d:ℝ)*r)∩euclideanSlab N (a/L) (t*((d:ℝ)*r)) := by
    intro y hy
    obtain ⟨hyB,hyS⟩:=hy
    refine ⟨?_,?_⟩
    · have hh:dist (coordProject y) x < r:=hyB
      have hNorm:=coordLift_norm_le hd (coordProject y-x)
      have he:(WithLp.toLp 2 (coordProject y-x):EVec d)=y-X:=rfl
      rw [he] at hNorm
      rw [mem_ball,dist_eq_norm]
      rw [dist_eq_norm] at hh
      exact hNorm.trans_lt (mul_lt_mul_of_pos_left hh hd')
    · have hh:|scalarDot v (coordProject y)-a| < t*r:=hyS
      have he:⟪N,y⟫-a/L=(scalarDot v (coordProject y)-a)/L := by
        unfold N V
        rw [real_inner_smul_left,coordDot_eq_inner,show (WithLp.toLp 2 (coordProject y):EVec d)=y from rfl]
        field_simp [hLpos.ne'] <;> ring
      change |⟪N,y⟫-a/L| < _
      rw [he,abs_div,abs_of_pos hLpos]
      apply (div_lt_iff₀ hLpos).mpr
      exact hh.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hD (mul_nonneg ht.le hr.le)])
  have hsmall : ball X (c*((d:ℝ)*r)) ⊆ 
        (coordProject (d:=d))⁻¹' (ball x ((c*d)*r)) := by
    intro y hy
    have hh:dist y X < c*((d:ℝ)*r):=hy
    have hnorm := coordProject_norm_le (y-X)
    change dist (coordProject y) x < _
    rw [dist_eq_norm] at hh ⊢
    have he:coordProject (y-X)=coordProject y-x:=rfl
    rw [he] at hnorm
    exact hnorm.trans_lt (by nlinarith)
  rw [Measure.map_apply (coordProject_measurable d)
    (measurableSet_ball.inter (gridSlab_measurable _ _ _)),
    Measure.map_apply (coordProject_measurable d) measurableSet_ball]
  refine (measure_mono hlarge).trans ((h X ((d:ℝ)*r) (mul_pos hd' hr)
    (by have hr' := (le_div_iff₀ hd').mp hr₀;nlinarith) t ht ht1 N hN (a/L)).trans ?_)
  exact mul_le_mul_right (measure_mono hsmall) _

theorem physicalGridLift_coordProject {d:ℕ}(μ:Measure (EVec d)):
    physicalGridLift (μ.map coordProject)=μ := by
  unfold physicalGridLift
  rw [Measure.map_map (coordLiftAdd_measurable d) (coordProject_measurable d)]
  exact Measure.map_id

theorem ancModulus_half {φ:ℝ → ℝ}(h:ancModulus φ):ancModulus (fun t=>φ (t/2)) := by
  intro ε hε
  obtain ⟨t₀,ht₀,hh⟩:=h ε hε
  exact ⟨2*t₀,by positivity,fun t ht hlt=>hh _ (by linarith) (by linarith)⟩

/-- Actual Euclidean ambient flattening under the manuscript's
enlarged-ball ANC, uniform in the support and radius cutoffs. -/
theorem actual_euclidean_ANC_moment {d:ℕ}(hd:0 < d)(c:ℝ)(hc:1 ≤ c)
    (φ:ℝ → ℝ)(hφ:ancModulus φ)(η:ℝ)(hη:0 < η):
    ∃m:ℕ,0 < m∧∀r₀ > 0,∀R₀:ℕ,∃C > 0,
      ∀(μ:Measure (EVec d)) [IsProbabilityMeasure μ],
        supportedEuclideanANC μ c r₀ φ → (∀ᵐx∂μ,‖x‖ ≤ (R₀:ℝ)) → 
        ∀R ≥ 1,localFourierMoment μ m R ≤ C*R^η := by
  obtain ⟨m,hm,H⟩ := actual_wideANC_ambient_moment hd ((2*c+1)*d)
    (fun t=>φ (t/2)) (ancModulus_half hφ) η hη
  refine ⟨m,hm,?_⟩
  intro r₀ hr₀ R₀
  obtain ⟨C,hC,h⟩ := H ((r₀/2)/d) (by positivity) R₀
  refine ⟨C,hC,?_⟩
  intro μ hProb hANC hSupp R hR
  let ν:=μ.map (coordProject (d:=d))
  have hν : wideGridANC ν ((2*c+1)*d) ((r₀/2)/d) (fun t=>φ (t/2)) :=
    wideANC_grid_of_euclidean hd μ (2*c+1) (r₀/2) _ (wideEuclideanANC_of_supported μ hc φ hANC)
  have hBox : ∀ᵐx∂ν,∀i,|x i| ≤ (R₀:ℝ) := by
    have hm : MeasurableSet {x:Param d|∀i,|x i| ≤ (R₀:ℝ)} := by
      rw [show {x:Param d|∀i,|x i| ≤ (R₀:ℝ)} = (⋂i:Fin d,{x:Param d | |x i| ≤ (R₀:ℝ)}) by ext x;simp]
      exact MeasurableSet.iInter fun i=>measurableSet_le (by fun_prop) measurable_const
    rw [ae_map_iff (coordProject_measurable d).aemeasurable hm]
    filter_upwards [hSupp] with x hx i
    exact (norm_le_pi_norm (coordProject x) i).trans ((coordProject_norm_le x).trans hx)
  simpa [ν,physicalGridLift_coordProject] using h ν hν hBox R hR

end
end R543.Actual
