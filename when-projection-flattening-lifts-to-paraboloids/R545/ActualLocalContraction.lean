module
public import R545.ActualPacking
public import R543.ActualEuclideanANC

@[expose] public section
namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

def affinePerturbed {d:ℕ}(e:EVec d)(b:ℝ)(E:EVec d→ℝ)(x:EVec d):ℝ :=
  ⟪e,x⟫+b+E x

def perturbTube {d:ℕ}(H:EVec d→ℝ)(z:EVec d)(s a:ℝ):Set (EVec d) :=
  ball z s ∩ {x| |H x|≤a}

theorem affinePerturbed_continuous {d:ℕ}(e:EVec d)(b:ℝ){E:EVec d→ℝ}
    {ell:NNReal}(hE:LipschitzWith ell E):Continuous (affinePerturbed e b E) :=by
  unfold affinePerturbed
  exact ((continuous_const.inner continuous_id).add continuous_const).add hE.continuous

theorem perturbTube_measurable {d:ℕ}{H:EVec d→ℝ}(hH:Continuous H)(z:EVec d)(s a:ℝ):
    MeasurableSet (perturbTube H z s a):=by
  exact measurableSet_ball.inter (measurableSet_le hH.abs.measurable measurable_const)

theorem affinePerturbed_diff_bound {d:ℕ}(e:EVec d)(he:‖e‖=1)(b:ℝ){E:EVec d→ℝ}
    {ell:NNReal}(hE:LipschitzWith ell E)(x y:EVec d):
    |affinePerturbed e b E y-affinePerturbed e b E x|≤(1+(ell:ℝ))*dist y x:=by
  have h1:=abs_real_inner_le_norm e (y-x)
  rw [he,one_mul,←dist_eq_norm,inner_sub_right] at h1
  have h2:=hE.dist_le_mul y x
  rw [Real.dist_eq] at h2
  unfold affinePerturbed
  rw [show (⟪e,y⟫+b+E y)-(⟪e,x⟫+b+E x)
    =(⟪e,y⟫-⟪e,x⟫)+(E y-E x) by ring]
  exact (abs_add_le _ _).trans (by nlinarith)

theorem perturbTube_one_step {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (c r₀:ℝ)(φ:ℝ→ℝ)(hANC:supportedEuclideanANC μ c r₀ φ)
    (K:ℕ)(hK:1≤K)(hc:c≤(K:ℝ)){τ:ℝ}(hτ:0<τ)(hτ4:τ<1/4)
    (hsmall:ENNReal.ofReal (φ (4*τ))*((4*K+1)^d:ℕ)≤(1/2:ℝ≥0∞))
    (e:EVec d)(he:‖e‖=1)(b:ℝ){E:EVec d→ℝ}{ell:NNReal}(hell:(ell:ℝ)≤τ)
    (hE:LipschitzWith ell E)(z:EVec d)(s:ℝ){w:ℝ}(hw:0<w)(hwr:w≤r₀):
    μ (perturbTube (affinePerturbed e b E) z s (τ*w))≤
      (1/2:ℝ≥0∞)*μ (perturbTube (affinePerturbed e b E) z (s+K*w) ((3*(K:ℝ)+2)*w)):=by
  let H:=affinePerturbed e b E
  let A:=perturbTube H z s (τ*w)
  let S:=μ.support∩A
  let V:=perturbTube H z (s+K*w) ((3*(K:ℝ)+2)*w)
  have hH:Continuous H:=affinePerturbed_continuous e b hE
  have hSB:S⊆ball z s:=fun _ hx=>hx.2.1
  have hST:TotallyBounded S:=(isCompact_closedBall z s).totallyBounded.subset
    (hSB.trans ball_subset_closedBall)
  obtain ⟨P,hP,hSep,hCover⟩:=actual_finite_net S hST hw
  have hAS:μ A=μ S:=by
    apply measure_congr
    filter_upwards [μ.support_mem_ae] with x hx
    simp [S,hx]
  have hCoverA:S⊆⋃p∈P,ball p w ∩ euclideanSlab e (⟪e,p⟫) ((4*τ)*w):=by
    intro y hy
    obtain ⟨p,hp,hyp⟩:=mem_iUnion₂.mp (hCover hy)
    have hpS:=hP hp
    have hh1:|H y|≤τ*w:=hy.2.2
    have hh2:|H p|≤τ*w:=hpS.2.2
    have hdiff:|H y-H p|≤2*τ*w:=by
      calc
        _ ≤ |H y|+|H p|:=abs_sub _ _
        _ ≤ _:=by linarith
    have hE' :=hE.dist_le_mul y p
    rw [Real.dist_eq] at hE'
    have hLip:|E y-E p|≤τ*w:=hE'.trans (mul_le_mul hell (le_of_lt hyp) dist_nonneg hτ.le)
    have hEq:⟪e,y⟫-⟪e,p⟫=(H y-H p)-(E y-E p):=by
      dsimp [H,affinePerturbed];ring
    refine mem_iUnion₂.mpr ⟨p,hp,hyp,?_⟩
    change |⟪e,y⟫-⟪e,p⟫|<(4*τ)*w
    rw [hEq]
    exact (abs_sub _ _).trans_lt (by nlinarith)
  have hBall (p:EVec d)(hp:p∈P):ball p ((K:ℝ)*w)⊆V:=by
    intro y hy
    have hpS:=hP hp
    have hpy:dist p z<s:=hpS.2.1
    have hyp:dist y p<(K:ℝ)*w:=hy
    have hHp:|H p|≤τ*w:=hpS.2.2
    have hd:=affinePerturbed_diff_bound e he b hE p y
    have hk:1≤(K:ℝ):=by exact_mod_cast hK
    have hell':(ell:ℝ)<1/4:=hell.trans_lt hτ4
    refine ⟨(dist_triangle y p z).trans_lt (by linarith),?_⟩
    change |H y|≤(3*(K:ℝ)+2)*w
    have hv : |H y|≤|H y-H p|+|H p|:=by
      simpa only [sub_add_cancel] using abs_add_le (H y-H p) (H p)
    calc
      _ ≤ _:=hv
      _ ≤ (1+(ell:ℝ))*dist y p+τ*w:=add_le_add hd hHp
      _ ≤ (1+1/4)*((K:ℝ)*w)+(1/4)*w:=by
        apply add_le_add
        · exact mul_le_mul (by linarith) hyp.le dist_nonneg (by norm_num)
        · exact mul_le_mul_of_nonneg_right hτ4.le hw.le
      _ ≤ _:=by nlinarith
  rw [hAS]
  calc
    _ ≤ μ (⋃p∈P,ball p w∩euclideanSlab e (⟪e,p⟫) ((4*τ)*w)):=measure_mono hCoverA
    _ ≤ ∑p∈P,μ (ball p w∩euclideanSlab e (⟪e,p⟫) ((4*τ)*w)):=measure_biUnion_finset_le P _
    _ ≤ ∑p∈P,ENNReal.ofReal (φ (4*τ))*μ (ball p ((K:ℝ)*w)∩V):=by
      apply Finset.sum_le_sum
      intro p hp
      have hpS:=hP hp
      refine (hANC p hpS.1 w hw hwr (4*τ) (by positivity) (by linarith) e he _).trans ?_
      apply mul_le_mul_right
      apply measure_mono
      intro y hy
      have hy':y∈ball p ((K:ℝ)*w):=(ball_subset_ball (mul_le_mul_of_nonneg_right hc hw.le)) hy
      exact ⟨hy',hBall p hp hy'⟩
    _ = ENNReal.ofReal (φ (4*τ))*(∑p∈P,μ (ball p ((K:ℝ)*w)∩V)):=by rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (φ (4*τ))*(((4*K+1)^d:ℕ)*μ V):=
      mul_le_mul_right (actual_net_measure_overlap μ hw P hSep K V (perturbTube_measurable hH ..)) _
    _ ≤ _:=by rw [←mul_assoc];exact mul_le_mul_left hsmall _

end
end R545.Actual
