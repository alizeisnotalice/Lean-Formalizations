module
public import R545.ActualTubeCover

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- A single block can be noninjective. This slice proof uses enlarged
output balls rather than any lower Lipschitz bound on the block. -/
theorem actual_block_slice {d n:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (K:Set (EVec d)) (hK:IsCompact K) (hFull:μ Kᶜ=0)
    {ell:NNReal}{ρ C r₀:ℝ}(hρ:0 < ρ) (hC:1 ≤ C)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀ (b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → ∀ (z:EVec d) (r t:ℝ), 0 < r → r ≤ r₀ → 0 < t → t < 1 → μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (F:EVec d → EVec n) (hF:LipschitzWith 2 F) (θ:EVec n) (hθ:‖θ‖=1)
    (e:EVec d) (he:‖e‖=1) (E:EVec d → ℝ) (hE:LipschitzWith ell E)
    (b a:ℝ){s:ℝ}(hs:0 < s){κ:ℝ}(hκ:0 < κ) (hκs:κ ≤ s)
    (hEq:∀x,⟪θ,F x⟫-a=s*affinePerturbed e b E x)
    (z:EVec n){r t:ℝ}(hr:0 < r) (hr₀:r ≤ r₀) (ht:0 < t) (ht1:t < 1):
    μ (F⁻¹' (ball z r∩euclideanSlab θ a (t*r))) ≤ ENNReal.ofReal (C*(t/κ)^ρ*(9:ℝ)^d)*μ (F⁻¹'ball z (6*r)):=by
  let A:=F⁻¹' (ball z r∩euclideanSlab θ a (t*r))
  let T:=K∩A
  let V:=F⁻¹'ball z (6*r)
  have hV:MeasurableSet V:=hF.continuous.measurable measurableSet_ball
  obtain ⟨P,hP,hSep,hCov⟩:=actual_finite_net T (hK.totallyBounded.subset inter_subset_left) hr
  have hAT:μ A=μ T:=by
    apply measure_congr
    have hka:∀ᵐ x∂μ,x∈K:=ae_iff.mpr hFull
    filter_upwards[hka] with x hx
    simp [T,hx]
  have hSub:T⊆⋃x∈P,ball x r∩A:=by
    intro y hy
    obtain ⟨x,hx,hxy⟩:=mem_iUnion₂.mp (hCov hy)
    exact mem_iUnion₂.mpr ⟨x,hx,hxy,hy.2⟩
  have hBig (x:EVec d) (hx:x∈P):ball x (2*r)⊆V:=by
    intro y hy
    have hfx:dist (F x) z < r:=(hP hx).2.1
    have hyx:dist y x < 2*r:=hy
    have hh:=hF.dist_le_mul y x
    have hff:dist (F y) (F x) ≤ 2*dist y x:=by exact_mod_cast hh
    exact (dist_triangle (F y) (F x) z).trans_lt (by linarith)
  let coeff:=ENNReal.ofReal (C*(t/κ)^ρ)
  have hLocal (x:EVec d) (hx:x∈P):μ (ball x r∩A) ≤ coeff*μ (ball x (2*r)∩V):=by
    rw[inter_eq_left.mpr (hBig x hx)]
    have hh:=actual_tangent_ball_estimate μ hρ hC hpert (fun y=>⟪θ,F y⟫-a) x
      hr hr₀ (show 0 < t*r by positivity) hκ hκs e he b E hE (fun y _=>hEq y) 0
    have hcoeff:(t*r)/(κ*r)=t/κ:=by field_simp[hr.ne',hκ.ne']
    rw[hcoeff] at hh
    refine (measure_mono ?_).trans hh
    intro y hy
    exact ⟨hy.1,by change |⟪θ,F y⟫-a-0| ≤ t*r;rw[sub_zero];exact hy.2.2.le⟩
  change μ A ≤ _
  rw[hAT]
  calc
    _ ≤ μ (⋃x∈P,ball x r∩A):=measure_mono hSub
    _ ≤ ∑x∈P,μ (ball x r∩A):=measure_biUnion_finset_le P _
    _ ≤ ∑x∈P,coeff*μ (ball x (2*r)∩V):=Finset.sum_le_sum hLocal
    _ = coeff*(∑x∈P,μ (ball x (2*r)∩V)):=by rw[Finset.mul_sum]
    _ ≤ coeff*(((9^d:ℕ):ℝ≥0∞)*μ V):=by
      apply mul_le_mul_right
      simpa using actual_net_measure_overlap μ hr P hSep 2 V hV
    _ = _:=by
      rw[←mul_assoc,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),Nat.cast_pow]
      norm_num <;> rfl

end
end R545.Actual
