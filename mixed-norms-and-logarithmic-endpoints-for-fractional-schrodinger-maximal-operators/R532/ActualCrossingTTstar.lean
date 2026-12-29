module
public import R532.ActualCrossingAdjointMass

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def actualCrossingRestrictedTTstar (α N:ℝ)(χ:ℝ→ℂ)(T:ℝ→ℝ)(E:Set ℝ)(x y:ℝ):ℂ:=
  if x∈E∧y∈E then actualFractionalTTstarKernel α N χ T x y else 0

theorem actualCrossingRestrictedTTstar_bound {α:ℝ}(hα:0<α)(hα1:α<1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃c C M:ℝ,0<c∧0<C∧0≤M∧∀N>0,∀T:ℝ→ℝ,∀E:Set ℝ,∀x y,x≠y→
      ‖actualCrossingRestrictedTTstar α N χ T E x y‖≤
        M*actualQuadraticEnvelope T (N^(1-α)) c C N 1 x y:=by
  obtain ⟨c,C,M,hc,hC,hM,H⟩:=actualFractionalTTstar_envelope hα hα1 χ hχ hs
  refine ⟨c,C,M,hc,hC,hM,fun N hN T E x y hxy=>?_⟩
  unfold actualCrossingRestrictedTTstar
  by_cases h:x∈E∧y∈E
  · rw [if_pos h];exact H N hN T x y hxy
  · rw [if_neg h,norm_zero]
    exact mul_nonneg hM (actualQuadraticEnvelope_nonneg hN)

theorem actualCrossingPhysical_TTstar {N:ℝ}(hN:0<N)(α:ℝ)(T:ℝ→ℝ)(hT:Measurable T)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(s:ℝ):
    let D:=actualCrossingPhysicalData hN α T hT χ hχ hs E hE hEV B hB hχB
    ActualTTstarRepresentation ((N^(-s):ℝ)•D.physicalOperator) N s (1/4)
      (actualCrossingRestrictedTTstar α N χ T E):=by
  intro D S hS hSV h hh u
  rw [actualCrossing_adjointScale_eq D.physicalOperator hN s (1/4)]
  have hGram:=D.physicalOperator_adjoint_quadratic S hS hSV h hh
  change (⟪D.physicalOperator.adjoint u,D.physicalOperator.adjoint u⟫_ℂ).re=_ at hGram
  have hG:actualFiniteGramKernel (volume.restrict D.F) D.k=
      (fun x y=>(Real.sqrt N:ℂ)*actualCrossingRestrictedTTstar α N χ T E x y):=by
    funext x y
    exact actualCrossingPhysicalGram hN α T hT χ hχ hs E hE hEV B hB hχB x y
  rw [hG] at hGram
  have hPair(x y:ℝ):actualTTstarPair
      (fun x y=>(Real.sqrt N:ℂ)*actualCrossingRestrictedTTstar α N χ T E x y) h x y=
        Real.sqrt N*actualTTstarPair (actualCrossingRestrictedTTstar α N χ T E) h x y:=by
    unfold actualTTstarPair
    have he:star (h x)*((Real.sqrt N:ℂ)*actualCrossingRestrictedTTstar α N χ T E x y)*h y=
      (Real.sqrt N:ℂ)*(star (h x)*actualCrossingRestrictedTTstar α N χ T E x y*h y):=by ring
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [hPair,integral_const_mul] at hGram
  have hPow:(N^(-(1/4):ℝ))^2*Real.sqrt N=1:=by
    rw [←Real.rpow_natCast (N^(-(1/4):ℝ)) 2,←Real.rpow_mul hN.le,Real.sqrt_eq_rpow,←Real.rpow_add hN]
    convert Real.rpow_zero N using 1
    norm_num
  rw [inner_smul_left_eq_smul,inner_smul_right_eq_smul,smul_smul,←pow_two,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hGram,←mul_assoc,hPow,one_mul]

end
end R532
