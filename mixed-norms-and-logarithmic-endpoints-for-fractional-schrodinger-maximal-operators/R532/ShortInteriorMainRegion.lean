module
public import R532.ShortInteriorUnitCallback

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section

/-- Main theorem callback in its actual positive-order and logarithmic
critical regions. The high-frequency order is chosen strictly below the
given order in the open region, and at the order in the critical region. -/
theorem shortInterior_rates_from_main {α p q s sStar γ:ℝ}
    (hα:0<α)(hα1:α≤1)(hp:1<p)(hpq:p≤q)
    (hs:sStar<s∨s=sStar∧((p,q)≠(3,3))∧0≤γ)
    (hMain:∀r g:ℝ,r>sStar∨r=sStar∧((p,q)≠(3,3))∧0≤g→
       ∃C>0,∀f:GlideSchwartz,eLpNorm (shortInteriorPhysicalMaximal α r g f) (ENNReal.ofReal q) volume≤ENNReal.ofReal C*eLpNorm f (ENNReal.ofReal p) volume):
    ∃c C:ℝ,0<c ∧ 0<C ∧ ∀T∈Ioc (0:ℝ) (1/2),
      ENNReal.ofReal (c*shortInteriorExactRate α p q s γ T)≤ shortInteriorPositiveOperatorNorm α s γ p q T ∧
      shortInteriorPositiveOperatorNorm α s γ p q T≤ shortInteriorOperatorNorm α s γ p q T ∧
      shortInteriorOperatorNorm α s γ p q T≤ENNReal.ofReal (C*shortInteriorExactRate α p q s γ T):=by
  have hP:0<p:=by linarith
  have hQ:0<q:=by linarith
  have hm:=shortInterior_physical_unit_callback hP hQ (hMain s γ hs)
  rcases hs with h|⟨h,hpq',hγ⟩
  · let s₀:=(sStar+s)/2
    have h0:sStar<s₀:=by unfold s₀;linarith
    have hs0:0<s-s₀:=by unfold s₀;linarith
    exact shortInterior_operator_rates hα hα1 hp hpq (Or.inl hs0)
      (shortInterior_physical_zero_unit_callback hP hQ (hMain s₀ 0 (Or.inl h0))) hm
  · exact shortInterior_operator_rates hα hα1 hp hpq (Or.inr ⟨rfl,hγ⟩)
      (shortInterior_physical_zero_unit_callback hP hQ (hMain s 0 (Or.inr ⟨h,hpq',le_rfl⟩))) hm

end
end R532
