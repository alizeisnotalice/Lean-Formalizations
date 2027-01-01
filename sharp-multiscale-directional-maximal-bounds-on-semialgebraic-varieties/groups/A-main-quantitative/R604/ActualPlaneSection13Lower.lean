module
public import R604.ActualPlaneCardRates
public import R604.ActualPlaneTheorem12
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem actual_plane_section13_lower (n d k:ℕ)(hd:0<d)(hdn:d<n)(hk:k≤d*(n-d))
    (hj:0<min k (n-d)) :
    let j:=min k (n-d)
    ∃D:ℕ,∃Z:Set (PlaneMatrix n),PlaneCarrier d k D Z∧
      (∀p:ℝ,0<p→p≤((j:ℝ)+1)→∃C:ℝ≥0∞,0<C∧C≠⊤∧∀N:ℕ,1≤N→
        C*ENNReal.ofReal ((N:ℝ)^((((j:ℝ)+1)/p-1)/j))≤worstSubsetNorm Z N (planeMaximal d) (ENNReal.ofReal p)) ∧
      (∃C:ℝ≥0∞,0<C∧C≠⊤∧∀N:ℕ,1≤N→C*(N:ℝ≥0∞)≤worstSubsetWeakOne Z N (planeMaximal d)):=by
  let a:=d-1
  let c:=n-d
  have hd':d=a+1:=by dsimp[a];omega
  have hn:n=a+(1+c):=by dsimp[a,c];omega
  have hc:k≤(a+1)*c:=by rw[←hd'];exact hk
  have hj':0<min k c:=hj
  have H:
    let j:=min k c
    ∃D:ℕ,∃Z:Set (PlaneMatrix (a+(1+c))),PlaneCarrier (a+1) k D Z∧
      (∀p:ℝ,0<p→p≤((j:ℝ)+1)→∃C:ℝ≥0∞,0<C∧C≠⊤∧∀N:ℕ,1≤N→
        C*ENNReal.ofReal ((N:ℝ)^((((j:ℝ)+1)/p-1)/j))≤worstSubsetNorm Z N (planeMaximal (a+1)) (ENNReal.ofReal p)) ∧
      (∃C:ℝ≥0∞,0<C∧C≠⊤∧∀N:ℕ,1≤N→C*(N:ℝ≥0∞)≤worstSubsetWeakOne Z N (planeMaximal (a+1))):=by
    intro j
    obtain ⟨D,hD⟩:=actualPlaneSharpCarrier_spec a c k hc
    refine ⟨D,actualPlaneSharpCarrier a c k hc,hD,?_,?_⟩
    · intro p hp hpK
      let e:=((j:ℝ)+1)/p-1
      let C:ℝ:=lowerDimensionConstant (a+(1+c)) j p / (2:ℝ)^e
      have hC:0<C:=div_pos (lowerDimensionConstant_pos (by omega) hp) (by positivity)
      refine ⟨actualPlaneLowerFactor a*ENNReal.ofReal C,ENNReal.mul_pos (actualPlaneLowerFactor_pos a).ne' (ENNReal.ofReal_pos.mpr hC).ne',
        ENNReal.mul_ne_top (actualPlaneLowerFactor_finite a) ENNReal.ofReal_ne_top,?_⟩
      intro N hN
      rw [mul_assoc,←ENNReal.ofReal_mul hC.le]
      exact (actual_plane_card_rates a c k N (by omega) hj' hc hp hpK).1
    · let C:ℝ:=lowerDimensionConstant (a+(1+c)) j 1 / (2:ℝ)^j
      have hC:0<C:=div_pos (lowerDimensionConstant_pos (by omega) zero_lt_one) (by positivity)
      refine ⟨actualPlaneLowerFactor a*ENNReal.ofReal C,ENNReal.mul_pos (actualPlaneLowerFactor_pos a).ne' (ENNReal.ofReal_pos.mpr hC).ne',
        ENNReal.mul_ne_top (actualPlaneLowerFactor_finite a) ENNReal.ofReal_ne_top,?_⟩
      intro N hN
      rw [mul_assoc,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul hC.le]
      exact (actual_plane_card_rates a c k N (by omega) hj' hc (p:=1) zero_lt_one (by linarith [show (0:ℝ)≤((min k c:ℕ):ℝ) by positivity])).2
  rw [←hd',←hn,←show n-d=c from rfl] at H
  exact H
end
end R604
