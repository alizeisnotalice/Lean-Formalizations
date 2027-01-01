module
public import Gap.Recovery.Section8.ActualM23GeneralLineFields
public import Gap.Recovery.Section10.PhaseWedgeTime
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}
theorem M23WedgeAngle_integrable (B:Transport.Range Q c C T){M:ℝ}(J:M23GeneralSources Q c C T M)
    {b:ℝ}(hb:b∈Ioc 0 1)(x:Amb n)(hx:‖x‖=Real.sqrt n)(a:Amb n):
    Integrable (fun t=>∫β in Ioc (b/2) b,wedgeDensity n (β*t) ρ A (J.v t) x a) (logTime T) :=by
  let τ:=weighted ρ
  let d:=sphereBivector n x a
  by_cases hd:d=0
  · have h0(t β:ℝ):wedgeDensity n (β*t) ρ A (J.v t) x a=0:=by
      unfold wedgeDensity
      rw [show sphereBivector n x a=d from rfl,hd]
      simp [roundBivectorStressQuad,lineTensor]
    simp [h0]
  let e:=(‖d‖)⁻¹ • d
  have he:‖e‖=1:=by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have hAxis(t β:ℝ):‖d‖^2*weakMovingHeatedAngle n τ A (J.v t) (β*t) x e=
      wedgeDensity n (β*t) ρ A (J.v t) x a:=by
    unfold weakMovingHeatedAngle
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change ‖d‖^2*(kernel n (β*t) x y*J.v t y*projectedLineGap n A e y)=
      kernel n (β*t) x y*J.v t y*roundBivectorStressQuad n A y d
    rw [←quad_axis d A y]
    unfold e
    ring
  refine ((M23LineAngle_integrable B J hb x hx e he).const_mul (‖d‖^2)).congr (ae_of_all _ fun t=>?_ )
  dsimp only
  unfold M23LineAngle
  rw [←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun β=>hAxis t β)

theorem M23WedgeAngle_fraction (B:Transport.Range Q c C T){M:ℝ}(J:M23GeneralSources Q c C T M)
    {b:ℝ}(hb:b∈Ioc 0 1){t:ℝ}(ht:0<t)(x:Amb n)(hx:‖x‖=Real.sqrt n)(a:Amb n):
    Integrable (fun β=>wedgeDensity n (β*t) ρ A (J.v t) x a) (volume.restrict (Ioc (b/2) b))∧
      (∀ᵐβ∂volume.restrict (Ioc (b/2) b),0≤wedgeDensity n (β*t) ρ A (J.v t) x a):=by
  obtain ⟨_,hv₂,hv₀,_,_⟩:=J.annulus_input B t
  let L₀:=b*t
  have hL₀:0<L₀:=mul_pos hb.1 ht
  have haI:IntervalIntegrable (fun l=>wedgeDensity n l ρ A (J.v t) x a) volume (L₀/2) L₀:=
    phase_wedge_density_integrable_time hn pair (x:=x) (e:=a) (half_pos hL₀) (by linarith only [hL₀]) hv₂
  refine ⟨?_,?_⟩
  · have h:=haI.comp_mul_right (c:=t) (by simp) (by simp)
    rw [show (L₀/2)/t=b/2 by unfold L₀;field_simp [ht.ne'],show L₀/t=b by unfold L₀;field_simp [ht.ne'],
      intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hb.1]:b/2≤b)] at h
    exact h
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    unfold wedgeDensity
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1,hv₀] with y hy hv
    exact mul_nonneg (mul_nonneg (kernel_positive hn (mul_pos ((half_pos hb.1).trans hβ.1) ht) hx hy).le hv)
      (roundBivectorStressQuad_nonneg_le_norm hn pair hy _).1
end YauGap.Recovery
