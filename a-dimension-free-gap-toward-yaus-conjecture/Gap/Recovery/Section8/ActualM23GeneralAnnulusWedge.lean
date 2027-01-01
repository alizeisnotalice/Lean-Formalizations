module
public import Gap.Recovery.Section8.ActualM23GeneralAnnulusScore
public import Gap.Core.Transfer.QuadraticLine
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer TensorProduct
open scoped ENNReal ContDiff Topology InnerProductSpace TensorProduct Interval
set_option maxHeartbeats 1800000 in
theorem actual_M23_general_annulus_wedge {c C:ℝ}(hc:0<c)(hcc:c≤C):
    ∃ D≥0, ∀ {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}{s:ℝ}
      {p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
      (Q:CommonPhysicalSources hn p pair s ι)(hs:0<s){t:ℝ}(ht:0<t)(htU:2*t≤Q.U)
      (hSmall:((C*Real.exp 2)*Real.exp 1920000*(2^52:ℝ))*t^48≤1)
      {b:ℝ}(hb:b∈Ioc 0 1){x:Amb n}(hx:‖x‖=Real.sqrt n)
      (z:ℤ)(hz:x∈dyadicBand s Q.scale z t)
      {g v:Amb n→ℝ}(hgm:Measurable g)(hg₂:MemLp g 2 (weighted ρ))
      (hvm:Measurable v)(hv₂:MemLp v 2 (weighted ρ))(hv₀:∀ᵐy∂weighted ρ,0≤v y)
      (hgs:∀ᵐy∂weighted ρ,g y≠0→0<(centralBand c C s Q.scale t).indicator Q.weight y)
      {M:ℝ}(hM:0≤M)
      (hRatio:∀ᵐy∂weighted ρ,g y^2/((centralBand c C s Q.scale t).indicator Q.weight y)≤M*v y)
      (a:Amb n)(ha:⟪a,x⟫_ℝ=0),
      ‖bivector (sphereBivector n x a) (∫l in b*t/2..b*t,normalScoreVector n (weighted ρ) A g l x)‖^2≤
        M*D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*
          ((∫l in b*t/2..b*t,wedgeDensity n l ρ A v x a)/(b*t)):=by
  obtain ⟨D,hD,hAnn⟩:=actual_M23_general_annulus_score hc hcc
  refine ⟨D,hD,?_⟩
  intro n hn ρ A s p pair ι Q hs t ht htU hSmall b hb x hx z hz g v hgm hg₂ hvm hv₂ hv₀ hgs M hM hRatio a ha
  let τ:=weighted ρ
  let l:=b*t
  let d:=sphereBivector n x a
  let V:=∫ℓ in l/2..l,normalScoreVector n τ A g ℓ x
  have hl:0<l:=mul_pos hb.1 ht
  have hle:l/2≤l:=by linarith
  let e:=(‖d‖)⁻¹ • d
  change ‖bivector d V‖^2≤M*D*s*b^(49/100:ℝ)*Real.exp (-(Real.log 2)^2*(z:ℝ)^2/491520000)*((∫ℓ in l/2..l,wedgeDensity n ℓ ρ A v x a)/l)
  by_cases hd:d=0
  · have h0 : ∀ ℓ,wedgeDensity n ℓ ρ A v x a=0 := by
      intro ℓ
      unfold wedgeDensity
      rw [show sphereBivector n x a=d from rfl,hd]
      simp [roundBivectorStressQuad,lineTensor]
    simp [hd,bivector_norm_sq_gram,h0]
  have he:‖e‖=1:=by
    unfold e
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd)]
  have hA:=hAnn hn Q hs ht htU hSmall hb hx z hz hgm hg₂ hvm hv₂ hv₀ hgs hM hRatio he
  have hVC : lineComplement e V=∫ℓ in l/2..l,lineComplement e (normalScoreVector n τ A g ℓ x) := by
    unfold V
    rw [intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le hle]
    obtain ⟨_,_,hc⟩ := weak_score_time_continuous hn pair (L:=l) (half_pos hl) hx hg₂ e
    exact ((lineComplement e).integral_comp_comm ((hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)).symm
  have hAxis (ℓ : ℝ):
      ‖d‖^2*(∫y,kernel n ℓ x y*v y*projectedLineGap n A e y∂τ)=
        wedgeDensity n ℓ ρ A v x a := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    change ‖d‖^2*(kernel n ℓ x y*v y*projectedLineGap n A e y)=
      kernel n ℓ x y*v y*roundBivectorStressQuad n A y d
    rw [←quad_axis d A y]
    unfold e
    ring
  have hInt : ‖d‖^2*(∫ℓ in l/2..l,∫y,kernel n ℓ x y*v y*projectedLineGap n A e y∂τ)=
        ∫ℓ in l/2..l,wedgeDensity n ℓ ρ A v x a := by
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    funext ℓ
    exact hAxis ℓ
  rw [bivector_norm_sq_projected,←show e=(‖d‖)⁻¹ • d from rfl,hVC]
  have hW:=mul_le_mul_of_nonneg_left hA (sq_nonneg ‖d‖)
  change _≤_ at hW
  convert hW using 1
  rw [←hInt]
  ring
end YauGap.Recovery
