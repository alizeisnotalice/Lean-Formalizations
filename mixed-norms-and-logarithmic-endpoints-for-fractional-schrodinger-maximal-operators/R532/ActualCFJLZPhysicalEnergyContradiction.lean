module
public import R532.ActualCFJLZPhysicalPairSum

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem physical_projection_energy_scalar (C C₁ Cl Ca p q β d D e v τ b₀ c₀ L δ₀ Cg:ℝ)
    (hC:0≤C)(hC₁:0<C₁)(hCl:0<Cl)(hCa:0≤Ca)(hp:0≤p)(hq:0≤q)
    (hβ:0≤β)(hd:d=3*β)(hD:0≤D)(hτ:0<τ)(hb₀:0<b₀)(hL:0<L)
    (hδ:0<δ₀)(hCg:0<Cg)(he:5*e+2*v≤6*e)(hGap:6*e+2*c₀<29*b₀*τ/120):
    ∀ᶠK:ℝ in atTop,∀H A S U M lam a₁ Dloss Lamp mass:ℝ,
      0<H→K^b₀/L≤H→0<A→1≤S→S≤K→A≤12*S→0<U→0<M→0≤lam→0≤a₁→
      0<Dloss→Dloss≤Cl*(Real.log K)^p→0≤Lamp→Lamp≤Ca*(Real.log K)^q→
      U≤C₁*H^(-τ/2)*A^β→lam≤Lamp*K^v*U*a₁→U*M/(2*Dloss)≤mass→
      mass*(a₁*K^(-e))^2≤C*K^e*(K/S)^D*
        (projectionPhysicalB1 δ₀ K H S U (τ/100) e)^(2/3:ℝ)*
        (projectionPhysicalB2 δ₀ Cg K H S U M (τ/100) (τ/100) d e)^(1/3:ℝ)*S⁻¹→
        lam^2*M^(2/3:ℝ)<K^(D-2*c₀):=by
  let G₁:=projectionGeomConstant δ₀
  let G₂:=Cg*G₁^d
  have hG₁:0<G₁:=by unfold G₁;linarith [(projectionGeomConstant_bounds hδ).1]
  have hG₂:0<G₂:=by unfold G₂;positivity
  let C':=C*G₁^(2/3:ℝ)*G₂^(1/3:ℝ)
  have hC':0≤C':=by unfold C';positivity
  let C'' := Ca^2*(2*Cl)*C'*C₁^(1/2:ℝ)*(12:ℝ)^(β/2)
  have hC'':0≤C'':=by unfold C'';positivity
  have H:=prop26_scalar_power_impossible C'' (2*q+p) D e τ b₀ c₀ L hC'' hτ hb₀ hL hGap
  filter_upwards [H,eventually_ge_atTop (Real.exp 1)] with K hEvent hK H A S U M lam a₁ Dloss Lamp mass hH hHlb hA hS hSK hAS hU hM hlam ha₁ hLoss hLossLog hLamp hAmpLog hCount hAmp hMass hEn
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hK1:1≤K:=(Real.one_le_exp (by norm_num)).trans hK
  have hS0:0<S:=by linarith
  have hLog:0<Real.log K:=by
    have H:=Real.log_le_log (Real.exp_pos _) hK
    rw [Real.log_exp] at H;linarith
  let B₁:=K^(2*e)*H^((τ/100)/2)*S^(3/2:ℝ)*U^(-1/2:ℝ)
  let B₂:=K^(2*e)*H^(τ/100+(τ/100)/2)*M*S^(-d/2)*U^(-1/2:ℝ)
  have hB₁:0<B₁:=by unfold B₁;positivity
  have hB₂:0<B₂:=by unfold B₂;positivity
  change mass*(a₁*K^(-e))^2≤C*K^e*(K/S)^D*(G₁*B₁)^(2/3:ℝ)*(G₂*B₂)^(1/3:ℝ)*S⁻¹ at hEn
  rw [Real.mul_rpow hG₁.le hB₁.le,Real.mul_rpow hG₂.le hB₂.le] at hEn
  have hEnergy:M*U*a₁^2*K^(-2*e)/(2*Dloss)≤C'*K^e*(K/S)^D*S⁻¹*B₁^(2/3:ℝ)*B₂^(1/3:ℝ):=by
    have HH:=mul_le_mul_of_nonneg_right hMass (sq_nonneg (a₁*K^(-e)))
    rw [show U*M/(2*Dloss)*(a₁*K^(-e))^2=M*U*a₁^2*K^(-2*e)/(2*Dloss) by
      rw [show K^(-2*e)=(K^(-e))^2 by rw [←Real.rpow_mul_natCast hK0.le];congr 1;ring]
      ring] at HH
    exact HH.trans (hEn.trans_eq (by unfold C';ring))
  have hSolve:=prop26_scalar_energy_close hK1 hH hA hS hSK hU hM hlam ha₁ hD hC' hC₁
    (show 0<2*Dloss by positivity) hLamp hβ hd hAS he hCount hAmp hEnergy
  have hAmpSq:Lamp^2≤Ca^2*(Real.log K)^(2*q):=by
    have H:=pow_le_pow_left₀ hLamp hAmpLog 2
    rw [show (Ca*(Real.log K)^q)^2=Ca^2*(Real.log K)^(2*q) by
      rw [show (Real.log K)^(2*q)=((Real.log K)^q)^2 by rw [←Real.rpow_mul_natCast hLog.le];congr 1;ring];ring] at H
    exact H
  calc
    _≤_:=hSolve
    _≤ (Ca^2*(Real.log K)^(2*q)*(2*(Cl*(Real.log K)^p))*C'*C₁^(1/2:ℝ)*(12:ℝ)^(β/2))*
          K^(D+6*e)*H^(-29*τ/120):=by gcongr
    _=C''*(Real.log K)^(2*q+p)*K^(D+6*e)*H^(-29*τ/120):=by
      unfold C''
      rw [Real.rpow_add hLog]
      ring
    _<_:=hEvent H hHlb

end R532.CFJLZSelection
