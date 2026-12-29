module
public import R532.ActualCFJLZLemma25Scalar

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

theorem heavy_incidence_power_identity {H L Dv cδ cI β η τ δ₀ J:ℝ}
    (hH:0<H)(hL:0<L)(hDv:0<Dv)(hcδ:0<cδ)(hJ:0<J):
    let Λ:=H^(-2*β+δ₀)
    let X:=Λ*H^(-τ)
    let δ:=cδ/H
    cI*δ^(2*η-2*β)*(2*Λ*(L*Dv)^β)^(-1/2:ℝ)*(X/(8*J))^(3/2:ℝ)=
      (cI*cδ^(2*η-2*β)*(2*(L*Dv)^β)^(-1/2:ℝ))*H^(δ₀-2*η-3*τ/2)/(8*J)^(3/2:ℝ) :=by
  dsimp
  let B:ℝ:=2*(L*Dv)^β
  have hB:0<B:=mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos hL hDv) _)
  have hEq:2*H^(-2*β+δ₀)*(L*Dv)^β=B*H^(-2*β+δ₀):=by unfold B;ring
  rw [hEq,Real.div_rpow hcδ.le hH.le,
    Real.mul_rpow hB.le (Real.rpow_nonneg hH.le _),←Real.rpow_mul hH.le,
    Real.div_rpow (mul_nonneg (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hH.le _)) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hH.le _) (Real.rpow_nonneg hH.le _),
    ←Real.rpow_mul hH.le,←Real.rpow_mul hH.le]
  have hP: H^((-2*β+δ₀)*(-1/2))*H^((-2*β+δ₀)*(3/2))*H^(-τ*(3/2)) =
      H^(δ₀-2*β-3*τ/2):=by
    rw [←Real.rpow_add hH,←Real.rpow_add hH]
    congr 1
    ring
  have hP':H^(δ₀-2*β-3*τ/2)/H^(2*η-2*β)=H^(δ₀-2*η-3*τ/2):=by
    rw [←Real.rpow_sub hH]
    congr 1
    ring
  calc
    _=(cI*cδ^(2*η-2*β)*B^(-1/2:ℝ))*((H^((-2*β+δ₀)*(-1/2))*H^((-2*β+δ₀)*(3/2))*H^(-τ*(3/2)))/H^(2*η-2*β))/(8*J)^(3/2:ℝ):=by ring
    _=_:=by rw [hP,hP']

theorem lemma25_power_bound {H L Dv D cδ cI β η τ δ₀ ζ ω d J N M C₀ Q₀ Y:ℝ}
    (hH:0<H)(hL:0<L)(hDv:0<Dv)(hD:0<D)(hcδ:0<cδ)(hcI:0<cI)(hJ:0<J)(hN:0<N)
    (hC₀:0<C₀)(hM:0<M)(hQ₀:0≤Q₀)(hY:0≤Y)(hβ:d=3*β)
    (h:Y ≤
      (2*(Q₀*H^(2*ω))*(J*N)*(C₀*M*H^ζ*D^d))/
      (cI*(cδ/H)^(2*η-(d+β)/2)*(2*(H^(-2*β+δ₀))*(L*Dv)^β)^(-1/2:ℝ)*
        ((H^(-2*β+δ₀)*H^(-τ))/(8*J))^(3/2:ℝ))):
    Y ≤ (2*Q₀*C₀*D^d/(cI*cδ^(2*η-2*β)*(2*(L*Dv)^β)^(-1/2:ℝ)))*
      M*(J*N)*(8*J)^(3/2:ℝ)*H^(2*ω+ζ+2*η+3*τ/2-δ₀) :=by
  have hExp:2*η-(d+β)/2=2*η-2*β:=by rw [hβ];ring
  rw [hExp] at h
  have hEq:=heavy_incidence_power_identity (H:=H) (L:=L) (Dv:=Dv) (cδ:=cδ) (cI:=cI)
    (β:=β) (η:=η) (τ:=τ) (δ₀:=δ₀) (J:=J) hH hL hDv hcδ hJ
  dsimp at hEq
  rw [hEq] at h
  apply h.trans_eq
  have he:H^(2*ω+ζ+2*η+3*τ/2-δ₀)=H^(2*ω)*H^ζ/H^(δ₀-2*η-3*τ/2):=by
    rw [←Real.rpow_add hH,←Real.rpow_sub hH]
    congr 1
    ring
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

end R532.CFJLZSelection
