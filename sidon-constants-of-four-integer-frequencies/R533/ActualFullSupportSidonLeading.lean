module
public import R533.ActualFullSupportLeading

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def fullSidonLeading {m:ℕ}(k b:Fin m→ℤ):ℝ:=
  (cos (π/(relationLength k:ℝ)))⁻¹*(1+(π^2-fullA k b^2)/(2*fullM k b))

/-- Equation (7.1) of the paper, with a genuine absolute error bound uniform
in the second basis row for a fixed full-support first row. -/
theorem actual_fullSupport_Sidon_leading (k:Fin 4→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0):
    ∃C D0:ℝ,0<C∧1≤D0∧∀A B H:ℕ,normalizedTuple A B H→∀b:Fin 4→ℤ,
      rankTwoAffineLattice (fourTuple A B H) k b→D0≤transverseDistance k b→
      |sidonConstant (fourTuple A B H)-fullSidonLeading k b|≤C*(transverseDistance k b)⁻¹^3:=by
  obtain ⟨K,D1,hK,hD1,hLead⟩:=actual_fullSupport_CL_leading k hl hk
  let c:=cos (π/(relationLength k:ℝ))
  have hc:0<c:=(branch_theta_pos k hl).2.2
  let C:=2/c^2*(K+π^4/4)
  let D0:=D1+π^2/c
  have hC:0<C:=by unfold C;positivity
  have hD0:1≤D0:=by unfold D0;linarith[show 0≤π^2/c by positivity]
  refine ⟨C,D0,hC,hD0,fun A B H hn b hL hD=>?_⟩
  let D:=transverseDistance k b
  let ρ:=D⁻¹
  let n:=fourTuple A B H
  let u:=actualCL (oneDimensionalRows n)
  let δ:ℝ:=(π^2-fullA k b^2)/(2*fullM k b)
  have hd:1≤D:=hD0.trans hD
  have hDp:0<D:=by linarith
  have hρ:0<ρ:=inv_pos.mpr hDp
  have hρ1:ρ≤1:=inv_le_one_of_one_le₀ hd
  have hL':D1≤D:=by unfold D0 at hD;linarith[show 0≤π^2/c by positivity]
  have hDM:D^2≤fullM k b:=(fullM_D_bounds k b hl hk ⟨0,hk 0⟩).1
  have hM:0<fullM k b:=(sq_pos_of_pos hDp).trans_le hDM
  have hA:=fullHalfDistance_bounds (fullAlpha k b)
  change 0≤fullA k b∧fullA k b≤π/2 at hA
  have hP:0≤π^2-fullA k b^2:=by nlinarith[pow_le_pow_left₀ hA.1 hA.2 2]
  have hδ:0≤δ:=by unfold δ;positivity
  have hδU:δ≤π^2/2*ρ^2:=by
    unfold δ
    calc
      _≤π^2/(2*fullM k b):=div_le_div_of_nonneg_right (by nlinarith[sq_nonneg (fullA k b)]) (by positivity)
      _≤π^2/(2*D^2):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      _=_:=by unfold ρ;field_simp <;> ring
  have hApprox:|u-fullLeading k b|≤K*ρ^3:=hLead A B H hn b hL hL'
  have hBounds:=actual_two_row_bound hn hL hl hDp
  change c-π^2/(2*D^2)≤u∧u≤c at hBounds
  have hLoss:π^2/(2*D^2)=π^2/2*ρ^2:=by unfold ρ;field_simp <;> ring
  rw[hLoss] at hBounds
  have hHalf:π^2/2*ρ^2≤c/2:=by
    have H':π^2/c≤D:=by unfold D0 at hD;linarith
    have hh:π^2*ρ≤c:=by
      unfold ρ
      rw[←div_eq_mul_inv,div_le_iff₀ hDp]
      nlinarith only [(div_le_iff₀ hc).1 H']
    have H'':π^2*ρ*ρ≤c*1:=mul_le_mul hh hρ1 hρ.le hc.le
    nlinarith
  have hu:c/2≤u:=by linarith[hBounds.1]
  have hup:0<u:=by linarith
  have hInv:0<c*u:=mul_pos hc hup
  have hCInv:(c*u)⁻¹≤2/c^2:=by
    have H:c^2/2≤c*u:=by nlinarith [mul_le_mul_of_nonneg_left hu hc.le]
    calc
      _≤(c^2/2)⁻¹:=(inv_le_inv₀ hInv (by positivity)).2 H
      _=_:=by ring
  have he: u⁻¹-c⁻¹*(1+δ)=(fullLeading k b-u+δ*(c-u))/(c*u):=by
    have hLE:fullLeading k b=c-c*δ:=by unfold fullLeading δ c;ring
    rw[hLE]
    field_simp [hc.ne',hup.ne'] <;> ring
  have hNumer:|fullLeading k b-u+δ*(c-u)|≤(K+π^4/4)*ρ^3:=by
    have hρp:ρ^4≤ρ^3:=by nlinarith[mul_nonneg (pow_nonneg hρ.le 3) (sub_nonneg.mpr hρ1)]
    calc
      _≤|fullLeading k b-u|+|δ*(c-u)|:=abs_add_le _ _
      _≤K*ρ^3+(π^2/2*ρ^2)*(π^2/2*ρ^2):=by
        rw[abs_sub_comm (fullLeading k b),abs_of_nonneg (mul_nonneg hδ (sub_nonneg.mpr hBounds.2))]
        exact add_le_add hApprox (mul_le_mul hδU (by linarith[hBounds.1]) (sub_nonneg.mpr hBounds.2) (by positivity))
      _=K*ρ^3+(π^4/4)*ρ^4:=by ring
      _≤K*ρ^3+(π^4/4)*ρ^3:=add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hρp (show 0≤π^4/4 by positivity))
      _=_:=by ring
  rw[sidonConstant_inverse_actualCL (by decide : 0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)]
  change |u⁻¹-c⁻¹*(1+δ)|≤C*ρ^3
  rw[he,abs_div,abs_of_pos hInv,div_eq_mul_inv]
  calc
    _≤(K+π^4/4)*ρ^3*(2/c^2):=mul_le_mul hNumer hCInv (by positivity) (by positivity)
    _=_:=by unfold C;ring

end
end R533.Actual
