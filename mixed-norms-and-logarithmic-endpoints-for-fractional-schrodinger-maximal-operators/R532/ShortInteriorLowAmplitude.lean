module
public import R532.ShortInteriorLowPowerVariation

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorLowAmplitude (α s γ u:ℝ):ℝ:=u^α*shortInteriorWeight s γ u

theorem shortInteriorLowAmplitude_pos {u:ℝ}(hu:0<u)(α s γ:ℝ):0 < shortInteriorLowAmplitude α s γ u:=by unfold shortInteriorLowAmplitude;positivity [shortInteriorWeight_pos s γ u]

theorem shortInteriorLowAmplitude_smooth (α s γ:ℝ):ContDiffOn ℝ ∞ (shortInteriorLowAmplitude α s γ) (Ioi 0):=
  (contDiffOn_fun_id.rpow_const_of_ne (fun u hu=>(show 0<u from hu).ne')).mul (shortInteriorWeight_smooth s γ).contDiffOn

theorem shortInteriorLowAmplitude_eq (α s γ:ℝ){u:ℝ}(hu:0<u):
    shortInteriorLowAmplitude α s γ u=shortInteriorBesselCorrection s 0 1 u*shortInteriorLowPower (α-s) γ u:=by
  unfold shortInteriorLowAmplitude shortInteriorWeight shortInteriorBesselCorrection shortInteriorLowPower
  rw [zero_div,Real.rpow_zero,one_mul,inv_one,one_mul,shortInteriorJapanese_power hu]
  change u^α*(u^(-s)*(1+u⁻¹^2)^(-s/2)*shortInteriorLog u^(-γ))=_
  rw [show α-s=α+(-s) by ring,Real.rpow_add hu];ring

theorem shortInteriorLowAmplitude_jets (α s γ:ℝ):∃C>0,∀u>0,
    u* |deriv (shortInteriorLowAmplitude α s γ) u|≤C*shortInteriorLowAmplitude α s γ u ∧
    u^2* |deriv (deriv (shortInteriorLowAmplitude α s γ)) u|≤C*shortInteriorLowAmplitude α s γ u:=by
  let W:=shortInteriorWeight s γ
  let f:=shortInteriorLowAmplitude α s γ
  let V:=fun u:ℝ=>u^α
  let K:=|α|+|s|+|γ|
  let C:=1+K^2+K+2*|s|+5*|γ|
  have hK:0≤K:=by unfold K;positivity
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro u hu
  have hV:ContDiffOn ℝ ∞ V (Ioi 0):=contDiffOn_fun_id.rpow_const_of_ne (fun u hu=>(show 0<u from hu).ne')
  have h1:deriv V u=α*u^(α-1):=by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id u).rpow_const (p:=α) (Or.inl hu.ne')).deriv
  have h2:deriv (deriv V) u=α*(α-1)*u^(α-2):=by
    have hE:deriv V=ᶠ[𝓝 u] fun v=>α*v^(α-1):=(eventually_gt_nhds hu).mono (fun v hv=>by simpa only [id_eq,one_mul] using ((hasDerivAt_id v).rpow_const (p:=α) (Or.inl hv.ne')).deriv)
    rw [hE.deriv_eq]
    have H:=(((hasDerivAt_id u).rpow_const (p:=α-1) (Or.inl hu.ne')).const_mul α).deriv
    change deriv (fun v=>α*v^(α-1)) u=_ at H
    rw [H];simp only [id_eq,one_mul];rw [show α-1-1=α-2 by ring];ring
  have hS:=shortInteriorWeightSlope_bound hu s γ
  have hW:=shortInteriorWeight_pos s γ u
  have hJ:=shortInteriorWeight_deriv hu s γ
  have hJ2:=shortInteriorWeight_deriv2 hu s γ
  have hE1:u*deriv f u=f u*(α+shortInteriorWeightSlope s γ u):=by
    change u*deriv (fun u=>V u*W u) u=_
    rw [shortInterior_product_deriv hV (shortInteriorWeight_smooth s γ).contDiffOn hu,h1]
    have hP:u*u^(α-1)=u^α:=by rw [Real.rpow_sub hu,Real.rpow_one];field_simp
    change _=V u*W u*(α+shortInteriorWeightSlope s γ u)
    calc
      _=α*(u*u^(α-1))*W u+V u*(u*deriv W u):=by ring
      _=_:=by rw [hP,hJ];unfold V;ring
  have hE2:u^2*deriv (deriv f) u=f u*((α+shortInteriorWeightSlope s γ u)^2-(α+shortInteriorWeightSlope s γ u)+u*deriv (shortInteriorWeightSlope s γ) u):=by
    change u^2*deriv (deriv (fun u=>V u*W u)) u=_
    rw [shortInterior_product_deriv2 hV (shortInteriorWeight_smooth s γ).contDiffOn hu,h1,h2]
    have hP:u*u^(α-1)=u^α:=by rw [Real.rpow_sub hu,Real.rpow_one];field_simp
    have hP2:u^2*u^(α-2)=u^α:=by rw [Real.rpow_sub hu,Real.rpow_two];field_simp
    change _=V u*W u*((α+shortInteriorWeightSlope s γ u)^2-(α+shortInteriorWeightSlope s γ u)+u*deriv (shortInteriorWeightSlope s γ) u)
    calc
      _=α*(α-1)*(u^2*u^(α-2))*W u+2*α*(u*u^(α-1))*(u*deriv W u)+V u*(u^2*deriv (deriv W) u):=by ring
      _=_:=by rw [hP,hP2,hJ,hJ2];unfold V;ring
  have hBound:|α+shortInteriorWeightSlope s γ u|≤K:=(abs_add_le _ _).trans (add_le_add le_rfl hS.1) |>.trans_eq (by unfold K;ring)
  have hf:0<f u:=shortInteriorLowAmplitude_pos hu _ _ _
  constructor
  · have H:=congrArg abs hE1
    rw [abs_mul,abs_of_pos hu,abs_mul,abs_of_pos hf] at H
    rw [H,mul_comm C]
    exact mul_le_mul_of_nonneg_left (hBound.trans (by unfold C;linarith [sq_nonneg K,abs_nonneg s,abs_nonneg γ])) hf.le
  · have H:=congrArg abs hE2
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos hf] at H
    rw [H,mul_comm C]
    apply mul_le_mul_of_nonneg_left _ hf.le
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos hu]
    have hSq:=pow_le_pow_left₀ (abs_nonneg _) hBound 2
    rw [sq_abs] at hSq
    unfold C;linarith [hS.2]

end
end R532
