module
public import R604.ActualHilbertBad

@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter CZ
open scoped ENNReal
noncomputable section

theorem realHilbertMax_add {f g:ℝ→ℂ} (hf:Integrable f) (hg:Integrable g) (x:ℝ):
    realHilbertMax (f+g) x≤realHilbertMax f x+realHilbertMax g x:=by
  unfold realHilbertMax
  refine iSup_le fun a=>iSup_le fun ha=>?_
  have he:realHilbertAt a (f+g) x=realHilbertAt a f x+realHilbertAt a g x:=by
    unfold realHilbertAt
    simp_rw [Pi.add_apply,mul_add]
    rw [integral_add (sharpHilbert_integrand ha hf x) (sharpHilbert_integrand ha hg x)]
  rw [he]
  refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact add_le_add (le_iSup_of_le a (le_iSup_of_le ha le_rfl)) (le_iSup_of_le a (le_iSup_of_le ha le_rfl))

theorem realHilbertMax_weak_continuous {f:ℝ→ℂ} (hf:Continuous f) (hI:Integrable f)
    {t:ℝ} (ht:0<t):
    ENNReal.ofReal t*volume {x:ℝ|ENNReal.ofReal (3*t)<realHilbertMax f x}≤
      50000*(∫⁻x,ENNReal.ofReal ‖f x‖) := by
  let g:=goodPart f t
  let b:=badPart f t
  let E:=enlargedBadSet f t
  let P:=badPotential f t
  let M:=realCenteredHL (fun y=>ENNReal.ofReal ‖b y‖)
  let A:=∫⁻x,ENNReal.ofReal ‖f x‖
  let G:={x:ℝ|ENNReal.ofReal t<realHilbertMax g x}
  let B:={x:ℝ|ENNReal.ofReal t<P x}
  let D:={x:ℝ|ENNReal.ofReal (t/16)<M x}
  have hg:Integrable g:=goodPart_integrable hf.measurable hI _
  have hb:Integrable b:=badPart_integrable hf.measurable hI _
  have hg2:MemLp g 2:=goodPart_memLp_two hf hI ht
  have eF:f=g+b:=by unfold b badPart g;abel
  have hSub:{x:ℝ|ENNReal.ofReal (3*t)<realHilbertMax f x}⊆ E∪(G∪(B∪D)):=by
    intro x hx
    by_cases hE:x∈E
    · exact Or.inl hE
    right
    by_contra hn
    have hg':realHilbertMax g x≤ENNReal.ofReal t:=le_of_not_gt fun h=>hn (Or.inl h)
    have hb':P x≤ENNReal.ofReal t:=le_of_not_gt fun h=>hn (Or.inr (Or.inl h))
    have hd':M x≤ENNReal.ofReal (t/16):=le_of_not_gt fun h=>hn (Or.inr (Or.inr h))
    have hM:16*M x≤ENNReal.ofReal t:=by
      apply (mul_le_mul' le_rfl hd').trans_eq
      rw [show (16:ℝ≥0∞)=ENNReal.ofReal 16 by norm_num,←ENNReal.ofReal_mul (by norm_num),
        show (16:ℝ)*(t/16)=t by ring]
    have H:realHilbertMax f x≤realHilbertMax g x+(P x+16*M x):=by
      rw [eF]
      exact (realHilbertMax_add hg hb x).trans (add_le_add le_rfl (sharpBad_pointwise hf.measurable hI t x hE))
    change ENNReal.ofReal (3*t)<realHilbertMax f x at hx
    apply not_lt_of_ge _ hx
    apply H.trans
    refine (add_le_add hg' (add_le_add hb' hM)).trans_eq ?_
    rw [←ENNReal.ofReal_add ht.le ht.le,←ENNReal.ofReal_add ht.le (by positivity),show t+(t+t)=3*t by ring]
  have hE:ENNReal.ofReal t*volume E≤4*A:=by
    apply (mul_le_mul' le_rfl (enlargedBadSet_budget hI ht)).trans_eq
    rw [←mul_assoc,←ENNReal.ofReal_mul ht.le,show t*(4/t)=4 by field_simp]
    norm_num
    unfold A
    simp_rw [←ofReal_norm]
  have hmG:= (realHilbertMax_strong_two g hg2).1
  have hMG:ENNReal.ofReal (t^2)*volume G≤∫⁻x,(realHilbertMax g x)^2:=by
    have hS:G⊆{x:ℝ|ENNReal.ofReal (t^2)≤(realHilbertMax g x)^2}:=by
      intro x hx
      change ENNReal.ofReal (t^2)≤(realHilbertMax g x)^2
      rw [ENNReal.ofReal_pow ht.le]
      exact pow_le_pow_left' hx.le 2
    exact (mul_le_mul' le_rfl (measure_mono hS)).trans
      (mul_meas_ge_le_lintegral₀ (hmG.pow_const 2).aemeasurable _)
  have hG:ENNReal.ofReal t*volume G≤49152*A:=by
    have H:=hMG.trans ((realHilbertMax_strong_two g hg2).2.trans
      (mul_le_mul' le_rfl (goodPart_square_integral hf hI ht)))
    have HH:=mul_le_mul' (le_rfl (a:=ENNReal.ofReal (1/t))) H
    change ENNReal.ofReal (1/t)*(ENNReal.ofReal (t^2)*volume G)≤
      ENNReal.ofReal (1/t)*(24576*(ENNReal.ofReal (2*t)*A)) at HH
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),show 1/t*t^2=t by field_simp] at HH
    calc _≤_:=HH
         _=_:=by rw [←mul_assoc,←mul_assoc,show (24576:ℝ≥0∞)=ENNReal.ofReal 24576 by norm_num,
                      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
                      show (1/t*24576)*(2*t)=49152 by field_simp <;> ring];norm_num
  have hB:ENNReal.ofReal t*volume B≤320*A:=by
    have hSub':B⊆{x:ℝ|ENNReal.ofReal t≤P x}:=fun x hx=>show ENNReal.ofReal t≤P x from hx.le
    exact ((mul_le_mul' le_rfl (measure_mono hSub')).trans
      (mul_meas_ge_le_lintegral₀ (badPotential_measurable f t).aemeasurable _)).trans (badPotential_L1 hf.measurable hI t)
  have hFin:(∫⁻x,ENNReal.ofReal ‖b x‖)≠⊤:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hb.norm (Filter.Eventually.of_forall (fun _=>norm_nonneg _))]
    exact ENNReal.ofReal_ne_top
  have hD:ENNReal.ofReal t*volume D≤96*A:=by
    have HM:=realCenteredHL_weak (fun y=>ENNReal.ofReal ‖b y‖) (badPart_measurable hf.measurable t).norm.ennreal_ofReal hFin (c:=ENNReal.ofReal (t/16))
      (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
    apply (mul_le_mul' le_rfl HM).trans
    have hA:=badPart_mass hf.measurable hI t
    apply (mul_le_mul' le_rfl (ENNReal.div_le_div_right (mul_le_mul' le_rfl hA) _)).trans_eq
    rw [div_eq_mul_inv,mul_comm (ENNReal.ofReal t),mul_assoc,
      ←ENNReal.ofReal_inv_of_pos (by positivity:0<t/16),←ENNReal.ofReal_mul (by positivity),
      show (t/16)⁻¹*t=16 by field_simp,
      show (16:ℝ) = 16 by rfl]
    norm_num [mul_assoc,mul_comm,mul_left_comm]
    unfold A
    simp_rw [←ofReal_norm]
    rw [←mul_assoc,←mul_assoc];norm_num
  apply (mul_le_mul' le_rfl ((measure_mono hSub).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _))))))).trans
  rw [mul_add,mul_add,mul_add]
  apply (add_le_add hE (add_le_add hG (add_le_add hB hD))).trans
  rw [←add_mul,←add_mul,←add_mul]
  exact mul_le_mul' (by norm_num) le_rfl

end
end R604
